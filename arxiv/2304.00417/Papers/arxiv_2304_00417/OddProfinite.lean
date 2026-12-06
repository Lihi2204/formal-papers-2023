module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennadiy Feldman, "On a characterization of
   shifts of Haar distributions on compact open subgroups of a compact Abelian group",
   arXiv:2304.00417v1, https://arxiv.org/abs/2304.00417. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2304_00417.Defs
public import PaperLib.Algebra.Group.Subgroup.RatLocalizedSubgroup
public import PaperLib.GroupTheory.Torsion.PrimaryDecomposition
public import Mathlib.NumberTheory.Padics.ProperSpace

import PaperLib.GroupTheory.Torsion.DivisibleStructure
import PaperLib.GroupTheory.Torsion.ReducedUlm
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

/-!
# Odd-Profinite Product Groups and Their Pontryagin Duals

This module develops the structure and Pontryagin duality of compact totally disconnected Abelian
groups of the form
$$
\mathbf{P}_{p > 2} (\Delta_p^{n_p} \times F_p),
$$
where $n_p \in \mathbb{N}$ and each $F_p$ is a finite discrete Abelian $p$-group (Eq. (2) and
Eq. (4) of Gennadiy Feldman, `arXiv:2304.00417v1`), under standard Lean axioms:

1. **Model and predicate**: `OddPrime`, `OddProfiniteModel`, `IsOddPadicProduct`, and basic
   invariance properties (`isOddPadicProduct_of_equiv`, `isOddPadicProduct_of_subsingleton`).
2. **Pontryagin duality of $\Delta_p$ and infinite products**:
   `padicIntPontryaginEquiv` ($\widehat{\Delta_p} \simeq^+ \mathbb{Z}(p^\infty)$) and the dual
   of a product of compact Abelian groups as a direct sum of duals.
3. **Dual characterization and closed-subgroup heredity**:
   `isOddPadicProduct_iff_pontryaginDual` characterizes `IsOddPadicProduct X` among compact
   Hausdorff Abelian groups by odd torsion and finiteness of all odd-$p$-socles of $\widehat{X}$;
   `isOddPadicProduct_iff_exists_finite_pGroup` links to arbitrary finite discrete $p$-groups
   $F_p$; `IsOddPadicProduct.closedSubgroup` deduces closed-subgroup heredity.

## Main declarations

* `Papers.arxiv_2304_00417.OddPrime`, `Papers.arxiv_2304_00417.OddProfiniteModel`,
  `Papers.arxiv_2304_00417.IsOddPadicProduct`,
  `Papers.arxiv_2304_00417.isOddPadicProduct_iff_exists_finite_pGroup`,
  `Papers.arxiv_2304_00417.padicIntPontryaginEquiv`,
  `Papers.arxiv_2304_00417.isOddPadicProduct_iff_pontryaginDual`,
  `Papers.arxiv_2304_00417.IsOddPadicProduct.closedSubgroup`.

## Source correspondence

* `main.tex` (`arXiv:2304.00417v1`), Section 2 (Eq. (2), Eq. (4)).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_00417

open Function Filter Topology
open scoped DirectSum

/-! ### 1. Odd $p$-Adic Product Model -/

section OddPadicModel

/-- The subtype of odd prime numbers $p \in \mathcal{P}$ with $p > 2$. -/
abbrev OddPrime : Type := {p : ℕ // p.Prime ∧ 2 < p}

/-- Canonical compact totally disconnected odd-$p$-adic product group
$\mathbf{P}_{p > 2} (\Delta_p^{n_p} \times F_p)$ (Eq. (2)), where $F_p = \prod_{i=1}^{m_p}
\mathbb{Z}/p^{e_{p, i}}\mathbb{Z}$ is a finite discrete Abelian $p$-group. -/
abbrev OddProfiniteModel (n m : OddPrime → ℕ)
    (e : ∀ p : OddPrime, Fin (m p) → ℕ) : Type :=
  ∀ p : OddPrime, (Fin (n p) → @PadicInt p.1 ⟨p.2.1⟩) × (∀ i : Fin (m p), ZMod (p.1 ^ e p i))

/-- Property that a topological Abelian group $X$ is topologically isomorphic to a group of the
form $\mathbf{P}_{p > 2} (\Delta_p^{n_p} \times F_p)$ (Eq. (2)), where $n_p \in \mathbb{N}$ and
each $F_p$ is a finite discrete Abelian $p$-group. -/
def IsOddPadicProduct (X : Type*) [AddCommGroup X] [TopologicalSpace X] : Prop :=
  ∃ (n m : OddPrime → ℕ) (e : ∀ p : OddPrime, Fin (m p) → ℕ),
    Nonempty (X ≃ₜ+ OddProfiniteModel n m e)

lemma isOddPadicProduct_def (X : Type*) [AddCommGroup X] [TopologicalSpace X] :
    IsOddPadicProduct X ↔
      ∃ (n m : OddPrime → ℕ) (e : ∀ p : OddPrime, Fin (m p) → ℕ),
        Nonempty (X ≃ₜ+ OddProfiniteModel n m e) :=
  Iff.rfl

theorem isOddPadicProduct_of_equiv {X Z : Type*} [AddCommGroup X] [TopologicalSpace X]
    [AddCommGroup Z] [TopologicalSpace Z] (e : X ≃ₜ+ Z) (hZ : IsOddPadicProduct Z) :
    IsOddPadicProduct X := by
  rcases hZ with ⟨n, m, exp, ⟨eZ⟩⟩
  exact ⟨n, m, exp, ⟨e.trans eZ⟩⟩

theorem isOddPadicProduct_of_subsingleton {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [Subsingleton X] : IsOddPadicProduct X := by
  refine ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ i ↦ Fin.elim0 i, ⟨?_⟩⟩
  exact
    { toFun := fun _ _ ↦ (fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i)
      invFun := fun _ ↦ 0
      left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := fun _ ↦ funext fun _ ↦
        Prod.ext (funext fun i ↦ Fin.elim0 i) (funext fun i ↦ Fin.elim0 i)
      map_add' := fun _ _ ↦ funext fun _ ↦
        Prod.ext (funext fun i ↦ Fin.elim0 i) (funext fun i ↦ Fin.elim0 i)
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }

end OddPadicModel

/-! ### 2. Pontryagin Duality of $\Delta_p$ and Infinite Compact Products -/

section PadicAndProductDuality

private def pruferToAddCircleHom (p : ℕ) : Rat.PruferGroup p →+ AddCircle (1 : ℝ) :=
  QuotientAddGroup.map (Rat.intSubgroupInInvPrimes {p}) (AddSubgroup.zmultiples (1 : ℝ))
    ((Rat.castHom ℝ).toAddMonoidHom.comp (Rat.addSubgroupInvPrime p).subtype) fun q hq ↦ by
      rw [Rat.mem_intSubgroupInInvPrimes, AddSubgroup.mem_zmultiples_iff] at hq
      obtain ⟨n, hn⟩ := hq
      rw [AddSubgroup.mem_comap, AddSubgroup.mem_zmultiples_iff]
      refine ⟨n, ?_⟩
      change n • (1 : ℝ) = ((q : ℚ) : ℝ)
      rw [zsmul_one, ← hn, zsmul_one, Rat.cast_intCast]

private lemma pruferToAddCircleHom_injective (p : ℕ) : Injective (pruferToAddCircleHom p) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  obtain ⟨⟨q, hq⟩, rfl⟩ := Rat.pruferQuotientMk_surjective p x
  have hx' : (QuotientAddGroup.mk (q : ℝ) : AddCircle (1 : ℝ)) = 0 := hx
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at hx'
  obtain ⟨n, hn⟩ := hx'
  rw [zsmul_one] at hn
  have hqn : q = (n : ℚ) := Rat.cast_injective (by simpa using hn.symm)
  rw [Rat.pruferQuotientMk_eq_zero_iff, Rat.mem_intSubgroupInInvPrimes,
    AddSubgroup.mem_zmultiples_iff]
  exact ⟨n, by change n • (1 : ℚ) = q; rw [zsmul_one, hqn]⟩

private def padicOrder (p : ℕ) (hp : p.Prime) (x : Rat.PruferGroup p) : ℕ := by
  classical
  exact Nat.find (Rat.PruferGroup.exists_pow_smul_eq_zero hp x)

private lemma padicOrder_spec (p : ℕ) (hp : p.Prime) (x : Rat.PruferGroup p) :
    (p ^ padicOrder p hp x) • x = 0 := by
  classical
  exact Nat.find_spec (Rat.PruferGroup.exists_pow_smul_eq_zero hp x)

private lemma padicToZModPow_smul_eq {p : ℕ} [Fact p.Prime] {x : Rat.PruferGroup p}
    {m n : ℕ} (hm : (p ^ m) • x = 0) (hn : (p ^ n) • x = 0) (z : ℤ_[p]) :
    (PadicInt.toZModPow m z).val • x = (PadicInt.toZModPow n z).val • x := by
  let M := max m n
  have hcast : ∀ {k : ℕ} (hk : k ≤ M), (p ^ k) • x = 0 →
      (PadicInt.toZModPow M z).val • x = (PadicInt.toZModPow k z).val • x := by
    intro k hk hkx
    have hmod : (PadicInt.toZModPow M z).val ≡ (PadicInt.toZModPow k z).val [MOD p ^ k] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      calc ((PadicInt.toZModPow M z).val : ZMod (p ^ k))
          = ZMod.castHom (pow_dvd_pow p hk) (ZMod (p ^ k))
              (((PadicInt.toZModPow M z).val : ZMod (p ^ M))) := by
            rw [map_natCast]
        _ = ZMod.castHom (pow_dvd_pow p hk) (ZMod (p ^ k)) (PadicInt.toZModPow M z) := by
            rw [ZMod.natCast_zmod_val]
        _ = PadicInt.toZModPow k z := by
            rw [← PadicInt.zmod_cast_comp_toZModPow k M hk]; rfl
        _ = ((PadicInt.toZModPow k z).val : ZMod (p ^ k)) := by rw [ZMod.natCast_zmod_val]
    rcases le_total (PadicInt.toZModPow M z).val (PadicInt.toZModPow k z).val with hle | hle
    · obtain ⟨c, hc⟩ := (Nat.modEq_iff_dvd' hle).mp hmod
      have hsub : (PadicInt.toZModPow k z).val = (PadicInt.toZModPow M z).val + p ^ k * c := by
        omega
      have hc0 : (p ^ k * c) • x = 0 := by rw [mul_nsmul, hkx, smul_zero]
      rw [hsub, add_nsmul, hc0, add_zero]
    · obtain ⟨c, hc⟩ := (Nat.modEq_iff_dvd' hle).mp hmod.symm
      have hsub : (PadicInt.toZModPow M z).val = (PadicInt.toZModPow k z).val + p ^ k * c := by
        omega
      have hc0 : (p ^ k * c) • x = 0 := by rw [mul_nsmul, hkx, smul_zero]
      rw [hsub, add_nsmul, hc0, add_zero]
  exact (hcast (le_max_left m n) hm).symm.trans (hcast (le_max_right m n) hn)

private def padicPruferPairVal (p : ℕ) [Fact p.Prime] (z : ℤ_[p]) (x : Rat.PruferGroup p) :
    Circle :=
  AddCircle.toCircle
    (pruferToAddCircleHom p ((PadicInt.toZModPow (padicOrder p Fact.out x) z).val • x))

private lemma padicPruferPairVal_eq_of_pow_smul {p : ℕ} [Fact p.Prime] {x : Rat.PruferGroup p}
    {m : ℕ} (hm : (p ^ m) • x = 0) (z : ℤ_[p]) :
    padicPruferPairVal p z x =
      AddCircle.toCircle (pruferToAddCircleHom p ((PadicInt.toZModPow m z).val • x)) := by
  dsimp [padicPruferPairVal]
  rw [padicToZModPow_smul_eq (padicOrder_spec p Fact.out x) hm z]

private lemma padicPruferPairVal_add_left (p : ℕ) [Fact p.Prime] (z₁ z₂ : ℤ_[p])
    (x : Rat.PruferGroup p) :
    padicPruferPairVal p (z₁ + z₂) x =
      padicPruferPairVal p z₁ x * padicPruferPairVal p z₂ x := by
  let k := padicOrder p Fact.out x
  have hk : (p ^ k) • x = 0 := padicOrder_spec p Fact.out x
  have hmod : (PadicInt.toZModPow k (z₁ + z₂)).val ≡
      (PadicInt.toZModPow k z₁).val + (PadicInt.toZModPow k z₂).val [MOD p ^ k] := by
    rw [← ZMod.natCast_eq_natCast_iff, map_add, ZMod.natCast_zmod_val, Nat.cast_add,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have hsmul : (PadicInt.toZModPow k (z₁ + z₂)).val • x =
      ((PadicInt.toZModPow k z₁).val + (PadicInt.toZModPow k z₂).val) • x := by
    obtain ⟨c, hc⟩ := Nat.modEq_iff_dvd.mp hmod
    have hneg' : ((PadicInt.toZModPow k (z₁ + z₂)).val : ℤ) -
        (((PadicInt.toZModPow k z₁).val + (PadicInt.toZModPow k z₂).val : ℕ) : ℤ) =
        -(c * ((p ^ k : ℕ) : ℤ)) := by
      have h1 : (((PadicInt.toZModPow k z₁).val + (PadicInt.toZModPow k z₂).val : ℕ) : ℤ) -
          ((PadicInt.toZModPow k (z₁ + z₂)).val : ℤ) = ((p ^ k : ℕ) : ℤ) * c := by
        simpa [Nat.cast_add] using hc
      linarith
    have hpow_z : ((p ^ k : ℕ) : ℤ) • x = 0 := by rw [natCast_zsmul]; exact hk
    have hdiff : (((PadicInt.toZModPow k (z₁ + z₂)).val : ℤ) -
        (((PadicInt.toZModPow k z₁).val + (PadicInt.toZModPow k z₂).val : ℕ) : ℤ)) • x = 0 := by
      rw [hneg', neg_zsmul, mul_zsmul, hpow_z, zsmul_zero, neg_zero]
    rw [sub_zsmul, natCast_zsmul, natCast_zsmul, ← sub_eq_add_neg] at hdiff
    exact sub_eq_zero.mp hdiff
  dsimp [padicPruferPairVal]
  rw [hsmul, add_nsmul, map_add, AddCircle.toCircle_add]

private lemma padicPruferPairVal_add_right (p : ℕ) [Fact p.Prime] (z : ℤ_[p])
    (x₁ x₂ : Rat.PruferGroup p) :
    padicPruferPairVal p z (x₁ + x₂) =
      padicPruferPairVal p z x₁ * padicPruferPairVal p z x₂ := by
  let k := max (padicOrder p Fact.out x₁) (padicOrder p Fact.out x₂)
  have hk₁ : (p ^ k) • x₁ = 0 := by
    obtain ⟨d, hd⟩ := Nat.pow_dvd_pow p (le_max_left (padicOrder p Fact.out x₁)
      (padicOrder p Fact.out x₂))
    rw [hd, mul_nsmul, padicOrder_spec, smul_zero]
  have hk₂ : (p ^ k) • x₂ = 0 := by
    obtain ⟨d, hd⟩ := Nat.pow_dvd_pow p (le_max_right (padicOrder p Fact.out x₁)
      (padicOrder p Fact.out x₂))
    rw [hd, mul_nsmul, padicOrder_spec, smul_zero]
  have hk12 : (p ^ k) • (x₁ + x₂) = 0 := by rw [nsmul_add, hk₁, hk₂, add_zero]
  rw [padicPruferPairVal_eq_of_pow_smul hk12, padicPruferPairVal_eq_of_pow_smul hk₁,
    padicPruferPairVal_eq_of_pow_smul hk₂, smul_add, map_add, AddCircle.toCircle_add]

private lemma padicPruferPairVal_continuous_left (p : ℕ) [Fact p.Prime] (x : Rat.PruferGroup p) :
    Continuous (fun z : ℤ_[p] ↦ padicPruferPairVal p z x) := by
  let k := padicOrder p Fact.out x
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  rw [Metric.continuous_iff]
  intro z ε hε
  refine ⟨(p : ℝ) ^ (-(k : ℤ)), zpow_pos hp_pos _, fun z' hz' ↦ ?_⟩
  have hmem : z' - z ∈ Ideal.span {(p : ℤ_[p]) ^ k} :=
    (PadicInt.norm_le_pow_iff_mem_span_pow (z' - z) k).mp (by
      simpa [dist_eq_norm] using hz'.le)
  have hker : PadicInt.toZModPow k (z' - z) = 0 := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow]; exact hmem
  have heq : PadicInt.toZModPow k z' = PadicInt.toZModPow k z :=
    sub_eq_zero.mp (by rw [← map_sub, hker])
  have hval : padicPruferPairVal p z' x = padicPruferPairVal p z x := by
    dsimp [padicPruferPairVal]; rw [heq]
  simpa [hval] using hε

private def padicPruferHom (p : ℕ) [Fact p.Prime] :
    Rat.PruferGroup p →+ DualGroup ℤ_[p] where
  toFun x := Additive.ofMul
    { toFun := fun m ↦ padicPruferPairVal p (Multiplicative.toAdd m) x
      map_one' := by
        change padicPruferPairVal p 0 x = 1
        simp [padicPruferPairVal, map_zero, AddCircle.toCircle_zero]
      map_mul' := fun m₁ m₂ ↦ by
        change padicPruferPairVal p (Multiplicative.toAdd m₁ + Multiplicative.toAdd m₂) x =
          padicPruferPairVal p (Multiplicative.toAdd m₁) x *
            padicPruferPairVal p (Multiplicative.toAdd m₂) x
        exact padicPruferPairVal_add_left p _ _ x
      continuous_toFun := (padicPruferPairVal_continuous_left p x).comp continuous_toAdd }
  map_zero' := dualGroup_ext fun z ↦ by
    change padicPruferPairVal p z 0 = 1
    simp [padicPruferPairVal, AddCircle.toCircle_zero]
  map_add' x₁ x₂ := dualGroup_ext fun z ↦ by
    change padicPruferPairVal p z (x₁ + x₂) =
      padicPruferPairVal p z x₁ * padicPruferPairVal p z x₂
    exact padicPruferPairVal_add_right p z x₁ x₂

/-- Existence of the Pontryagin duality isomorphism $\widehat{\Delta_p} \simeq^+
\mathbb{Z}(p^\infty)$ (`§1`, line 134). -/
theorem exists_padicIntPontryaginEquiv (p : ℕ) [Fact p.Prime] :
    Nonempty (DualGroup ℤ_[p] ≃+ Rat.PruferGroup p) := by
  have hp : p.Prime := Fact.out
  have hφ_inj : Injective (padicPruferHom p) := (injective_iff_map_eq_zero _).mpr fun x hx ↦ by
    have h1 : charPair (1 : ℤ_[p]) (padicPruferHom p x) = 1 := by rw [hx, charPair_zero_right]
    change padicPruferPairVal p 1 x = 1 at h1
    by_cases hk0 : padicOrder p hp x = 0
    · have h0 := padicOrder_spec p hp x
      rwa [hk0, pow_zero, one_smul] at h0
    · have hlt1 : 1 < p ^ padicOrder p hp x := one_lt_pow₀ hp.one_lt hk0
      have h1_val : (PadicInt.toZModPow (padicOrder p hp x) (1 : ℤ_[p])).val = 1 := by
        rw [map_one]
        exact ZMod.val_one'' (Nat.ne_of_gt hlt1)
      dsimp [padicPruferPairVal] at h1
      rw [h1_val, one_smul] at h1
      exact pruferToAddCircleHom_injective p
        (AddCircle.injective_toCircle one_ne_zero (by simpa using h1))
  have hφ_surj : Surjective (padicPruferHom p) := fun y ↦ by
    let χ := Additive.toMul y
    have hU : IsOpen (χ ⁻¹' Circle.centeredArc (Real.pi / 2)) :=
      (Circle.isOpen_centeredArc (Real.pi / 2)).preimage χ.continuous
    have h0U : (0 : ℤ_[p]) ∈ (fun z : ℤ_[p] ↦ χ (Multiplicative.ofAdd z)) ⁻¹'
        Circle.centeredArc (Real.pi / 2) := by
      change χ 1 ∈ Circle.centeredArc (Real.pi / 2)
      rw [_root_.map_one, Circle.mem_centeredArc (by linarith [Real.pi_pos])]
      simp [Real.pi_pos]
    obtain ⟨r, hr_pos, hr_sub⟩ :=
      Metric.isOpen_iff.mp (hU.preimage continuous_ofAdd) (0 : ℤ_[p]) h0U
    have hlim : Tendsto (fun k : ℕ ↦ ((p : ℝ)⁻¹) ^ k) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr hp.one_lt))
    obtain ⟨k, hk_lt⟩ := ((Metric.tendsto_nhds.mp hlim r hr_pos).exists : ∃ k : ℕ, _)
    have hball_lt : (p : ℝ) ^ (-(k : ℤ)) < r := by
      simpa [zpow_neg, zpow_natCast, inv_pow, Real.norm_eq_abs, abs_of_nonneg] using hk_lt
    have hker_kill : ∀ z : ℤ_[p], PadicInt.toZModPow k z = 0 → charPair z y = 1 := fun z hz ↦ by
      have hz_mem : z ∈ Ideal.span {(p : ℤ_[p]) ^ k} := by
        rw [← PadicInt.ker_toZModPow, RingHom.mem_ker]; exact hz
      refine Circle.eq_one_of_forall_pow_mem_centeredArc_pi_div_two fun n _ ↦ ?_
      have hn_mem : (n : ℤ_[p]) * z ∈ Ideal.span {(p : ℤ_[p]) ^ k} := Ideal.mul_mem_left _ _ hz_mem
      have hn_norm : dist ((n : ℤ_[p]) * z) 0 < r := by
        rw [dist_zero_right]
        exact ((PadicInt.norm_le_pow_iff_mem_span_pow ((n : ℤ_[p]) * z) k).mpr hn_mem).trans_lt
          hball_lt
      have hpow : (charPair z y) ^ n = charPair ((n : ℤ_[p]) * z) y := by
        rw [← charPair_nsmul_left, nsmul_eq_mul]
      rw [hpow]
      exact hr_sub hn_norm
    have hpk1_kill : (charPair (1 : ℤ_[p]) y) ^ (p ^ k) = 1 := by
      rw [← charPair_nsmul_left, nsmul_one]
      exact hker_kill ((p ^ k : ℕ) : ℤ_[p]) (by rw [map_natCast, ZMod.natCast_self])
    let eC := AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)
    let θ : AddCircle (1 : ℝ) := eC.symm (charPair (1 : ℤ_[p]) y)
    have hθ_eq : AddCircle.toCircle θ = charPair (1 : ℤ_[p]) y := by
      rw [← AddCircle.homeomorphCircle_apply one_ne_zero θ]
      exact eC.apply_symm_apply _
    obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective θ
    have hpk_θ : (p ^ k : ℕ) • θ = 0 := AddCircle.injective_toCircle one_ne_zero <| by
      rw [AddCircle.toCircle_nsmul, hθ_eq, hpk1_kill, AddCircle.toCircle_zero]
    rw [← ha, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_zmultiples_iff] at hpk_θ
    obtain ⟨m, hm⟩ := hpk_θ
    rw [nsmul_eq_mul, zsmul_one] at hm
    have hpk_pos : (0 : ℝ) < (p ^ k : ℕ) := Nat.cast_pos.mpr (pow_pos hp.pos k)
    let q : ℚ := (m : ℚ) / (p : ℚ) ^ k
    have hq_mem : q ∈ Rat.addSubgroupInvPrime p :=
      (Rat.mem_addSubgroupInvPrime_iff_exists_div_pow hp).mpr ⟨m, k, rfl⟩
    let x : Rat.PruferGroup p := Rat.pruferQuotientMk p ⟨q, hq_mem⟩
    have hpk_x : (p ^ k) • x = 0 := by
      dsimp [x]
      rw [← map_nsmul, Rat.pruferQuotientMk_eq_zero_iff, Rat.mem_intSubgroupInInvPrimes,
        AddSubgroup.mem_zmultiples_iff]
      refine ⟨m, ?_⟩
      rw [zsmul_one, AddSubmonoidClass.coe_nsmul, nsmul_eq_mul]
      dsimp [q]
      push_cast
      exact (mul_div_cancel₀ (m : ℚ) (pow_ne_zero k (Nat.cast_ne_zero.mpr hp.ne_zero))).symm
    have h1_match : charPair (1 : ℤ_[p]) (padicPruferHom p x) = charPair (1 : ℤ_[p]) y := by
      rw [← hθ_eq, ← ha]
      change padicPruferPairVal p 1 x = AddCircle.toCircle (QuotientAddGroup.mk a)
      rw [padicPruferPairVal_eq_of_pow_smul hpk_x]
      congr 1
      have ha_eq : a = (q : ℝ) := by
        have hqR : (q : ℝ) = (m : ℝ) / ((p ^ k : ℕ) : ℝ) := by dsimp [q]; push_cast; rfl
        rw [hqR, hm]
        field_simp [hpk_pos.ne']
      by_cases hk0 : k = 0
      · subst hk0
        rw [pow_zero, one_smul] at hpk_x
        rw [hpk_x, smul_zero, map_zero]
        have hm' : a = (m : ℝ) := by simpa [ha_eq] using hm.symm
        rw [hm']
        symm
        rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
        exact ⟨m, by simp⟩
      · have hlt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt hk0
        rw [map_one, ZMod.val_one'' (Nat.ne_of_gt hlt1), one_smul]
        change QuotientAddGroup.mk (q : ℝ) = QuotientAddGroup.mk a
        rw [ha_eq]
    refine ⟨x, dualGroup_ext fun z ↦ ?_⟩
    let rZ : ℤ_[p] := z - ((PadicInt.toZModPow k z).val : ℤ_[p]) * 1
    have hrZ : PadicInt.toZModPow k rZ = 0 := by
      dsimp [rZ]; rw [map_sub, mul_one, map_natCast, ZMod.natCast_zmod_val, sub_self]
    have hy_rZ : charPair rZ y = 1 := hker_kill rZ hrZ
    have hφ_rZ : charPair rZ (padicPruferHom p x) = 1 := by
      change padicPruferPairVal p rZ x = 1
      rw [padicPruferPairVal_eq_of_pow_smul hpk_x, hrZ, ZMod.val_zero, zero_smul, map_zero,
        AddCircle.toCircle_zero]
    have hdec : z = rZ + (PadicInt.toZModPow k z).val • (1 : ℤ_[p]) := by
      dsimp [rZ]; rw [nsmul_one, mul_one]; ring
    conv_lhs => rw [hdec]
    conv_rhs => rw [hdec]
    rw [charPair_add_left, charPair_add_left, hφ_rZ, hy_rZ, one_mul, one_mul,
      charPair_nsmul_left, charPair_nsmul_left, h1_match]
  exact ⟨(AddEquiv.ofBijective (padicPruferHom p) ⟨hφ_inj, hφ_surj⟩).symm⟩

/-- **Pontryagin duality of $\Delta_p$** (`§1`, line 134): $\widehat{\Delta_p} \simeq^+
\mathbb{Z}(p^\infty)$. -/
def padicIntPontryaginEquiv (p : ℕ) [Fact p.Prime] :
    DualGroup ℤ_[p] ≃+ Rat.PruferGroup p :=
  Classical.choice (exists_padicIntPontryaginEquiv p)

private def dualGroupProdEquiv (A B : Type*) [AddCommGroup A] [TopologicalSpace A]
    [AddCommGroup B] [TopologicalSpace B] :
    DualGroup (A × B) ≃+ DualGroup A × DualGroup B where
  toFun y :=
    (Additive.ofMul ((Additive.toMul y).comp
        ⟨MonoidHom.inl (Multiplicative A) (Multiplicative B),
          continuous_ofAdd.comp ((continuous_toAdd.prodMk continuous_const))⟩),
      Additive.ofMul ((Additive.toMul y).comp
        ⟨MonoidHom.inr (Multiplicative A) (Multiplicative B),
          continuous_ofAdd.comp ((continuous_const.prodMk continuous_toAdd))⟩))
  invFun p := Additive.ofMul
    { toFun := fun m ↦
        (Additive.toMul p.1) (Multiplicative.ofAdd (Multiplicative.toAdd m).1) *
          (Additive.toMul p.2) (Multiplicative.ofAdd (Multiplicative.toAdd m).2)
      map_one' := by simp
      map_mul' := fun m₁ m₂ ↦ by
        rw [toAdd_mul, Prod.fst_add, Prod.snd_add, ofAdd_add, ofAdd_add, map_mul, map_mul]
        ac_rfl
      continuous_toFun :=
        ((Additive.toMul p.1).continuous.comp
          (continuous_ofAdd.comp (continuous_fst.comp continuous_toAdd))).mul
        ((Additive.toMul p.2).continuous.comp
          (continuous_ofAdd.comp (continuous_snd.comp continuous_toAdd))) }
  left_inv y := dualGroup_ext fun ⟨a, b⟩ ↦ by
    change charPair (a, (0 : B)) y * charPair ((0 : A), b) y = charPair (a, b) y
    rw [← charPair_add_left]
    simp
  right_inv p := Prod.ext
    (dualGroup_ext fun a ↦ by
      change charPair a p.1 * charPair (0 : B) p.2 = charPair a p.1
      rw [charPair_zero_left, mul_one])
    (dualGroup_ext fun b ↦ by
      change charPair (0 : A) p.1 * charPair b p.2 = charPair b p.2
      rw [charPair_zero_left, one_mul])
  map_add' y₁ y₂ := Prod.ext (dualGroup_ext fun _ ↦ rfl) (dualGroup_ext fun _ ↦ rfl)

private def dualGroupPiFinEquiv {n : ℕ} (A : Type*) [AddCommGroup A] [TopologicalSpace A] :
    DualGroup (Fin n → A) ≃+ (Fin n → DualGroup A) := by
  let singleHom : Fin n → A →ₜ+ (Fin n → A) := fun i ↦
    { toFun := fun a ↦ Pi.single i a
      map_zero' := Pi.single_zero i
      map_add' := fun a b ↦ by
        ext j; simp only [Pi.add_apply, Pi.single_apply]; split_ifs <;> simp
      continuous_toFun := continuous_pi fun j ↦ by
        by_cases hij : j = i
        · subst hij; simp only [Pi.single_eq_same]; exact continuous_id
        · simp only [Pi.single_eq_of_ne hij]; exact continuous_const }
  let toFun : DualGroup (Fin n → A) →+ (Fin n → DualGroup A) :=
    { toFun := fun y i ↦ Additive.ofMul ((Additive.toMul y).comp
        ⟨(singleHom i).toAddMonoidHom.toMultiplicative,
          continuous_ofAdd.comp ((singleHom i).continuous.comp continuous_toAdd)⟩)
      map_zero' := funext fun _ ↦ dualGroup_ext fun _ ↦ rfl
      map_add' := fun _ _ ↦ funext fun _ ↦ dualGroup_ext fun _ ↦ rfl }
  let invFun : (Fin n → DualGroup A) →+ DualGroup (Fin n → A) :=
    { toFun := fun g ↦ Additive.ofMul
        { toFun := fun m ↦ ∏ i : Fin n,
            (Additive.toMul (g i)) (Multiplicative.ofAdd ((Multiplicative.toAdd m) i))
          map_one' := by simp
          map_mul' := fun m₁ m₂ ↦ by
            simp_rw [toAdd_mul, Pi.add_apply, ofAdd_add, map_mul, Finset.prod_mul_distrib]
          continuous_toFun := by
            have hcont : ∀ (s : Finset (Fin n)), Continuous (fun m : Multiplicative (Fin n → A) ↦
                ∏ i ∈ s, (Additive.toMul (g i))
                  (Multiplicative.ofAdd ((Multiplicative.toAdd m) i))) := fun s ↦ by
              induction s using Finset.induction_on with
              | empty => simp only [Finset.prod_empty]; exact continuous_const
              | insert a s ha ih =>
                simp only [Finset.prod_insert ha]
                exact ((Additive.toMul (g a)).continuous.comp
                  (continuous_ofAdd.comp ((continuous_apply a).comp continuous_toAdd))).mul ih
            exact hcont Finset.univ }
      map_zero' := dualGroup_ext fun _ ↦ by
        change (∏ i : Fin n, (1 : Circle)) = 1; simp
      map_add' := fun g₁ g₂ ↦ dualGroup_ext fun f ↦ by
        change (∏ i : Fin n, charPair (f i) (g₁ i) * charPair (f i) (g₂ i)) =
          (∏ i : Fin n, charPair (f i) (g₁ i)) * (∏ i : Fin n, charPair (f i) (g₂ i))
        exact Finset.prod_mul_distrib }
  refine
    { toFun := toFun
      invFun := invFun
      left_inv := fun y ↦ dualGroup_ext fun f ↦ by
        change (∏ i : Fin n, charPair (Pi.single i (f i) : Fin n → A) y) = charPair f y
        have hsum : (∑ i : Fin n, (Pi.single i (f i) : Fin n → A)) = f := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        have hprod : ∀ (s : Finset (Fin n)),
            (∏ i ∈ s, charPair (Pi.single i (f i) : Fin n → A) y) =
              charPair (∑ i ∈ s, (Pi.single i (f i) : Fin n → A)) y := fun s ↦ by
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.sum_insert ha, charPair_add_left, ih]
        rw [hprod Finset.univ, hsum]
      right_inv := fun g ↦ funext fun i ↦ dualGroup_ext fun a ↦ by
        change (∏ j : Fin n, charPair ((Pi.single i a : Fin n → A) j) (g j)) = charPair a (g i)
        rw [Finset.prod_eq_single i]
        · simp
        · intro j _ hji; simp [Pi.single_eq_of_ne hji]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      map_add' := toFun.map_add }

private def dualGroupPiEquivDirectSum {ι : Type*} [DecidableEq ι] (K : ι → Type*)
    [∀ i, AddCommGroup (K i)] [∀ i, TopologicalSpace (K i)] :
    DualGroup (Π i, K i) ≃+ ⨁ i, DualGroup (K i) := by
  classical
  let ιMap : ∀ i : ι, K i →+ (Π j, K j) := fun i ↦
    { toFun := fun k ↦ Pi.single i k
      map_zero' := Pi.single_zero i
      map_add' := fun a b ↦ by
        ext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj] }
  have hιMap_cont : ∀ i : ι, Continuous (ιMap i) := fun i ↦ continuous_pi fun j ↦ by
    change Continuous (fun k : K i ↦ (Pi.single i k : Π l, K l) j)
    by_cases hji : j = i
    · subst hji; simp only [Pi.single_eq_same]; exact continuous_id
    · simp only [Pi.single_eq_of_ne hji]; exact continuous_const
  let evalCoord : DualGroup (Π j, K j) →+ ∀ i, DualGroup (K i) :=
    { toFun := fun y i ↦ Additive.ofMul ((Additive.toMul y).comp
        ⟨(ιMap i).toMultiplicative, continuous_ofAdd.comp ((hιMap_cont i).comp continuous_toAdd)⟩)
      map_zero' := funext fun _ ↦ dualGroup_ext fun _ ↦ rfl
      map_add' := fun _ _ ↦ funext fun _ ↦ dualGroup_ext fun _ ↦ rfl }
  have hfin_supp : ∀ y : DualGroup (Π j, K j), Set.Finite {i : ι | evalCoord y i ≠ 0} := by
    intro y
    let χ := Additive.toMul y
    have hU : IsOpen ((fun x : Π j, K j ↦ χ (Multiplicative.ofAdd x)) ⁻¹'
        Circle.centeredArc (Real.pi / 2)) :=
      ((Circle.isOpen_centeredArc (Real.pi / 2)).preimage χ.continuous).preimage continuous_ofAdd
    have h0U : (0 : Π j, K j) ∈ (fun x : Π j, K j ↦ χ (Multiplicative.ofAdd x)) ⁻¹'
        Circle.centeredArc (Real.pi / 2) := by
      change χ 1 ∈ Circle.centeredArc (Real.pi / 2)
      rw [_root_.map_one, Circle.mem_centeredArc (by linarith [Real.pi_pos])]
      simp [Real.pi_pos]
    obtain ⟨S, U, hU_open, hS_sub⟩ := isOpen_pi_iff.mp hU 0 h0U
    refine S.finite_toSet.subset fun i hi ↦ ?_
    by_contra hiS
    apply hi
    refine dualGroup_ext fun k ↦ ?_
    refine Circle.eq_one_of_forall_pow_mem_centeredArc_pi_div_two fun n _ ↦ ?_
    have hmem_pi : (Pi.single i (n • k) : Π j, K j) ∈ (S : Set ι).pi U := fun j hj ↦ by
      have hji : j ≠ i := fun h ↦ hiS (h ▸ hj)
      rw [Pi.single_eq_of_ne hji]
      exact (hU_open j hj).2
    have hpow : (charPair k (evalCoord y i)) ^ n =
        charPair (Pi.single i (n • k) : Π j, K j) y := by
      rw [← charPair_nsmul_left]; rfl
    rw [hpow]
    exact hS_sub hmem_pi
  have hdite_ne_zero : ∀ {i : ι} (x : DualGroup (K i)) (hdec : Decidable (x ≠ 0)),
      @dite _ (x ≠ 0) hdec (fun _ ↦ x) (fun _ ↦ 0) = x := fun x _ ↦ by
    split_ifs with h <;> [rfl; exact (not_not.mp h).symm]
  let toFun : DualGroup (Π j, K j) →+ ⨁ i, DualGroup (K i) :=
    { toFun := fun y ↦ DFinsupp.mk (hfin_supp y).toFinset fun i ↦ evalCoord y i
      map_zero' := DFinsupp.ext fun i ↦ by
        simp only [DFinsupp.mk_apply, DFinsupp.zero_apply, map_zero, Pi.zero_apply]
        split_ifs <;> rfl
      map_add' := fun y₁ y₂ ↦ DFinsupp.ext fun i ↦ by
        rw [DFinsupp.add_apply, DFinsupp.mk_apply, DFinsupp.mk_apply, DFinsupp.mk_apply]
        simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, map_add, Pi.add_apply]
        rw [hdite_ne_zero, hdite_ne_zero, hdite_ne_zero] }
  let invFun : (⨁ i, DualGroup (K i)) →+ DualGroup (Π j, K j) :=
    DirectSum.toAddMonoid fun i ↦
      { toFun := fun yi ↦ Additive.ofMul
          { toFun := fun m ↦ (Additive.toMul yi) (Multiplicative.ofAdd ((Multiplicative.toAdd m) i))
            map_one' := by simp
            map_mul' := fun m₁ m₂ ↦ by simp [ofAdd_add, map_mul]
            continuous_toFun := (Additive.toMul yi).continuous.comp
              (continuous_ofAdd.comp ((continuous_apply i).comp continuous_toAdd)) }
        map_zero' := dualGroup_ext fun _ ↦ rfl
        map_add' := fun _ _ ↦ dualGroup_ext fun _ ↦ rfl }
  have hto_inj : Injective toFun := (injective_iff_map_eq_zero toFun).mpr fun y hy ↦ by
    have hcoord : ∀ i, evalCoord y i = 0 := fun i ↦ by
      simpa [toFun] using congrArg (fun d ↦ d i) hy
    refine dualGroup_ext fun f ↦ ?_
    have h_eq_on_fin : ∀ S : Finset ι,
        charPair (∑ i ∈ S, (Pi.single i (f i) : Π j, K j)) y = 1 := fun S ↦ by
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, charPair_add_left, ih, mul_one]
        exact (congrArg (fun w ↦ charPair (f a) w) (hcoord a)).trans (by simp)
    have hnhds : ∀ ε : ℝ, 0 < ε → dist (charPair f y : ℂ) 1 < ε := fun ε hε ↦ by
      have hopen : IsOpen ((fun x : Π j, K j ↦ (charPair x y : ℂ)) ⁻¹'
          Metric.ball (charPair f y : ℂ) ε) :=
        Metric.isOpen_ball.preimage (continuous_subtype_val.comp (continuous_charPair_left y))
      obtain ⟨S, U, hU_in, hS_sub⟩ := isOpen_pi_iff.mp hopen f (by simp [hε])
      let g : Π j, K j := fun j ↦ if j ∈ S then f j else 0
      have hg_in : g ∈ (S : Set ι).pi U := fun j hj ↦ by
        change (if j ∈ S then f j else 0) ∈ U j
        split_ifs with h <;> [exact (hU_in j hj).2; exact absurd hj h]
      have hg_one : charPair g y = 1 :=
        (by ext j; simp [g, Finset.sum_apply] :
          g = ∑ i ∈ S, (Pi.single i (f i) : Π j, K j)) ▸ h_eq_on_fin S
      have hball : (charPair g y : ℂ) ∈ Metric.ball (charPair f y : ℂ) ε := hS_sub hg_in
      rwa [hg_one, Circle.coe_one, Metric.mem_ball, dist_comm] at hball
    exact Circle.ext (dist_eq_zero.mp (le_antisymm
      (le_of_forall_pos_le_add fun ε hε ↦ (hnhds ε hε).le.trans (by simp)) dist_nonneg))
  have hto_inv : ∀ d : ⨁ i, DualGroup (K i), toFun (invFun d) = d := fun d ↦ by
    induction d using DirectSum.induction_on with
    | zero => simp
    | of i xi =>
      refine DFinsupp.ext fun j ↦ dualGroup_ext fun k ↦ ?_
      have hev : evalCoord (invFun (DirectSum.of (fun i ↦ DualGroup (K i)) i xi)) j =
          (DirectSum.of (fun i ↦ DualGroup (K i)) i xi) j := dualGroup_ext fun a ↦ by
        dsimp only [evalCoord, invFun, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        rw [DirectSum.toAddMonoid_of]
        change charPair (ιMap j a i) xi =
          charPair a ((DirectSum.of (fun i ↦ DualGroup (K i)) i xi) j)
        by_cases hji : j = i
        · subst hji; simp [ιMap, Pi.single_eq_same]
        · rw [DirectSum.of_eq_of_ne (h := hji)]; simp [ιMap, Pi.single_eq_of_ne (Ne.symm hji)]
      dsimp only [toFun, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [DFinsupp.mk_apply]; simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      rw [hdite_ne_zero]; exact congrArg (charPair k) hev
    | add d₁ d₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]
  exact AddEquiv.ofBijective toFun ⟨hto_inj, fun d ↦ ⟨invFun d, hto_inv d⟩⟩

end PadicAndProductDuality

/-! ### 3. Dual Characterization and Closed-Subgroup Heredity -/

section DualCharacterization

private def dualGroupEquivOfContinuousAddEquiv {X Z : Type*} [AddCommGroup X]
    [TopologicalSpace X] [AddCommGroup Z] [TopologicalSpace Z] (e : X ≃ₜ+ Z) :
    DualGroup X ≃+ DualGroup Z where
  toFun y := Additive.ofMul ((Additive.toMul y).comp
    ⟨e.symm.toAddMonoidHom.toMultiplicative,
      continuous_ofAdd.comp (e.symm.continuous.comp continuous_toAdd)⟩)
  invFun w := Additive.ofMul ((Additive.toMul w).comp
    ⟨e.toAddMonoidHom.toMultiplicative,
      continuous_ofAdd.comp (e.continuous.comp continuous_toAdd)⟩)
  left_inv y := dualGroup_ext fun x ↦ by
    change charPair (e.symm (e x)) y = charPair x y
    rw [e.symm_apply_apply]
  right_inv w := dualGroup_ext fun z ↦ by
    change charPair (e (e.symm z)) w = charPair z w
    rw [e.apply_symm_apply]
  map_add' _ _ := dualGroup_ext fun _ ↦ rfl

private def dualGroupZModEquiv (N : ℕ) [NeZero N] : DualGroup (ZMod N) ≃+ ZMod N := by
  let toChar : DualGroup (ZMod N) ≃+ AddChar (ZMod N) Circle :=
    { toFun := fun y ↦
        { toFun := fun a ↦ charPair a y
          map_zero_eq_one' := charPair_zero_left y
          map_add_eq_mul' := fun a b ↦ charPair_add_left a b y }
      invFun := fun ψ ↦ Additive.ofMul
        { toFun := fun m ↦ ψ (Multiplicative.toAdd m)
          map_one' := ψ.map_zero_eq_one
          map_mul' := fun m₁ m₂ ↦ ψ.map_add_eq_mul _ _
          continuous_toFun := continuous_of_discreteTopology }
      left_inv := fun y ↦ dualGroup_ext fun _ ↦ rfl
      right_inv := fun ψ ↦ by ext _; rfl
      map_add' := fun _ _ ↦ by ext _; rfl }
  exact toChar.trans (AddChar.circleEquivComplex.trans (AddChar.zmodAddEquiv (n := N)).symm)

private def dualGroupOddProfiniteModelEquiv (n m : OddPrime → ℕ)
    (e : ∀ p : OddPrime, Fin (m p) → ℕ) :
    DualGroup (OddProfiniteModel n m e) ≃+
      ⨁ p : OddPrime,
        (Fin (n p) → Rat.PruferGroup p.1) × (∀ i : Fin (m p), ZMod (p.1 ^ e p i)) := by
  let K : OddPrime → Type :=
    fun p ↦ (Fin (n p) → @PadicInt p.1 ⟨p.2.1⟩) × (∀ i : Fin (m p), ZMod (p.1 ^ e p i))
  have _ : ∀ p : OddPrime, IsTopologicalAddGroup (K p) := fun p ↦ by
    let _ : Fact p.1.Prime := ⟨p.2.1⟩
    exact inferInstance
  let zmodFamEquiv : ∀ p : OddPrime,
      DualGroup (∀ i : Fin (m p), ZMod (p.1 ^ e p i)) ≃+
        (∀ i : Fin (m p), ZMod (p.1 ^ e p i)) := fun p ↦ by
    let _ : NeZero p.1 := ⟨p.2.1.ne_zero⟩
    exact (dualGroupPiEquivDirectSum (fun i : Fin (m p) ↦ ZMod (p.1 ^ e p i))).trans
      ((DFinsupp.mapRange.addEquiv fun i ↦ dualGroupZModEquiv (p.1 ^ e p i)).trans
        { toEquiv := DFinsupp.equivFunOnFintype
          map_add' := fun _ _ ↦ rfl })
  let coordEquiv : ∀ p : OddPrime,
      DualGroup (K p) ≃+
        (Fin (n p) → Rat.PruferGroup p.1) × (∀ i : Fin (m p), ZMod (p.1 ^ e p i)) := fun p ↦ by
    let _ : Fact p.1.Prime := ⟨p.2.1⟩
    exact (dualGroupProdEquiv _ _).trans
      (AddEquiv.prodCongr
        ((dualGroupPiFinEquiv ℤ_[p.1]).trans
          (AddEquiv.piCongrRight fun _ ↦ padicIntPontryaginEquiv p.1))
        (zmodFamEquiv p))
  exact (dualGroupPiEquivDirectSum K).trans (DFinsupp.mapRange.addEquiv coordEquiv)

lemma finite_annihilated_of_finite_pSocle {A : Type*} [AddCommGroup A]
    {N : ℕ} (hN : 0 < N)
    (hsoc : ∀ p : ℕ, p.Prime → p ∣ N → Finite (AddCommGroup.pSocle A p)) :
    Finite {a : A | N • a = 0} := by
  classical
  induction N using Nat.strong_induction_on generalizing A with
  | ind N ih =>
    by_cases hN1 : N = 1
    · subst hN1
      have _ : Subsingleton {a : A | 1 • a = 0} :=
        ⟨fun a b ↦ Subtype.ext (by
          have ha : 1 • a.1 = 0 := a.2
          have hb : 1 • b.1 = 0 := b.2
          rw [one_smul] at ha hb
          exact ha.trans hb.symm)⟩
      exact Finite.of_subsingleton
    · let p := N.minFac
      have hp : p.Prime := Nat.minFac_prime hN1
      have hp_dvd : p ∣ N := Nat.minFac_dvd N
      let M := N / p
      have hNM : p * M = N := Nat.mul_div_cancel' hp_dvd
      have hM_pos : 0 < M := Nat.div_pos (Nat.le_of_dvd hN hp_dvd) hp.pos
      have hM_lt : M < N := Nat.div_lt_self hN hp.one_lt
      have hM_fin : Finite {a : A | M • a = 0} :=
        ih M hM_lt hM_pos fun q hq hqd ↦ hsoc q hq (dvd_trans hqd (Nat.div_dvd_of_dvd hp_dvd))
      have hp_fin : Finite (AddCommGroup.pSocle A p) := hsoc p hp hp_dvd
      let f : {a : A | N • a = 0} → {a : A | M • a = 0} := fun ⟨a, ha⟩ ↦
        ⟨p • a, by change M • (p • a) = 0; rw [← mul_smul, mul_comm M p, hNM]; exact ha⟩
      let pick : ∀ y : {a : A | M • a = 0}, {a : A | N • a = 0} := fun y ↦
        if h : ∃ a : {a : A | N • a = 0}, f a = y then Classical.choose h
        else ⟨0, smul_zero N⟩
      let embed : {a : A | N • a = 0} → {a : A | M • a = 0} × AddCommGroup.pSocle A p :=
        fun a ↦ (f a, ⟨a.1 - (pick (f a)).1, by
          have hex : ∃ x : {a : A | N • a = 0}, f x = f a := ⟨a, rfl⟩
          have hpick : f (pick (f a)) = f a := by
            dsimp [pick]
            rw [dite_eq_iff.mpr (Or.inl ⟨hex, rfl⟩)]
            exact Classical.choose_spec hex
          have hp_eq : p • a.1 = p • (pick (f a)).1 := congrArg Subtype.val hpick.symm
          rw [AddCommGroup.mem_pSocle_iff, smul_sub, hp_eq, sub_self]⟩)
      have hinj : Injective embed := fun a₁ a₂ h ↦ by
        have hf : f a₁ = f a₂ := congrArg Prod.fst h
        have hs : a₁.1 - (pick (f a₁)).1 = a₂.1 - (pick (f a₂)).1 :=
          congrArg (fun p ↦ (p.2 : A)) h
        rw [hf] at hs
        exact Subtype.ext (sub_left_inj.mp hs)
      exact Finite.of_injective embed hinj

private lemma finite_of_isReduced_of_isAddPGroup_of_finite_pSocle {p : ℕ} (hp : p.Prime)
    {Q : Type*} [AddCommGroup Q] (hpQ : IsAddPGroup p Q) (hRed : AddCommGroup.IsReduced Q)
    (hSoc : Finite (AddCommGroup.pSocle Q p)) :
    Finite Q := by
  classical
  have hdiv_ulm : PaperLib.AddCommGroup.IsDivisible (AddCommGroup.pUlmSubgroup p Q) := by
    refine AddCommGroup.isDivisible_of_isAddPGroup hp
      (fun ⟨w, _⟩ ↦ let ⟨k, hk⟩ := hpQ w; ⟨k, Subtype.ext hk⟩) fun ⟨w, hw⟩ ↦ ?_
    rw [AddCommGroup.mem_pUlmSubgroup_iff] at hw
    obtain ⟨z₀, hz₀⟩ := hw 1
    rw [pow_one] at hz₀
    let F := {z : Q | p • z = w}
    have hF_fin : Finite F :=
      Finite.of_injective (fun z : F ↦ (⟨z.1 - z₀, by
        rw [AddCommGroup.mem_pSocle_iff, smul_sub, z.2, hz₀, sub_self]⟩ : AddCommGroup.pSocle Q p))
        fun z₁ z₂ h ↦ Subtype.ext (sub_left_inj.mp (congrArg Subtype.val h))
    choose y hy using fun k : ℕ ↦ hw (k + 1)
    let f : ℕ → F := fun k ↦ ⟨(p ^ k) • y k, by
      change p • ((p ^ k) • y k) = w; rw [← mul_smul, ← pow_succ']; exact hy k⟩
    have hinf_fiber : ∃ z : F, Set.Infinite (f ⁻¹' {z}) := by
      by_contra! hfin
      exact Set.infinite_univ ((Set.finite_iUnion fun z : F ↦ hfin z).subset fun k _ ↦
        Set.mem_iUnion.mpr ⟨f k, rfl⟩)
    obtain ⟨z, hz_inf⟩ := hinf_fiber
    refine ⟨⟨z.1, AddCommGroup.mem_pUlmSubgroup_iff.mpr fun n ↦ ?_⟩, Subtype.ext z.2⟩
    obtain ⟨k, hk_eq, hkn⟩ := (hz_inf.sdiff (Finset.finite_toSet (Finset.range n))).nonempty
    have hnk : n ≤ k := not_lt.mp (by simpa using hkn)
    refine ⟨(p ^ (k - n)) • y k, ?_⟩
    rw [← mul_smul, ← pow_add, Nat.add_sub_of_le hnk]; exact congrArg Subtype.val hk_eq
  have hulm : AddCommGroup.pUlmSubgroup p Q = ⊥ := hRed.eq_bot_of_isDivisible _ hdiv_ulm
  have hcard_bound : ∀ (k : ℕ) {A : Type _} [AddCommGroup A],
      IsAddPGroup p A → AddCommGroup.pUlmSubgroup p A = ⊥ → ¬ AddMonoid.ExponentExists A →
      Finite (AddCommGroup.pSocle A p) → k ≤ Nat.card (AddCommGroup.pSocle A p) := by
    intro k; induction k with
    | zero => intros; exact Nat.zero_le _
    | succ k ih =>
      intro A _ hpA hA_ulm hA_unb hA_soc
      obtain ⟨m, a, r, _, hm1, hord, _, hcompl, hker_p, hker_ulm, hker_unb⟩ :=
        AddCommGroup.exists_cyclic_retraction_of_pUlmSubgroup_eq_bot hp hpA hA_ulm hA_unb 1
      have hker_soc : Finite (AddCommGroup.pSocle r.ker p) :=
        Finite.of_injective (fun x : AddCommGroup.pSocle r.ker p ↦
          (⟨x.1.1, by rw [AddCommGroup.mem_pSocle_iff]; exact congrArg Subtype.val x.2⟩ :
            AddCommGroup.pSocle A p))
          fun x y h ↦ Subtype.ext (Subtype.ext
            (congrArg (fun z : AddCommGroup.pSocle A p ↦ (z.1 : A)) h))
      have hk_le := ih hker_p hker_ulm hker_unb hker_soc
      let b : A := (p ^ (m - 1)) • a
      have hb_soc : b ∈ AddCommGroup.pSocle A p := by
        rw [AddCommGroup.mem_pSocle_iff]; dsimp [b]
        rw [← mul_smul, ← pow_succ', Nat.sub_add_cancel hm1, ← hord, addOrderOf_nsmul_eq_zero]
      have hb_not_ker : b ∉ r.ker := fun hb_ker ↦ by
        have hb_mem : b ∈ AddSubgroup.zmultiples a :=
          ⟨(p ^ (m - 1) : ℤ), by change ((p ^ (m - 1) : ℕ) : ℤ) • a = b; rw [natCast_zsmul]⟩
        have hb0 : b = 0 := AddSubgroup.mem_bot.mp
          (hcompl.disjoint.eq_bot ▸ ⟨hb_mem, hb_ker⟩)
        exact absurd (Nat.le_of_dvd (pow_pos hp.pos _)
          (hord ▸ addOrderOf_dvd_of_nsmul_eq_zero hb0))
          (not_le.mpr (Nat.pow_lt_pow_right hp.one_lt (Nat.sub_lt hm1 one_pos)))
      let ι : Option (AddCommGroup.pSocle r.ker p) → AddCommGroup.pSocle A p
        | none => ⟨b, hb_soc⟩
        | some x => ⟨x.1.1, by rw [AddCommGroup.mem_pSocle_iff]; exact congrArg Subtype.val x.2⟩
      have hι_inj : Injective ι := by
        rintro (_ | x) (_ | y) h
        · rfl
        · exfalso
          have hval : b = (y.1 : A) := congrArg Subtype.val h
          exact hb_not_ker (hval ▸ y.1.2)
        · exfalso
          have hval : (x.1 : A) = b := congrArg Subtype.val h
          exact hb_not_ker (hval ▸ x.1.2)
        · exact congrArg some (Subtype.ext (Subtype.ext
            (congrArg (fun z : AddCommGroup.pSocle A p ↦ (z.1 : A)) h)))
      have hcard_lt := Nat.card_le_card_of_injective ι hι_inj
      have _ := Fintype.ofFinite (AddCommGroup.pSocle r.ker p)
      have _ := Fintype.ofFinite (AddCommGroup.pSocle A p)
      rw [Nat.card_eq_fintype_card, Fintype.card_option, Nat.card_eq_fintype_card] at hcard_lt
      rw [Nat.card_eq_fintype_card] at hk_le ⊢; omega
  have hexp : AddMonoid.ExponentExists Q := by
    by_contra hunb
    exact absurd (hcard_bound (Nat.card (AddCommGroup.pSocle Q p) + 1) hpQ hulm hunb hSoc)
      (by omega)
  obtain ⟨M, hM_pos, hM_kill⟩ := hexp
  have hfin_set : Finite {q : Q | M • q = 0} :=
    finite_annihilated_of_finite_pSocle hM_pos fun l hl _ ↦ by
      by_cases hlp : l = p
      · subst hlp; exact hSoc
      · have _ : Subsingleton (AddCommGroup.pSocle Q l) := ⟨fun x y ↦ by
          have kill0 : ∀ z ∈ AddCommGroup.pSocle Q l, z = 0 := fun z hz ↦ by
            obtain ⟨k, hk⟩ := hpQ z
            exact AddSubgroup.mem_bot.mp (AddSubgroup.mem_of_nsmul_mem_of_coprime (H := ⊥)
              (AddSubgroup.mem_bot.mpr (AddCommGroup.mem_pSocle_iff.mp hz))
              (AddSubgroup.mem_bot.mpr hk) (((Nat.coprime_primes hl hp).mpr hlp).pow_right k))
          exact Subtype.ext ((kill0 x.1 x.2).trans (kill0 y.1 y.2).symm)⟩
        exact Finite.of_subsingleton
  exact Finite.of_injective (fun q : Q ↦ (⟨q, hM_kill q⟩ : {q : Q | M • q = 0}))
    fun _ _ h ↦ congrArg Subtype.val h

private lemma finite_pSocle_pruferGroup (p : ℕ) (hp : p.Prime) :
    Finite (AddCommGroup.pSocle (Rat.PruferGroup p) p) := by
  let f : Fin p → Rat.PruferGroup p := fun i ↦
    Rat.pruferQuotientMk p ⟨(i.1 : ℚ) / p,
      (Rat.mem_addSubgroupInvPrime_iff_exists_div_pow hp).mpr ⟨i.1, 1, by simp⟩⟩
  have hsurj : ∀ x : AddCommGroup.pSocle (Rat.PruferGroup p) p, ∃ i : Fin p, f i = x.1 := by
    rintro ⟨x, hx⟩
    rw [AddCommGroup.mem_pSocle_iff] at hx
    obtain ⟨⟨q, hq⟩, rfl⟩ := Rat.pruferQuotientMk_surjective p x
    rw [← map_nsmul, Rat.pruferQuotientMk_eq_zero_iff, Rat.mem_intSubgroupInInvPrimes,
      AddSubgroup.mem_zmultiples_iff] at hx
    obtain ⟨a, ha⟩ := hx
    rw [zsmul_one, AddSubmonoidClass.coe_nsmul, nsmul_eq_mul] at ha
    let r : ℤ := a % (p : ℤ)
    have hr0 : 0 ≤ r := Int.emod_nonneg a (Nat.cast_ne_zero.mpr hp.ne_zero)
    have hr_lt : r < p := Int.emod_lt_of_pos a (Nat.cast_pos.mpr hp.pos)
    refine ⟨⟨r.toNat, by omega⟩, ?_⟩
    dsimp [f]
    apply sub_eq_zero.mp
    rw [← map_sub, Rat.pruferQuotientMk_eq_zero_iff, Rat.mem_intSubgroupInInvPrimes,
      AddSubgroup.mem_zmultiples_iff]
    refine ⟨-(a / (p : ℤ)), ?_⟩
    have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hq_eq : q = (a : ℚ) / p :=
      eq_div_of_mul_eq hpQ (by rw [mul_comm]; exact ha.symm)
    have ha_div : (a : ℤ) = (p : ℤ) * (a / p) + r := (Int.mul_ediv_add_emod a p).symm
    have ha_divQ : (a : ℚ) = (p : ℚ) * ((a / (p : ℤ) : ℤ) : ℚ) + (r.toNat : ℚ) := by
      have hr_cast : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr0
      exact_mod_cast (by rw [hr_cast]; exact ha_div)
    change -(a / (p : ℤ)) • (1 : ℚ) = (r.toNat : ℚ) / p - q
    rw [zsmul_one, hq_eq, ha_divQ]
    push_cast
    field_simp [hpQ]
    ring
  let g : AddCommGroup.pSocle (Rat.PruferGroup p) p → Fin p := fun x ↦ Classical.choose (hsurj x)
  exact Finite.of_injective g fun x₁ x₂ h ↦ Subtype.ext <| by
    have h1 : f (g x₁) = x₁.1 := Classical.choose_spec (hsurj x₁)
    have h2 : f (g x₂) = x₂.1 := Classical.choose_spec (hsurj x₂)
    rw [← h1, ← h2, h]

private lemma finitePGroupEquivPiZMod {p : ℕ} (hp : p.Prime) (Q : Type*) [AddCommGroup Q]
    [Finite Q] (hpQ : IsAddPGroup p Q) :
    ∃ (mp : ℕ) (ep : Fin mp → ℕ), Nonempty (Q ≃+ ∀ i : Fin mp, ZMod (p ^ ep i)) := by
  classical
  obtain ⟨ι, hι, q, hq_prime, r, ⟨eQ⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite Q
  let ι' := {i : ι // r i ≠ 0}
  let _ : Fintype ι' := inferInstance
  let eQ_fun : Q ≃+ ∀ i : ι, ZMod (q i ^ r i) := eQ.trans (DirectSum.addEquivProd _)
  let eQ_nz : Q ≃+ ∀ i : ι', ZMod (q i.1 ^ r i.1) :=
    eQ_fun.trans
      { toFun := fun f i ↦ f i.1
        invFun := fun f i ↦ if hi : r i ≠ 0 then f ⟨i, hi⟩ else 0
        left_inv := fun f ↦ funext fun i ↦ by
          by_cases hi : r i ≠ 0
          · simp [hi]
          · have hr0 : r i = 0 := not_not.mp hi
            have _ : Subsingleton (ZMod (q i ^ r i)) := by rw [hr0, pow_zero]; infer_instance
            simp [hi, Subsingleton.elim (f i) 0]
        right_inv := fun f ↦ funext fun i ↦ dite_eq_iff.mpr (Or.inl ⟨i.2, rfl⟩)
        map_add' := fun _ _ ↦ rfl }
  have hq_eq : ∀ i : ι', q i.1 = p := fun i ↦ by
    let z : ∀ j : ι', ZMod (q j.1 ^ r j.1) := Pi.single i (1 : ZMod (q i.1 ^ r i.1))
    obtain ⟨k, hk⟩ := hpQ (eQ_nz.symm z)
    have hzk : (p ^ k) • z = 0 := by
      have h' := congrArg eQ_nz hk
      rwa [map_nsmul, eQ_nz.apply_symm_apply, map_zero] at h'
    have h1k : ((p ^ k : ℕ) : ZMod (q i.1 ^ r i.1)) = 0 := by
      have hzi := congrArg (fun d ↦ d i) hzk
      simpa [z, nsmul_eq_mul] using hzi
    have hdvd : q i.1 ^ r i.1 ∣ p ^ k := (ZMod.natCast_eq_zero_iff _ _).mp h1k
    have hqi_dvd : q i.1 ∣ p ^ k := dvd_trans (dvd_pow_self _ i.2) hdvd
    exact (Nat.prime_dvd_prime_iff_eq (hq_prime i.1) hp).mp ((hq_prime i.1).dvd_of_dvd_pow hqi_dvd)
  let mp := Fintype.card ι'
  let eι : ι' ≃ Fin mp := Fintype.equivFin ι'
  let ep : Fin mp → ℕ := fun j ↦ r (eι.symm j).1
  let eQ_cast : (∀ i : ι', ZMod (q i.1 ^ r i.1)) ≃+ (∀ i : ι', ZMod (p ^ r i.1)) :=
    AddEquiv.piCongrRight fun i ↦ (ZMod.ringEquivCongr (by rw [hq_eq i])).toAddEquiv
  let eQ_fin : (∀ i : ι', ZMod (p ^ r i.1)) ≃+ (∀ j : Fin mp, ZMod (p ^ ep j)) :=
    { toEquiv := Equiv.piCongrLeft' (fun i ↦ ZMod (p ^ r i.1)) eι, map_add' := fun _ _ ↦ rfl }
  exact ⟨mp, ep, ⟨eQ_nz.trans (eQ_cast.trans eQ_fin)⟩⟩

private lemma isOddPadicProduct_of_dual_conditions {X : Type*} [AddCommGroup X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [CompactSpace X] [T2Space X]
    (htors : ∀ y : DualGroup X, ∃ m : ℕ, 0 < m ∧ Odd m ∧ m • y = 0)
    (hsoc : ∀ p : OddPrime, Finite (AddCommGroup.pSocle (DualGroup X) p.1)) :
    IsOddPadicProduct X := by
  classical
  let Y := DualGroup X
  have hY_tors : IsAddTorsion Y := fun y ↦
    let ⟨m, hm0, _, hm⟩ := htors y; isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m, hm0, hm⟩
  have hY_2bot : ∀ p : Nat.Primes, ¬ 2 < p.1 →
      Subsingleton (AddCommGroup.primaryComponent Y p.1) := fun p hp2 ↦ ⟨fun a b ↦ by
    have hp_eq2 : p.1 = 2 := by have := p.2.two_le; omega
    suffices h0 : ∀ x : AddCommGroup.primaryComponent Y p.1, x = 0 from (h0 a).trans (h0 b).symm
    intro x
    obtain ⟨k, hk⟩ := AddCommGroup.isAddPGroup_primaryComponent Y p.1 x
    obtain ⟨m, hm0, hm_odd, hm⟩ := htors x.1
    have hcop : Nat.Coprime (p.1 ^ k) m := by
      rw [hp_eq2]; exact (Nat.coprime_two_left.mpr hm_odd).pow_left k
    exact Subtype.ext (AddSubgroup.mem_bot.mp (AddSubgroup.mem_of_nsmul_mem_of_coprime (H := ⊥)
      (AddSubgroup.mem_bot.mpr (congrArg Subtype.val hk)) (AddSubgroup.mem_bot.mpr hm) hcop))⟩
  let e_primes : Y ≃+ ⨁ p : Nat.Primes, AddCommGroup.primaryComponent Y p.1 :=
    (IsAddTorsion.primaryDirectSumEquiv (A := Y) hY_tors).symm
  let incl : (⨁ p : OddPrime, AddCommGroup.primaryComponent Y p.1) →+
      ⨁ p : Nat.Primes, AddCommGroup.primaryComponent Y p.1 :=
    DirectSum.toAddMonoid fun p ↦
      DirectSum.of (fun q : Nat.Primes ↦ AddCommGroup.primaryComponent Y q.1) ⟨p.1, p.2.1⟩
  let proj : (⨁ p : Nat.Primes, AddCommGroup.primaryComponent Y p.1) →+
      ⨁ p : OddPrime, AddCommGroup.primaryComponent Y p.1 :=
    DirectSum.toAddMonoid fun p ↦
      if hp2 : 2 < p.1 then
        DirectSum.of (fun q : OddPrime ↦ AddCommGroup.primaryComponent Y q.1) ⟨p.1, p.2, hp2⟩
      else 0
  let toOddEquiv :
      (⨁ p : Nat.Primes, AddCommGroup.primaryComponent Y p.1) ≃+
        ⨁ p : OddPrime, AddCommGroup.primaryComponent Y p.1 :=
    AddEquiv.ofBijective proj
      ⟨fun a b hab ↦ by
        refine DFinsupp.ext fun p ↦ ?_
        by_cases hp2 : 2 < p.1
        · have hq := congrArg (fun d ↦ d ⟨p.1, p.2, hp2⟩) hab
          have hproj : ∀ d : ⨁ q : Nat.Primes, AddCommGroup.primaryComponent Y q.1,
              proj d ⟨p.1, p.2, hp2⟩ = d p := fun d ↦ by
            induction d using DirectSum.induction_on with
            | zero => simp
            | of q y =>
              dsimp [proj]
              rw [DirectSum.toAddMonoid_of]
              by_cases hq2 : 2 < q.1
              · rw [dite_eq_iff.mpr (Or.inl ⟨hq2, rfl⟩)]
                by_cases hqp : q = p
                · subst hqp; simp
                · have hne : (⟨q.1, q.2, hq2⟩ : OddPrime) ≠ ⟨p.1, p.2, hp2⟩ := fun heq ↦
                    hqp (Subtype.ext (congrArg (fun r : OddPrime ↦ r.1) heq))
                  simp only [DirectSum.of_apply]
                  rw [dite_eq_right hne, dite_eq_right hqp]
              · rw [dite_eq_iff.mpr (Or.inr ⟨hq2, rfl⟩)]
                have hqp : q ≠ p := fun heq ↦ by subst heq; exact hq2 hp2
                simp only [AddMonoidHom.zero_apply, DirectSum.zero_apply, DirectSum.of_apply]
                rw [dite_eq_right hqp]
            | add d₁ d₂ h₁ h₂ => simp [map_add, h₁, h₂]
          rwa [hproj a, hproj b] at hq
        · have _ := hY_2bot p hp2; exact Subsingleton.elim _ _,
       fun d ↦ ⟨incl d, by
         induction d using DirectSum.induction_on with
         | zero => simp
         | of p x =>
           dsimp [incl, proj]
           rw [DirectSum.toAddMonoid_of]
           let f₀ : ∀ q : Nat.Primes, AddCommGroup.primaryComponent Y q.1 →+
                 ⨁ r : OddPrime, AddCommGroup.primaryComponent Y r.1 := fun q ↦
             if hq2 : 2 < q.1 then
               DirectSum.of (fun r : OddPrime ↦ AddCommGroup.primaryComponent Y r.1)
                 ⟨q.1, q.2, hq2⟩
             else 0
           have hof := DirectSum.toAddMonoid_of f₀ ⟨p.1, p.2.1⟩ x
           change (DirectSum.toAddMonoid f₀)
             ((DirectSum.of (fun q : Nat.Primes ↦ AddCommGroup.primaryComponent Y q.1)
               ⟨p.1, p.2.1⟩) x) =
             (DirectSum.of (fun r : OddPrime ↦ AddCommGroup.primaryComponent Y r.1) p) x
           rw [hof]; dsimp [f₀]; rw [dite_eq_iff.mpr (Or.inl ⟨p.2.2, rfl⟩)]
         | add a b ha hb => rw [map_add, map_add, ha, hb]⟩⟩
  let e_odd_hom : Y ≃+ ⨁ p : OddPrime, AddCommGroup.primaryComponent Y p.1 :=
    e_primes.trans toOddEquiv
  have hp_piece : ∀ p : OddPrime, ∃ (np mp : ℕ) (ep : Fin mp → ℕ),
      Nonempty (AddCommGroup.primaryComponent Y p.1 ≃+
        (Fin np → Rat.PruferGroup p.1) × (∀ i : Fin mp, ZMod (p.1 ^ ep i))) := fun p ↦ by
    let P := AddCommGroup.primaryComponent Y p.1
    have hpP : IsAddPGroup p.1 P := AddCommGroup.isAddPGroup_primaryComponent Y p.1
    have hPsoc : Finite (AddCommGroup.pSocle P p.1) :=
      Finite.of_injective (fun x : AddCommGroup.pSocle P p.1 ↦
        (⟨x.1.1, by rw [AddCommGroup.mem_pSocle_iff]; exact congrArg Subtype.val x.2⟩ :
          AddCommGroup.pSocle Y p.1))
        fun x y h ↦ Subtype.ext (Subtype.ext
          (congrArg (fun z : AddCommGroup.pSocle Y p.1 ↦ z.1) h))
    let D := AddCommGroup.maxDivisibleSubgroup P
    let Q := P ⧸ D
    let ePQ : D × Q ≃+ P := (AddCommGroup.maxDivisibleProdQuotientEquiv P).symm
    have hpD : IsAddPGroup p.1 D := fun x ↦ let ⟨k, hk⟩ := hpP x.1; ⟨k, Subtype.ext hk⟩
    have hDsoc : Finite (AddCommGroup.pSocle D p.1) :=
      Finite.of_injective (fun x : AddCommGroup.pSocle D p.1 ↦
        (⟨ePQ (x.1, 0), by
          rw [AddCommGroup.mem_pSocle_iff, ← map_nsmul,
            show p.1 • (x.1, (0 : Q)) = 0 from Prod.ext x.2 (smul_zero _), map_zero]⟩ :
          AddCommGroup.pSocle P p.1))
        fun x y h ↦ Subtype.ext (congrArg Prod.fst (ePQ.injective
          (congrArg (fun z : AddCommGroup.pSocle P p.1 ↦ z.1) h)))
    have hDdiv : ∀ x : D, ∃ y : D, p.1 • y = x := fun x ↦
      (AddCommGroup.instIsDivisibleMaxDivisibleSubgroup P).exists_nsmul_eq x p.1 p.2.1.pos
    have _ : Fact p.1.Prime := ⟨p.2.1⟩
    let eD : (⨁ _ : AddCommGroup.HomocyclicSocleIndex D p.1, Rat.PruferGroup p.1) ≃+ D :=
      AddCommGroup.divisiblePGroupEquiv D hpD hDdiv
    have hidx_fin : Finite (AddCommGroup.HomocyclicSocleIndex D p.1) := by
      let _ : Module (ZMod p.1) (AddCommGroup.pSocle D p.1) :=
        AddCommGroup.instModuleZModPSocle D p.1
      let b := Module.Basis.ofVectorSpace (ZMod p.1) (AddCommGroup.pSocle D p.1)
      exact Finite.of_injective (fun i ↦ b i) b.injective
    let _ := Fintype.ofFinite (AddCommGroup.HomocyclicSocleIndex D p.1)
    let np := Fintype.card (AddCommGroup.HomocyclicSocleIndex D p.1)
    let eIdx : AddCommGroup.HomocyclicSocleIndex D p.1 ≃ Fin np := Fintype.equivFin _
    let eD_idx : (⨁ _ : AddCommGroup.HomocyclicSocleIndex D p.1, Rat.PruferGroup p.1) ≃+
        (Fin np → Rat.PruferGroup p.1) :=
      (DirectSum.addEquivProd _).trans
        { toEquiv := Equiv.piCongrLeft' (fun _ ↦ Rat.PruferGroup p.1) eIdx
          map_add' := fun _ _ ↦ rfl }
    have eD_fin : D ≃+ (Fin np → Rat.PruferGroup p.1) := eD.symm.trans eD_idx
    have hQred : AddCommGroup.IsReduced Q :=
      AddCommGroup.instIsReducedQuotientMaxDivisibleSubgroup P
    have hpQ : IsAddPGroup p.1 Q := fun q ↦ by
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective q
      obtain ⟨k, hk⟩ := hpP a
      exact ⟨k, by rw [← QuotientAddGroup.mk_nsmul, hk, QuotientAddGroup.mk_zero]⟩
    have hQsoc : Finite (AddCommGroup.pSocle Q p.1) :=
      Finite.of_injective (fun x : AddCommGroup.pSocle Q p.1 ↦
        (⟨ePQ (0, x.1), by
          rw [AddCommGroup.mem_pSocle_iff, ← map_nsmul,
            show p.1 • ((0 : D), x.1) = 0 from Prod.ext (smul_zero _) x.2, map_zero]⟩ :
          AddCommGroup.pSocle P p.1))
        fun x y h ↦ Subtype.ext (congrArg Prod.snd (ePQ.injective
          (congrArg (fun z : AddCommGroup.pSocle P p.1 ↦ z.1) h)))
    have hQfin : Finite Q :=
      finite_of_isReduced_of_isAddPGroup_of_finite_pSocle p.2.1 hpQ hQred hQsoc
    obtain ⟨mp, ep, ⟨eQ_fin⟩⟩ := finitePGroupEquivPiZMod p.2.1 Q hpQ
    exact ⟨np, mp, ep, ⟨ePQ.symm.trans (AddEquiv.prodCongr eD_fin eQ_fin)⟩⟩
  choose n m e he using hp_piece
  let _ (p : OddPrime) : NeZero p.1 := ⟨p.2.1.ne_zero⟩
  let e_sum : Y ≃+ DualGroup (OddProfiniteModel n m e) :=
    e_odd_hom.trans
      ((DFinsupp.mapRange.addEquiv fun p ↦ Classical.choice (he p)).trans
        (dualGroupOddProfiniteModelEquiv n m e).symm)
  let e_top : DualGroup X ≃ₜ+ DualGroup (OddProfiniteModel n m e) :=
    { toAddEquiv := e_sum
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  let e_pont : PontryaginDual (Multiplicative (DualGroup X)) ≃ₜ*
      PontryaginDual (Multiplicative (DualGroup (OddProfiniteModel n m e))) :=
    PontryaginDual.congr (continuousMulEquivOfAdd e_top)
  let e_bidual : DualGroup (DualGroup X) ≃ₜ+ DualGroup (DualGroup (OddProfiniteModel n m e)) :=
    continuousAddEquivOfMul e_pont
  exact ⟨n, m, e, ⟨(bidualEquiv X).trans (e_bidual.trans (bidualEquiv _).symm)⟩⟩

/-- **Dual characterization of odd $p$-adic products**: a compact Hausdorff Abelian group $X$
belongs to the class $\mathbf{P}_{p > 2}(\Delta_p^{n_p} \times F_p)$ if and only if every element
of $\widehat{X}$ has finite odd order and every odd-$p$-socle $\widehat{X}[p]$ ($p > 2$ prime) is
finite. -/
theorem isOddPadicProduct_iff_pontryaginDual (X : Type*) [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [CompactSpace X] [T2Space X] :
    IsOddPadicProduct X ↔
      (∀ y : DualGroup X, ∃ m : ℕ, 0 < m ∧ Odd m ∧ m • y = 0) ∧
        (∀ p : OddPrime, Finite (AddCommGroup.pSocle (DualGroup X) p.1)) := by
  classical
  constructor
  · rintro ⟨n, m, e, ⟨eX⟩⟩
    let φ : DualGroup X ≃+
        ⨁ p : OddPrime,
          (Fin (n p) → Rat.PruferGroup p.1) × (∀ i : Fin (m p), ZMod (p.1 ^ e p i)) :=
      (dualGroupEquivOfContinuousAddEquiv eX).trans (dualGroupOddProfiniteModelEquiv n m e)
    constructor
    · intro y
      let d := φ y
      let S := d.support
      have hp_kill : ∀ p : OddPrime, ∃ k : ℕ, (p.1 ^ k) • d p = 0 := fun p ↦ by
        let f₁ : Fin (n p) → ℕ := fun i ↦
          Nat.find (Rat.PruferGroup.exists_pow_smul_eq_zero p.2.1 ((d p).1 i))
        let k₁ : ℕ := Finset.univ.sup f₁
        let k₂ : ℕ := Finset.univ.sup fun i : Fin (m p) ↦ e p i
        refine ⟨max k₁ k₂, Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)⟩
        · have hi := Nat.find_spec (Rat.PruferGroup.exists_pow_smul_eq_zero p.2.1 ((d p).1 i))
          have hle : f₁ i ≤ max k₁ k₂ :=
            le_trans (Finset.le_sup (Finset.mem_univ i)) (le_max_left _ _)
          obtain ⟨c, hc⟩ := Nat.pow_dvd_pow p.1 hle
          change (p.1 ^ max k₁ k₂) • (d p).1 i = 0
          rw [hc, mul_nsmul, hi, smul_zero]
        · have hle : e p i ≤ max k₁ k₂ :=
            le_trans (Finset.le_sup (Finset.mem_univ i)) (le_max_right _ _)
          obtain ⟨c, hc⟩ := Nat.pow_dvd_pow p.1 hle
          change (p.1 ^ max k₁ k₂) • (d p).2 i = 0
          rw [hc, mul_comm (p.1 ^ e p i) c, mul_nsmul, nsmul_eq_mul]
          have hpow0 : ((p.1 ^ e p i : ℕ) : ZMod (p.1 ^ e p i)) = 0 := ZMod.natCast_self _
          rw [hpow0, zero_mul]
      choose k hk using hp_kill
      let M : ℕ := ∏ p ∈ S, p.1 ^ k p
      have hM_pos : 0 < M := Finset.prod_pos fun p _ ↦ pow_pos p.2.1.pos _
      have hM_odd : Odd M := by
        have hodd_prod : ∀ (T : Finset OddPrime), Odd (∏ p ∈ T, p.1 ^ k p) := fun T ↦ by
          induction T using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.prod_insert ha]
            exact Odd.mul
              ((a.2.1.eq_two_or_odd'.resolve_left (ne_of_gt a.2.2)).pow) ih
        exact hodd_prod S
      refine ⟨M, hM_pos, hM_odd, φ.injective ?_⟩
      rw [map_nsmul, map_zero]
      ext p : 1
      change (M • d) p = 0
      by_cases hpS : p ∈ S
      · obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun q : OddPrime ↦ q.1 ^ k q) hpS
        have hM_eq : M = p.1 ^ k p * c := hc
        change M • d p = 0
        rw [hM_eq, mul_nsmul, hk p, smul_zero]
      · have hp0 : d p = 0 := by simpa [S, DFinsupp.mem_support_iff] using hpS
        change M • d p = 0
        rw [hp0, smul_zero]
    · intro q
      let proj : AddCommGroup.pSocle (DualGroup X) q.1 →
          (Fin (n q) → AddCommGroup.pSocle (Rat.PruferGroup q.1) q.1) ×
            (∀ i : Fin (m q), ZMod (q.1 ^ e q i)) := fun ⟨y, hy⟩ ↦
        (fun i ↦ ⟨((φ y q).1 i), by
            rw [AddCommGroup.mem_pSocle_iff]
            have hmy := congrArg (fun d ↦ (d q).1 i) (map_nsmul φ q.1 y)
            rw [AddCommGroup.mem_pSocle_iff.mp hy, map_zero] at hmy
            exact hmy.symm⟩,
          (φ y q).2)
      have hinj : Injective proj := fun ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ h ↦ Subtype.ext <| φ.injective <| by
        ext p : 1
        by_cases hpq : p = q
        · subst hpq
          exact Prod.ext
            (funext fun i ↦ congrArg (fun z ↦ (z.1 i : Rat.PruferGroup p.1)) h)
            (congrArg (fun z ↦ z.2) h)
        · have hkill : ∀ y ∈ AddCommGroup.pSocle (DualGroup X) q.1, φ y p = 0 := fun y hy ↦ by
            have hq_kill : q.1 • φ y p = 0 := by
              have hmy := congrArg (fun d ↦ d p) (map_nsmul φ q.1 y)
              rw [AddCommGroup.mem_pSocle_iff.mp hy, map_zero] at hmy
              exact hmy.symm
            have hp_kill : ∃ k : ℕ, (p.1 ^ k) • φ y p = 0 := by
              let f₁ : Fin (n p) → ℕ := fun i ↦
                Nat.find (Rat.PruferGroup.exists_pow_smul_eq_zero p.2.1 ((φ y p).1 i))
              let k₁ : ℕ := Finset.univ.sup f₁
              let k₂ : ℕ := Finset.univ.sup fun i : Fin (m p) ↦ e p i
              refine ⟨max k₁ k₂, Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)⟩
              · have hi := Nat.find_spec
                  (Rat.PruferGroup.exists_pow_smul_eq_zero p.2.1 ((φ y p).1 i))
                have hle : f₁ i ≤ max k₁ k₂ :=
                  le_trans (Finset.le_sup (Finset.mem_univ i)) (le_max_left _ _)
                obtain ⟨c, hc⟩ := Nat.pow_dvd_pow p.1 hle
                change (p.1 ^ max k₁ k₂) • (φ y p).1 i = 0
                rw [hc, mul_nsmul, hi, smul_zero]
              · have hle : e p i ≤ max k₁ k₂ :=
                  le_trans (Finset.le_sup (Finset.mem_univ i)) (le_max_right _ _)
                obtain ⟨c, hc⟩ := Nat.pow_dvd_pow p.1 hle
                change (p.1 ^ max k₁ k₂) • (φ y p).2 i = 0
                rw [hc, mul_comm (p.1 ^ e p i) c, mul_nsmul, nsmul_eq_mul]
                have hpow0 : ((p.1 ^ e p i : ℕ) : ZMod (p.1 ^ e p i)) = 0 := ZMod.natCast_self _
                rw [hpow0, zero_mul]
            obtain ⟨k, hk⟩ := hp_kill
            have hcop : Nat.Coprime q.1 (p.1 ^ k) :=
              ((Nat.coprime_primes q.2.1 p.2.1).mpr (fun h ↦ hpq (Subtype.ext h.symm))).pow_right k
            exact AddSubgroup.mem_bot.mp (AddSubgroup.mem_of_nsmul_mem_of_coprime (H := ⊥)
              (AddSubgroup.mem_bot.mpr hq_kill) (AddSubgroup.mem_bot.mpr hk) hcop)
          exact (hkill y₁ hy₁).trans (hkill y₂ hy₂).symm
      have _ := finite_pSocle_pruferGroup q.1 q.2.1
      let _ : NeZero q.1 := ⟨q.2.1.ne_zero⟩
      exact Finite.of_injective proj hinj
  · rintro ⟨htors, hsoc⟩
    exact isOddPadicProduct_of_dual_conditions htors hsoc

/-- Equivalence between `IsOddPadicProduct X` and topological isomorphism with a product over odd
primes $\mathbf{P}_{p > 2}(\Delta_p^{n_p} \times F_p)$ where $F_p$ are arbitrary finite discrete
Abelian $p$-groups. -/
theorem isOddPadicProduct_iff_exists_finite_pGroup (X : Type*) [AddCommGroup X]
    [TopologicalSpace X] :
    IsOddPadicProduct X ↔
      ∃ (n : OddPrime → ℕ) (F : OddPrime → Type)
        (_ : ∀ p, AddCommGroup (F p)) (_ : ∀ p, TopologicalSpace (F p))
        (_ : ∀ p, DiscreteTopology (F p)) (_ : ∀ p, Finite (F p))
        (_ : ∀ p, IsPGroup p.1 (Multiplicative (F p))),
        Nonempty (X ≃ₜ+ ∀ p : OddPrime, (Fin (n p) → @PadicInt p.1 ⟨p.2.1⟩) × F p) := by
  classical
  let _ (p : OddPrime) : NeZero p.1 := ⟨p.2.1.ne_zero⟩
  constructor
  · rintro ⟨n, m, e, ⟨eX⟩⟩
    refine ⟨n, fun p ↦ ∀ i : Fin (m p), ZMod (p.1 ^ e p i),
      fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
      fun _ ↦ inferInstance, fun p f ↦ ?_, ⟨eX⟩⟩
    refine ⟨Finset.univ.sup fun i : Fin (m p) ↦ e p i,
      Multiplicative.toAdd.injective (funext fun i ↦ ?_)⟩
    rw [toAdd_pow, toAdd_one, Pi.zero_apply, Pi.smul_apply]
    obtain ⟨c, hc⟩ := Nat.pow_dvd_pow p.1 (Finset.le_sup (Finset.mem_univ i))
    change (p.1 ^ Finset.univ.sup fun j : Fin (m p) ↦ e p j) • Multiplicative.toAdd f i = 0
    rw [hc, mul_comm (p.1 ^ e p i) c, mul_nsmul, nsmul_eq_mul]
    have hpow0 : ((p.1 ^ e p i : ℕ) : ZMod (p.1 ^ e p i)) = 0 := ZMod.natCast_self _
    rw [hpow0, zero_mul]
  · rintro ⟨n, F, hAdd, hTop, hDisc, hFin, hpF, ⟨eX⟩⟩
    let _ := hAdd; let _ := hTop; let _ := hDisc; let _ := hFin
    let _ : ∀ p : OddPrime, IsTopologicalAddGroup (F p) := fun _ ↦ inferInstance
    have hp_piece : ∀ p : OddPrime, ∃ (mp : ℕ) (ep : Fin mp → ℕ),
        Nonempty (F p ≃+ ∀ i : Fin mp, ZMod (p.1 ^ ep i)) := fun p ↦
      finitePGroupEquivPiZMod p.2.1 (F p) fun x ↦ by
        obtain ⟨k, hk⟩ := hpF p (Multiplicative.ofAdd x)
        exact ⟨k, by simpa [toAdd_pow] using congrArg Multiplicative.toAdd hk⟩
    choose m e he using hp_piece
    let eModel :
        (∀ p : OddPrime, (Fin (n p) → @PadicInt p.1 ⟨p.2.1⟩) × F p) ≃ₜ+
          OddProfiniteModel n m e :=
      { toAddEquiv := AddEquiv.piCongrRight fun p ↦
          AddEquiv.prodCongr (AddEquiv.refl _) (Classical.choice (he p))
        continuous_toFun := continuous_pi fun p ↦
          (continuous_fst.comp (continuous_apply p)).prodMk
            (continuous_of_discreteTopology.comp (continuous_snd.comp (continuous_apply p)))
        continuous_invFun := continuous_pi fun p ↦
          (continuous_fst.comp (continuous_apply p)).prodMk
            (continuous_of_discreteTopology.comp (continuous_snd.comp (continuous_apply p))) }
    exact ⟨n, m, e, ⟨eX.trans eModel⟩⟩

/-- Closed-subgroup heredity: every closed subgroup $H \le X$ of an odd $p$-adic product group $X$
is again an odd $p$-adic product group. -/
theorem IsOddPadicProduct.closedSubgroup {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [CompactSpace X] [T2Space X]
    (hX : IsOddPadicProduct X) (H : AddSubgroup X) (hH : IsClosed (H : Set X)) :
    IsOddPadicProduct H := by
  classical
  have _ : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  have ⟨htorsX, hsocX⟩ := (isOddPadicProduct_iff_pontryaginDual X).mp hX
  let Y := DualGroup X
  let A := annihilatorDual H
  let eH : DualGroup H ≃ₜ+ Y ⧸ A := subgroupDualEquiv H hH
  rw [isOddPadicProduct_iff_pontryaginDual]
  constructor
  · intro y
    obtain ⟨w, hw⟩ := QuotientAddGroup.mk_surjective (eH y)
    obtain ⟨m, hm0, hm_odd, hm⟩ := htorsX w
    refine ⟨m, hm0, hm_odd, eH.injective ?_⟩
    rw [map_nsmul, map_zero, ← hw, ← QuotientAddGroup.mk_nsmul, hm, QuotientAddGroup.mk_zero]
  · intro p
    have _ : Finite (AddCommGroup.pSocle Y p.1) := hsocX p
    let P := AddCommGroup.primaryComponent Y p.1
    have hpP : IsAddPGroup p.1 P := AddCommGroup.isAddPGroup_primaryComponent Y p.1
    have hPsoc : Finite (AddCommGroup.pSocle P p.1) :=
      Finite.of_injective (fun x : AddCommGroup.pSocle P p.1 ↦
        (⟨x.1.1, by rw [AddCommGroup.mem_pSocle_iff]; exact congrArg Subtype.val x.2⟩ :
          AddCommGroup.pSocle Y p.1))
        fun x y h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : AddCommGroup.pSocle Y p.1 ↦ z.1) h))
    let B : AddSubgroup P := A.comap P.subtype
    have hpB : IsAddPGroup p.1 B := fun x ↦ let ⟨k, hk⟩ := hpP x.1; ⟨k, Subtype.ext hk⟩
    have hBsoc : Finite (AddCommGroup.pSocle B p.1) :=
      Finite.of_injective (fun x : AddCommGroup.pSocle B p.1 ↦
        (⟨x.1.1, by rw [AddCommGroup.mem_pSocle_iff]; exact congrArg Subtype.val x.2⟩ :
          AddCommGroup.pSocle P p.1))
        fun x y h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : AddCommGroup.pSocle P p.1 ↦ z.1) h))
    let DB := AddCommGroup.maxDivisibleSubgroup B
    have hKB_fin : Finite (B ⧸ DB) :=
      finite_of_isReduced_of_isAddPGroup_of_finite_pSocle p.2.1
        (fun q ↦ let ⟨a, ha⟩ := QuotientAddGroup.mk_surjective q; let ⟨k, hk⟩ := hpB a;
          ⟨k, ha ▸ by rw [← QuotientAddGroup.mk_nsmul, hk, QuotientAddGroup.mk_zero]⟩)
        (AddCommGroup.instIsReducedQuotientMaxDivisibleSubgroup B)
        (Finite.of_injective (fun x : AddCommGroup.pSocle (B ⧸ DB) p.1 ↦
          (⟨(AddCommGroup.maxDivisibleProdQuotientEquiv B).symm (0, x.1), by
            rw [AddCommGroup.mem_pSocle_iff, ← map_nsmul,
              show p.1 • ((0 : DB), x.1) = 0 from Prod.ext (smul_zero _) x.2, map_zero]⟩ :
            AddCommGroup.pSocle B p.1))
          fun x y h ↦ Subtype.ext (congrArg Prod.snd
            ((AddCommGroup.maxDivisibleProdQuotientEquiv B).symm.injective
              (congrArg (fun z : AddCommGroup.pSocle B p.1 ↦ z.1) h))))
    let DB_in_P : AddSubgroup P := DB.map B.subtype
    have _ : PaperLib.AddCommGroup.IsDivisible DB_in_P :=
      @AddCommGroup.IsDivisible.of_surjective DB DB_in_P _ _
        (AddCommGroup.instIsDivisibleMaxDivisibleSubgroup B)
        { toFun := fun x ↦ ⟨x.1.1, x.1, x.2, rfl⟩
          map_zero' := Subtype.ext rfl
          map_add' := fun _ _ ↦ Subtype.ext rfl }
        fun ⟨_, x, hx, rfl⟩ ↦ ⟨⟨x, hx⟩, rfl⟩
    let M := P ⧸ DB_in_P
    let ePD : P ≃+ DB_in_P × M := AddSubgroup.divisibleProdQuotientEquiv DB_in_P
    have hMsoc : Finite (AddCommGroup.pSocle M p.1) :=
      Finite.of_injective (fun x : AddCommGroup.pSocle M p.1 ↦
        (⟨ePD.symm (0, x.1), by
          rw [AddCommGroup.mem_pSocle_iff, ← map_nsmul,
            show p.1 • ((0 : DB_in_P), x.1) = 0 from Prod.ext (smul_zero _) x.2, map_zero]⟩ :
          AddCommGroup.pSocle P p.1))
        fun x y h ↦ Subtype.ext (congrArg Prod.snd (ePD.symm.injective
          (congrArg (fun z : AddCommGroup.pSocle P p.1 ↦ z.1) h)))
    let K : AddSubgroup M := B.map (QuotientAddGroup.mk' DB_in_P)
    have hK_fin : Finite K := by
      let ψ : B ⧸ DB →+ K := QuotientAddGroup.lift DB
        { toFun := fun b ↦ ⟨QuotientAddGroup.mk b.1, b, b.2, rfl⟩
          map_zero' := Subtype.ext (QuotientAddGroup.mk_zero _)
          map_add' := fun b₁ b₂ ↦ Subtype.ext (QuotientAddGroup.mk_add (N := DB_in_P) b₁.1 b₂.1) }
        fun b hb ↦ Subtype.ext ((QuotientAddGroup.eq_zero_iff _).mpr ⟨b, hb, rfl⟩)
      have hψ_surj : Surjective ψ := fun ⟨_, b, hb, hbeq⟩ ↦
        ⟨QuotientAddGroup.mk ⟨b, hb⟩, Subtype.ext hbeq⟩
      exact Finite.of_surjective ψ hψ_surj
    have hpK_fin : Finite {m : M | p.1 • m ∈ K} := by
      let pick : ∀ k : K, {m : M | p.1 • m ∈ K} := fun k ↦
        if h : ∃ m : {m : M | p.1 • m ∈ K}, p.1 • m.1 = k.1 then Classical.choose h
        else ⟨0, by simp [K.zero_mem]⟩
      let emb : {m : M | p.1 • m ∈ K} → K × AddCommGroup.pSocle M p.1 := fun m ↦
        (⟨p.1 • m.1, m.2⟩, ⟨m.1 - (pick ⟨p.1 • m.1, m.2⟩).1, by
          have hex : ∃ x : {m : M | p.1 • m ∈ K}, p.1 • x.1 = p.1 • m.1 := ⟨m, rfl⟩
          have hp_eq : p.1 • (pick ⟨p.1 • m.1, m.2⟩).1 = p.1 • m.1 := by
            dsimp [pick]; rw [dite_eq_iff.mpr (Or.inl ⟨hex, rfl⟩)]; exact Classical.choose_spec hex
          rw [AddCommGroup.mem_pSocle_iff, smul_sub, hp_eq, sub_self]⟩)
      have hinj : Injective emb := fun m₁ m₂ h ↦ by
        have hk : p.1 • m₁.1 = p.1 • m₂.1 := congrArg (fun z ↦ z.1.1) h
        have hs : m₁.1 - (pick ⟨p.1 • m₁.1, m₁.2⟩).1 = m₂.1 - (pick ⟨p.1 • m₂.1, m₂.2⟩).1 :=
          congrArg (fun z ↦ (z.2 : M)) h
        have hpick_eq : pick ⟨p.1 • m₁.1, m₁.2⟩ = pick ⟨p.1 • m₂.1, m₂.2⟩ := by
          congr 1; exact Subtype.ext hk
        rw [hpick_eq] at hs; exact Subtype.ext (sub_left_inj.mp hs)
      exact Finite.of_injective emb hinj
    have hYA_fin : Finite (AddCommGroup.pSocle (Y ⧸ A) p.1) := by
      let liftMap : {m : M | p.1 • m ∈ K} → AddCommGroup.pSocle (Y ⧸ A) p.1 := fun m ↦
        ⟨QuotientAddGroup.mk (Quotient.out m.1).1, by
          rw [AddCommGroup.mem_pSocle_iff, ← QuotientAddGroup.mk_nsmul]
          have hmK : (QuotientAddGroup.mk (p.1 • Quotient.out m.1) : M) ∈ K := by
            have hout : (QuotientAddGroup.mk (Quotient.out m.1) : M) = m.1 := Quotient.out_eq m.1
            have hns : (QuotientAddGroup.mk (p.1 • Quotient.out m.1) : M) = p.1 • m.1 := by
              rw [QuotientAddGroup.mk_nsmul, hout]
            rw [hns]; exact m.2
          obtain ⟨b, hb, hbeq⟩ := hmK
          obtain ⟨d, _, hd⟩ := (QuotientAddGroup.eq).mp hbeq
          have hsub_in_A : -(b.1) + p.1 • (Quotient.out m.1).1 ∈ A := by
            change (-b + p.1 • Quotient.out m.1).1 ∈ A; rw [← hd]; exact d.2
          have hmemA : p.1 • (Quotient.out m.1).1 ∈ A := by
            have : p.1 • (Quotient.out m.1).1 = (-(b.1) + p.1 • (Quotient.out m.1).1) + b.1 := by
              abel
            rw [this]; exact A.add_mem hsub_in_A hb
          exact (QuotientAddGroup.eq_zero_iff _).mpr hmemA⟩
      have hsurj : Surjective liftMap := by
        rintro ⟨q, hq⟩; rw [AddCommGroup.mem_pSocle_iff] at hq
        obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective q
        obtain ⟨m, hm0, _, hm⟩ := htorsX y
        let k := Nat.factorization m p.1; let d := m / p.1 ^ k
        have hm_eq : m = p.1 ^ k * d := (Nat.mul_div_cancel' (Nat.ordProj_dvd m p.1)).symm
        have hcop : p.1.Coprime d := (p.2.1.coprime_iff_not_dvd).mpr fun ⟨t, ht⟩ ↦ by
          have hpow_dvd : p.1 ^ (k + 1) ∣ m := by
            rw [hm_eq, ht, pow_succ, ← mul_assoc]; exact dvd_mul_right _ _
          exact absurd (Nat.Prime.pow_dvd_iff_le_factorization p.2.1 hm0.ne' |>.mp hpow_dvd)
            (Nat.not_succ_le_self k)
        rcases (hcop.pow_left k).isCoprime with ⟨u, v, huv⟩
        have hy_decomp : y = (u * ((p.1 ^ k : ℕ) : ℤ)) • y + (v * (d : ℤ)) • y := by
          rw [← add_zsmul]; have : u * ((p.1 ^ k : ℕ) : ℤ) + v * d = 1 := by exact_mod_cast huv
          rw [this, one_zsmul]
        let y_p : Y := (v * (d : ℤ)) • y
        have hyp_mem : y_p ∈ P := by
          refine ⟨k, ?_⟩; dsimp [y_p]
          have hkill : (p.1 ^ k * d) • y = 0 := hm_eq ▸ hm
          rw [← natCast_zsmul, ← mul_zsmul]
          have h1 : ((p.1 ^ k : ℕ) : ℤ) * (v * (d : ℤ)) = v * (((p.1 ^ k * d : ℕ) : ℤ)) := by
            push_cast; ring
          rw [h1, mul_zsmul, natCast_zsmul, hkill, zsmul_zero]
        by_cases hk0 : k = 0
        · rw [hk0, pow_zero, one_mul] at hm_eq
          have hm_d : d • y = 0 := hm_eq ▸ hm
          have hq0 : (QuotientAddGroup.mk y : Y ⧸ A) = 0 :=
            AddSubgroup.mem_bot.mp (AddSubgroup.mem_of_nsmul_mem_of_coprime (H := ⊥)
              (AddSubgroup.mem_bot.mpr hq) (AddSubgroup.mem_bot.mpr
                (by rw [← QuotientAddGroup.mk_nsmul, hm_d, QuotientAddGroup.mk_zero])) hcop)
          refine ⟨⟨0, by simp [K.zero_mem]⟩, Subtype.ext ?_⟩
          change (QuotientAddGroup.mk (Quotient.out (0 : M)).1 : Y ⧸ A) = QuotientAddGroup.mk y
          obtain ⟨⟨b, hb⟩, _, hbd⟩ := (QuotientAddGroup.eq_zero_iff _).mp (Quotient.out_eq (0 : M))
          have hout_A : (Quotient.out (0 : M)).1 ∈ A := by rw [← hbd]; exact hb
          rw [(QuotientAddGroup.eq_zero_iff _).mpr hout_A, hq0]
        · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
          have hy_mk_eq : (QuotientAddGroup.mk y : Y ⧸ A) = QuotientAddGroup.mk y_p := by
            symm; rw [QuotientAddGroup.eq]
            have hsub : -y_p + y = (u * ((p.1 ^ k : ℕ) : ℤ)) • y :=
              neg_add_eq_sub _ _ |>.trans (sub_eq_of_eq_add hy_decomp)
            have hdiff : -y_p + y = (u * ((p.1 ^ (k - 1) : ℕ) : ℤ)) • (p.1 • y) := by
              rw [hsub]
              have hpk_eq : ((p.1 ^ k : ℕ) : ℤ) = ((p.1 ^ (k - 1) : ℕ) : ℤ) * (p.1 : ℤ) := by
                have hnat : p.1 ^ k = p.1 ^ (k - 1) * p.1 := by
                  rw [← pow_succ, Nat.sub_add_cancel hk1]
                exact_mod_cast hnat
              rw [hpk_eq, ← mul_assoc, mul_zsmul, natCast_zsmul]
            have hpyA : p.1 • y ∈ A := (QuotientAddGroup.eq_zero_iff _).mp (by
              rw [QuotientAddGroup.mk_nsmul]; exact hq)
            rw [hdiff]; exact A.zsmul_mem hpyA _
          have hyp_pA : p.1 • y_p ∈ A := (QuotientAddGroup.eq_zero_iff _).mp (by
            rw [QuotientAddGroup.mk_nsmul, ← hy_mk_eq]; exact hq)
          let yp_P : P := ⟨y_p, hyp_mem⟩; let m₀ : M := QuotientAddGroup.mk yp_P
          have hm₀ : p.1 • m₀ ∈ K := ⟨p.1 • yp_P, hyp_pA, by
            change QuotientAddGroup.mk (p.1 • yp_P) = p.1 • QuotientAddGroup.mk yp_P
            rw [QuotientAddGroup.mk_nsmul]⟩
          refine ⟨⟨m₀, hm₀⟩, Subtype.ext ?_⟩
          change (QuotientAddGroup.mk (Quotient.out m₀).1 : Y ⧸ A) = QuotientAddGroup.mk y
          rw [hy_mk_eq, QuotientAddGroup.eq]
          obtain ⟨⟨b, hb⟩, _, hbd⟩ := (QuotientAddGroup.eq).mp (Quotient.out_eq m₀).symm
          have hmemA : -(y_p) + (Quotient.out m₀).1 ∈ A := by
            have : -(y_p) + (Quotient.out m₀).1 = (-yp_P + Quotient.out m₀).1 := rfl
            rw [this, ← hbd]; exact hb
          have hneg : -(Quotient.out m₀).1 + y_p = -(-(y_p) + (Quotient.out m₀).1) := by abel
          rw [hneg]; exact A.neg_mem hmemA
      exact Finite.of_surjective liftMap hsurj
    exact Finite.of_equiv (AddCommGroup.pSocle (Y ⧸ A) p.1)
      { toFun := fun x ↦ ⟨eH.symm x.1, by
          rw [AddCommGroup.mem_pSocle_iff, ← map_nsmul,
            AddCommGroup.mem_pSocle_iff.mp x.2, map_zero]⟩
        invFun := fun x ↦ ⟨eH x.1, by
          rw [AddCommGroup.mem_pSocle_iff, ← map_nsmul,
            AddCommGroup.mem_pSocle_iff.mp x.2, map_zero]⟩
        left_inv := fun x ↦ Subtype.ext (eH.apply_symm_apply x.1)
        right_inv := fun x ↦ Subtype.ext (eH.symm_apply_apply x.1) }

end DualCharacterization

end Papers.arxiv_2304_00417
