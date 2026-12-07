module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charlotte Deconinck, Karel Dekimpe,
   "Nielsen numbers of affine n-valued maps on nilmanifolds", arXiv:2304.04438,
   https://arxiv.org/abs/2304.04438. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.NilfactorGowers.Nilmanifold
public import PaperLib.GroupTheory.Nilpotent.AbelsFormula
public import PaperLib.GroupTheory.Nilpotent.LocallyNilpotent
public import PaperLib.GroupTheory.Nilpotent.MalcevBasis

import PaperLib.GroupTheory.Nilpotent.ResidualFiniteness
import Mathlib.Algebra.MvPolynomial.Monad
import TauCeti.GroupTheory.FiniteAbelian.TorsionFree

/-!
# Isolator Lower Central Series and Theorem 3.1 (Discrete Mal'cev Bases)

Formalizes the group-theoretic portion of Section 3 (`main.tex`, lines 234–313: isolator lower
central series, isolator-compatible Mal'cev bases, and Theorem 3.1 on block-polynomial
multiplication and powering) of Charlotte Deconinck and Karel Dekimpe, *Nielsen numbers of affine
$n$-valued maps on nilmanifolds* (`arXiv:2304.04438v1`), proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2304_04438

open Subgroup ENNReal
open scoped commutatorElement Matrix

/-! ### 1. Lower Central Isolator Series `N_i = \sqrt[N]{\gamma_i(N)}` -/

/-- The `i`-th isolator subgroup $N_i = \sqrt[N]{\gamma_i(N)}$ (`arXiv:2304.04438v1`, Section 3). -/
@[expose] def lcsIsolator (N : Type*) [Group N] (i : ℕ) : Subgroup N :=
  (Group.lowerCentralFiltration N i).isolator

section IsolatorSeries
variable {N : Type*} [Group N]

theorem lowerCentralFiltration_le_lcsIsolator (i : ℕ) :
    Group.lowerCentralFiltration N i ≤ lcsIsolator N i :=
  (Group.lowerCentralFiltration N i).le_isolator

@[simp] theorem lcsIsolator_zero : lcsIsolator N 0 = ⊤ := by simp [lcsIsolator]
@[simp] theorem lcsIsolator_one : lcsIsolator N 1 = ⊤ := by simp [lcsIsolator]

theorem antitone_lcsIsolator : Antitone (lcsIsolator N) :=
  fun _ _ hij ↦ Subgroup.isolator_mono (Group.antitone_lowerCentralFiltration hij)

private lemma map_lowerCentralFiltration_le {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (ψ : G₁ →* G₂) : ∀ i : ℕ,
    (Group.lowerCentralFiltration G₁ i).map ψ ≤ Group.lowerCentralFiltration G₂ i
  | 0 => by simp
  | i + 1 => by
    rw [Group.lowerCentralFiltration_succ, Group.lowerCentralFiltration_succ,
      Subgroup.map_lowerCentralSeries]
    exact Subgroup.lowerCentralSeries_mono i le_top

variable [Group.IsNilpotent N]

@[simp] theorem mem_lcsIsolator_iff {i : ℕ} {x : N} :
    x ∈ lcsIsolator N i ↔ ∃ m : ℕ, 0 < m ∧ x ^ m ∈ Group.lowerCentralFiltration N i :=
  Subgroup.mem_isolator_iff_exists_pow_mem

instance instNormalLcsIsolator (i : ℕ) : (lcsIsolator N i).Normal := by
  rw [lcsIsolator]; infer_instance

theorem map_lcsIsolator_le (ψ : N →* N) (i : ℕ) : (lcsIsolator N i).map ψ ≤ lcsIsolator N i := by
  rintro _ ⟨x, hx, rfl⟩; obtain ⟨m, hm, hxm⟩ := mem_lcsIsolator_iff.mp hx
  exact mem_lcsIsolator_iff.mpr
    ⟨m, hm, map_pow ψ x m ▸ map_lowerCentralFiltration_le ψ i (Subgroup.mem_map_of_mem ψ hxm)⟩

instance instCharacteristicLcsIsolator (i : ℕ) : (lcsIsolator N i).Characteristic :=
  Subgroup.characteristic_iff_map_le.mpr fun ϕ ↦ map_lcsIsolator_le ϕ.toMonoidHom i

instance instIsMulTorsionFreeQuotientLcsIsolator (i : ℕ) :
    IsMulTorsionFree (N ⧸ lcsIsolator N i) :=
  QuotientGroup.isMulTorsionFree_iff_powSaturated.mpr
    (Group.lowerCentralFiltration N i).powSaturated_isolator

/-- **Central filtration commutator law**:
`⁅lcsIsolator N i, lcsIsolator N j⁆ ≤ lcsIsolator N (i + j)`. -/
theorem commutator_lcsIsolator_le (i j : ℕ) :
    ⁅lcsIsolator N i, lcsIsolator N j⁆ ≤ lcsIsolator N (i + j) := by
  let π := QuotientGroup.mk' (lcsIsolator N (i + j))
  have hcp : ∀ {u y : N} {b : ℕ}, 0 < b → ⁅u, y ^ b⁆ ∈ lcsIsolator N (i + j) →
      ⁅u, y⁆ ∈ lcsIsolator N (i + j) := fun {u y b} hb hc ↦ by
    have hcm : Commute (π u) ((π y) ^ b) := commutatorElement_eq_one_iff_commute.mp <| by
      rw [← map_pow, ← map_commutatorElement]; exact (QuotientGroup.eq_one_iff _).mpr hc
    have hc' : Commute (π u) (π y) := mul_inv_eq_iff_eq_mul.mp
      (Group.pow_injective_of_isLocallyNilpotent_of_isMulTorsionFree hb (show
        (π u * π y * (π u)⁻¹) ^ b = (π y) ^ b by rw [conj_pow, hcm.eq, mul_inv_cancel_right]))
    exact (QuotientGroup.eq_one_iff _).mp
      ((map_commutatorElement π u y).trans (commutatorElement_eq_one_iff_commute.mpr hc'))
  rw [Subgroup.commutator_le]; intro x hx y hy
  obtain ⟨a, ha, hxa⟩ := mem_lcsIsolator_iff.mp hx; obtain ⟨b, hb, hyb⟩ := mem_lcsIsolator_iff.mp hy
  have h1 : ⁅x ^ a, y⁆ ∈ lcsIsolator N (i + j) := hcp hb <| lowerCentralFiltration_le_lcsIsolator
    (i + j) (Group.commutator_lowerCentralFiltration_le i j
      (Subgroup.commutator_mem_commutator hxa hyb))
  rw [← commutatorElement_inv]
  exact inv_mem (hcp ha (by rwa [← commutatorElement_inv, inv_mem_iff]))

theorem commutator_top_lcsIsolator_le (i : ℕ) :
    ⁅(⊤ : Subgroup N), lcsIsolator N i⁆ ≤ lcsIsolator N (i + 1) := by
  simpa [Nat.add_comm 1 i] using commutator_lcsIsolator_le 1 i

theorem lcsIsolator_eq_bot_of_nilpotencyClass_le [IsMulTorsionFree N] {c : ℕ}
    (hc : Group.nilpotencyClass N ≤ c) : lcsIsolator N (c + 1) = ⊥ := by
  rw [lcsIsolator, Group.lowerCentralFiltration_succ,
    Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr hc,
    ← Group.periodicTorsion_eq_bot_isolator N]
  exact Group.periodicTorsion_eq_bot_iff_isMulTorsionFree.mpr inferInstance

theorem lcsIsolator_le_center_of_nilpotencyClass_le [IsMulTorsionFree N] {c : ℕ}
    (hc : Group.nilpotencyClass N ≤ c) : lcsIsolator N c ≤ Subgroup.center N := by
  rcases c with _ | c
  · have hbot : (⊤ : Subgroup N) = ⊥ := by
      simpa using Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr hc
    exact fun x _ ↦ Subgroup.mem_center_iff.mpr fun _ ↦ by
      simp [Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_top x)]
  · exact fun x hx ↦ Subgroup.mem_center_iff.mpr fun g ↦ (commutatorElement_eq_one_iff_commute.mp <|
      Subgroup.mem_bot.mp <| lcsIsolator_eq_bot_of_nilpotencyClass_le hc ▸
        commutator_top_lcsIsolator_le (c + 1)
          (Subgroup.commutator_mem_commutator (mem_top g) hx)).eq
end IsolatorSeries

/-! ### 2. Factor Groups and Ranks -/

/-- The `i`-th isolator factor group $N_i / N_{i+1}$ (`arXiv:2304.04438v1`, Section 3, p. 4). -/
abbrev lcsFactor (N : Type*) [Group N] (i : ℕ) : Type _ :=
  ↥(lcsIsolator N i) ⧸ (lcsIsolator N (i + 1)).subgroupOf (lcsIsolator N i)

/-- The rank $k_i = h(N_i / N_{i+1})$ of the `i`-th isolator factor (`arXiv:2304.04438v1`, p. 4). -/
noncomputable def lcsRank (N : Type*) [Group N] [Group.IsNilpotent N] (i : ℕ) : ℕ :=
  Group.hirschLength (lcsFactor N i)

section Factors
variable {N : Type*} [Group N] [Group.IsNilpotent N]

instance instIsMulTorsionFreeLcsFactor (i : ℕ) : IsMulTorsionFree (lcsFactor N i) := by
  refine QuotientGroup.isMulTorsionFree_iff_powSaturated.mpr
    (Submonoid.powSaturated_iff_npow.mpr fun m x hxm ↦ ?_)
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Or.inl rfl
  · obtain ⟨r, hr, hxmr⟩ := mem_lcsIsolator_iff.mp (hxm : x.1 ^ m ∈ lcsIsolator N (i + 1))
    exact Or.inr (mem_lcsIsolator_iff.mpr ⟨m * r, Nat.mul_pos hm hr, pow_mul x.1 m r ▸ hxmr⟩)

instance instIsMulCommutativeLcsFactor (i : ℕ) [NeZero i] : IsMulCommutative (lcsFactor N i) := by
  have hi : 1 ≤ i := Nat.pos_of_ne_zero (NeZero.ne i); refine ⟨⟨fun q₁ q₂ ↦ ?_⟩⟩
  obtain ⟨x₁, rfl⟩ := QuotientGroup.mk'_surjective _ q₁
  obtain ⟨x₂, rfl⟩ := QuotientGroup.mk'_surjective _ q₂
  have h1 : QuotientGroup.mk'
      ((lcsIsolator N (i + 1)).subgroupOf (lcsIsolator N i)) ⁅x₁, x₂⁆ = 1 :=
    (QuotientGroup.eq_one_iff _).mpr <| antitone_lcsIsolator (by omega : i + 1 ≤ i + i)
      (commutator_lcsIsolator_le i i (Subgroup.commutator_mem_commutator x₁.2 x₂.2))
  rwa [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at h1

/-- Commutative group structure on the $i$-th isolator factor $N_i / N_{i+1}$ for $i \ge 1$. -/
@[expose, instance_reducible]
def lcsFactorCommGroup {i : ℕ} (hi : 1 ≤ i) : CommGroup (lcsFactor N i) :=
  have : NeZero i := ⟨by omega⟩
  { (inferInstance : Group (lcsFactor N i)) with mul_comm := fun a b ↦ mul_comm' a b }

theorem fg_subgroup_of_fg [Group.FG N] (K : Subgroup N) : Group.FG K :=
  have : Group.IsPolycyclic N := Group.IsPolycyclic.of_fg_isNilpotent
  (Group.fg_iff_subgroup_fg K).mpr (Subgroup.wellFoundedGT_iff_forall_fg.mp inferInstance K)

/-- Finiteness of $[N_i : \gamma_i(N)] < \infty$ (`arXiv:2304.04438v1`, Section 3, p. 4). -/
instance instFiniteIndexLowerCentralFiltrationSubgroupOf [Group.FG N] (i : ℕ) :
    ((Group.lowerCentralFiltration N i).subgroupOf (lcsIsolator N i)).FiniteIndex := by
  obtain ⟨S, hS_gen, hS_fin⟩ := Group.fg_iff.mp (fg_subgroup_of_fg (lcsIsolator N i))
  exact Subgroup.finiteIndex_of_closure_eq_top_of_pow_mem hS_fin hS_gen fun s _ ↦
    mem_lcsIsolator_iff.mp s.2

instance instFGLcsFactor [Group.FG N] (i : ℕ) : Group.FG (lcsFactor N i) :=
  have : Group.FG ↥(lcsIsolator N i) := fg_subgroup_of_fg (lcsIsolator N i)
  Group.fg_of_surjective (QuotientGroup.mk'_surjective _)

/-- For `1 ≤ i`, `lcsFactor N i` is isomorphic to `Multiplicative (Fin (lcsRank N i) → ℤ)`. -/
theorem nonempty_mulEquiv_lcsFactor [Group.FG N] {i : ℕ} (hi : 1 ≤ i) :
    Nonempty (lcsFactor N i ≃* Multiplicative (Fin (lcsRank N i) → ℤ)) := by
  let _ : CommGroup (lcsFactor N i) := lcsFactorCommGroup hi
  have : IsMulTorsionFree (lcsFactor N i) := instIsMulTorsionFreeLcsFactor i
  obtain ⟨S, hS_gen, hS_fin⟩ := Group.fg_iff.mp (inferInstance : Group.FG (lcsFactor N i))
  obtain ⟨k, _, ⟨e⟩⟩ := CommGroup.equiv_multiplicative_fin_int_of_isMulTorsionFree
    (A := lcsFactor N i) (s := hS_fin.toFinset) (by rw [Set.Finite.coe_toFinset]; exact hS_gen)
  let ePi : Multiplicative (Fin k → ℤ) ≃* (Fin k → Multiplicative ℤ) :=
    { toFun := fun x j ↦ Multiplicative.ofAdd (x.toAdd j)
      invFun := fun f ↦ Multiplicative.ofAdd fun j ↦ (f j).toAdd
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl }
  have hk : lcsRank N i = k := by
    rw [lcsRank, (e.trans ePi).hirschLength_eq, Group.hirschLength_pi_fin_multiplicative_int]
  subst hk; exact ⟨e⟩

/-- Cumulative block offset `∑_{t < s} k_t` in `Fin ((∑ t, k t) + 1)`. -/
def blockOffset {c : ℕ} (k : Fin c → ℕ) (s : Fin (c + 1)) : Fin ((∑ t : Fin c, k t) + 1) :=
  ⟨∑ t ∈ Finset.univ.filter (fun t : Fin c ↦ t.val < s.val), k t,
    Nat.lt_succ_of_le (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _)⟩

@[simp] theorem blockOffset_zero {c : ℕ} (k : Fin c → ℕ) : blockOffset k 0 = 0 := by
  ext; simp [blockOffset]
@[simp] theorem blockOffset_last {c : ℕ} (k : Fin c → ℕ) :
    blockOffset k (Fin.last c) = Fin.last (∑ t : Fin c, k t) := by ext; simp [blockOffset]

private lemma blockOffset_succ_val {c : ℕ} (k : Fin c → ℕ) (s : Fin c) :
    (blockOffset k s.succ).val = (blockOffset k s.castSucc).val + k s := by
  have hfilt : Finset.univ.filter (fun t : Fin c ↦ t.val < s.succ.val) =
      insert s (Finset.univ.filter (fun t : Fin c ↦ t.val < s.val)) := by
    ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.val_succ, Fin.ext_iff]; omega
  simp only [blockOffset, Fin.val_castSucc]; rw [hfilt, Finset.sum_insert (by simp), add_comm]

private lemma blockOffset_monotone {c : ℕ} (k : Fin c → ℕ) : Monotone (blockOffset k) :=
  fun _ _ hab ↦ Fin.mk_le_mk.mpr <| Finset.sum_le_sum_of_subset fun _ ht ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.mp ht).2 hab⟩

/-- Equivalence `(Σ s : Fin c, Fin (k s)) ≃ Fin (∑ t : Fin c, k t)`. -/
noncomputable def blockSigmaEquiv {c : ℕ} (k : Fin c → ℕ) :
    (Σ s : Fin c, Fin (k s)) ≃ Fin (∑ t : Fin c, k t) :=
  let toF : (Σ s : Fin c, Fin (k s)) → Fin (∑ t : Fin c, k t) := fun p ↦
    ⟨(blockOffset k p.1.castSucc).val + p.2.val, by
      have := blockOffset_succ_val k p.1; have := (blockOffset k p.1.succ).isLt; omega⟩
  Equiv.ofBijective toF ((Fintype.bijective_iff_injective_and_card toF).mpr
    ⟨fun ⟨s₁, j₁⟩ ⟨s₂, j₂⟩ h ↦ by
      have hv := congrArg Fin.val h
      obtain rfl : s₁ = s₂ := by
        rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
        · have := blockOffset_monotone k (Fin.succ_le_castSucc_iff.mpr hlt)
          have := blockOffset_succ_val k s₁; dsimp [toF] at hv; omega
        · rfl
        · have := blockOffset_monotone k (Fin.succ_le_castSucc_iff.mpr hgt)
          have := blockOffset_succ_val k s₂; dsimp [toF] at hv; omega
      exact congrArg (Sigma.mk s₁) (Fin.ext (by dsimp [toF] at hv; omega)),
      by simp [Fintype.card_sigma]⟩)

@[simp] theorem blockSigmaEquiv_val {c : ℕ} (k : Fin c → ℕ) (s : Fin c) (j : Fin (k s)) :
    (blockSigmaEquiv k ⟨s, j⟩).val = (blockOffset k s.castSucc).val + j.val := by
  rfl

/-- Flattens block coordinates `z : ∀ s : Fin c, Fin (k s) → ℤ` to `Fin (∑ t, k t) → ℤ`. -/
noncomputable def flattenBlockCoords {c : ℕ} {k : Fin c → ℕ}
    (z : ∀ s : Fin c, Fin (k s) → ℤ) : Fin (∑ t : Fin c, k t) → ℤ :=
  fun idx ↦ z ((blockSigmaEquiv k).symm idx).1 ((blockSigmaEquiv k).symm idx).2

@[simp] theorem flattenBlockCoords_apply {c : ℕ} {k : Fin c → ℕ}
    (z : ∀ s : Fin c, Fin (k s) → ℤ) (s : Fin c) (j : Fin (k s)) :
    flattenBlockCoords z (blockSigmaEquiv k ⟨s, j⟩) = z s j := by
  unfold flattenBlockCoords; rw [(blockSigmaEquiv k).symm_apply_apply]

/-- A tuple `a : Fin (∑ t : Fin c, k t) → G` is **compatible with the isolators of the lower
central series** (`arXiv:2304.04438v1`, Section 3, p. 4). -/
@[expose] def IsIsolatorCompatibleBasis {G : Type*} [Group G] {c : ℕ} (k : Fin c → ℕ)
    (a : Fin (∑ t : Fin c, k t) → G) : Prop :=
  Group.IsMalcevBasis a ∧
    ∀ s : Fin (c + 1), lcsIsolator G (s.val + 1) = Group.malcevSubgroup a (blockOffset k s)

/-- **Theorem 3.1 (1)** (`arXiv:2304.04438v1`, p. 5):
$N_i = \mathrm{grp}\{a_{i,1}, \dots, a_{c,k_c}\}$. -/
theorem IsIsolatorCompatibleBasis.lcsIsolator_eq_malcevSubgroup {G : Type*} [Group G] {c : ℕ}
    {k : Fin c → ℕ} {a : Fin (∑ t : Fin c, k t) → G} (hcompat : IsIsolatorCompatibleBasis k a)
    (s : Fin (c + 1)) :
    lcsIsolator G (s.val + 1) = Group.malcevSubgroup a (blockOffset k s) := hcompat.2 s

end Factors

section Theorem31
variable {N : Type*} [Group N] [Group.IsNilpotent N]

private def cutLo {m : ℕ} (cut : ℕ) (x : Fin m → ℤ) : Fin m → ℤ :=
  fun i ↦ if i.val < cut then x i else 0
private def cutHi {m : ℕ} (cut : ℕ) (x : Fin m → ℤ) : Fin m → ℤ :=
  fun i ↦ if cut ≤ i.val then x i else 0

private lemma malcevProd_cut_split {G : Type*} [Group G] :
    ∀ {m : ℕ} (b : Fin m → G) (u : Fin m → ℤ) (cut : ℕ),
      Group.malcevProd b u = Group.malcevProd b (cutLo cut u) * Group.malcevProd b (cutHi cut u)
  | 0, _, _, _ => by simp
  | _ + 1, b, u, 0 => by
    rw [show cutLo 0 u = 0 from funext fun _ ↦ by simp [cutLo],
      show cutHi 0 u = u from funext fun _ ↦ by simp [cutHi], Group.malcevProd_zero_right, one_mul]
  | _ + 1, b, u, cut + 1 => by
    rw [← Fin.cons_self_tail b, ← Fin.cons_self_tail u]
    have hlo : cutLo (cut + 1) (Fin.cons (u 0) (Fin.tail u)) =
        Fin.cons (u 0) (cutLo cut (Fin.tail u)) := by
      ext i; induction i using Fin.cases <;> simp [cutLo]
    have hhi : cutHi (cut + 1) (Fin.cons (u 0) (Fin.tail u)) =
        Fin.cons 0 (cutHi cut (Fin.tail u)) := by
      ext i; induction i using Fin.cases <;> simp [cutHi]
    rw [hlo, hhi, Group.malcevProd_cons, Group.malcevProd_cons, Group.malcevProd_cons,
      zpow_zero, one_mul, malcevProd_cut_split (Fin.tail b) (Fin.tail u) cut, mul_assoc]

private lemma malcevProd_cutHi_mem {G : Type*} [Group G] {m : ℕ} (a : Fin m → G)
    (cut : Fin (m + 1)) (u : Fin m → ℤ) :
    Group.malcevProd a (cutHi cut.val u) ∈ Group.malcevSubgroup a cut := by
  rw [Group.malcevProd_def]; refine Subgroup.list_prod_mem _ fun z hz ↦ ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
  by_cases h : cut.val ≤ i.val <;> simp [cutHi, h, zpow_mem, Group.a_mem_malcevSubgroup]

private lemma coords_cutLo_mul_of_mem {G : Type*} [Group G] {m : ℕ} {a : Fin m → G}
    (ha : Group.IsMalcevBasis a) (cut : Fin (m + 1)) (x : Fin m → ℤ) {r : G}
    (hr : r ∈ Group.malcevSubgroup a cut) : ∀ idx : Fin m, idx.val < cut.val →
    ha.coords (Group.malcevProd a (cutLo cut.val x) * r) idx = x idx := fun idx hlt ↦ by
  let y : Fin m → ℤ := fun i ↦ if i.val < cut.val then x i else ha.coords r i
  have hr0 := (ha.mem_malcevSubgroup_iff_forall_lt_coords_eq_zero _ r).mp hr
  have hy : Group.malcevProd a (cutLo cut.val x) * r = Group.malcevProd a y := by
    rw [malcevProd_cut_split a y cut.val]; congr 1
    · congr 1; ext i; by_cases h : i.val < cut.val <;> simp [cutLo, y, h]
    · conv_lhs => rw [← ha.malcevProd_coords r]
      congr 1; ext i; by_cases h : cut.val ≤ i.val <;>
        simp [cutHi, y, h, fun h' ↦ hr0 i (Nat.lt_of_not_le h')]
  rw [hy, ha.coords_malcevProd]; simp [y, hlt]

private lemma blockSigmaEquiv_bounds {c : ℕ} (k : Fin c → ℕ) (s : Fin c) (j : Fin (k s)) :
    (blockOffset k s.castSucc).val ≤ (blockSigmaEquiv k ⟨s, j⟩).val ∧
      (blockSigmaEquiv k ⟨s, j⟩).val < (blockOffset k s.succ).val := by
  have := blockOffset_succ_val k s; have := j.isLt; rw [blockSigmaEquiv_val]; omega

private lemma block_idx_eq_sigma {c : ℕ} {k : Fin c → ℕ} {s : Fin c}
    {idx : Fin (∑ t : Fin c, k t)} (hlo : (blockOffset k s.castSucc).val ≤ idx.val)
    (hhi : idx.val < (blockOffset k s.succ).val) :
    idx = blockSigmaEquiv k ⟨s, ⟨idx.val - (blockOffset k s.castSucc).val, by
      have := blockOffset_succ_val k s; omega⟩⟩ := Fin.ext (by simp; omega)

private def midBlock {c : ℕ} (k : Fin c → ℕ) (s : Fin c) (u : Fin (∑ t : Fin c, k t) → ℤ) :
    Fin (∑ t : Fin c, k t) → ℤ :=
  fun i ↦ if (blockOffset k s.castSucc).val ≤ i.val ∧ i.val < (blockOffset k s.succ).val
    then u i else 0

/-- **Existence of an isolator-compatible Mal'cev basis** (`arXiv:2304.04438v1`, Section 3). -/
theorem exists_isIsolatorCompatibleBasis [Group.FG N] [IsMulTorsionFree N] (c : ℕ)
    (hc : Group.nilpotencyClass N ≤ c) :
    let k : Fin c → ℕ := fun s ↦ lcsRank N (s.val + 1)
    ∃ a : Fin (∑ t : Fin c, k t) → N, IsIsolatorCompatibleBasis k a := by
  dsimp only; let k : Fin c → ℕ := fun s ↦ lcsRank N (s.val + 1); let m := ∑ t : Fin c, k t
  let e (s : Fin c) : lcsFactor N (s.val + 1) ≃* Multiplicative (Fin (k s) → ℤ) :=
    Classical.choice (nonempty_mulEquiv_lcsFactor (Nat.succ_pos s.val))
  choose b hb_mk using fun (s : Fin c) (j : Fin (k s)) ↦ QuotientGroup.mk'_surjective
    ((lcsIsolator N (s.val + 2)).subgroupOf (lcsIsolator N (s.val + 1)))
    ((e s).symm (Multiplicative.ofAdd (Pi.single j 1)))
  let a : Fin m → N :=
    fun idx ↦ (b ((blockSigmaEquiv k).symm idx).1 ((blockSigmaEquiv k).symm idx).2).1
  have ha_app : ∀ s j, a (blockSigmaEquiv k ⟨s, j⟩) = (b s j).1 :=
    fun s j ↦ by dsimp [a]; rw [(blockSigmaEquiv k).symm_apply_apply]
  have hsub_le : ∀ s : Fin (c + 1),
      Group.malcevSubgroup a (blockOffset k s) ≤ lcsIsolator N (s.val + 1) := fun s ↦ by
    rw [Group.malcevSubgroup_def, Subgroup.closure_le]; rintro _ ⟨idx, hle, rfl⟩
    let p := (blockSigmaEquiv k).symm idx; have hp := (blockSigmaEquiv k).apply_symm_apply idx
    have hs_le : s.val ≤ p.1.val := by
      by_contra hlt
      have h1 : p.1.succ ≤ s := Fin.mk_le_mk.mpr (Nat.succ_le_of_lt (not_le.mp hlt))
      have hmon : (blockOffset k p.1.succ).val ≤ (blockOffset k s).val := blockOffset_monotone k h1
      have hsucc := blockOffset_succ_val k p.1; have := p.2.isLt
      have : idx.val = (blockOffset k p.1.castSucc).val + p.2.val := by rw [← hp]; rfl
      omega
    rw [← hp, ha_app]; exact antitone_lcsIsolator (Nat.add_le_add_right hs_le 1) (b p.1 p.2).2
  have hblk_prod : ∀ (s : Fin c) (x : Fin m → ℤ),
      (∀ idx : Fin m, idx.val < (blockOffset k s.castSucc).val → x idx = 0) →
      (∀ idx : Fin m, (blockOffset k s.succ).val ≤ idx.val → x idx = 0) →
      ∃ hmem : Group.malcevProd a x ∈ lcsIsolator N (s.val + 1), e s (QuotientGroup.mk'
          ((lcsIsolator N (s.val + 2)).subgroupOf (lcsIsolator N (s.val + 1)))
          ⟨Group.malcevProd a x, hmem⟩) =
        Multiplicative.ofAdd (fun j : Fin (k s) ↦ x (blockSigmaEquiv k ⟨s, j⟩)) := by
    intro s x hx_lo hx_hi
    have hmem := hsub_le s.castSucc ((show cutHi (blockOffset k s.castSucc).val x = x from
      funext fun i ↦ by by_cases h : (blockOffset k s.castSucc).val ≤ i.val <;>
        simp [cutHi, h, fun h' ↦ hx_lo i (Nat.lt_of_not_le h')]) ▸
      malcevProd_cutHi_mem a (blockOffset k s.castSucc) x)
    let π := QuotientGroup.mk' ((lcsIsolator N (s.val + 2)).subgroupOf (lcsIsolator N (s.val + 1)))
    let ψ : ↥(lcsIsolator N (s.val + 1)) →* Multiplicative (Fin (k s) → ℤ) :=
      (e s).toMonoidHom.comp π
    have hfm : ∀ i : Fin m, a i ^ x i ∈ lcsIsolator N (s.val + 1) := fun i ↦ by
      by_cases h1 : (blockOffset k s.castSucc).val ≤ i.val
      · exact zpow_mem (hsub_le s.castSucc (Group.a_mem_malcevSubgroup a h1)) _
      · simp [hx_lo i (Nat.lt_of_not_le h1)]
    have hpeq : (⟨Group.malcevProd a x, hmem⟩ : ↥(lcsIsolator N (s.val + 1))) =
        (List.ofFn fun i : Fin m ↦ (⟨a i ^ x i, hfm i⟩ : ↥(lcsIsolator N (s.val + 1)))).prod :=
      Subtype.ext (by
        change Group.malcevProd a x = (lcsIsolator N (s.val + 1)).subtype _
        rw [map_list_prod, List.map_ofFn]; exact Group.malcevProd_def a x)
    refine ⟨hmem, ?_⟩; change ψ ⟨Group.malcevProd a x, hmem⟩ = _
    rw [hpeq, map_list_prod, List.map_ofFn, Fin.prod_ofFn]
    apply Multiplicative.toAdd.injective; rw [toAdd_prod]; ext l
    simp only [Finset.sum_apply, toAdd_ofAdd, Function.comp_apply]
    have hterm : ∀ i : Fin m, Multiplicative.toAdd (ψ ⟨a i ^ x i, hfm i⟩) l =
        if i = blockSigmaEquiv k ⟨s, l⟩ then x i else 0 := fun i ↦ by
      by_cases hbd : (blockOffset k s.castSucc).val ≤ i.val ∧ i.val < (blockOffset k s.succ).val
      · obtain ⟨j, hj⟩ : ∃ j : Fin (k s), i = blockSigmaEquiv k ⟨s, j⟩ :=
          ⟨⟨i.val - (blockOffset k s.castSucc).val, by
            have := blockOffset_succ_val k s; omega⟩, block_idx_eq_sigma hbd.1 hbd.2⟩
        subst hj
        have hsub : (⟨a (blockSigmaEquiv k ⟨s, j⟩) ^ x (blockSigmaEquiv k ⟨s, j⟩), hfm _⟩ :
            ↥(lcsIsolator N (s.val + 1))) = b s j ^ x (blockSigmaEquiv k ⟨s, j⟩) :=
          Subtype.ext (by
            change a (blockSigmaEquiv k ⟨s, j⟩) ^ x (blockSigmaEquiv k ⟨s, j⟩) =
              (b s j : N) ^ x (blockSigmaEquiv k ⟨s, j⟩)
            rw [ha_app])
        have hψ : ψ (⟨a (blockSigmaEquiv k ⟨s, j⟩) ^ x (blockSigmaEquiv k ⟨s, j⟩), hfm _⟩ :
            ↥(lcsIsolator N (s.val + 1))) =
            Multiplicative.ofAdd (Pi.single j (1 : ℤ)) ^ x (blockSigmaEquiv k ⟨s, j⟩) := by
          rw [hsub]; change (e s) (π (b s j ^ x (blockSigmaEquiv k ⟨s, j⟩))) = _
          rw [map_zpow, map_zpow, hb_mk, (e s).apply_symm_apply]
        rw [hψ, ← ofAdd_zsmul, toAdd_ofAdd, Pi.smul_apply, smul_eq_mul]
        by_cases hjl : j = l
        · subst hjl; simp
        · rw [Pi.single_eq_of_ne (Ne.symm hjl), mul_zero, ite_eq_right fun h ↦ hjl
            (eq_of_heq (Sigma.ext_iff.mp ((blockSigmaEquiv k).injective h)).2)]
      · have hxi : x i = 0 := by
          by_cases h1 : (blockOffset k s.castSucc).val ≤ i.val
          · exact hx_hi i (Nat.not_lt.mp fun h2 ↦ hbd ⟨h1, h2⟩)
          · exact hx_lo i (Nat.lt_of_not_le h1)
        rw [show (⟨a i ^ x i, hfm i⟩ : ↥(lcsIsolator N (s.val + 1))) = 1 from
          Subtype.ext (by simp [hxi]), map_one, toAdd_one, Pi.zero_apply, hxi, ite_self]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ]; rfl
  have htail : ∀ d : ℕ, ∀ s : Fin (c + 1), c - s.val = d →
      (∀ g ∈ lcsIsolator N (s.val + 1), ∃ x : Fin m → ℤ,
        (∀ idx : Fin m, idx.val < (blockOffset k s).val → x idx = 0) ∧ Group.malcevProd a x = g) ∧
      (∀ x y : Fin m → ℤ,
        (∀ idx : Fin m, idx.val < (blockOffset k s).val → x idx = 0) →
        (∀ idx : Fin m, idx.val < (blockOffset k s).val → y idx = 0) →
        Group.malcevProd a x = Group.malcevProd a y → x = y) := by
    intro d; induction d with
    | zero =>
      intro s hs; obtain rfl : s = Fin.last c := Fin.ext (by have := s.isLt; dsimp; omega)
      simp only [Fin.val_last, lcsIsolator_eq_bot_of_nilpotencyClass_le hc, blockOffset_last]
      exact ⟨fun g hg ↦ ⟨0, fun _ _ ↦ rfl, by simp [Subgroup.mem_bot.mp hg]⟩,
        fun x y hx hy _ ↦ funext fun idx ↦ (hx idx idx.isLt).trans (hy idx idx.isLt).symm⟩
    | succ d ih =>
      intro s hs; let s₀ : Fin c := ⟨s.val, by omega⟩
      obtain ⟨hex_next, hinj_next⟩ := ih s₀.succ (by simp [s₀]; omega)
      let π := QuotientGroup.mk'
        ((lcsIsolator N (s₀.val + 2)).subgroupOf (lcsIsolator N (s₀.val + 1)))
      refine ⟨fun g hg ↦ ?_, fun x y hx0 hy0 heq ↦ ?_⟩
      · let w := Multiplicative.toAdd (e s₀ (π ⟨g, hg⟩))
        let u : Fin m → ℤ := fun idx ↦
          if h : (blockOffset k s₀.castSucc).val ≤ idx.val ∧ idx.val < (blockOffset k s₀.succ).val
          then w ⟨idx.val - (blockOffset k s₀.castSucc).val, by
            have := blockOffset_succ_val k s₀; omega⟩ else 0
        have hu_hi : ∀ idx : Fin m, (blockOffset k s₀.succ).val ≤ idx.val → u idx = 0 :=
          fun _ h ↦ dite_eq_right (by omega)
        obtain ⟨_, hu_eq⟩ := hblk_prod s₀ u (fun _ h ↦ dite_eq_right (by omega)) hu_hi
        have hu_w : (fun j : Fin (k s₀) ↦ u (blockSigmaEquiv k ⟨s₀, j⟩)) = w := by
          ext j; simp only [u, dite_eq_left (blockSigmaEquiv_bounds k s₀ j)]; congr 1; ext; simp
        obtain ⟨y, hy0, hy_prod⟩ := hex_next ((Group.malcevProd a u)⁻¹ * g)
          ((QuotientGroup.eq (s := (lcsIsolator N (s₀.val + 2)).subgroupOf _)).mp
            ((e s₀).injective (hu_eq.trans (by rw [hu_w]; rfl))))
        let x : Fin m → ℤ := fun idx ↦
          if idx.val < (blockOffset k s₀.succ).val then u idx else y idx
        refine ⟨x, fun idx h ↦ ?_, ?_⟩
        · have hlt_succ : idx.val < (blockOffset k s₀.succ).val :=
            lt_of_lt_of_le h (blockOffset_monotone k s₀.castSucc_le_succ)
          change (if idx.val < (blockOffset k s₀.succ).val then u idx else y idx) = 0
          rw [ite_eq_left hlt_succ]
          exact dite_eq_right (by have : (blockOffset k s₀.castSucc).val =
            (blockOffset k s).val := rfl; omega)
        · have hlo : cutLo (blockOffset k s₀.succ).val x = u := funext fun idx ↦ by
            by_cases h : idx.val < (blockOffset k s₀.succ).val
            · simp [cutLo, x, h]
            · simp [cutLo, x, h, (hu_hi idx (Nat.not_lt.mp h)).symm]
          have hhi : cutHi (blockOffset k s₀.succ).val x = y := funext fun idx ↦ by
            by_cases h : (blockOffset k s₀.succ).val ≤ idx.val <;>
              simp [cutHi, x, h, fun h' ↦ hy0 idx (Nat.lt_of_not_le h')]
          rw [malcevProd_cut_split a x (blockOffset k s₀.succ).val, hlo, hhi, hy_prod,
            mul_inv_cancel_left]
      · rw [malcevProd_cut_split a x (blockOffset k s₀.succ).val,
          malcevProd_cut_split a y (blockOffset k s₀.succ).val] at heq
        obtain ⟨hx_mem, hx_eq⟩ := hblk_prod s₀ (cutLo (blockOffset k s₀.succ).val x)
          (fun idx h ↦ by simp [cutLo, hx0 idx h]) (fun _ h ↦ by simp [cutLo, h])
        obtain ⟨hy_mem, hy_eq⟩ := hblk_prod s₀ (cutLo (blockOffset k s₀.succ).val y)
          (fun idx h ↦ by simp [cutLo, hy0 idx h]) (fun _ h ↦ by simp [cutLo, h])
        have hπ_eq : π ⟨_, hx_mem⟩ = π ⟨_, hy_mem⟩ := by
          have h1x := antitone_lcsIsolator (Nat.le_succ _)
            (hsub_le s₀.succ (malcevProd_cutHi_mem a (blockOffset k s₀.succ) x))
          have h1y := antitone_lcsIsolator (Nat.le_succ _)
            (hsub_le s₀.succ (malcevProd_cutHi_mem a (blockOffset k s₀.succ) y))
          have hp := congrArg π (Subtype.ext heq :
            (⟨_, hx_mem⟩ : ↥(lcsIsolator N (s₀.val + 1))) * ⟨_, h1x⟩ = ⟨_, hy_mem⟩ * ⟨_, h1y⟩)
          have hx1 : π ⟨_, h1x⟩ = 1 := (QuotientGroup.eq_one_iff _).mpr
            (hsub_le s₀.succ (malcevProd_cutHi_mem a (blockOffset k s₀.succ) x))
          have hy1 : π ⟨_, h1y⟩ = 1 := (QuotientGroup.eq_one_iff _).mpr
            (hsub_le s₀.succ (malcevProd_cutHi_mem a (blockOffset k s₀.succ) y))
          rwa [map_mul, map_mul, hx1, hy1, mul_one, mul_one] at hp
        have hw_eq := Multiplicative.ofAdd.injective
          (hx_eq.symm.trans ((congrArg (e s₀) hπ_eq).trans hy_eq))
        have hlo_eq :
            cutLo (blockOffset k s₀.succ).val x = cutLo (blockOffset k s₀.succ).val y := by
          ext idx; by_cases h1 : idx.val < (blockOffset k s₀.castSucc).val
          · simp [cutLo, hx0 idx h1, hy0 idx h1]
          · by_cases h2 : idx.val < (blockOffset k s₀.succ).val
            · simpa [cutLo, h2, ← block_idx_eq_sigma (Nat.le_of_not_lt h1) h2] using
                congrFun hw_eq ⟨idx.val - (blockOffset k s₀.castSucc).val, by
                  have := blockOffset_succ_val k s₀; omega⟩
            · simp [cutLo, h2]
        rw [hlo_eq] at heq
        have hhi_eq := hinj_next (cutHi (blockOffset k s₀.succ).val x)
          (cutHi (blockOffset k s₀.succ).val y) (fun _ h ↦ by simp [cutHi, h])
          (fun _ h ↦ by simp [cutHi, h]) (mul_left_cancel heq)
        ext idx; by_cases h : idx.val < (blockOffset k s₀.succ).val
        · simpa [cutLo, h] using congrFun hlo_eq idx
        · simpa [cutHi, Nat.not_lt.mp h] using congrFun hhi_eq idx
  have hlcs_eq : ∀ s : Fin (c + 1),
      lcsIsolator N (s.val + 1) = Group.malcevSubgroup a (blockOffset k s) := fun s ↦ by
    refine le_antisymm (fun g hg ↦ ?_) (hsub_le s)
    obtain ⟨x, hx0, rfl⟩ := (htail (c - s.val) s rfl).1 g hg
    rw [Group.malcevProd_def]; refine Subgroup.list_prod_mem _ fun z hz ↦ ?_
    obtain ⟨idx, rfl⟩ := List.mem_ofFn.mp hz
    by_cases hlt : idx.val < (blockOffset k s).val
    · simp [hx0 idx hlt]
    · exact zpow_mem (Group.a_mem_malcevSubgroup a (Nat.not_lt.mp hlt)) _
  obtain ⟨hex0, hinj0⟩ := htail c 0 (Nat.sub_zero c)
  have hstep_comm : ∀ idx : Fin m,
      ∃ s : Fin c, Group.malcevSubgroup a idx.castSucc ≤ lcsIsolator N (s.val + 1) ∧
        lcsIsolator N (s.val + 2) ≤ Group.malcevSubgroup a idx.succ := fun idx ↦ by
    let p := (blockSigmaEquiv k).symm idx; have hp := (blockSigmaEquiv k).apply_symm_apply idx
    have hhi : idx.succ.val ≤ (blockOffset k p.1.succ).val := by
      have := blockOffset_succ_val k p.1
      have : idx.val = (blockOffset k p.1.castSucc).val + p.2.val := by rw [← hp]; rfl
      dsimp; omega
    exact ⟨p.1, (Group.malcevSubgroup_antitone a (by rw [← hp]; exact Nat.le_add_right _ _)).trans
        (hlcs_eq p.1.castSucc).symm.le,
      (hlcs_eq p.1.succ).le.trans (Group.malcevSubgroup_antitone a hhi)⟩
  refine ⟨a, ⟨⟨fun x y ↦ hinj0 x y (fun _ h ↦ by simp at h) (fun _ h ↦ by simp at h),
      fun g ↦ let ⟨x, _, hx⟩ := hex0 g (by simp); ⟨x, hx⟩⟩, fun idx ↦ ?_, fun idx ↦ ?_⟩, hlcs_eq⟩
  · rcases eq_or_lt_of_le (Nat.le_of_lt_succ idx.isLt) with hlast | hlt
    · rw [show idx = Fin.last m from Fin.ext hlast, Group.malcevSubgroup_last_eq_bot]
      infer_instance
    · obtain ⟨s, h1, h2⟩ := hstep_comm ⟨idx.val, hlt⟩
      rw [show idx = (⟨idx.val, hlt⟩ : Fin m).castSucc from rfl,
        ← Subgroup.commutator_top_left_le_iff]
      exact (Subgroup.commutator_mono le_rfl h1).trans
        ((commutator_top_lcsIsolator_le (s.val + 1)).trans
          (h2.trans (Group.malcevSubgroup_succ_le a _)))
  · obtain ⟨s, h1, h2⟩ := hstep_comm idx
    exact (Subgroup.commutator_mono le_rfl h1).trans
      ((commutator_top_lcsIsolator_le (s.val + 1)).trans h2)

omit [Group.IsNilpotent N] in
private lemma midBlock_mem {c : ℕ} {k : Fin c → ℕ} {a : Fin (∑ t : Fin c, k t) → N}
    (hcompat : IsIsolatorCompatibleBasis k a) (s : Fin c) (u : Fin (∑ t : Fin c, k t) → ℤ) :
    Group.malcevProd a (midBlock k s u) ∈ lcsIsolator N (s.val + 1) :=
  (hcompat.2 s.castSucc).symm ▸ (show midBlock k s u =
    cutHi (blockOffset k s.castSucc).val (midBlock k s u) from funext fun i ↦ by
      by_cases h1 : (blockOffset k s.castSucc).val ≤ i.val <;> simp [cutHi, midBlock, h1]) ▸
    malcevProd_cutHi_mem a _ _

private lemma qN_malcevProd_split {c : ℕ} {k : Fin c → ℕ} {a : Fin (∑ t : Fin c, k t) → N}
    (hcompat : IsIsolatorCompatibleBasis k a) (s : Fin c) (u : Fin (∑ t : Fin c, k t) → ℤ) :
    QuotientGroup.mk' (lcsIsolator N (s.val + 2)) (Group.malcevProd a u) =
      QuotientGroup.mk' (lcsIsolator N (s.val + 2))
          (Group.malcevProd a (cutLo (blockOffset k s.castSucc).val u)) *
        QuotientGroup.mk' (lcsIsolator N (s.val + 2)) (Group.malcevProd a (midBlock k s u)) := by
  have hhi1 : QuotientGroup.mk' (lcsIsolator N (s.val + 2))
      (Group.malcevProd a (cutHi (blockOffset k s.succ).val u)) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr ((hcompat.2 s.succ).symm ▸ malcevProd_cutHi_mem a _ u)
  have h1 : cutLo (blockOffset k s.castSucc).val (cutLo (blockOffset k s.succ).val u) =
      cutLo (blockOffset k s.castSucc).val u := funext fun i ↦ by
    have := blockOffset_monotone k s.castSucc_le_succ
    by_cases h : i.val < (blockOffset k s.castSucc).val <;> simp [cutLo, h]; omega
  have h2 : cutHi (blockOffset k s.castSucc).val (cutLo (blockOffset k s.succ).val u) =
      midBlock k s u := funext fun i ↦ by
    by_cases h : (blockOffset k s.castSucc).val ≤ i.val <;> simp [cutHi, cutLo, midBlock, h]
  conv_lhs => rw [malcevProd_cut_split a u (blockOffset k s.succ).val, map_mul, hhi1, mul_one,
    malcevProd_cut_split a (cutLo (blockOffset k s.succ).val u) (blockOffset k s.castSucc).val,
    h1, h2, map_mul]

private lemma list_ofFn_comm_right {M : Type*} [Monoid M] :
    ∀ {n : ℕ} (f : Fin n → M) (y : M), (∀ i, Commute (f i) y) → Commute (List.ofFn f).prod y
  | 0, _, _, _ => by simp
  | _ + 1, f, y, h => by
    rw [List.ofFn_succ, List.prod_cons]
    exact (h 0).mul_left (list_ofFn_comm_right (fun i ↦ f i.succ) y fun i ↦ h i.succ)

private lemma list_ofFn_mul_of_comm {M : Type*} [Monoid M] :
    ∀ {n : ℕ} (f g : Fin n → M), (∀ i j, Commute (f i) (g j)) →
      (List.ofFn f).prod * (List.ofFn g).prod = (List.ofFn fun i ↦ f i * g i).prod
  | 0, _, _, _ => by simp
  | _ + 1, f, g, hfg => by
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons,
      List.prod_cons, mul_assoc (f 0), ← mul_assoc (List.ofFn fun i ↦ f i.succ).prod (g 0),
      (list_ofFn_comm_right (fun i ↦ f i.succ) (g 0) fun i ↦ hfg i.succ 0).eq, mul_assoc (g 0),
      list_ofFn_mul_of_comm (fun i ↦ f i.succ) (fun i ↦ g i.succ) fun i j ↦ hfg i.succ j.succ,
      ← mul_assoc]

private lemma list_ofFn_zpow_of_comm {M : Type*} [Group M] :
    ∀ {n : ℕ} (f : Fin n → M) (r : ℤ), (∀ i j, Commute (f i) (f j)) →
      (List.ofFn f).prod ^ r = (List.ofFn fun i ↦ f i ^ r).prod
  | 0, _, _, _ => by simp
  | _ + 1, f, r, hff => by
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons,
      (list_ofFn_comm_right (fun i ↦ f i.succ) (f 0) fun i ↦ hff i.succ 0).symm.mul_zpow,
      list_ofFn_zpow_of_comm (fun i ↦ f i.succ) r fun i j ↦ hff i.succ j.succ]

private lemma qN_midBlock_add_zpow {c : ℕ} {k : Fin c → ℕ} {a : Fin (∑ t : Fin c, k t) → N}
    (hcompat : IsIsolatorCompatibleBasis k a) (s : Fin c) :
    let qN := QuotientGroup.mk' (lcsIsolator N (s.val + 2))
    (∀ u v, qN (Group.malcevProd a (midBlock k s u)) * qN (Group.malcevProd a (midBlock k s v)) =
      qN (Group.malcevProd a (midBlock k s (u + v)))) ∧
    (∀ u r, qN (Group.malcevProd a (midBlock k s u)) ^ r =
      qN (Group.malcevProd a (midBlock k s (fun i ↦ r * u i)))) := by
  let qN := QuotientGroup.mk' (lcsIsolator N (s.val + 2))
  have hcomm_fn : ∀ (w₁ w₂ : Fin (∑ t : Fin c, k t) → ℤ) (i j : Fin (∑ t : Fin c, k t)),
      Commute (qN (a i ^ midBlock k s w₁ i)) (qN (a j ^ midBlock k s w₂ j)) := fun w₁ w₂ i j ↦ by
    by_cases hi : (blockOffset k s.castSucc).val ≤ i.val ∧ i.val < (blockOffset k s.succ).val
    · by_cases hj : (blockOffset k s.castSucc).val ≤ j.val ∧ j.val < (blockOffset k s.succ).val
      · have hq : qN ⁅a i, a j⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr <|
          antitone_lcsIsolator (by omega : s.val + 2 ≤ s.val + 1 + (s.val + 1))
            (commutator_lcsIsolator_le (s.val + 1) (s.val + 1) (Subgroup.commutator_mem_commutator
              ((hcompat.2 s.castSucc).symm ▸ Group.a_mem_malcevSubgroup a hi.1)
              ((hcompat.2 s.castSucc).symm ▸ Group.a_mem_malcevSubgroup a hj.1)))
        rw [map_commutatorElement, commutatorElement_eq_one_iff_commute] at hq
        rw [map_zpow, map_zpow]; exact (hq.zpow_left _).zpow_right _
      · rw [show midBlock k s w₂ j = 0 from ite_eq_right hj, zpow_zero, map_one]
        exact Commute.one_right _
    · rw [show midBlock k s w₁ i = 0 from ite_eq_right hi, zpow_zero, map_one]
      exact Commute.one_left _
  refine ⟨fun u v ↦ ?_, fun u r ↦ ?_⟩
  · simp only [Group.malcevProd_def, map_list_prod, List.map_ofFn, Function.comp_def]
    rw [list_ofFn_mul_of_comm _ _ (hcomm_fn u v)]
    refine congrArg List.prod (List.ofFn_inj.mpr (funext fun i ↦ ?_))
    rw [← map_mul, ← zpow_add]
    by_cases hi : (blockOffset k s.castSucc).val ≤ i.val ∧ i.val < (blockOffset k s.succ).val
    · rw [show midBlock k s u i = u i from ite_eq_left hi,
        show midBlock k s v i = v i from ite_eq_left hi,
        show midBlock k s (u + v) i = u i + v i from ite_eq_left hi]
    · rw [show midBlock k s u i = 0 from ite_eq_right hi,
        show midBlock k s v i = 0 from ite_eq_right hi,
        show midBlock k s (u + v) i = 0 from ite_eq_right hi, add_zero]
  · simp only [Group.malcevProd_def, map_list_prod, List.map_ofFn, Function.comp_def]
    rw [list_ofFn_zpow_of_comm _ r (hcomm_fn u u)]
    refine congrArg List.prod (List.ofFn_inj.mpr (funext fun i ↦ ?_))
    rw [← map_zpow, ← zpow_mul, mul_comm]
    by_cases hi : (blockOffset k s.castSucc).val ≤ i.val ∧ i.val < (blockOffset k s.succ).val
    · rw [show midBlock k s u i = u i from ite_eq_left hi,
        show midBlock k s (fun j ↦ r * u j) i = r * u i from ite_eq_left hi]
    · rw [show midBlock k s u i = 0 from ite_eq_right hi,
        show midBlock k s (fun j ↦ r * u j) i = 0 from ite_eq_right hi, mul_zero]

private lemma coords_block_add_prefix {c : ℕ} {k : Fin c → ℕ}
    {a : Fin (∑ t : Fin c, k t) → N} (hcompat : IsIsolatorCompatibleBasis k a) :
    let ha := hcompat.1; let m := ∑ t : Fin c, k t
    (∀ (s : Fin c) (j : Fin (k s)) (x y : Fin m → ℤ),
      ha.coords (Group.malcevProd a x * Group.malcevProd a y) (blockSigmaEquiv k ⟨s, j⟩) =
        x (blockSigmaEquiv k ⟨s, j⟩) + y (blockSigmaEquiv k ⟨s, j⟩) +
          ha.coords (Group.malcevProd a (cutLo (blockOffset k s.castSucc).val x) *
            Group.malcevProd a (cutLo (blockOffset k s.castSucc).val y))
            (blockSigmaEquiv k ⟨s, j⟩)) ∧
    (∀ (s : Fin c) (j : Fin (k s)) (z : Fin m → ℤ) (r : ℤ),
      ha.coords ((Group.malcevProd a z) ^ r) (blockSigmaEquiv k ⟨s, j⟩) =
        r * z (blockSigmaEquiv k ⟨s, j⟩) +
          ha.coords ((Group.malcevProd a (cutLo (blockOffset k s.castSucc).val z)) ^ r)
            (blockSigmaEquiv k ⟨s, j⟩)) := by
  have hlcs := hcompat.2; let ha := hcompat.1; let m := ∑ t : Fin c, k t
  let cutL (s : Fin c) (u : Fin m → ℤ) := cutLo (blockOffset k s.castSucc).val u
  let qK (s : Fin c) := QuotientGroup.mk' (lcsIsolator N (s.val + 1))
  let qN (s : Fin c) := QuotientGroup.mk' (lcsIsolator N (s.val + 2))
  have hstep : ∀ (s : Fin c) (g w : N) (d : Fin m → ℤ),
      (∀ i : Fin m, i.val < (blockOffset k s.castSucc).val → d i = 0) →
      (∀ i : Fin m, (blockOffset k s.succ).val ≤ i.val → d i = 0) →
      w⁻¹ * g ∈ lcsIsolator N (s.val + 1) →
      qN s g = qN s w * qN s (Group.malcevProd a d) →
      ∀ j : Fin (k s), ha.coords g (blockSigmaEquiv k ⟨s, j⟩) =
        d (blockSigmaEquiv k ⟨s, j⟩) + ha.coords w (blockSigmaEquiv k ⟨s, j⟩) := by
    intro s g w d hd_lo hd_hi hwg hqN j
    have htrunc : cutLo (blockOffset k s.castSucc).val (ha.coords g) =
        cutLo (blockOffset k s.castSucc).val (ha.coords w) := by
      have hg_fac : g = Group.malcevProd a (cutL s (ha.coords w)) *
          (Group.malcevProd a (cutHi (blockOffset k s.castSucc).val
            (ha.coords w)) * (w⁻¹ * g)) := by
        rw [← mul_assoc, ← malcevProd_cut_split a (ha.coords w) (blockOffset k s.castSucc).val,
          ha.malcevProd_coords, mul_inv_cancel_left]
      ext i; by_cases hi : i.val < (blockOffset k s.castSucc).val
      · simp only [cutLo, ite_eq_left hi]; rw [hg_fac]
        exact coords_cutLo_mul_of_mem ha (blockOffset k s.castSucc) (ha.coords w)
          (mul_mem (malcevProd_cutHi_mem a _ _) (hlcs s.castSucc ▸ hwg)) i hi
      · simp [cutLo, hi]
    have hd_mid : midBlock k s d = d := funext fun i ↦ by
      by_cases h1 : (blockOffset k s.castSucc).val ≤ i.val
      · by_cases h2 : i.val < (blockOffset k s.succ).val <;>
          simp [midBlock, h1, h2, fun h' ↦ hd_hi i (Nat.not_lt.mp h')]
      · simp [midBlock, h1, hd_lo i (Nat.lt_of_not_le h1)]
    have hmid_eq : qN s (Group.malcevProd a (midBlock k s (ha.coords g))) =
        qN s (Group.malcevProd a (midBlock k s (ha.coords w + d))) := by
      have h1 : qN s (Group.malcevProd a (ha.coords g)) =
          qN s (Group.malcevProd a (ha.coords w)) * qN s (Group.malcevProd a d) := by
        rw [ha.malcevProd_coords, ha.malcevProd_coords]; exact hqN
      rw [qN_malcevProd_split hcompat s (ha.coords g), qN_malcevProd_split hcompat s (ha.coords w),
        htrunc, mul_assoc, ← hd_mid, (qN_midBlock_add_zpow hcompat s).1] at h1
      exact mul_left_cancel h1
    have hdiff : (Group.malcevProd a (midBlock k s (ha.coords w + d)))⁻¹ *
        Group.malcevProd a (midBlock k s (ha.coords g)) ∈
          Group.malcevSubgroup a (blockOffset k s.succ) :=
      hlcs s.succ ▸ QuotientGroup.eq.mp hmid_eq.symm
    have hfac : Group.malcevProd a (midBlock k s (ha.coords g)) = Group.malcevProd a
        (cutLo (blockOffset k s.succ).val (midBlock k s (ha.coords w + d))) *
        ((Group.malcevProd a (midBlock k s (ha.coords w + d)))⁻¹ *
          Group.malcevProd a (midBlock k s (ha.coords g))) := by
      rw [show cutLo (blockOffset k s.succ).val (midBlock k s (ha.coords w + d)) =
        midBlock k s (ha.coords w + d) from funext fun i ↦ by
          by_cases h : i.val < (blockOffset k s.succ).val <;> simp [cutLo, midBlock, h],
        mul_inv_cancel_left]
    have hj_b := blockSigmaEquiv_bounds k s j
    have hc := congrArg (fun x : N ↦ ha.coords x (blockSigmaEquiv k ⟨s, j⟩)) hfac
    rw [ha.coords_malcevProd, coords_cutLo_mul_of_mem ha (blockOffset k s.succ) _ hdiff
      (blockSigmaEquiv k ⟨s, j⟩) hj_b.2,
      show midBlock k s (ha.coords g) (blockSigmaEquiv k ⟨s, j⟩) =
        ha.coords g (blockSigmaEquiv k ⟨s, j⟩) from ite_eq_left hj_b,
      show midBlock k s (ha.coords w + d) (blockSigmaEquiv k ⟨s, j⟩) =
        ha.coords w (blockSigmaEquiv k ⟨s, j⟩) + d (blockSigmaEquiv k ⟨s, j⟩) from
        ite_eq_left hj_b] at hc
    linarith
  have hqK : ∀ s u, qK s (Group.malcevProd a u) = qK s (Group.malcevProd a (cutL s u)) :=
    fun s u ↦ by
    have hhi : qK s (Group.malcevProd a (cutHi (blockOffset k s.castSucc).val u)) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr ((hlcs s.castSucc).symm ▸ malcevProd_cutHi_mem a _ u)
    rw [malcevProd_cut_split a u (blockOffset k s.castSucc).val, map_mul, hhi, mul_one]
  have hcomm_cut : ∀ s {g : N}, g ∈ lcsIsolator N (s.val + 1) → ∀ w : N,
      Commute (qN s g) (qN s w) := fun s g hg w ↦ (commutatorElement_eq_one_iff_commute.mp <| by
    rw [← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr (commutator_top_lcsIsolator_le (s.val + 1)
      (Subgroup.commutator_mem_commutator (mem_top _) hg))).symm
  refine ⟨fun s j x y ↦ ?_, fun s j z r ↦ ?_⟩
  · have hwg : (Group.malcevProd a (cutL s x) * Group.malcevProd a (cutL s y))⁻¹ *
        (Group.malcevProd a x * Group.malcevProd a y) ∈ lcsIsolator N (s.val + 1) :=
      QuotientGroup.eq.mp (by change qK s _ = qK s _; rw [map_mul, map_mul, hqK s x, hqK s y])
    have hqN : qN s (Group.malcevProd a x * Group.malcevProd a y) =
        qN s (Group.malcevProd a (cutL s x) * Group.malcevProd a (cutL s y)) *
          qN s (Group.malcevProd a (midBlock k s (x + y))) := by
      rw [map_mul, qN_malcevProd_split hcompat s x, qN_malcevProd_split hcompat s y, map_mul,
        mul_assoc, ← mul_assoc (qN s (Group.malcevProd a (midBlock k s x))),
        (hcomm_cut s (midBlock_mem hcompat s x) _).eq,
        mul_assoc (qN s (Group.malcevProd a (cutL s y))), (qN_midBlock_add_zpow hcompat s).1,
        mul_assoc]
    have hres := hstep s _ _ (midBlock k s (x + y)) (fun _ h ↦ by simp [midBlock, h])
      (fun _ h ↦ by simp [midBlock, h]) hwg hqN j
    rwa [show midBlock k s (x + y) (blockSigmaEquiv k ⟨s, j⟩) =
      x (blockSigmaEquiv k ⟨s, j⟩) + y (blockSigmaEquiv k ⟨s, j⟩) from
      ite_eq_left (blockSigmaEquiv_bounds k s j)] at hres
  · have hwg : ((Group.malcevProd a (cutL s z)) ^ r)⁻¹ *
        (Group.malcevProd a z) ^ r ∈ lcsIsolator N (s.val + 1) :=
      QuotientGroup.eq.mp (by change qK s _ = qK s _; rw [map_zpow, map_zpow, hqK s z])
    have hqN : qN s ((Group.malcevProd a z) ^ r) =
        qN s ((Group.malcevProd a (cutL s z)) ^ r) *
          qN s (Group.malcevProd a (midBlock k s (fun i ↦ r * z i))) := by
      rw [map_zpow, qN_malcevProd_split hcompat s z,
        (hcomm_cut s (midBlock_mem hcompat s z) _).symm.mul_zpow, ← map_zpow,
        (qN_midBlock_add_zpow hcompat s).2]
    have hres := hstep s _ _ (midBlock k s (fun i ↦ r * z i)) (fun _ h ↦ by simp [midBlock, h])
      (fun _ h ↦ by simp [midBlock, h]) hwg hqN j
    rwa [show midBlock k s (fun i ↦ r * z i) (blockSigmaEquiv k ⟨s, j⟩) =
      r * z (blockSigmaEquiv k ⟨s, j⟩) from ite_eq_left (blockSigmaEquiv_bounds k s j)] at hres

/-- **Theorem 3.1 (2)** (`arXiv:2304.04438v1`, p. 5): rational polynomials
$p_i : \mathbb{Q}^{k_1 + \cdots + k_{i-1}} \times \mathbb{Q}^{k_1 + \cdots + k_{i-1}}
\to \mathbb{Q}^{k_i}$ expressing block multiplication (with $p_1 = 0$). -/
theorem IsIsolatorCompatibleBasis.exists_mvPolynomial_blockMul {c : ℕ} {k : Fin c → ℕ}
    {a : Fin (∑ t : Fin c, k t) → N} (hcompat : IsIsolatorCompatibleBasis k a) :
    let ha := hcompat.1
    ∃ p : ∀ s : Fin c, Fin (k s) →
        MvPolynomial (Fin (blockOffset k s.castSucc).val ⊕ Fin (blockOffset k s.castSucc).val) ℚ,
      (∀ (s : Fin c), s.val = 0 → ∀ j : Fin (k s), p s j = 0) ∧
      ∀ (x y : ∀ s : Fin c, Fin (k s) → ℤ) (s : Fin c) (j : Fin (k s)),
        (ha.coords (Group.malcevProd a (flattenBlockCoords x) *
            Group.malcevProd a (flattenBlockCoords y)) (blockSigmaEquiv k ⟨s, j⟩) : ℚ) =
          (x s j : ℚ) + (y s j : ℚ) +
            MvPolynomial.eval
              (Sum.elim
                (fun idx : Fin (blockOffset k s.castSucc).val ↦
                  (flattenBlockCoords x ⟨idx.val, lt_of_lt_of_le idx.isLt
                    (Nat.le_of_lt_succ (blockOffset k s.castSucc).isLt)⟩ : ℚ))
                (fun idx : Fin (blockOffset k s.castSucc).val ↦
                  (flattenBlockCoords y ⟨idx.val, lt_of_lt_of_le idx.isLt
                    (Nat.le_of_lt_succ (blockOffset k s.castSucc).isLt)⟩ : ℚ)))
              (p s j) := by
  dsimp only; obtain ⟨P, hP⟩ := hcompat.1.exists_mvPolynomial_mul
  let p : ∀ s : Fin c, Fin (k s) →
      MvPolynomial (Fin (blockOffset k s.castSucc).val ⊕ Fin (blockOffset k s.castSucc).val) ℚ :=
    fun s j ↦ if _hs0 : s.val = 0 then 0 else MvPolynomial.bind₁
      (Sum.elim
        (fun idx ↦ if h : idx.val < (blockOffset k s.castSucc).val
          then MvPolynomial.X (Sum.inl ⟨idx.val, h⟩) else 0)
        (fun idx ↦ if h : idx.val < (blockOffset k s.castSucc).val
          then MvPolynomial.X (Sum.inr ⟨idx.val, h⟩) else 0))
      (P (blockSigmaEquiv k ⟨s, j⟩))
  refine ⟨p, fun s hs0 _ ↦ dite_eq_left hs0, fun x y s j ↦ ?_⟩
  rw [(coords_block_add_prefix hcompat).1 s j (flattenBlockCoords x) (flattenBlockCoords y),
    flattenBlockCoords_apply, flattenBlockCoords_apply]
  push_cast; congr 1; by_cases hs0 : s.val = 0
  · have h0 : (blockOffset k s.castSucc).val = 0 := by
      rw [show s.castSucc = 0 from Fin.ext hs0, blockOffset_zero]; rfl
    have htr : ∀ u : Fin (∑ t, k t) → ℤ, cutLo (blockOffset k s.castSucc).val u = 0 :=
      fun _ ↦ funext fun _ ↦ by simp [cutLo, h0]
    rw [show p s j = 0 from dite_eq_left hs0, htr, htr]; simp
  · rw [show p s j = _ from dite_eq_right hs0, hP,
      show ∀ (g : _ → MvPolynomial _ ℚ) (s₀ : _ → ℚ) φ,
        MvPolynomial.eval s₀ (MvPolynomial.bind₁ g φ) =
          MvPolynomial.eval (fun i ↦ MvPolynomial.eval s₀ (g i)) φ from
        fun g s₀ φ ↦ MvPolynomial.eval₂Hom_bind₁ (RingHom.id ℚ) s₀ g φ]
    refine congrArg (fun f ↦ MvPolynomial.eval f (P (blockSigmaEquiv k ⟨s, j⟩))) (funext fun v ↦ ?_)
    rcases v with idx | idx <;> by_cases h : idx.val < (blockOffset k s.castSucc).val <;>
      simp [cutLo, h]

/-- **Theorem 3.1 (3)** (`arXiv:2304.04438v1`, p. 5): rational polynomials
$q_i : \mathbb{Q} \times \mathbb{Q}^{k_1 + \cdots + k_{i-1}} \to \mathbb{Q}^{k_i}$
expressing integer powering $(a_1^{z_1} \cdots a_c^{z_c})^r$ (with $q_1 = 0$). -/
theorem IsIsolatorCompatibleBasis.exists_mvPolynomial_blockZPow {c : ℕ} {k : Fin c → ℕ}
    {a : Fin (∑ t : Fin c, k t) → N} (hcompat : IsIsolatorCompatibleBasis k a) :
    let ha := hcompat.1
    ∃ q : ∀ s : Fin c, Fin (k s) → MvPolynomial (Unit ⊕ Fin (blockOffset k s.castSucc).val) ℚ,
      (∀ (s : Fin c), s.val = 0 → ∀ j : Fin (k s), q s j = 0) ∧
      ∀ (z : ∀ s : Fin c, Fin (k s) → ℤ) (r : ℤ) (s : Fin c) (j : Fin (k s)),
        (ha.coords ((Group.malcevProd a (flattenBlockCoords z)) ^ r)
            (blockSigmaEquiv k ⟨s, j⟩) : ℚ) =
          (r : ℚ) * (z s j : ℚ) +
            MvPolynomial.eval
              (Sum.elim (fun _ : Unit ↦ (r : ℚ))
                (fun idx : Fin (blockOffset k s.castSucc).val ↦
                  (flattenBlockCoords z ⟨idx.val, lt_of_lt_of_le idx.isLt
                    (Nat.le_of_lt_succ (blockOffset k s.castSucc).isLt)⟩ : ℚ)))
              (q s j) := by
  dsimp only; obtain ⟨Q, hQ⟩ := hcompat.1.exists_mvPolynomial_zpow
  let q : ∀ s : Fin c, Fin (k s) → MvPolynomial (Unit ⊕ Fin (blockOffset k s.castSucc).val) ℚ :=
    fun s j ↦ if _hs0 : s.val = 0 then 0 else MvPolynomial.bind₁
      (Sum.elim
        (fun idx ↦ if h : idx.val < (blockOffset k s.castSucc).val
          then MvPolynomial.X (Sum.inr ⟨idx.val, h⟩) else 0)
        (fun _ ↦ MvPolynomial.X (Sum.inl ())))
      (Q (blockSigmaEquiv k ⟨s, j⟩))
  refine ⟨q, fun s hs0 _ ↦ dite_eq_left hs0, fun z r s j ↦ ?_⟩
  rw [(coords_block_add_prefix hcompat).2 s j (flattenBlockCoords z) r, flattenBlockCoords_apply]
  push_cast; congr 1; by_cases hs0 : s.val = 0
  · have h0 : (blockOffset k s.castSucc).val = 0 := by
      rw [show s.castSucc = 0 from Fin.ext hs0, blockOffset_zero]; rfl
    rw [show q s j = 0 from dite_eq_left hs0,
      show cutLo (blockOffset k s.castSucc).val (flattenBlockCoords z) = 0 from
        funext fun _ ↦ by simp [cutLo, h0]]; simp
  · rw [show q s j = _ from dite_eq_right hs0, hQ,
      show ∀ (g : _ → MvPolynomial _ ℚ) (s₀ : _ → ℚ) φ,
        MvPolynomial.eval s₀ (MvPolynomial.bind₁ g φ) =
          MvPolynomial.eval (fun i ↦ MvPolynomial.eval s₀ (g i)) φ from
        fun g s₀ φ ↦ MvPolynomial.eval₂Hom_bind₁ (RingHom.id ℚ) s₀ g φ]
    refine congrArg (fun f ↦ MvPolynomial.eval f (Q (blockSigmaEquiv k ⟨s, j⟩))) (funext fun v ↦ ?_)
    rcases v with idx | ⟨⟩ <;> [by_cases h : idx.val < (blockOffset k s.castSucc).val <;>
      simp [cutLo, h]; simp]

end Theorem31
end Papers.arxiv_2304_04438

