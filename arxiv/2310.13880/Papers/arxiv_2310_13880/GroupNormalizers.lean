module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M Krithika, P Vanchinathan, "An Elementary
   Problem in Galois Theory about the Roots of Irreducible Polynomials", arXiv:2310.13880v2,
   https://arxiv.org/abs/2310.13880v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Pointwise.Stabilizer
public import Mathlib.GroupTheory.GroupAction.FixingSubgroup
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Papers.arxiv_2310_13880.Basic
public import TauCeti.FieldTheory.GaloisGroups.Symmetric.Basic

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.SpecificGroups.Alternating.MaximalSubgroups
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TauCeti.FieldTheory.GaloisGroups.Cubic
import TauCeti.FieldTheory.GaloisGroups.Stabilizer
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

/-!
# Normalizers in Alternating, Dihedral, and Symmetric Galois Groups

This module formalizes the group-theoretic normalizer computations and their applications to
root cluster sizes from M. Krithika and P. Vanchinathan, *An Elementary Problem in Galois Theory
about the Roots of Irreducible Polynomials* (`arXiv:2310.13880`):

1. **Proposition 1 (`\label{maximal}`, lines 233–237)**: for `4 ≤ n`, any subgroup `H` of index
   `n` in `alternatingGroup α` (with `Nat.card α = n`) is maximal (`IsCoatom H`), isomorphic to
   `alternatingGroup (Fin (n - 1))`, and self-normalizing (`Subgroup.normalizer H = H`).
2. **Alternating cluster size (`lines 423–432`)**: irreducible separable polynomials of degree
   `n ≥ 4` with Galois group `alternatingGroup (Fin n)` have `polyClusterSize K f = 1`, while
   `X ^ 3 - 3 * X - 1 : ℚ[X]` exhibits `polyClusterSize = 3 ≠ 1` at `n = 3`.
3. **Dihedral Remark (`lines 453–471`)**: any irreducible separable polynomial of degree `n` with
   Galois group `DihedralGroup n` has `polyClusterSize K f = if Odd n then 1 else 2`.
4. **Subsection 3.3 Lemma (`lines 486–494`) and Theorem 3 (`\label{fixkroots}`, lines 163–169)**:
   sharp boundary repairs (`2 ≤ A.ncard` for the permutation normalizer lemma, and
   `k = 0 ∨ k + 2 ≤ n` for Theorem 3) together with genuine-carrier counterexamples at `|A| = 1`
   (`Ω = Fin 3`, `A = {0}`) and `k = n - 1` (`K = ℚ`, `n = 3`, `k = 2`, `f = X ^ 3 - 2`).

## Main declarations

- `Papers.«arxiv-2310.13880».isCoatom_of_index_eq_card_alternatingGroup`,
  `Papers.«arxiv-2310.13880».nonempty_mulEquiv_alternatingGroup_of_index_eq_card`,
  `Papers.«arxiv-2310.13880».normalizer_eq_self_of_index_eq_card_alternatingGroup`,
  `Papers.«arxiv-2310.13880».polyClusterSize_eq_one_of_mulEquiv_alternatingGroup`,
  `Papers.«arxiv-2310.13880».alternating_three_sharpness_witness`.
- `Papers.«arxiv-2310.13880».relIndex_normalizer_zpowers_sr`,
  `Papers.«arxiv-2310.13880».polyClusterSize_eq_of_mulEquiv_dihedralGroup`,
  `Papers.«arxiv-2310.13880».polyClusterSize_eq_two_of_mulEquiv_dihedralGroup_four`.
- `Papers.«arxiv-2310.13880».normalizer_fixingSubgroup_compl`,
  `Papers.«arxiv-2310.13880».stabilizerPermMulEquivProd`,
  `Papers.«arxiv-2310.13880».relIndex_normalizer_fixingSubgroup_compl`,
  `Papers.«arxiv-2310.13880».fixingSubgroup_compl_singleton_counterexample`.
- `Papers.«arxiv-2310.13880».finrank_adjoin_roots_of_hasFullSymmetricGaloisGroup`,
  `Papers.«arxiv-2310.13880».extensionClusterSize_adjoin_roots_of_hasFullSymmetricGaloisGroup`,
  `Papers.«arxiv-2310.13880».theorem3_adjoin_k_roots`,
  `Papers.«arxiv-2310.13880».theorem3_k_eq_n_sub_one_counterexample`.

## Source correspondence

- `main.tex`:
  - Proposition 1 (`\label{maximal}`, `lines 233–237`), Proposition 2 (`lines 423–432`).
  - Dihedral Remark (`lines 453–471`).
  - Subsection 3.3 Lemma (`lines 486–494`) and Theorem 3 (`\label{fixkroots}`, `lines 163–169`).

## Formalization notes

- Subsection 3.3 Lemma (`lines 486–494`) omits the condition `2 ≤ |A|`: when `|A| = 1`, `S_A` is
  trivial in `S_Ω`, so its normalizer is all of `S_Ω` rather than `S_A × S_{Aᶜ}` (`|Ω|! ≠ |Aᶜ|!`).
- Theorem 3 (`lines 163–169`) states `k < n` instead of `k = 0 ∨ k + 2 ≤ n`: when `k = n - 1`
  (`n ≥ 2`), adjoining `n - 1` roots already yields the full splitting field, so the minimal
  polynomial of a primitive element has cluster size `n! ≠ (n - 1)!`.
-/

public section

open scoped Pointwise
open Module Polynomial IntermediateField Equiv

namespace Papers.arxiv_2310_13880

noncomputable section

section GroupHelpers

private theorem map_normalizer_mulEquiv {G G' : Type*} [Group G] [Group G']
    (e : G ≃* G') (H : Subgroup G) :
    (Subgroup.normalizer (H : Set G)).map e.toMonoidHom =
      Subgroup.normalizer ((H.map e.toMonoidHom : Subgroup G') : Set G') := by
  ext g'
  rw [Subgroup.mem_map_equiv, Subgroup.mem_normalizer_iff, Subgroup.mem_normalizer_iff]
  constructor
  · intro h k'
    have h1 := h (e.symm k')
    rw [Subgroup.mem_map_equiv, Subgroup.mem_map_equiv]
    simpa [map_mul, map_inv] using h1
  · intro h k
    have h1 := h (e k)
    rw [Subgroup.mem_map_equiv, Subgroup.mem_map_equiv] at h1
    simpa [map_mul, map_inv] using h1

private theorem relIndex_normalizer_map_equiv {G G' : Type*} [Group G] [Group G']
    (e : G ≃* G') (H : Subgroup G) :
    (H.map e.toMonoidHom).relIndex
        (Subgroup.normalizer ((H.map e.toMonoidHom : Subgroup G') : Set G')) =
      H.relIndex (Subgroup.normalizer (H : Set G)) := by
  rw [← map_normalizer_mulEquiv e H]
  exact Subgroup.relIndex_map_map_of_injective H (Subgroup.normalizer (H : Set G)) e.injective

private theorem normalizer_map_equiv_eq_self_iff {G G' : Type*} [Group G] [Group G']
    (e : G ≃* G') (H : Subgroup G) :
    Subgroup.normalizer ((H.map e.toMonoidHom : Subgroup G') : Set G') = H.map e.toMonoidHom ↔
      Subgroup.normalizer (H : Set G) = H := by
  rw [← map_normalizer_mulEquiv e H]
  exact (Subgroup.map_injective e.injective).eq_iff

private theorem nonempty_mulEquiv_of_card_eq_three {G H : Type*} [Group G] [Group H]
    (hG : Nat.card G = 3) (hH : Nat.card H = 3) : Nonempty (G ≃* H) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : Finite H := Nat.finite_of_card_ne_zero (by omega)
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : IsCyclic G := isCyclic_of_prime_card hG
  have : IsCyclic H := isCyclic_of_prime_card hH
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  obtain ⟨k, hk⟩ := IsCyclic.exists_generator (α := H)
  have hog : orderOf g = 3 := (orderOf_eq_card_of_forall_mem_zpowers hg).trans hG
  have hok : orderOf k = 3 := (orderOf_eq_card_of_forall_mem_zpowers hk).trans hH
  exact ⟨mulEquivOfOrderOfEq hg hk (hog.trans hok.symm)⟩

end GroupHelpers

section AlternatingMaximal

private theorem isCoatom_of_index_eq_four_alternatingGroup {α : Type*} [Fintype α] [DecidableEq α]
    {H : Subgroup (alternatingGroup α)} (hH : H.index = 4) :
    IsCoatom H := by
  refine ⟨fun htop ↦ by simp [htop] at hH, fun K hHK ↦ ?_⟩
  have : Finite (alternatingGroup α) := inferInstance
  have hKlt : K.index < H.index := Subgroup.index_strictAnti hHK
  have hKdvd : K.index ∣ H.index := by
    rw [← Subgroup.relIndex_mul_index hHK.le]
    exact dvd_mul_left K.index (H.relIndex K)
  have hKpos : 0 < K.index := Subgroup.index_pos
  have hcases : K.index = 1 ∨ K.index = 2 := by
    rw [hH] at hKlt hKdvd
    have hle : K.index ≤ 4 := Nat.le_of_dvd (by decide) hKdvd
    interval_cases k : K.index <;> simp_all
  rcases hcases with h1 | h2
  · exact Subgroup.index_eq_one.mp h1
  · exfalso
    have hgen : Subgroup.closure
        {g : alternatingGroup α | Equiv.Perm.IsThreeCycle (g : Equiv.Perm α)} ≤ K := by
      rw [Subgroup.closure_le]
      intro g hg
      have hord : orderOf g = 3 := by
        rw [← Subgroup.orderOf_coe]
        exact Equiv.Perm.IsThreeCycle.orderOf hg
      have hg4 : (g ^ 2) ^ 2 = g := by
        calc (g ^ 2) ^ 2 = g ^ 3 * g := by group
          _ = 1 * g := by rw [← hord, pow_orderOf_eq_one]
          _ = g := one_mul g
      rw [← hg4]
      exact Subgroup.sq_mem_of_index_two h2 (g ^ 2)
    rw [alternatingGroup.closure_isThreeCycles_eq_top, top_le_iff] at hgen
    simp [hgen] at h2

private theorem normalizer_eq_self_of_index_eq_four_alternatingGroup {α : Type*} [Fintype α]
    [DecidableEq α] (hcard : Nat.card α = 4) {H : Subgroup (alternatingGroup α)}
    (hH : H.index = 4) :
    Subgroup.normalizer (H : Set (alternatingGroup α)) = H := by
  have hcoat := isCoatom_of_index_eq_four_alternatingGroup hH
  rcases eq_or_lt_of_le (Subgroup.le_normalizer (H := H)) with h | hlt
  · exact h.symm
  · exfalso
    have htop : Subgroup.normalizer (H : Set (alternatingGroup α)) = ⊤ := hcoat.2 _ hlt
    have hnorm : H.Normal := Subgroup.normalizer_eq_top_iff.mp htop
    have : Nontrivial α := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    have hcardAlt : Nat.card (alternatingGroup α) = 12 := by
      rw [nat_card_alternatingGroup, hcard]
      decide
    have hcardH : Nat.card H = 3 := by
      have hm := H.card_mul_index
      rw [hcardAlt, hH] at hm
      omega
    let e : α ≃ Fin 4 :=
      Fintype.equivFinOfCardEq (by simpa [Nat.card_eq_fintype_card] using hcard)
    let τ₀ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
    let τ : alternatingGroup α :=
      ⟨e.symm.permCongrHom τ₀, by
        rw [Equiv.Perm.mem_alternatingGroup]
        change Equiv.Perm.sign (e.symm.permCongr τ₀) = 1
        rw [Equiv.Perm.sign_permCongr]
        decide⟩
    have hτ_ord : orderOf τ = 2 := by
      rw [← Subgroup.orderOf_coe]
      change orderOf (e.symm.permCongrHom τ₀) = 2
      rw [MulEquiv.orderOf_eq]
      have hτ₀ : τ₀ * τ₀ = 1 := by decide
      have hτ₀_ne : τ₀ ≠ 1 := by decide
      exact orderOf_eq_prime hτ₀ hτ₀_ne
    let K : Subgroup (alternatingGroup α) := Subgroup.zpowers τ
    have hcardK : Nat.card K = 2 := by
      rw [Nat.card_zpowers, hτ_ord]
    have hdisj : H ⊓ K = ⊥ :=
      disjoint_iff.mp (Subgroup.disjoint_of_coprime_natCard (by rw [hcardH, hcardK]; decide))
    have hHK_card : Nat.card (H ⊔ K : Subgroup (alternatingGroup α)) = 6 := by
      let f : K × H → ↥(H ⊔ K) := fun ⟨k, h⟩ ↦
        ⟨k.1 * h.1, Subgroup.mul_mem _ (Subgroup.mem_sup_right k.2) (Subgroup.mem_sup_left h.2)⟩
      have hf_bij : Function.Bijective f := by
        refine ⟨fun ⟨k₁, h₁⟩ ⟨k₂, h₂⟩ heq ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
        · have hx' : k₁.1 * h₁.1 = k₂.1 * h₂.1 := congrArg Subtype.val heq
          have hmem : k₂.1⁻¹ * k₁.1 = h₂.1 * h₁.1⁻¹ := by
            calc k₂.1⁻¹ * k₁.1 = k₂.1⁻¹ * (k₁.1 * h₁.1) * h₁.1⁻¹ := by group
              _ = k₂.1⁻¹ * (k₂.1 * h₂.1) * h₁.1⁻¹ := by rw [hx']
              _ = h₂.1 * h₁.1⁻¹ := by group
          have hin : h₂.1 * h₁.1⁻¹ ∈ H ⊓ K :=
            ⟨H.mul_mem h₂.2 (H.inv_mem h₁.2), hmem ▸ K.mul_mem (K.inv_mem k₂.2) k₁.2⟩
          rw [hdisj, Subgroup.mem_bot] at hin
          have hk_eq : k₁ = k₂ := Subtype.ext (eq_of_inv_mul_eq_one (hmem.trans hin)).symm
          have hh_eq : h₁ = h₂ := Subtype.ext (eq_of_mul_inv_eq_one hin).symm
          exact Prod.ext hk_eq hh_eq
        · have hx' : x ∈ (K ⊔ H : Subgroup (alternatingGroup α)) := by rwa [sup_comm]
          have hmul : (↑(K ⊔ H) : Set (alternatingGroup α)) = (K : Set _) * (H : Set _) :=
            Subgroup.mul_normal K H
          have hxmul : x ∈ (K : Set (alternatingGroup α)) * (H : Set _) := hmul ▸ hx'
          obtain ⟨k, hk, h, hh, rfl⟩ := Set.mem_mul.mp hxmul
          exact ⟨(⟨k, hk⟩, ⟨h, hh⟩), rfl⟩
      rw [← Nat.card_congr (Equiv.ofBijective f hf_bij), Nat.card_prod, hcardK, hcardH]
    have hHK_lt : H < H ⊔ K := by
      refine lt_of_le_of_ne le_sup_left fun heq ↦ ?_
      rw [← heq, hcardH] at hHK_card
      omega
    rw [hcoat.2 _ hHK_lt, Subgroup.card_top, hcardAlt] at hHK_card
    omega

private def alternatingSuccEmb (m : ℕ) :
    alternatingGroup (Fin m) →*
      ↥(MulAction.stabilizer (alternatingGroup (Fin (m + 1))) (0 : Fin (m + 1))) where
  toFun g :=
    ⟨⟨Equiv.Perm.decomposeFin.symm (0, g.1), by
      rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.decomposeFin.symm_sign,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h, one_mul, Equiv.Perm.mem_alternatingGroup.mp g.2]⟩,
      by
      rw [MulAction.mem_stabilizer_iff]
      change Equiv.Perm.decomposeFin.symm (0, g.1) 0 = 0
      exact Equiv.Perm.decomposeFin_symm_apply_zero 0 g.1⟩
  map_one' := by
    apply Subtype.ext
    apply Subtype.ext
    refine Equiv.Perm.ext fun i ↦ ?_
    induction i using Fin.cases with
    | zero => exact Equiv.Perm.decomposeFin_symm_apply_zero 0 1
    | succ j =>
      change Equiv.Perm.decomposeFin.symm (0, 1) j.succ = j.succ
      rw [Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.Perm.one_apply,
        Equiv.refl_apply]
  map_mul' g₁ g₂ := by
    apply Subtype.ext
    apply Subtype.ext
    refine Equiv.Perm.ext fun i ↦ ?_
    induction i using Fin.cases with
    | zero =>
      change Equiv.Perm.decomposeFin.symm (0, g₁.1 * g₂.1) 0 =
        Equiv.Perm.decomposeFin.symm (0, g₁.1) (Equiv.Perm.decomposeFin.symm (0, g₂.1) 0)
      rw [Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_zero,
        Equiv.Perm.decomposeFin_symm_apply_zero]
    | succ j =>
      change Equiv.Perm.decomposeFin.symm (0, g₁.1 * g₂.1) j.succ =
        Equiv.Perm.decomposeFin.symm (0, g₁.1) (Equiv.Perm.decomposeFin.symm (0, g₂.1) j.succ)
      simp only [Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply,
        Equiv.Perm.mul_apply]

private theorem alternatingSuccEmb_bijective (m : ℕ) :
    Function.Bijective (alternatingSuccEmb m) := by
  refine ⟨fun g₁ g₂ h ↦ ?_, fun ⟨⟨π, hπ⟩, hstab⟩ ↦ ?_⟩
  · apply Subtype.ext
    refine Equiv.Perm.ext fun j ↦ ?_
    have h' := congrArg (fun x ↦ x.1.1 j.succ) h
    change Equiv.Perm.decomposeFin.symm (0, g₁.1) j.succ =
      Equiv.Perm.decomposeFin.symm (0, g₂.1) j.succ at h'
    simp only [Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply] at h'
    exact Fin.succ_inj.mp h'
  · have hπ0 : π 0 = 0 := by
      have h' := MulAction.mem_stabilizer_iff.mp hstab
      change π 0 = 0 at h'
      exact h'
    rcases hdecomp : Equiv.Perm.decomposeFin π with ⟨p, σ⟩
    have hpσ : Equiv.Perm.decomposeFin.symm (p, σ) = π :=
      hdecomp ▸ Equiv.Perm.decomposeFin.symm_apply_apply π
    have hp0 : p = 0 := by
      rw [← hπ0, ← hpσ, Equiv.Perm.decomposeFin_symm_apply_zero]
    subst hp0
    have hσalt : σ ∈ alternatingGroup (Fin m) := by
      rw [Equiv.Perm.mem_alternatingGroup]
      have hsign := Equiv.Perm.mem_alternatingGroup.mp hπ
      rw [← hpσ, Equiv.Perm.decomposeFin.symm_sign,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h, one_mul] at hsign
      exact hsign
    refine ⟨⟨σ, hσalt⟩, Subtype.ext (Subtype.ext ?_)⟩
    exact hpσ

private theorem alternatingGroup_five_le_setup {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (h5 : 5 ≤ n) (hcard : Nat.card α = n) {H : Subgroup (alternatingGroup α)} (hH : H.index = n) :
    IsCoatom H ∧ Nonempty (H ≃* alternatingGroup (Fin (n - 1))) ∧
      Subgroup.normalizer (H : Set (alternatingGroup α)) = H := by
  have hα5 : 5 ≤ Nat.card α := hcard ▸ h5
  have : IsSimpleGroup (alternatingGroup α) := alternatingGroup.isSimpleGroup hα5
  let Q := alternatingGroup α ⧸ H
  have hcardQ : Nat.card Q = n := by rw [← Subgroup.index_eq_card, hH]
  have : Finite Q := Nat.finite_of_card_ne_zero (by rw [hcardQ]; omega)
  have : Fintype Q := Fintype.ofFinite Q
  classical
  have : Nontrivial α := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have : Nontrivial Q := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  let φ : alternatingGroup α →* Equiv.Perm Q := MulAction.toPermHom (alternatingGroup α) Q
  have hker_le : φ.ker ≤ H := by
    rw [← Subgroup.normalCore_eq_ker]
    exact Subgroup.normalCore_le H
  have hker_ne_top : φ.ker ≠ ⊤ := by
    intro htop
    rw [htop, top_le_iff] at hker_le
    simp [hker_le] at hH
    omega
  have hker_bot : φ.ker = ⊥ :=
    (Subgroup.Normal.eq_bot_or_eq_top φ.ker).resolve_right hker_ne_top
  have hinj : Function.Injective φ := (MonoidHom.ker_eq_bot_iff φ).mp hker_bot
  let eφ : alternatingGroup α ≃* φ.range :=
    MulEquiv.ofBijective φ.rangeRestrict
      ⟨fun a b h ↦ hinj (congrArg Subtype.val h), fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
  have hcard_range : Nat.card φ.range = Nat.card (alternatingGroup α) :=
    Nat.card_congr eφ.toEquiv.symm
  have hidx_range : φ.range.index = 2 := by
    have hm := φ.range.card_mul_index
    have h2 : Nat.card (alternatingGroup α) * 2 = Nat.card (Equiv.Perm Q) := by
      rw [mul_comm, nat_card_alternatingGroup, Nat.card_perm, hcardQ, hcard]
      have hdvd : 2 ∣ Nat.factorial n := by
        have hfac : Nat.factorial 2 ∣ Nat.factorial n := Nat.factorial_dvd_factorial (by omega)
        simpa using hfac
      exact Nat.mul_div_cancel' hdvd
    rw [hcard_range, ← h2] at hm
    exact Nat.mul_left_cancel Nat.card_pos hm
  have hrange_eq : φ.range = alternatingGroup Q :=
    Equiv.Perm.eq_alternatingGroup_of_index_eq_two hidx_range
  let e₁ : alternatingGroup α ≃* alternatingGroup Q := eφ.trans (MulEquiv.subgroupCongr hrange_eq)
  let q0 : Q := ((1 : alternatingGroup α) : Q)
  have hH_map : H.map e₁.toMonoidHom = MulAction.stabilizer (alternatingGroup Q) q0 := by
    ext ⟨σ, hσ⟩
    rw [Subgroup.mem_map_equiv, MulAction.mem_stabilizer_iff, Subgroup.mk_smul]
    have hq : e₁.symm ⟨σ, hσ⟩ ∈ H ↔
        e₁.symm ⟨σ, hσ⟩ ∈ MulAction.stabilizer (alternatingGroup α) q0 := by
      rw [MulAction.stabilizer_quotient]
    rw [hq, MulAction.mem_stabilizer_iff]
    change (φ (e₁.symm ⟨σ, hσ⟩)) q0 = q0 ↔ σ q0 = q0
    have hsymm : φ (e₁.symm ⟨σ, hσ⟩) = σ :=
      congrArg Subtype.val (e₁.apply_symm_apply ⟨σ, hσ⟩)
    rw [hsymm]
  have hcoat_map : IsCoatom (H.map e₁.toMonoidHom) := by
    rw [hH_map, ← MulAction.stabilizer_singleton q0]
    exact alternatingGroup.isCoatom_stabilizer_singleton (by omega)
      (Set.singleton_nonempty q0) Set.subsingleton_singleton
  have hcoat : IsCoatom H := by
    refine ⟨fun htop ↦ by simp [htop] at hH; omega, fun K hHK ↦ ?_⟩
    have hlt : H.map e₁.toMonoidHom < K.map e₁.toMonoidHom :=
      lt_of_le_of_ne (Subgroup.map_mono hHK.le)
        fun heq ↦ hHK.ne (Subgroup.map_injective e₁.injective heq)
    have hKmap : K.map e₁.toMonoidHom = ⊤ := hcoat_map.2 _ hlt
    have hrange : e₁.toMonoidHom.range = ⊤ := MonoidHom.range_eq_top.mpr e₁.surjective
    rw [← hrange, ← Subgroup.map_top e₁.toMonoidHom] at hKmap
    exact Subgroup.map_injective e₁.injective hKmap
  have hH_ne_bot : H ≠ ⊥ := by
    intro hbot
    have hcardAlt := nat_card_alternatingGroup (α := α)
    have hm := H.card_mul_index
    rw [hH] at hm
    rw [hbot, Subgroup.card_bot, one_mul, hcardAlt, hcard] at hm
    have hfac : ∀ m : ℕ, 5 ≤ m → m * 2 < Nat.factorial m := by
      intro m hm5
      induction m, hm5 using Nat.le_induction with
      | base => decide
      | succ m hm5 ih =>
        rw [Nat.factorial_succ]
        nlinarith
    have hdvd2 : 2 ∣ Nat.factorial n := by
      simpa using Nat.factorial_dvd_factorial (by omega : 2 ≤ n)
    have heq2 : n * 2 = Nat.factorial n := by
      nth_rw 1 [hm]
      exact Nat.div_mul_cancel hdvd2
    have hlt := hfac n h5
    omega
  have hnorm : Subgroup.normalizer (H : Set (alternatingGroup α)) = H := by
    rcases eq_or_lt_of_le (Subgroup.le_normalizer (H := H)) with h | hlt
    · exact h.symm
    · have htop : Subgroup.normalizer (H : Set (alternatingGroup α)) = ⊤ := hcoat.2 _ hlt
      have hN : H.Normal := Subgroup.normalizer_eq_top_iff.mp htop
      rcases Subgroup.Normal.eq_bot_or_eq_top H with hb | ht
      · exact absurd hb hH_ne_bot
      · exact absurd ht hcoat.ne_top
  let eQ₀ : Q ≃ Fin n := Fintype.equivFinOfCardEq (by simpa [Nat.card_eq_fintype_card] using hcardQ)
  have : NeZero n := ⟨by omega⟩
  let eQ : Q ≃ Fin n := eQ₀.trans (Equiv.swap (eQ₀ q0) 0)
  have heQ1 : eQ q0 = 0 := by simp [eQ]
  have hm : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
  let eFin : Fin n ≃ Fin (n - 1 + 1) := (Fin.castOrderIso hm).toEquiv.symm
  let eQ' : Q ≃ Fin (n - 1 + 1) := eQ.trans eFin
  have heQ'1 : eQ' q0 = 0 := Fin.ext (by simp [eQ', heQ1, eFin])
  let eAlt : alternatingGroup Q ≃* alternatingGroup (Fin (n - 1 + 1)) := eQ'.altCongrHom
  have hmap_stab : (MulAction.stabilizer (alternatingGroup Q) q0).map eAlt.toMonoidHom =
      MulAction.stabilizer (alternatingGroup (Fin (n - 1 + 1))) (0 : Fin (n - 1 + 1)) := by
    ext ⟨σ, hσ⟩
    rw [Subgroup.mem_map_equiv, MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff]
    change (eAlt.symm ⟨σ, hσ⟩ : Equiv.Perm Q) q0 = q0 ↔ σ 0 = 0
    have hcoe : (eAlt.symm ⟨σ, hσ⟩ : Equiv.Perm Q) = eQ'.symm.permCongr σ := rfl
    rw [hcoe, Equiv.permCongr_apply, Equiv.symm_symm, heQ'1]
    exact ⟨fun h ↦ by simpa [heQ'1] using congrArg eQ' h,
      fun h ↦ by rw [h]; exact eQ'.symm_apply_eq.mpr heQ'1.symm⟩
  let eiso₁ : H ≃* ↥(H.map e₁.toMonoidHom) :=
    Subgroup.equivMapOfInjective H e₁.toMonoidHom e₁.injective
  let eiso₂ : ↥(H.map e₁.toMonoidHom) ≃*
      ↥((MulAction.stabilizer (alternatingGroup Q) q0).map eAlt.toMonoidHom) :=
    (MulEquiv.subgroupCongr hH_map).trans
      (Subgroup.equivMapOfInjective _ eAlt.toMonoidHom eAlt.injective)
  let eiso₃ : ↥((MulAction.stabilizer (alternatingGroup Q) q0).map eAlt.toMonoidHom) ≃*
      ↥(MulAction.stabilizer (alternatingGroup (Fin (n - 1 + 1))) (0 : Fin (n - 1 + 1))) :=
    MulEquiv.subgroupCongr hmap_stab
  let eiso₄ : alternatingGroup (Fin (n - 1)) ≃*
      ↥(MulAction.stabilizer (alternatingGroup (Fin (n - 1 + 1))) (0 : Fin (n - 1 + 1))) :=
    MulEquiv.ofBijective (alternatingSuccEmb (n - 1)) (alternatingSuccEmb_bijective (n - 1))
  exact ⟨hcoat, ⟨(eiso₁.trans eiso₂).trans (eiso₃.trans eiso₄.symm)⟩, hnorm⟩

/-- For `4 ≤ n` and `Nat.card α = n`, every subgroup `H` of index `n` in `alternatingGroup α` is
maximal (`IsCoatom H`). -/
theorem isCoatom_of_index_eq_card_alternatingGroup {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (hn : 4 ≤ n) (hcard : Nat.card α = n) {H : Subgroup (alternatingGroup α)} (hH : H.index = n) :
    IsCoatom H := by
  by_cases hn4 : n = 4
  · subst hn4
    exact isCoatom_of_index_eq_four_alternatingGroup hH
  · exact (alternatingGroup_five_le_setup (by omega) hcard hH).1

/-- For `4 ≤ n` and `Nat.card α = n`, every subgroup `H` of index `n` in `alternatingGroup α` is
isomorphic to `alternatingGroup (Fin (n - 1))`. -/
theorem nonempty_mulEquiv_alternatingGroup_of_index_eq_card {α : Type*} [Fintype α] [DecidableEq α]
    {n : ℕ} (hn : 4 ≤ n) (hcard : Nat.card α = n) {H : Subgroup (alternatingGroup α)}
    (hH : H.index = n) :
    Nonempty (H ≃* alternatingGroup (Fin (n - 1))) := by
  by_cases hn4 : n = 4
  · subst hn4
    have : Nontrivial α := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    have hcardAlt : Nat.card (alternatingGroup α) = 12 := by
      rw [nat_card_alternatingGroup, hcard]
      decide
    have hcardH : Nat.card H = 3 := by
      have hm := H.card_mul_index
      rw [hcardAlt, hH] at hm
      omega
    have hcardA3 : Nat.card (alternatingGroup (Fin (4 - 1))) = 3 := by
      rw [nat_card_alternatingGroup, Nat.card_fin]
      decide
    exact nonempty_mulEquiv_of_card_eq_three hcardH hcardA3
  · exact (alternatingGroup_five_le_setup (by omega) hcard hH).2.1

/-- For `4 ≤ n` and `Nat.card α = n`, every subgroup `H` of index `n` in `alternatingGroup α` is
self-normalizing (`Subgroup.normalizer (H : Set (alternatingGroup α)) = H`). -/
theorem normalizer_eq_self_of_index_eq_card_alternatingGroup {α : Type*} [Fintype α] [DecidableEq α]
    {n : ℕ} (hn : 4 ≤ n) (hcard : Nat.card α = n) {H : Subgroup (alternatingGroup α)}
    (hH : H.index = n) :
    Subgroup.normalizer (H : Set (alternatingGroup α)) = H := by
  by_cases hn4 : n = 4
  · subst hn4
    exact normalizer_eq_self_of_index_eq_four_alternatingGroup hcard hH
  · exact (alternatingGroup_five_le_setup (by omega) hcard hH).2.2

/-- Bundled properties of an index-`n` subgroup `H ≤ alternatingGroup α` when `4 ≤ n` and
`Nat.card α = n`: `H` is maximal, isomorphic to `alternatingGroup (Fin (n - 1))`, and
self-normalizing. -/
theorem proposition1_alternatingGroup_maximal {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (hn : 4 ≤ n) (hcard : Nat.card α = n) {H : Subgroup (alternatingGroup α)} (hH : H.index = n) :
    IsCoatom H ∧ Nonempty (H ≃* alternatingGroup (Fin (n - 1))) ∧
      Subgroup.normalizer (H : Set (alternatingGroup α)) = H :=
  ⟨isCoatom_of_index_eq_card_alternatingGroup hn hcard hH,
    nonempty_mulEquiv_alternatingGroup_of_index_eq_card hn hcard hH,
    normalizer_eq_self_of_index_eq_card_alternatingGroup hn hcard hH⟩

/-- An irreducible separable polynomial `f : K[X]` of degree `n ≥ 4` with Galois group isomorphic
to `alternatingGroup (Fin n)` has `polyClusterSize K f = 1`. -/
theorem polyClusterSize_eq_one_of_mulEquiv_alternatingGroup {K : Type*} [Field K] {f : K[X]}
    {n : ℕ} (hf : Irreducible f) (hsep : f.Separable) (hdeg : f.natDegree = n) (hn : 4 ≤ n)
    (hgal : Nonempty (f.Gal ≃* alternatingGroup (Fin n))) :
    polyClusterSize K f = 1 := by
  obtain ⟨e⟩ := hgal
  have : Fact ((f.map (algebraMap K f.SplittingField)).Splits) := ⟨SplittingField.splits f⟩
  have hpos : 0 < Fintype.card (f.rootSet f.SplittingField) := by
    rw [Polynomial.card_rootSet_eq_natDegree hsep (SplittingField.splits f)]
    exact hf.natDegree_pos
  obtain ⟨⟨α, hα⟩⟩ := Fintype.card_pos_iff.mp hpos
  let H : Subgroup f.Gal := K⟮α⟯.fixingSubgroup
  have hstab : MulAction.stabilizer f.Gal (⟨α, hα⟩ : f.rootSet f.SplittingField) = H :=
    TauCeti.stabilizer_eq_fixingSubgroup_adjoin_simple ⟨α, hα⟩
  have hH_idx : H.index = n := by
    rw [← hstab, TauCeti.index_stabilizer_eq_natDegree hf hsep ⟨α, hα⟩, hdeg]
  let H' : Subgroup (alternatingGroup (Fin n)) := H.map e.toMonoidHom
  have hH'_idx : H'.index = n := (Subgroup.index_map_equiv H e).trans hH_idx
  have hnorm' : Subgroup.normalizer (H' : Set (alternatingGroup (Fin n))) = H' :=
    normalizer_eq_self_of_index_eq_card_alternatingGroup hn (Nat.card_fin n) hH'_idx
  have hnorm : Subgroup.normalizer (H : Set f.Gal) = H :=
    (normalizer_map_equiv_eq_self_iff e H).mp hnorm'
  rw [polyClusterSize_eq_relIndex_normalizer hf hsep hα]
  change H.relIndex (Subgroup.normalizer (H : Set f.Gal)) = 1
  rw [hnorm, Subgroup.relIndex_self]

/-- Over a perfect field, any irreducible polynomial of degree `n ≥ 4` with Galois group
isomorphic to `alternatingGroup (Fin n)` has `polyClusterSize K f = 1`. -/
theorem polyClusterSize_eq_one_of_mulEquiv_alternatingGroup_of_perfectField {K : Type*} [Field K]
    [PerfectField K] {f : K[X]} {n : ℕ} (hf : Irreducible f) (hdeg : f.natDegree = n)
    (hn : 4 ≤ n) (hgal : Nonempty (f.Gal ≃* alternatingGroup (Fin n))) :
    polyClusterSize K f = 1 :=
  polyClusterSize_eq_one_of_mulEquiv_alternatingGroup hf
    (PerfectField.separable_of_irreducible hf) hdeg hn hgal

/-- Sharpness witness at degree `n = 3` for alternating Galois cluster sizes: `X ^ 3 - 3 * X - 1`
in `ℚ[X]` is irreducible and separable of degree `3`, has Galois group isomorphic to
`alternatingGroup (Fin 3)`, and satisfies `polyClusterSize ℚ (X ^ 3 - 3 * X - 1) = 3 ≠ 1`. -/
theorem alternating_three_sharpness_witness :
    let f : ℚ[X] := X ^ 3 - 3 * X - 1
    Irreducible f ∧ f.Separable ∧ f.natDegree = 3 ∧
      Nonempty (f.Gal ≃* alternatingGroup (Fin 3)) ∧
      polyClusterSize ℚ f = 3 ∧ polyClusterSize ℚ f ≠ 1 := by
  have hdeg : (X ^ 3 - 3 * X - 1 : ℚ[X]).natDegree = 3 := by compute_degree!
  have hirr : Irreducible (X ^ 3 - 3 * X - 1 : ℚ[X]) :=
    TauCeti.irreducible_X_pow_three_sub_three_mul_X_sub_one
  have hsep : (X ^ 3 - 3 * X - 1 : ℚ[X]).Separable := hirr.separable
  have hcardGal : Nat.card (X ^ 3 - 3 * X - 1 : ℚ[X]).Gal = 3 :=
    TauCeti.natCard_gal_X_pow_three_sub_three_mul_X_sub_one
  have hcardAlt : Nat.card (alternatingGroup (Fin 3)) = 3 := by
    rw [nat_card_alternatingGroup, Nat.card_fin]
    decide
  have hgal : Nonempty ((X ^ 3 - 3 * X - 1 : ℚ[X]).Gal ≃* alternatingGroup (Fin 3)) :=
    nonempty_mulEquiv_of_card_eq_three hcardGal hcardAlt
  let f : ℚ[X] := X ^ 3 - 3 * X - 1
  have : IsGalois ℚ f.SplittingField := IsGalois.of_separable_splitting_field hsep
  have : Fact ((f.map (algebraMap ℚ f.SplittingField)).Splits) := ⟨SplittingField.splits f⟩
  have hpos : 0 < Fintype.card (f.rootSet f.SplittingField) := by
    rw [Polynomial.card_rootSet_eq_natDegree hsep (SplittingField.splits f), hdeg]
    decide
  obtain ⟨⟨α, hα⟩⟩ := Fintype.card_pos_iff.mp hpos
  let H : Subgroup f.Gal := ℚ⟮α⟯.fixingSubgroup
  have hstab : MulAction.stabilizer f.Gal (⟨α, hα⟩ : f.rootSet f.SplittingField) = H :=
    TauCeti.stabilizer_eq_fixingSubgroup_adjoin_simple ⟨α, hα⟩
  have hH_idx : H.index = 3 := by
    rw [← hstab, TauCeti.index_stabilizer_eq_natDegree hirr hsep ⟨α, hα⟩, hdeg]
  have hH_card : Nat.card H = 1 := by
    have hm := H.card_mul_index
    rw [hcardGal, hH_idx] at hm
    omega
  have hH_bot : H = ⊥ := Subgroup.card_eq_one.mp hH_card
  have hcluster : polyClusterSize ℚ f = 3 := by
    rw [polyClusterSize_eq_relIndex_normalizer hirr hsep hα]
    change H.relIndex (Subgroup.normalizer (H : Set f.Gal)) = 3
    rw [hH_bot, Subgroup.normalizer_eq_top, Subgroup.relIndex_top_right, Subgroup.index_bot,
      hcardGal]
  exact ⟨hirr, hsep, hdeg, hgal, hcluster, by rw [hcluster]; decide⟩

end AlternatingMaximal

section DihedralRemark

/-- In `DihedralGroup n` (`0 < n`), the index of the reflection subgroup `zpowers (sr j)` in its
normalizer is `1` when `n` is odd and `2` when `n` is even. -/
theorem relIndex_normalizer_zpowers_sr {n : ℕ} (hn : 0 < n) (j : ZMod n) :
    (Subgroup.zpowers (DihedralGroup.sr j)).relIndex
        (Subgroup.normalizer (Subgroup.zpowers (DihedralGroup.sr j) : Set (DihedralGroup n))) =
      if Odd n then 1 else 2 := by
  have : NeZero n := ⟨hn.ne'⟩
  let S : Subgroup (DihedralGroup n) := Subgroup.zpowers (DihedralGroup.sr j)
  let N : Subgroup (DihedralGroup n) := Subgroup.normalizer (S : Set (DihedralGroup n))
  have hcardS : Nat.card S = 2 := by
    rw [Nat.card_zpowers, DihedralGroup.orderOf_sr]
  have hr_mem : ∀ i : ZMod n, DihedralGroup.r i ∈ N ↔ 2 * i = 0 := by
    intro i
    rw [Subgroup.mem_normalizer_iff]
    constructor
    · intro h
      have hs := (h (DihedralGroup.sr j)).mp (Subgroup.mem_zpowers _)
      rw [TauCeti.mem_zpowers_dihedralSr_iff] at hs
      have hconj : DihedralGroup.r i * DihedralGroup.sr j * (DihedralGroup.r i)⁻¹ =
          DihedralGroup.sr (j - 2 * i) := by
        rw [DihedralGroup.inv_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r]
        exact congrArg DihedralGroup.sr (by ring)
      rw [hconj] at hs
      rcases hs with h1 | h2
      · exact absurd h1 (TauCeti.dihedralSr_ne_one _)
      · have hjeq := DihedralGroup.sr.inj h2
        linear_combination -hjeq
    · intro hi h
      dsimp only [S]
      simp_rw [TauCeti.mem_zpowers_dihedralSr_iff]
      constructor
      · rintro (rfl | rfl)
        · left
          group
        · right
          rw [DihedralGroup.inv_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r]
          congr 1
          linear_combination -hi
      · intro hconj
        rcases hconj with h1 | h2
        · left
          calc h = (DihedralGroup.r i)⁻¹ *
                (DihedralGroup.r i * h * (DihedralGroup.r i)⁻¹) * DihedralGroup.r i := by group
            _ = 1 := by rw [h1]; group
        · right
          have h2' : h = (DihedralGroup.r i)⁻¹ * DihedralGroup.sr j * DihedralGroup.r i := by
            calc h = (DihedralGroup.r i)⁻¹ *
                  (DihedralGroup.r i * h * (DihedralGroup.r i)⁻¹) * DihedralGroup.r i := by group
              _ = (DihedralGroup.r i)⁻¹ * DihedralGroup.sr j * DihedralGroup.r i := by rw [h2]
          rw [h2', DihedralGroup.inv_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r]
          congr 1
          linear_combination hi
  have hsr_mem : ∀ k : ZMod n, DihedralGroup.sr k ∈ N ↔ 2 * (j - k) = 0 := by
    intro k
    have hsj : DihedralGroup.sr j ∈ N := Subgroup.le_normalizer (Subgroup.mem_zpowers _)
    have hmul : DihedralGroup.sr k ∈ N ↔ DihedralGroup.sr k * DihedralGroup.sr j ∈ N :=
      ⟨fun hk ↦ N.mul_mem hk hsj, fun hkj ↦ by
        have := N.mul_mem hkj (N.inv_mem hsj)
        simpa [mul_assoc] using this⟩
    rw [hmul, DihedralGroup.sr_mul_sr, hr_mem]
  let T := { i : ZMod n // 2 * i = 0 }
  let e : N ≃ T × Bool :=
    { toFun := fun g ↦
        match hg : g.1 with
        | DihedralGroup.r i => (⟨i, (hr_mem i).mp (hg ▸ g.2)⟩, false)
        | DihedralGroup.sr k => (⟨j - k, (hsr_mem k).mp (hg ▸ g.2)⟩, true)
      invFun := fun
        | (⟨i, hi⟩, false) => ⟨DihedralGroup.r i, (hr_mem i).mpr hi⟩
        | (⟨i, hi⟩, true) => ⟨DihedralGroup.sr (j - i), (hsr_mem (j - i)).mpr (by
            simpa [sub_sub_cancel] using hi)⟩
      left_inv := fun ⟨g, hg⟩ ↦ by
        cases g with
        | r i => rfl
        | sr k =>
          apply Subtype.ext
          simp [sub_sub_cancel]
      right_inv := fun ⟨⟨i, hi⟩, b⟩ ↦ by
        cases b with
        | false => rfl
        | true =>
          ext
          · simp [sub_sub_cancel]
          · rfl }
  have hcardN : Nat.card N = 2 * Nat.card T := by
    rw [Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool,
      mul_comm]
  have hcardT : Nat.card T = if Odd n then 1 else 2 := by
    split_ifs with hodd
    · have hunit : IsUnit (2 : ZMod n) := (ZMod.isUnit_iff_coprime 2 n).mpr
        (Nat.coprime_two_left.mpr hodd)
      refine Nat.card_eq_one_iff_exists.mpr ⟨⟨0, by ring⟩, fun ⟨i, hi⟩ ↦ Subtype.ext ?_⟩
      exact hunit.mul_right_eq_zero.mp hi
    · have heven : Even n := Nat.not_odd_iff_even.mp hodd
      obtain ⟨m, rfl⟩ := heven
      have hmpos : 0 < m := by omega
      have hne : (m : ZMod (m + m)) ≠ 0 := by
        intro hzero
        have hm_dvd2 : m + m ∣ m := (ZMod.natCast_eq_zero_iff m (m + m)).mp hzero
        have := Nat.le_of_dvd hmpos hm_dvd2
        omega
      let eT : T ≃ Bool :=
        { toFun := fun ⟨i, _⟩ ↦ decide (i = 0)
          invFun := fun
            | true => ⟨0, by ring⟩
            | false => ⟨(m : ZMod (m + m)), by
                norm_cast
                rw [two_mul, ZMod.natCast_self]⟩
          left_inv := fun ⟨i, hi⟩ ↦ by
            have hdvd : (m + m) ∣ 2 * i.val := by
              rw [← ZMod.natCast_eq_zero_iff]
              push_cast
              simpa [ZMod.natCast_zmod_val] using hi
            have hm_dvd : m ∣ i.val := by
              have h2m : 2 * m ∣ 2 * i.val := by rwa [two_mul]
              exact Nat.dvd_of_mul_dvd_mul_left (by decide) h2m
            have hilt : i.val < m + m := ZMod.val_lt i
            have hcases : i.val = 0 ∨ i.val = m := by
              obtain ⟨q, hq⟩ := hm_dvd
              rcases q with _ | _ | q
              · left; simp [hq]
              · right; simp [hq]
              · nlinarith
            rcases hcases with h0 | hm_eq
            · have hi0 : i = 0 := by
                rw [← ZMod.natCast_zmod_val i, h0]
                simp
              simp [hi0]
            · have him : i = (m : ZMod (m + m)) := by
                rw [← ZMod.natCast_zmod_val i, hm_eq]
              simp [him, hne]
          right_inv := fun b ↦ by
            cases b with
            | true => simp
            | false => simp [hne] }
      rw [Nat.card_congr eT, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
  have hm := Subgroup.relIndex_mul_card (H := S) (K := N)
  rw [inf_of_le_left Subgroup.le_normalizer, hcardS, hcardN, hcardT] at hm
  dsimp only [S, N] at hm
  by_cases hodd : Odd n <;> simp [hodd] at hm ⊢ <;> omega

private theorem normal_of_le_dihedralRotations {n : ℕ} {K : Subgroup (DihedralGroup n)}
    (hK : K ≤ TauCeti.dihedralRotations n) : K.Normal := by
  refine ⟨fun k hk g ↦ ?_⟩
  by_cases hg : g ∈ TauCeti.dihedralRotations n
  · obtain ⟨i, rfl⟩ := TauCeti.mem_dihedralRotations_iff.mp hg
    obtain ⟨j, hkj⟩ := TauCeti.mem_dihedralRotations_iff.mp (hK hk)
    have hconj : DihedralGroup.r i * k * (DihedralGroup.r i)⁻¹ = k := by
      rw [hkj, DihedralGroup.inv_r, DihedralGroup.r_mul_r, DihedralGroup.r_mul_r]
      exact congrArg DihedralGroup.r (by ring)
    rwa [hconj]
  · rw [TauCeti.conj_eq_inv_of_notMem_dihedralRotations hg (hK hk)]
    exact K.inv_mem hk

/-- Any irreducible separable polynomial `f : K[X]` of degree `n` whose Galois group is
isomorphic to `DihedralGroup n` satisfies `polyClusterSize K f = if Odd n then 1 else 2`. -/
theorem polyClusterSize_eq_of_mulEquiv_dihedralGroup {K : Type*} [Field K] {f : K[X]} {n : ℕ}
    (hf : Irreducible f) (hsep : f.Separable) (hdeg : f.natDegree = n)
    (hgal : Nonempty (f.Gal ≃* DihedralGroup n)) :
    polyClusterSize K f = if Odd n then 1 else 2 := by
  obtain ⟨e⟩ := hgal
  have hn_pos : 0 < n := hdeg ▸ hf.natDegree_pos
  have hdvd : 2 * n ∣ Nat.factorial n := by
    have h := Polynomial.natCard_gal_dvd_factorial_natDegree f
    rwa [Nat.card_congr e.toEquiv, DihedralGroup.nat_card, hdeg] at h
  have hn3 : 3 ≤ n := by
    by_contra! hlt
    interval_cases n <;> simp at hdvd
  have hpos : 0 < Fintype.card (f.rootSet f.SplittingField) := by
    rw [Polynomial.card_rootSet_eq_natDegree hsep (SplittingField.splits f)]
    exact hf.natDegree_pos
  obtain ⟨⟨α, hα⟩⟩ := Fintype.card_pos_iff.mp hpos
  let H : Subgroup f.Gal := K⟮α⟯.fixingSubgroup
  have hstab : MulAction.stabilizer f.Gal (⟨α, hα⟩ : f.rootSet f.SplittingField) = H :=
    TauCeti.stabilizer_eq_fixingSubgroup_adjoin_simple ⟨α, hα⟩
  have hH_idx : H.index = n := by
    rw [← hstab, TauCeti.index_stabilizer_eq_natDegree hf hsep ⟨α, hα⟩, hdeg]
  let H₀ : Subgroup (DihedralGroup n) := H.map e.toMonoidHom
  have hH₀_idx : H₀.index = n := (Subgroup.index_map_equiv H e).trans hH_idx
  have hH₀_card : Nat.card H₀ = 2 := by
    have hm := H₀.card_mul_index
    rw [hH₀_idx, DihedralGroup.nat_card] at hm
    exact Nat.mul_right_cancel hn_pos hm
  have hnot_rot : ¬ H₀ ≤ TauCeti.dihedralRotations n := by
    intro hle
    have hnorm₀ : H₀.Normal := normal_of_le_dihedralRotations hle
    have hnorm : H.Normal := by
      refine ⟨fun h hh g ↦ ?_⟩
      have he := hnorm₀.conj_mem (e h) (Subgroup.mem_map_of_mem e.toMonoidHom hh) (e g)
      rw [← map_mul, ← map_inv, ← map_mul, Subgroup.mem_map_equiv, MulEquiv.symm_apply_apply] at he
      exact he
    have hH_bot : H = ⊥ := by
      rw [eq_bot_iff]
      intro h hh
      apply Polynomial.Gal.ext
      intro β hβ
      have : MulAction.IsPretransitive f.Gal (f.rootSet f.SplittingField) :=
        Polynomial.Gal.galActionAux_isPretransitive hf
      obtain ⟨σ, hσ⟩ := MulAction.IsPretransitive.exists_smul_eq (M := f.Gal)
        (⟨α, hα⟩ : f.rootSet f.SplittingField) ⟨β, hβ⟩
      have hσα : σ α = β :=
        (Polynomial.Gal.coe_smul σ ⟨α, hα⟩).symm ▸ congrArg Subtype.val hσ
      have hconj : σ⁻¹ * h * σ ∈ H := by
        simpa [mul_assoc] using hnorm.conj_mem h hh σ⁻¹
      have hfix : (σ⁻¹ * h * σ) α = α := (IntermediateField.mem_fixingSubgroup_iff K⟮α⟯ _).mp hconj
        α (mem_adjoin_simple_self K α)
      change σ⁻¹ (h (σ α)) = α at hfix
      rw [hσα] at hfix
      calc h β = σ (σ⁻¹ (h β)) := (σ.apply_symm_apply (h β)).symm
        _ = σ α := by rw [hfix]
        _ = β := hσα
    dsimp only [H₀] at hH₀_idx
    rw [MulEquiv.toMonoidHom_eq_coe, Subgroup.index_map_equiv] at hH₀_idx
    rw [hH_bot, Subgroup.index_bot, Nat.card_congr e.toEquiv, DihedralGroup.nat_card] at hH₀_idx
    omega
  have hex_sr : ∃ j : ZMod n, DihedralGroup.sr j ∈ H₀ := by
    rw [IsConcreteLE.not_le_iff_exists] at hnot_rot
    obtain ⟨g, hgH₀, hgrot⟩ := hnot_rot
    cases g with
    | r i => exact absurd (TauCeti.r_mem_dihedralRotations i) hgrot
    | sr j => exact ⟨j, hgH₀⟩
  obtain ⟨j, hj⟩ := hex_sr
  have hS_le : Subgroup.zpowers (DihedralGroup.sr j) ≤ H₀ := Subgroup.zpowers_le.mpr hj
  have hH₀_eq : H₀ = Subgroup.zpowers (DihedralGroup.sr j) := by
    have : NeZero n := ⟨hn_pos.ne'⟩
    have : Finite (DihedralGroup n) := inferInstance
    refine (Subgroup.eq_of_le_of_card_ge hS_le ?_).symm
    rw [Nat.card_zpowers, DihedralGroup.orderOf_sr, hH₀_card]
  rw [polyClusterSize_eq_relIndex_normalizer hf hsep hα]
  change H.relIndex (Subgroup.normalizer (H : Set f.Gal)) = if Odd n then 1 else 2
  rw [← relIndex_normalizer_map_equiv e H]
  change H₀.relIndex (Subgroup.normalizer (H₀ : Set (DihedralGroup n))) = if Odd n then 1 else 2
  rw [hH₀_eq]
  exact relIndex_normalizer_zpowers_sr hn_pos j

/-- Over a perfect field, any irreducible polynomial of degree `n` with Galois group isomorphic to
`DihedralGroup n` has `polyClusterSize K f = if Odd n then 1 else 2`. -/
theorem polyClusterSize_eq_of_mulEquiv_dihedralGroup_of_perfectField {K : Type*} [Field K]
    [PerfectField K] {f : K[X]} {n : ℕ} (hf : Irreducible f) (hdeg : f.natDegree = n)
    (hgal : Nonempty (f.Gal ≃* DihedralGroup n)) :
    polyClusterSize K f = if Odd n then 1 else 2 :=
  polyClusterSize_eq_of_mulEquiv_dihedralGroup hf (PerfectField.separable_of_irreducible hf) hdeg
    hgal

/-- Any irreducible separable quartic with Galois group `DihedralGroup 4` has
`polyClusterSize K f = 2`. -/
theorem polyClusterSize_eq_two_of_mulEquiv_dihedralGroup_four {K : Type*} [Field K] {f : K[X]}
    (hf : Irreducible f) (hsep : f.Separable) (hdeg : f.natDegree = 4)
    (hgal : Nonempty (f.Gal ≃* DihedralGroup 4)) :
    polyClusterSize K f = 2 := by
  have h := polyClusterSize_eq_of_mulEquiv_dihedralGroup hf hsep hdeg hgal
  have hnot : ¬ Odd 4 := by decide
  simpa [hnot] using h

end DihedralRemark

section PermutationNormalizer

/-- For any subset `A : Set Ω` with `2 ≤ A.ncard`, the normalizer of
`fixingSubgroup (Equiv.Perm Ω) Aᶜ` inside `Equiv.Perm Ω` equals the setwise stabilizer
`MulAction.stabilizer (Equiv.Perm Ω) A`. -/
theorem normalizer_fixingSubgroup_compl {Ω : Type*} {A : Set Ω} (hA : 2 ≤ A.ncard) :
    Subgroup.normalizer (fixingSubgroup (Equiv.Perm Ω) Aᶜ : Set (Equiv.Perm Ω)) =
      MulAction.stabilizer (Equiv.Perm Ω) A := by
  classical
  let H : Subgroup (Equiv.Perm Ω) := fixingSubgroup (Equiv.Perm Ω) Aᶜ
  have hmem : ∀ (σ : Equiv.Perm Ω) (a : Ω),
      σ ∈ Subgroup.normalizer (H : Set (Equiv.Perm Ω)) → a ∈ A → σ a ∈ A := by
    intro σ a hσ ha
    by_contra ha'
    have hlt : ({a} : Set Ω).ncard < A.ncard := by
      simpa [Set.ncard_singleton] using (by omega : 1 < A.ncard)
    obtain ⟨b, hbA, hbne⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard hlt (Set.finite_singleton a)
    have hba : b ≠ a := by simpa using hbne
    let τ : Equiv.Perm Ω := Equiv.swap a b
    have hτ : τ ∈ H := by
      rw [_root_.mem_fixingSubgroup_iff]
      intro y hy
      have hya : y ≠ a := fun h ↦ hy (h ▸ ha)
      have hyb : y ≠ b := fun h ↦ hy (h ▸ hbA)
      exact Equiv.swap_apply_of_ne_of_ne hya hyb
    have hconj : σ * τ * σ⁻¹ ∈ H := (Subgroup.mem_normalizer_iff.mp hσ τ).mp hτ
    rw [← Equiv.swap_apply_apply σ a b, _root_.mem_fixingSubgroup_iff] at hconj
    have hfix := hconj (σ a) ha'
    change Equiv.swap (σ a) (σ b) (σ a) = σ a at hfix
    rw [Equiv.swap_apply_left] at hfix
    exact hba (σ.injective hfix)
  ext σ
  rw [Subgroup.mem_normalizer_iff, MulAction.mem_stabilizer_set]
  constructor
  · intro hσ b
    have hσ' : σ ∈ Subgroup.normalizer (H : Set (Equiv.Perm Ω)) :=
      Subgroup.mem_normalizer_iff.mpr hσ
    have hσ_inv : σ⁻¹ ∈ Subgroup.normalizer (H : Set (Equiv.Perm Ω)) :=
      (Subgroup.normalizer (H : Set (Equiv.Perm Ω))).inv_mem hσ'
    refine ⟨fun hσb ↦ ?_, fun hb ↦ hmem σ b hσ' hb⟩
    simpa using hmem σ⁻¹ (σ b) hσ_inv hσb
  · intro hstab h
    rw [_root_.mem_fixingSubgroup_iff, _root_.mem_fixingSubgroup_iff]
    constructor
    · intro hfix y hy
      have hy' : σ⁻¹ y ∈ Aᶜ := fun hin ↦ hy (by
        have h' := (hstab (σ⁻¹ y)).mpr hin
        rw [Equiv.Perm.smul_def, Equiv.Perm.inv_def, σ.apply_symm_apply] at h'
        exact h')
      have h1 := hfix (σ⁻¹ y) hy'
      rw [Equiv.Perm.smul_def] at h1
      rw [Equiv.Perm.smul_def, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h1,
        Equiv.Perm.inv_def, σ.apply_symm_apply]
    · intro hfix y hy
      have hy' : σ y ∈ Aᶜ := fun hin ↦ hy ((hstab y).mp (by rwa [Equiv.Perm.smul_def]))
      have h1 := hfix (σ y) hy'
      rw [Equiv.Perm.smul_def, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        Equiv.Perm.inv_def, σ.symm_apply_apply] at h1
      exact σ.injective h1

/-- The setwise stabilizer `MulAction.stabilizer (Equiv.Perm Ω) A` is isomorphic to
`Equiv.Perm A × Equiv.Perm (Aᶜ : Set Ω)`. -/
def stabilizerPermMulEquivProd {Ω : Type*} (A : Set Ω) :
    MulAction.stabilizer (Equiv.Perm Ω) A ≃* Equiv.Perm A × Equiv.Perm (Aᶜ : Set Ω) := by
  classical
  let f : MulAction.stabilizer (Equiv.Perm Ω) A →* Equiv.Perm A × Equiv.Perm (Aᶜ : Set Ω) :=
    { toFun := fun σ ↦
        (σ.1.subtypePerm fun x ↦ MulAction.mem_stabilizer_set.mp σ.2 x,
         σ.1.subtypePerm fun x ↦ not_congr (MulAction.mem_stabilizer_set.mp σ.2 x))
      map_one' := by
        ext x <;> rfl
      map_mul' := fun σ τ ↦ by
        ext x <;> rfl }
  refine MulEquiv.ofBijective f ⟨fun σ τ h ↦ ?_, fun ⟨u, v⟩ ↦ ?_⟩
  · apply Subtype.ext
    ext x
    by_cases hx : x ∈ A
    · have h1 := congrArg (fun p : Equiv.Perm A × Equiv.Perm (Aᶜ : Set Ω) ↦ (p.1 ⟨x, hx⟩ : Ω)) h
      simpa [f] using h1
    · have h1 := congrArg (fun p : Equiv.Perm A × Equiv.Perm (Aᶜ : Set Ω) ↦ (p.2 ⟨x, hx⟩ : Ω)) h
      simpa [f] using h1
  · let π : Equiv.Perm Ω := Equiv.Perm.subtypeCongrHom (· ∈ A) (u, v)
    have hπ : π ∈ MulAction.stabilizer (Equiv.Perm Ω) A := by
      rw [MulAction.mem_stabilizer_set]
      intro x
      by_cases hx : x ∈ A
      · have hpx : π x = (u ⟨x, hx⟩ : Ω) := by simp [π, hx]
        rw [Equiv.Perm.smul_def, hpx]
        exact iff_of_true (u ⟨x, hx⟩).2 hx
      · have hpx : π x = (v ⟨x, hx⟩ : Ω) := by simp [π, hx]
        rw [Equiv.Perm.smul_def, hpx]
        exact iff_of_false (v ⟨x, hx⟩).2 hx
    refine ⟨⟨π, hπ⟩, ?_⟩
    ext x
    · have hx : x.1 ∈ A := x.2
      simp [f, π, hx]
    · have hx : x.1 ∉ A := x.2
      simp [f, π, hx]

/-- The pointwise fixer `fixingSubgroup (Equiv.Perm Ω) Aᶜ` is isomorphic to `Equiv.Perm A`. -/
def fixingSubgroupComplMulEquiv {Ω : Type*} (A : Set Ω) :
    fixingSubgroup (Equiv.Perm Ω) Aᶜ ≃* Equiv.Perm A := by
  classical
  have hmem : ∀ (σ : Equiv.Perm Ω),
      σ ∈ fixingSubgroup (Equiv.Perm Ω) Aᶜ → ∀ x, σ x ∈ A ↔ x ∈ A := by
    intro σ hσ x
    rw [_root_.mem_fixingSubgroup_iff] at hσ
    by_cases hx : x ∈ A
    · refine iff_of_true ?_ hx
      by_contra hxa
      have hfix := hσ (σ x) hxa
      rw [Equiv.Perm.smul_def] at hfix
      exact hxa ((σ.injective hfix).symm ▸ hx)
    · refine iff_of_false ?_ hx
      intro hσx
      have hfix := hσ x hx
      rw [Equiv.Perm.smul_def] at hfix
      exact hx (hfix ▸ hσx)
  let f : fixingSubgroup (Equiv.Perm Ω) Aᶜ →* Equiv.Perm A :=
    { toFun := fun σ ↦ σ.1.subtypePerm (hmem σ.1 σ.2)
      map_one' := by ext x; rfl
      map_mul' := fun σ τ ↦ by ext x; rfl }
  refine MulEquiv.ofBijective f ⟨fun σ τ h ↦ ?_, fun u ↦ ?_⟩
  · apply Subtype.ext
    ext x
    by_cases hx : x ∈ A
    · have h1 := congrArg (fun p : Equiv.Perm A ↦ (p ⟨x, hx⟩ : Ω)) h
      simpa [f] using h1
    · have hσx : σ.1 x = x := by
        simpa [Equiv.Perm.smul_def] using (_root_.mem_fixingSubgroup_iff (Equiv.Perm Ω)).mp σ.2 x hx
      have hτx : τ.1 x = x := by
        simpa [Equiv.Perm.smul_def] using (_root_.mem_fixingSubgroup_iff (Equiv.Perm Ω)).mp τ.2 x hx
      rw [hσx, hτx]
  · let π : Equiv.Perm Ω := Equiv.Perm.ofSubtype u
    have hπ : π ∈ fixingSubgroup (Equiv.Perm Ω) Aᶜ := by
      rw [_root_.mem_fixingSubgroup_iff]
      intro y hy
      exact Equiv.Perm.ofSubtype_apply_of_not_mem u hy
    refine ⟨⟨π, hπ⟩, ?_⟩
    ext x
    exact Equiv.Perm.ofSubtype_apply_of_mem u x.2

/-- For a finite set `Ω` and `A : Set Ω` with `2 ≤ A.ncard`, the index of
`fixingSubgroup (Equiv.Perm Ω) Aᶜ` inside its normalizer equals `Nat.factorial Aᶜ.ncard`. -/
theorem relIndex_normalizer_fixingSubgroup_compl {Ω : Type*} [Finite Ω] {A : Set Ω}
    (hA : 2 ≤ A.ncard) :
    (fixingSubgroup (Equiv.Perm Ω) Aᶜ).relIndex
        (Subgroup.normalizer (fixingSubgroup (Equiv.Perm Ω) Aᶜ : Set (Equiv.Perm Ω))) =
      Nat.factorial Aᶜ.ncard := by
  rw [normalizer_fixingSubgroup_compl hA]
  let H := fixingSubgroup (Equiv.Perm Ω) Aᶜ
  let N := MulAction.stabilizer (Equiv.Perm Ω) A
  have hHN : H ≤ N := by
    dsimp only [H, N]
    rw [← normalizer_fixingSubgroup_compl hA]
    exact Subgroup.le_normalizer
  have hm := Subgroup.relIndex_mul_card (H := H) (K := N)
  rw [inf_of_le_left hHN] at hm
  have hcardH : Nat.card H = Nat.factorial A.ncard := by
    rw [Nat.card_congr (fixingSubgroupComplMulEquiv A).toEquiv, Nat.card_perm,
      Nat.card_coe_set_eq]
  have hcardN : Nat.card N = Nat.factorial A.ncard * Nat.factorial Aᶜ.ncard := by
    rw [Nat.card_congr (stabilizerPermMulEquivProd A).toEquiv, Nat.card_prod,
      Nat.card_perm, Nat.card_perm, Nat.card_coe_set_eq, Nat.card_coe_set_eq]
  dsimp only [H, N] at hm
  rw [hcardH, hcardN, mul_comm _ Aᶜ.ncard.factorial] at hm
  exact Nat.mul_right_cancel (Nat.factorial_pos _) hm

/-- For a finite set `Ω` and `s : Set Ω` with `s = ∅ ∨ 2 ≤ sᶜ.ncard`, the index of
`fixingSubgroup (Equiv.Perm Ω) s` inside its normalizer equals `Nat.factorial s.ncard`. -/
theorem relIndex_normalizer_fixingSubgroup {Ω : Type*} [Finite Ω] {s : Set Ω}
    (hs : s = ∅ ∨ 2 ≤ sᶜ.ncard) :
    (fixingSubgroup (Equiv.Perm Ω) s).relIndex
        (Subgroup.normalizer (fixingSubgroup (Equiv.Perm Ω) s : Set (Equiv.Perm Ω))) =
      Nat.factorial s.ncard := by
  rcases hs with rfl | hs2
  · simp [fixingSubgroup_empty]
  · have h := relIndex_normalizer_fixingSubgroup_compl (A := sᶜ) hs2
    simpa [compl_compl] using h

/-- Counterexample showing that the `2 ≤ A.ncard` condition in `normalizer_fixingSubgroup_compl`
and `relIndex_normalizer_fixingSubgroup_compl` is sharp: for `Ω = Fin 3` and `A = {0}`, `A` is a
proper nonempty subset of `Fin 3`, yet the normalizer of `fixingSubgroup (Equiv.Perm (Fin 3)) Aᶜ`
is `⊤` (not `MulAction.stabilizer (Equiv.Perm (Fin 3)) A`), and its relative index is
`6 ≠ 2 = Nat.factorial Aᶜ.ncard`. -/
theorem fixingSubgroup_compl_singleton_counterexample :
    ({0} : Set (Fin 3)).Nonempty ∧ ({0} : Set (Fin 3)) ≠ Set.univ ∧
      Subgroup.normalizer
        (fixingSubgroup (Equiv.Perm (Fin 3)) ({0} : Set (Fin 3))ᶜ : Set (Equiv.Perm (Fin 3))) = ⊤ ∧
      Subgroup.normalizer
        (fixingSubgroup (Equiv.Perm (Fin 3)) ({0} : Set (Fin 3))ᶜ : Set (Equiv.Perm (Fin 3))) ≠
        MulAction.stabilizer (Equiv.Perm (Fin 3)) ({0} : Set (Fin 3)) ∧
      (fixingSubgroup (Equiv.Perm (Fin 3)) ({0} : Set (Fin 3))ᶜ).relIndex
        (Subgroup.normalizer
          (fixingSubgroup (Equiv.Perm (Fin 3)) ({0} : Set (Fin 3))ᶜ :
            Set (Equiv.Perm (Fin 3)))) = 6 ∧
      Nat.factorial ({0} : Set (Fin 3))ᶜ.ncard = 2 := by
  have hne : ({0} : Set (Fin 3)).Nonempty := Set.singleton_nonempty 0
  have hnu : ({0} : Set (Fin 3)) ≠ Set.univ := by
    intro h
    have : (1 : Fin 3) ∈ ({0} : Set (Fin 3)) := h ▸ Set.mem_univ 1
    simp at this
  have hbot : fixingSubgroup (Equiv.Perm (Fin 3)) ({0} : Set (Fin 3))ᶜ = ⊥ := by
    rw [eq_bot_iff]
    intro σ hσ
    rw [_root_.mem_fixingSubgroup_iff] at hσ
    have h1 : σ 1 = 1 := hσ 1 (by simp)
    have h2 : σ 2 = 2 := hσ 2 (by simp)
    refine Equiv.Perm.ext fun x ↦ ?_
    match x with
    | 0 =>
      match h0 : σ 0 with
      | 0 => rfl
      | 1 => exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
      | 2 => exact absurd (σ.injective (h0.trans h2.symm)) (by decide)
    | 1 => exact h1
    | 2 => exact h2
  have hnorm_top :
      Subgroup.normalizer
        (fixingSubgroup (Equiv.Perm (Fin 3)) ({0} : Set (Fin 3))ᶜ :
          Set (Equiv.Perm (Fin 3))) = ⊤ := by
    rw [hbot, Subgroup.normalizer_eq_top]
  have hstab_ne :
      Subgroup.normalizer
        (fixingSubgroup (Equiv.Perm (Fin 3)) ({0} : Set (Fin 3))ᶜ :
          Set (Equiv.Perm (Fin 3))) ≠
        MulAction.stabilizer (Equiv.Perm (Fin 3)) ({0} : Set (Fin 3)) := by
    rw [hnorm_top]
    intro h
    have hswap : Equiv.swap (0 : Fin 3) 1 ∈
        MulAction.stabilizer (Equiv.Perm (Fin 3)) ({0} : Set (Fin 3)) := h ▸ Subgroup.mem_top _
    rw [MulAction.mem_stabilizer_set] at hswap
    have := (hswap 1).mp (by simp)
    simp at this
  have hrel :
      (fixingSubgroup (Equiv.Perm (Fin 3)) ({0} : Set (Fin 3))ᶜ).relIndex
        (Subgroup.normalizer
          (fixingSubgroup (Equiv.Perm (Fin 3)) ({0} : Set (Fin 3))ᶜ :
            Set (Equiv.Perm (Fin 3)))) = 6 := by
    rw [hnorm_top, hbot, Subgroup.relIndex_top_right, Subgroup.index_bot, Nat.card_perm,
      Nat.card_fin]
    decide
  have hcompl_card : ({0} : Set (Fin 3))ᶜ.ncard = 2 := by
    have := Set.ncard_add_ncard_compl ({0} : Set (Fin 3))
    rw [Nat.card_fin, Set.ncard_singleton] at this
    omega
  refine ⟨hne, hnu, hnorm_top, hstab_ne, hrel, by rw [hcompl_card]; decide⟩

end PermutationNormalizer

section TheoremThree

private theorem mem_fixingSubgroup_adjoin_iff {K E : Type*} [Field K] [Field E] [Algebra K E]
    (s : Set E) (σ : Gal(E/K)) :
    σ ∈ (IntermediateField.adjoin K s).fixingSubgroup ↔ ∀ x ∈ s, σ x = x := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  refine ⟨fun h x hx ↦ h x (IntermediateField.subset_adjoin K s hx), fun h x hx ↦ ?_⟩
  induction hx using IntermediateField.adjoin_induction with
  | mem y hy => exact h y hy
  | algebraMap c => exact σ.commutes c
  | add a b _ _ ha hb => rw [map_add, ha, hb]
  | mul a b _ _ ha hb => rw [map_mul, ha, hb]
  | inv a _ ha => rw [map_inv₀, ha]

private theorem hasFullSymmetricGaloisGroup_of_nonempty_mulEquiv_perm {K : Type*} [Field K]
    {f : K[X]} {n : ℕ} (hsep : f.Separable) (hdeg : f.natDegree = n)
    (hgal : Nonempty (f.Gal ≃* Equiv.Perm (Fin n))) :
    f.HasFullSymmetricGaloisGroup := by
  obtain ⟨e⟩ := hgal
  rw [Polynomial.hasFullSymmetricGaloisGroup_iff_natCard_gal_eq_factorial_natDegree hsep,
    Nat.card_congr e.toEquiv, Nat.card_perm, Nat.card_fin, hdeg]

private def rootSetActionHom (K : Type*) [Field K] (f : K[X]) :
    Gal(f.SplittingField/K) →* Equiv.Perm (f.rootSet f.SplittingField) :=
  MulAction.toPermHom Gal(f.SplittingField/K) (f.rootSet f.SplittingField)

private theorem rootSetActionHom_injective (K : Type*) [Field K] (f : K[X]) :
    Function.Injective (rootSetActionHom K f) := by
  rw [injective_iff_map_eq_one]
  intro σ hσ
  refine AlgEquiv.ext fun x ↦
    (AlgHom.mem_equalizer σ.toAlgHom (AlgEquiv.refl : Gal(f.SplittingField/K)).toAlgHom x).mp
      ((SetLike.ext_iff.mp ?_ x).mpr Algebra.mem_top)
  rw [eq_top_iff, ← SplittingField.adjoin_rootSet, Algebra.adjoin_le_iff]
  intro r hr
  exact congrArg Subtype.val (Equiv.Perm.ext_iff.mp hσ ⟨r, hr⟩)

private def rootSetActionEquiv {K : Type*} [Field K] {f : K[X]}
    (hgal : f.HasFullSymmetricGaloisGroup) :
    Gal(f.SplittingField/K) ≃* Equiv.Perm (f.rootSet f.SplittingField) :=
  MulEquiv.ofBijective (rootSetActionHom K f) <| by
    have hsep : f.Separable := hgal.separable
    have : IsGalois K f.SplittingField := IsGalois.of_separable_splitting_field hsep
    have hcardGal : Nat.card Gal(f.SplittingField/K) = Nat.card f.Gal := by
      rw [IsGalois.card_aut_eq_finrank K f.SplittingField,
        ← Polynomial.Gal.card_of_separable hsep]
    have hcardPerm :
        Nat.card (Equiv.Perm (f.rootSet f.SplittingField)) = f.natDegree.factorial := by
      rw [Nat.card_perm, Nat.card_eq_fintype_card,
        Polynomial.card_rootSet_eq_natDegree hsep (SplittingField.splits f)]
    have hcardEq : Nat.card Gal(f.SplittingField/K) =
        Nat.card (Equiv.Perm (f.rootSet f.SplittingField)) := by
      rw [hcardGal, hcardPerm]
      exact (Polynomial.hasFullSymmetricGaloisGroup_iff_natCard_gal_eq_factorial_natDegree hsep).mp
        hgal
    exact (Nat.bijective_iff_injective_and_card (rootSetActionHom K f)).mpr
      ⟨rootSetActionHom_injective K f, hcardEq⟩

private theorem map_adjoin_fixingSubgroup_galActionHom {K : Type*} [Field K] {f : K[X]}
    (hgal : f.HasFullSymmetricGaloisGroup) (s : Set f.SplittingField)
    (hs_sub : s ⊆ f.rootSet f.SplittingField) :
    (IntermediateField.adjoin K s).fixingSubgroup.map (rootSetActionEquiv hgal).toMonoidHom =
      fixingSubgroup (Equiv.Perm (f.rootSet f.SplittingField))
        (Subtype.val ⁻¹' s : Set (f.rootSet f.SplittingField)) := by
  let φ := rootSetActionEquiv hgal
  ext π
  rw [Subgroup.mem_map_equiv, mem_fixingSubgroup_adjoin_iff, _root_.mem_fixingSubgroup_iff]
  constructor
  · intro h y hy
    apply Subtype.ext
    have h1 : ((π y : f.rootSet f.SplittingField) : f.SplittingField) =
        (φ.symm π) (y : f.SplittingField) := by
      have hact : ((φ (φ.symm π) y : f.rootSet f.SplittingField) : f.SplittingField) =
          (φ.symm π) (y : f.SplittingField) := rfl
      rwa [φ.apply_symm_apply] at hact
    change ((π y : f.rootSet f.SplittingField) : f.SplittingField) = (y : f.SplittingField)
    rw [h1]
    exact h y.1 hy
  · intro h x hx
    have hx' : x ∈ f.rootSet f.SplittingField := hs_sub hx
    have h1 := h ⟨x, hx'⟩ hx
    have h2 : ((π ⟨x, hx'⟩ : f.rootSet f.SplittingField) : f.SplittingField) =
        (φ.symm π) x := by
      have hact : ((φ (φ.symm π) ⟨x, hx'⟩ : f.rootSet f.SplittingField) : f.SplittingField) =
          (φ.symm π) x := rfl
      rwa [φ.apply_symm_apply] at hact
    rw [← h2]
    exact congrArg Subtype.val h1

private theorem ncard_preimage_rootSet {K : Type*} [Field K] {f : K[X]} {n : ℕ}
    (hsep : f.Separable) (hdeg : f.natDegree = n) {s : Set f.SplittingField}
    (hs_sub : s ⊆ f.rootSet f.SplittingField) :
    Nat.card (f.rootSet f.SplittingField) = n ∧
      (Subtype.val ⁻¹' s : Set (f.rootSet f.SplittingField)).ncard = s.ncard ∧
      ((Subtype.val ⁻¹' s : Set (f.rootSet f.SplittingField))ᶜ).ncard = n - s.ncard := by
  have hroots : Nat.card (f.rootSet f.SplittingField) = n := by
    rw [Nat.card_eq_fintype_card,
      Polynomial.card_rootSet_eq_natDegree hsep (SplittingField.splits f), hdeg]
  have hs0 : (Subtype.val ⁻¹' s : Set (f.rootSet f.SplittingField)).ncard = s.ncard := by
    have himg : Subtype.val '' (Subtype.val ⁻¹' s : Set (f.rootSet f.SplittingField)) = s :=
      Set.image_preimage_eq_iff.mpr (by simpa using hs_sub)
    have hnc := Set.ncard_image_of_injective
      (Subtype.val ⁻¹' s : Set (f.rootSet f.SplittingField)) Subtype.coe_injective
    rw [himg] at hnc
    exact hnc.symm
  have hs0c : ((Subtype.val ⁻¹' s : Set (f.rootSet f.SplittingField))ᶜ).ncard = n - s.ncard := by
    have := Set.ncard_add_ncard_compl (Subtype.val ⁻¹' s : Set (f.rootSet f.SplittingField))
    rw [hroots, hs0] at this
    omega
  exact ⟨hroots, hs0, hs0c⟩

/-- Degree of the extension obtained by adjoining any `k`-element subset of roots of an irreducible
separable degree-`n` polynomial with full symmetric Galois group: `[L_k : K] = n! / (n - k)!`. -/
theorem finrank_adjoin_roots_of_hasFullSymmetricGaloisGroup {K : Type*} [Field K] {f : K[X]}
    {n k : ℕ} (hsep : f.Separable) (hdeg : f.natDegree = n)
    (hgal : f.HasFullSymmetricGaloisGroup) {s : Set f.SplittingField}
    (hs_sub : s ⊆ f.rootSet f.SplittingField) (hs_card : s.ncard = k) :
    Module.finrank K (IntermediateField.adjoin K s) = Nat.factorial n / Nat.factorial (n - k) := by
  have : IsGalois K f.SplittingField := IsGalois.of_separable_splitting_field hsep
  let φ := rootSetActionEquiv hgal
  let s₀ : Set (f.rootSet f.SplittingField) := Subtype.val ⁻¹' s
  obtain ⟨hroots_card, hs₀_card, hs₀c_card⟩ := ncard_preimage_rootSet hsep hdeg hs_sub
  rw [hs_card] at hs₀_card hs₀c_card
  let H := (IntermediateField.adjoin K s).fixingSubgroup
  let H' := H.map φ.toMonoidHom
  have hH'_eq : H' = fixingSubgroup (Equiv.Perm (f.rootSet f.SplittingField)) s₀ :=
    map_adjoin_fixingSubgroup_galActionHom hgal s hs_sub
  have hH'_card : Nat.card H' = Nat.factorial (n - k) := by
    rw [hH'_eq, ← compl_compl s₀,
      Nat.card_congr (fixingSubgroupComplMulEquiv (s₀ᶜ)).toEquiv, Nat.card_perm,
      Nat.card_coe_set_eq, hs₀c_card]
  have hm := H'.card_mul_index
  have hidx : H'.index = H.index := Subgroup.index_map_equiv H φ
  rw [hH'_card, hidx, Nat.card_perm, hroots_card] at hm
  rw [IntermediateField.finrank_eq_fixingSubgroup_index f.SplittingField
    (IntermediateField.adjoin K s)]
  exact Nat.eq_div_of_mul_eq_right (Nat.factorial_pos _).ne' hm

/-- Extension-level cluster size of adjoining `k` roots of a polynomial with full symmetric Galois
group under the sharp condition `k = 0 ∨ k + 2 ≤ n`: `extensionClusterSize K L_k = k!`. -/
theorem extensionClusterSize_adjoin_roots_of_hasFullSymmetricGaloisGroup {K : Type*} [Field K]
    {f : K[X]} {n k : ℕ} (hsep : f.Separable) (hdeg : f.natDegree = n)
    (hgal : f.HasFullSymmetricGaloisGroup) {s : Set f.SplittingField}
    (hs_sub : s ⊆ f.rootSet f.SplittingField) (hs_card : s.ncard = k)
    (hk : k = 0 ∨ k + 2 ≤ n) :
    extensionClusterSize K (IntermediateField.adjoin K s) = Nat.factorial k := by
  have : IsGalois K f.SplittingField := IsGalois.of_separable_splitting_field hsep
  let φ := rootSetActionEquiv hgal
  let s₀ : Set (f.rootSet f.SplittingField) := Subtype.val ⁻¹' s
  obtain ⟨_, hs₀_card, hs₀c_card⟩ := ncard_preimage_rootSet hsep hdeg hs_sub
  rw [hs_card] at hs₀_card hs₀c_card
  rw [extensionClusterSize_eq_relIndex_normalizer_of_isGalois (IntermediateField.adjoin K s)]
  let H := (IntermediateField.adjoin K s).fixingSubgroup
  change H.relIndex (Subgroup.normalizer (H : Set Gal(f.SplittingField/K))) = Nat.factorial k
  rw [← relIndex_normalizer_map_equiv φ H, map_adjoin_fixingSubgroup_galActionHom hgal s hs_sub]
  have hs₀_cond : s₀ = ∅ ∨ 2 ≤ s₀ᶜ.ncard := by
    rcases hk with rfl | hk2
    · left
      exact (Set.ncard_eq_zero (Set.toFinite s₀)).mp hs₀_card
    · right
      dsimp only [s₀]
      omega
  rw [relIndex_normalizer_fixingSubgroup hs₀_cond, hs₀_card]

/-- Over a perfect field `K`, for an irreducible polynomial `f` of degree `n` with full symmetric
Galois group and `k = 0 ∨ k + 2 ≤ n`, the field `L_k = IntermediateField.adjoin K s` obtained by
adjoining any `k` roots of `f` has degree `n! / (n - k)!` and extension cluster size `k!`, and
every primitive element `γ` of `L_k` has minimal polynomial of degree `n! / (n - k)!` and
`polyClusterSize = k!`. -/
theorem theorem3_adjoin_k_roots_hasFullSymmetricGaloisGroup {K : Type*} [Field K] [PerfectField K]
    {f : K[X]} {n k : ℕ} (hf : Irreducible f) (hdeg : f.natDegree = n)
    (hgal : f.HasFullSymmetricGaloisGroup) {s : Set f.SplittingField}
    (hs_sub : s ⊆ f.rootSet f.SplittingField) (hs_card : s.ncard = k)
    (hk : k = 0 ∨ k + 2 ≤ n) :
    let Lk := IntermediateField.adjoin K s
    Module.finrank K Lk = Nat.factorial n / Nat.factorial (n - k) ∧
      extensionClusterSize K Lk = Nat.factorial k ∧
      ∀ {γ : Lk}, K⟮γ⟯ = ⊤ →
        (minpoly K γ).natDegree = Nat.factorial n / Nat.factorial (n - k) ∧
          polyClusterSize K (minpoly K γ) = Nat.factorial k := by
  have hsep : f.Separable := PerfectField.separable_of_irreducible hf
  have : IsGalois K f.SplittingField := IsGalois.of_separable_splitting_field hsep
  have hfin : Module.finrank K (IntermediateField.adjoin K s) =
      Nat.factorial n / Nat.factorial (n - k) :=
    finrank_adjoin_roots_of_hasFullSymmetricGaloisGroup hsep hdeg hgal hs_sub hs_card
  have hext : extensionClusterSize K (IntermediateField.adjoin K s) = Nat.factorial k :=
    extensionClusterSize_adjoin_roots_of_hasFullSymmetricGaloisGroup hsep hdeg hgal hs_sub hs_card
      hk
  refine ⟨hfin, hext, fun {γ} hγ ↦ ?_⟩
  have : Algebra.IsSeparable K (IntermediateField.adjoin K s) :=
    Algebra.isSeparable_tower_bot_of_isSeparable K (IntermediateField.adjoin K s) f.SplittingField
  have hγ_int : IsIntegral K γ := Algebra.IsIntegral.isIntegral γ
  have hdeg_γ : (minpoly K γ).natDegree = Nat.factorial n / Nat.factorial (n - k) := by
    rw [← IntermediateField.adjoin.finrank hγ_int, hγ, IntermediateField.finrank_top', hfin]
  have hpcs_γ : polyClusterSize K (minpoly K γ) = Nat.factorial k := by
    rw [← extensionClusterSize_eq_polyClusterSize_minpoly hγ, hext]
  exact ⟨hdeg_γ, hpcs_γ⟩

/-- Over a perfect field `K`, for an irreducible polynomial `f` of degree `n` with Galois group
isomorphic to `Equiv.Perm (Fin n)` and `k = 0 ∨ k + 2 ≤ n`, the field `L_k = adjoin K s`
obtained by adjoining `k` roots has degree `n! / (n - k)!` and extension cluster size `k!`, and
every primitive element `γ` of `L_k` has minimal polynomial of degree `n! / (n - k)!` and
`polyClusterSize = k!`. -/
theorem theorem3_adjoin_k_roots {K : Type*} [Field K] [PerfectField K] {f : K[X]} {n k : ℕ}
    (hf : Irreducible f) (hdeg : f.natDegree = n)
    (hgal : Nonempty (f.Gal ≃* Equiv.Perm (Fin n))) {s : Set f.SplittingField}
    (hs_sub : s ⊆ f.rootSet f.SplittingField) (hs_card : s.ncard = k)
    (hk : k = 0 ∨ k + 2 ≤ n) :
    let Lk := IntermediateField.adjoin K s
    Module.finrank K Lk = Nat.factorial n / Nat.factorial (n - k) ∧
      extensionClusterSize K Lk = Nat.factorial k ∧
      ∀ {γ : Lk}, K⟮γ⟯ = ⊤ →
        (minpoly K γ).natDegree = Nat.factorial n / Nat.factorial (n - k) ∧
          polyClusterSize K (minpoly K γ) = Nat.factorial k :=
  theorem3_adjoin_k_roots_hasFullSymmetricGaloisGroup hf hdeg
    (hasFullSymmetricGaloisGroup_of_nonempty_mulEquiv_perm
      (PerfectField.separable_of_irreducible hf) hdeg hgal)
    hs_sub hs_card hk

/-- Over a perfect field `K`, given an irreducible polynomial `f` of degree `n` with Galois group
`Equiv.Perm (Fin n)` and `k = 0 ∨ k + 2 ≤ n`, there exists an irreducible polynomial `g : K[X]` of
degree `n! / (n - k)!` with `polyClusterSize K g = k!`. -/
theorem exists_irred_polyClusterSize_factorial {K : Type*} [Field K] [PerfectField K] {f : K[X]}
    {n k : ℕ} (hf : Irreducible f) (hdeg : f.natDegree = n)
    (hgal : Nonempty (f.Gal ≃* Equiv.Perm (Fin n))) (hk : k = 0 ∨ k + 2 ≤ n) :
    ∃ g : K[X], Irreducible g ∧ g.natDegree = Nat.factorial n / Nat.factorial (n - k) ∧
      polyClusterSize K g = Nat.factorial k := by
  have hsep : f.Separable := PerfectField.separable_of_irreducible hf
  have hkn : k ≤ n := by omega
  have hroots_card : (f.rootSet f.SplittingField).ncard = n := by
    rw [← Set.fintypeCard_eq_ncard,
      Polynomial.card_rootSet_eq_natDegree hsep (SplittingField.splits f), hdeg]
  obtain ⟨s, hs_sub, hs_card⟩ := Set.exists_subset_card_eq (hkn.trans_eq hroots_card.symm)
  have hthm := theorem3_adjoin_k_roots hf hdeg hgal hs_sub hs_card hk
  let Lk := IntermediateField.adjoin K s
  have : IsGalois K f.SplittingField := IsGalois.of_separable_splitting_field hsep
  have : Algebra.IsSeparable K Lk :=
    Algebra.isSeparable_tower_bot_of_isSeparable K Lk f.SplittingField
  obtain ⟨γ, hγ⟩ := Field.exists_primitive_element K Lk
  obtain ⟨hdeg_g, hpcs_g⟩ := hthm.2.2 hγ
  have hγ_int : IsIntegral K γ := Algebra.IsIntegral.isIntegral γ
  exact ⟨minpoly K γ, minpoly.irreducible hγ_int, hdeg_g, hpcs_g⟩

/-- `X ^ 3 - 2 : ℚ[X]` has full symmetric Galois group `S₃`. -/
theorem hasFullSymmetricGaloisGroup_X_pow_three_sub_two :
    (X ^ 3 - 2 : ℚ[X]).HasFullSymmetricGaloisGroup := by
  have hlbl := TauCeti.hasGaloisLabel_X_pow_three_sub_two
  have hsep : (X ^ 3 - 2 : ℚ[X]).Separable := hlbl.separable
  have hdeg : (X ^ 3 - 2 : ℚ[X]).natDegree = 3 := by compute_degree!
  rw [Polynomial.hasFullSymmetricGaloisGroup_iff_natCard_gal_eq_factorial_natDegree hsep,
    TauCeti.natCard_gal_X_pow_three_sub_two, hdeg]
  decide

/-- For `f = X ^ 3 - 2 : ℚ[X]`, adjoining any two distinct roots of `f` in `f.SplittingField`
generates the entire splitting field `⊤`. -/
theorem adjoin_two_roots_X_pow_three_sub_two_eq_top {s : Set (X ^ 3 - 2 : ℚ[X]).SplittingField}
    (hs_sub : s ⊆ (X ^ 3 - 2 : ℚ[X]).rootSet (X ^ 3 - 2 : ℚ[X]).SplittingField)
    (hs_card : s.ncard = 2) :
    IntermediateField.adjoin ℚ s = ⊤ := by
  have hdeg : (X ^ 3 - 2 : ℚ[X]).natDegree = 3 := by compute_degree!
  let f : ℚ[X] := X ^ 3 - 2
  have hgal := hasFullSymmetricGaloisGroup_X_pow_three_sub_two
  have hsep : f.Separable := hgal.separable
  have : IsGalois ℚ f.SplittingField := IsGalois.of_separable_splitting_field hsep
  have hfin := finrank_adjoin_roots_of_hasFullSymmetricGaloisGroup hsep hdeg hgal hs_sub hs_card
  have htop_fin : Module.finrank ℚ f.SplittingField = 6 := by
    rw [← Polynomial.Gal.card_of_separable hsep, TauCeti.natCard_gal_X_pow_three_sub_two]
  have hfin6 : Module.finrank ℚ (IntermediateField.adjoin ℚ s) = 6 := by
    rw [hfin]
    decide
  exact IntermediateField.eq_of_le_of_finrank_le le_top (by
    rw [IntermediateField.finrank_top', htop_fin, hfin6])

/-- Counterexample showing that the `k = 0 ∨ k + 2 ≤ n` condition in
`extensionClusterSize_adjoin_roots_of_hasFullSymmetricGaloisGroup` and `theorem3_adjoin_k_roots`
is sharp: for `K = ℚ`, `n = 3`, `k = 2`, and `f = X ^ 3 - 2 : ℚ[X]`, `f` is irreducible of degree
`3` with full symmetric Galois group `S₃`, any `2`-element subset `s` of roots generates the
entire splitting field `⊤`, and every primitive element `γ` of `ℚ⟮s⟯` has minimal polynomial of
degree `6 = 3! / (3 - 2)!` with `polyClusterSize ℚ (minpoly ℚ γ) = 6 ≠ 2 = Nat.factorial 2`. -/
theorem theorem3_k_eq_n_sub_one_counterexample :
    let f : ℚ[X] := X ^ 3 - 2
    Irreducible f ∧ f.natDegree = 3 ∧ f.HasFullSymmetricGaloisGroup ∧
      (∃ s : Set f.SplittingField, s ⊆ f.rootSet f.SplittingField ∧ s.ncard = 2) ∧
      ∀ {s : Set f.SplittingField}, s ⊆ f.rootSet f.SplittingField → s.ncard = 2 →
        let L₂ := IntermediateField.adjoin ℚ s
        L₂ = ⊤ ∧ (∃ γ : L₂, ℚ⟮γ⟯ = ⊤) ∧
          ∀ {γ : L₂}, ℚ⟮γ⟯ = ⊤ →
            (minpoly ℚ γ).natDegree = Nat.factorial 3 / Nat.factorial (3 - 2) ∧
              polyClusterSize ℚ (minpoly ℚ γ) = 6 ∧
              polyClusterSize ℚ (minpoly ℚ γ) ≠ Nat.factorial 2 := by
  have hdeg : (X ^ 3 - 2 : ℚ[X]).natDegree = 3 := by compute_degree!
  let f : ℚ[X] := X ^ 3 - 2
  have hirr : Irreducible f := TauCeti.irreducible_X_pow_three_sub_two
  have hgal : f.HasFullSymmetricGaloisGroup := hasFullSymmetricGaloisGroup_X_pow_three_sub_two
  have hsep : f.Separable := hgal.separable
  have : IsGalois ℚ f.SplittingField := IsGalois.of_separable_splitting_field hsep
  have hroots_card : (f.rootSet f.SplittingField).ncard = 3 := by
    rw [← Set.fintypeCard_eq_ncard,
      Polynomial.card_rootSet_eq_natDegree hsep (SplittingField.splits f), hdeg]
  have hex_s : ∃ s : Set f.SplittingField, s ⊆ f.rootSet f.SplittingField ∧ s.ncard = 2 :=
    Set.exists_subset_card_eq (by rw [hroots_card]; decide)
  refine ⟨hirr, hdeg, hgal, hex_s, fun {s} hs_sub hs_card ↦ ?_⟩
  have hL₂_top : IntermediateField.adjoin ℚ s = ⊤ :=
    adjoin_two_roots_X_pow_three_sub_two_eq_top hs_sub hs_card
  let L₂ := IntermediateField.adjoin ℚ s
  have : Algebra.IsSeparable ℚ L₂ :=
    Algebra.isSeparable_tower_bot_of_isSeparable ℚ L₂ f.SplittingField
  have : IsGalois ℚ L₂ := by
    have heq : L₂ = ⊤ := hL₂_top
    rw [heq]
    exact IsGalois.of_algEquiv IntermediateField.topEquiv.symm
  have hfin6 : Module.finrank ℚ L₂ = 6 := by
    rw [finrank_adjoin_roots_of_hasFullSymmetricGaloisGroup hsep hdeg hgal hs_sub hs_card]
    decide
  refine ⟨hL₂_top, Field.exists_primitive_element ℚ L₂, fun {γ} hγ ↦ ?_⟩
  have hγ_int : IsIntegral ℚ γ := Algebra.IsIntegral.isIntegral γ
  have hdeg_γ : (minpoly ℚ γ).natDegree = 6 := by
    rw [← IntermediateField.adjoin.finrank hγ_int, hγ, IntermediateField.finrank_top', hfin6]
  have hpcs_γ : polyClusterSize ℚ (minpoly ℚ γ) = 6 := by
    rw [polyClusterSize_minpoly_eq_natDegree_of_isGalois hγ, hdeg_γ]
  refine ⟨by rw [hdeg_γ]; decide, hpcs_γ, by rw [hpcs_γ]; decide⟩

end TheoremThree

end

end Papers.arxiv_2310_13880
