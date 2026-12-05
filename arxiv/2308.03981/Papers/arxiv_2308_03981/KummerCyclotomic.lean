/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masao Okazaki, Kaoru Sano, "Northcott
   numbers for generalized weighted Weil heights", arXiv:2308.03981,
   https://arxiv.org/abs/2308.03981, DOI: https://doi.org/10.4064/aa230919-9-7. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2308.03981/README.md.
-/

public import PaperLib.NumberTheory.Height.NorthcottNumber
public import PaperLib.NumberTheory.Height.RelativeSilverman
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Papers.arxiv_2308_03981.Defs
public import Papers.arxiv_2308_03981.KummerTower

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.LinearDisjoint
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Papers.arxiv_2308_03981.GroupAndField
import TauCeti.NumberTheory.NumberField.Cyclotomic.Finrank
import TauCeti.NumberTheory.NumberField.Discriminant.OfIntegralBasis
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.PrimeIdeal

/-!
# Cyclotomic Disjointness, Relative Discriminants, and Prime Sequences (`arxiv-2308.03981`)

This module continues `Papers.«arxiv-2308.03981».KummerTower` for Section 4.3
(`\label{explicit}`, Remark 4.6, and `[Oka3, Lemma 3.2]`) of Masao Okazaki and Kaoru Sano,
*Northcott numbers for generalized weighted Weil heights* (`arXiv:2308.03981`, DOI
`10.4064/aa230919-9-7`).

All sequence-indexed definitions and theorems use **0-indexed** indices `i : ℕ`, so `d 0`, `p 0`,
`q 0`, `α 0` correspond to `d_1`, `p_1`, `q_1`, `α_1` in the paper.

## Main declarations

* `finrank_kummerField_adjoin_zeta`: cyclotomic disjointness `[K_i(ζ_{d_i}) : K_i] = d_i - 1`.
* `pow_mul_dvd_absNorm_relDiscr_kummer`: relative discriminant divisibility
  `(p_i q_i) ^ ([K_i : ℚ](d_i - 1)) ∣ N(d_{K_i(ζ_{d_i}^k α_i) / K_i})`.
* `deg_root_prod_kummer`: exact degree `deg((∏_{j ≤ i} α_j)^{1/N}) = N ∏_{j ≤ i} d_j`.
* `explicitDegBound`: the auxiliary degree sequence `D_i` (`∏_{j ≤ i} d_j` if `w → 0`, else `d_i`).
* `exists_explicit_prime_sequences`, `exists_explicit_prime_sequences_of_no_cond2`: existence of
  strictly increasing prime sequences `(d_i)`, `(p_i)`, `(q_i)` via Bertrand's postulate.
* `prime_seq_strict_and_distinct`, `boundedDegreeSet_kummerLimit_eq_iUnion`,
  `tendsto_weight_div_id_zero`, `tendsto_weight_mul_log_div_zero`,
  `eventually_not_dvd_discr_kummerField`, `kummer_shell_absLogHeight₁_gt`: Kummer limit union,
  asymptotic discriminant coprimality, and Silverman height lower bound on Kummer shells.

## Source correspondence

* `main.tex` (`arXiv:2308.03981`), Section 1 & Section 4.3:
  * Remark 1.6 (lines 268–271) & Remark 4.6 (lines 1064–1078):
    `explicitDegBound`, `exists_explicit_prime_sequences`,
    `exists_explicit_prime_sequences_of_no_cond2`.
  * Proof of Theorem 4.5 (lines 1139–1248, `[Oka3, Lemma 3.2]`):
    `finrank_kummerField_adjoin_zeta`, `pow_mul_dvd_absNorm_relDiscr_kummer`,
    `deg_root_prod_kummer`, `boundedDegreeSet_kummerLimit_eq_iUnion`,
    `eventually_not_dvd_discr_kummerField`, `kummer_shell_absLogHeight₁_gt`.
-/

public section

open Filter Height IntermediateField Module NumberField Polynomial
open scoped NumberField Topology

namespace Papers.arxiv_2308_03981

/-! ### Cyclotomic disjointness `[K_i(ζ_{d_i}) : K_i] = d_i - 1` -/

private lemma exists_galois_prime_subextension {Z : IntermediateField ℚ (AlgebraicClosure ℚ)}
    [FiniteDimensional ℚ Z] [IsGalois ℚ Z] [IsCyclic Gal(Z/ℚ)]
    {F : IntermediateField ℚ (AlgebraicClosure ℚ)} (hFZ : F ≤ Z) (hF_ne : F ≠ ⊥) :
    ∃ (E : IntermediateField ℚ (AlgebraicClosure ℚ)) (ℓ : ℕ),
      E ≤ F ∧ ℓ.Prime ∧ IsGalois ℚ E ∧ Module.finrank ℚ E = ℓ := by
  let F' : IntermediateField ℚ Z := F.restrict hFZ
  have hmapF' : IntermediateField.map Z.val F' = F := IntermediateField.lift_restrict hFZ
  have hF'_ne : F' ≠ ⊥ := fun hbot ↦ hF_ne <| by
    rw [← hmapF', hbot, IntermediateField.map_bot]
  have hF'_fin : 1 < Module.finrank ℚ F' := by
    have hpos : 0 < Module.finrank ℚ F' := Module.finrank_pos
    have hne1 : Module.finrank ℚ F' ≠ 1 := mt IntermediateField.finrank_eq_one_iff.mp hF'_ne
    omega
  have hcomm_Z : ∀ a b : Gal(Z/ℚ), a * b = b * a :=
    (IsCyclic.isMulCommutative (α := Gal(Z/ℚ))).is_comm.comm
  have : Subgroup.Normal F'.fixingSubgroup :=
    ⟨fun n hn g ↦ by rw [hcomm_Z g n, mul_inv_cancel_right]; exact hn⟩
  have : IsGalois ℚ F' := by
    have h := IsGalois.of_fixedField_normal_subgroup F'.fixingSubgroup
    rwa [IsGalois.fixedField_fixingSubgroup F'] at h
  have hcyc_F' : IsCyclic Gal(F'/ℚ) := by
    have : IsCyclic (Gal(Z/ℚ) ⧸ F'.fixingSubgroup) :=
      isCyclic_of_surjective (QuotientGroup.mk' F'.fixingSubgroup) (QuotientGroup.mk'_surjective _)
    have hcyc_fix : IsCyclic Gal(↥(IntermediateField.fixedField F'.fixingSubgroup)/ℚ) :=
      (MulEquiv.isCyclic (IsGalois.normalAutEquivQuotient F'.fixingSubgroup)).mp inferInstance
    rwa [IsGalois.fixedField_fixingSubgroup F'] at hcyc_fix
  have hcomm_F' : ∀ a b : Gal(F'/ℚ), a * b = b * a :=
    (IsCyclic.isMulCommutative (α := Gal(F'/ℚ))).is_comm.comm
  let m : ℕ := Nat.card Gal(F'/ℚ)
  have hm_eq : m = Module.finrank ℚ F' := IsGalois.card_aut_eq_finrank ℚ F'
  obtain ⟨ℓ, hℓ_prime, hℓ_dvd⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  obtain ⟨k, hm_mul⟩ := hℓ_dvd
  obtain ⟨g, hg⟩ := hcyc_F'
  have hord_g : orderOf g = m := orderOf_eq_card_of_forall_mem_zpowers hg
  let H : Subgroup Gal(F'/ℚ) := Subgroup.zpowers (g ^ ℓ)
  have : Subgroup.Normal H :=
    ⟨fun n hn x ↦ by rw [hcomm_F' x n, mul_inv_cancel_right]; exact hn⟩
  have hcard_H : Nat.card H = k := by
    rw [Nat.card_zpowers, orderOf_pow, hord_g, hm_mul, Nat.gcd_eq_right ⟨k, rfl⟩,
      Nat.mul_div_cancel_left _ hℓ_prime.pos]
  let E' : IntermediateField ℚ F' := IntermediateField.fixedField H
  have : IsGalois ℚ E' := IsGalois.of_fixedField_normal_subgroup H
  have hfin_E' : Module.finrank ℚ E' = ℓ := by
    have hmul := Module.finrank_mul_finrank ℚ E' F'
    rw [IntermediateField.finrank_fixedField_eq_card H, hcard_H, ← hm_eq, hm_mul] at hmul
    have hk_pos : 0 < k := by
      by_contra hk0; simp [show k = 0 by omega] at hm_mul; omega
    exact Nat.eq_of_mul_eq_mul_right hk_pos hmul
  let e_embed : F' →ₐ[ℚ] AlgebraicClosure ℚ := Z.val.comp F'.val
  let E : IntermediateField ℚ (AlgebraicClosure ℚ) := E'.map e_embed
  let iso : E' ≃ₐ[ℚ] E := E'.equivMap e_embed
  refine ⟨E, ℓ, ?_, hℓ_prime, IsGalois.of_algEquiv iso,
    iso.toLinearEquiv.finrank_eq.symm.trans hfin_E'⟩
  rintro x hx
  obtain ⟨y, _, rfl⟩ := (IntermediateField.mem_map E').mp hx
  exact hmapF' ▸ (IntermediateField.mem_map F').mpr ⟨y.1, y.2, rfl⟩

private lemma split_X_pow_sub_of_splits_minpoly
    {F K : IntermediateField ℚ (AlgebraicClosure ℚ)} (hFK : F ≤ K)
    {m : ℕ} (hm : 2 ≤ m) {a : AlgebraicClosure ℚ}
    (ha_pow : a ^ m ∈ F) (ha_ne : a ≠ 0)
    (hmin : minpoly F a = Polynomial.X ^ m - Polynomial.C (⟨a ^ m, ha_pow⟩ : F))
    (hsplits : ((minpoly F a).map (IntermediateField.inclusion hFK).toRingHom).Splits) :
    ∃ b ∈ K, b ≠ a ∧ b ^ m = a ^ m := by
  classical
  let P_F : F[X] := Polynomial.X ^ m - Polynomial.C (⟨a ^ m, ha_pow⟩ : F)
  let P_bar : (AlgebraicClosure ℚ)[X] := Polynomial.X ^ m - Polynomial.C (a ^ m)
  have hP_bar_eq : P_bar =
      (P_F.map (IntermediateField.inclusion hFK).toRingHom).map K.val.toRingHom := by
    simp [P_F, P_bar, Polynomial.map_sub, Polynomial.map_pow]
  have hsplits_PF : (P_F.map (IntermediateField.inclusion hFK).toRingHom).Splits := by
    dsimp only [P_F]; rwa [← hmin]
  have hsplits_bar : P_bar.Splits := hP_bar_eq ▸ hsplits_PF.map K.val.toRingHom
  have hP_bar_mon : P_bar.Monic := Polynomial.monic_X_pow_sub_C _ (by omega)
  have hnodup : P_bar.roots.Nodup := Polynomial.nodup_roots
    (Polynomial.separable_X_pow_sub_C (a ^ m)
      (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero m ha_ne))
  have hcard : P_bar.roots.card = m := by
    rw [Polynomial.splits_iff_card_roots.mp hsplits_bar, Polynomial.natDegree_X_pow_sub_C]
  have ha_root : a ∈ P_bar.roots := by rw [Polynomial.mem_roots hP_bar_mon.ne_zero]; simp [P_bar]
  have herase_ne : P_bar.roots.erase a ≠ 0 := fun h0 ↦ by
    have h := congrArg Multiset.card h0
    rw [Multiset.card_erase_of_mem ha_root, hcard, Nat.pred_eq_sub_one, Multiset.card_zero] at h
    omega
  obtain ⟨b, hb_erase⟩ := Multiset.exists_mem_of_ne_zero herase_ne
  have hb_root : b ∈ P_bar.roots := Multiset.mem_of_mem_erase hb_erase
  have hb_pow : b ^ m = a ^ m := by
    have hev := (Polynomial.mem_roots hP_bar_mon.ne_zero).mp hb_root
    simp only [P_bar, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C] at hev
    exact sub_eq_zero.mp hev
  have hb_in_K : b ∈ K := by
    have hP_K_roots : (P_F.map (IntermediateField.inclusion hFK).toRingHom).roots.card =
        (P_F.map (IntermediateField.inclusion hFK).toRingHom).natDegree :=
      Polynomial.splits_iff_card_roots.mp hsplits_PF
    rw [hP_bar_eq, ← Polynomial.roots_map_of_injective_of_card_eq_natDegree K.val.injective
      hP_K_roots] at hb_root
    obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp hb_root; exact y.2
  exact ⟨b, hb_in_K, (hnodup.mem_erase_iff.mp hb_erase).1, hb_pow⟩

section KummerCyclotomicSequence

variable {d p q : ℕ → ℕ} {α : ℕ → AlgebraicClosure ℚ}
  (hd_prime : ∀ i, (d i).Prime) (hd_strict : StrictMono d)
  (hp_prime : ∀ i, (p i).Prime) (hq_prime : ∀ i, (q i).Prime)
  (hα : ∀ i, (α i) ^ (d i) = (p i : AlgebraicClosure ℚ) / (q i : AlgebraicClosure ℚ))

include hd_prime hd_strict hp_prime hq_prime hα

private lemma finrank_adjoin_subset_eq_prod (hpq_ne : ∀ i, p i ≠ q i) (s : Finset ℕ) :
    Module.finrank ℚ (IntermediateField.adjoin ℚ (α '' (s : Set ℕ))) = ∏ j ∈ s, d j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, Set.image_empty, IntermediateField.adjoin_empty,
      IntermediateField.finrank_bot, Finset.prod_empty]
  | @insert a s ha ih =>
    rw [Finset.coe_insert, Set.image_insert_eq, Set.insert_eq, Set.union_comm,
      IntermediateField.adjoin_union, Finset.prod_insert ha]
    let A := IntermediateField.adjoin ℚ (α '' (s : Set ℕ))
    let B := IntermediateField.adjoin ℚ ({α a} : Set (AlgebraicClosure ℚ))
    have hB : Module.finrank ℚ B = d a := by
      rw [← deg_def]
      exact deg_kummer_root (hp_prime a) (hq_prime a) (hpq_ne a) (hd_prime a).one_le (hα a)
    have hcop : Nat.Coprime (Module.finrank ℚ A) (Module.finrank ℚ B) := by
      rw [ih, hB, Nat.coprime_prod_left_iff]
      exact fun j hj ↦ (Nat.coprime_primes (hd_prime j) (hd_prime a)).mpr
        (hd_strict.injective.ne (fun h ↦ ha (h ▸ hj)))
    rw [(IntermediateField.LinearDisjoint.of_finrank_coprime hcop).finrank_sup, ih, hB, mul_comm]

/-- **Cyclotomic disjointness**: for every `i : ℕ` and primitive `(d i)`-th root of unity
`ζ : AlgebraicClosure ℚ`, `[K_i(ζ) : K_i] = d i - 1`. -/
theorem finrank_kummerField_adjoin_zeta
    (hpq_distinct : ∀ i j, p i ≠ q j)
    (i : ℕ) {ζ : AlgebraicClosure ℚ} (hζ : IsPrimitiveRoot ζ (d i)) :
    Module.finrank (kummerField α i) ((kummerField α i)⟮ζ⟯) = d i - 1 := by
  have hpq_ne : ∀ j, p j ≠ q j := fun j ↦ hpq_distinct j j
  let K := kummerField α i
  let Z := IntermediateField.adjoin ℚ ({ζ} : Set (AlgebraicClosure ℚ))
  have : NeZero (d i) := ⟨(hd_prime i).ne_zero⟩
  have : IsCyclotomicExtension {d i} ℚ Z :=
    hζ.intermediateField_adjoin_isCyclotomicExtension (K := ℚ)
  have : IsGalois ℚ Z := IsCyclotomicExtension.isGalois (S := {d i}) (K := ℚ) (L := Z)
  have : FiniteDimensional ℚ Z := IsCyclotomicExtension.finiteDimensional (S := {d i}) (K := ℚ) Z
  have hZ_fin : Module.finrank ℚ Z = d i - 1 := by
    rw [IsPrimitiveRoot.finrank_adjoin_eq_totient hζ, Nat.totient_prime (hd_prime i)]
  have : IsCyclic Gal(Z/ℚ) := by
    have := ZMod.isCyclic_units_prime (hd_prime i)
    exact (MulEquiv.isCyclic (IsCyclotomicExtension.autEquivPow Z
      (Polynomial.cyclotomic.irreducible_rat (hd_prime i).pos))).mpr inferInstance
  have hinf_bot : Z ⊓ K = ⊥ := by
    by_contra hF_ne
    obtain ⟨E, ℓ, hEF, hℓ_prime, hgal_E, hE_fin⟩ :=
      exists_galois_prime_subextension inf_le_left hF_ne
    have hEK : E ≤ K := hEF.trans inf_le_right
    have hdvd_K : ℓ ∣ Module.finrank ℚ K :=
      hE_fin ▸ IntermediateField.finrank_dvd_of_le_right hEK
    rw [finrank_kummerField_eq_prod hd_prime hd_strict hp_prime hq_prime hα hpq_ne i] at hdvd_K
    obtain ⟨r, _, hr_dvd⟩ := (Nat.prime_iff.mp hℓ_prime).exists_mem_finset_dvd hdvd_K
    have hℓ_eq : ℓ = d r := (Nat.prime_dvd_prime_iff_eq hℓ_prime (hd_prime r)).mp hr_dvd
    rw [hℓ_eq] at hE_fin
    by_cases hd2 : d r = 2
    · have hr0 : r.val = 0 := by
        by_contra hne0
        have hlt := hd_strict (Nat.pos_of_ne_zero hne0); have h2 := (hd_prime 0).two_le; omega
      have hd0 : d 0 = 2 := by have : d r.val = d 0 := congrArg d hr0; omega
      have hi_pos : 1 ≤ i := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt)
      let K₁ := kummerField α 1
      have hK₁_le : K₁ ≤ K := kummerField_mono α hi_pos
      have hK₁_fin : Module.finrank ℚ K₁ = 2 := by
        rw [finrank_kummerField_eq_prod hd_prime hd_strict hp_prime hq_prime hα hpq_ne 1,
          Fin.prod_univ_one]
        exact hd0
      have hnot4_K : ¬ 4 ∣ Module.finrank ℚ K := by
        rw [finrank_kummerField_eq_prod hd_prime hd_strict hp_prime hq_prime hα hpq_ne i]
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
        rw [Fin.prod_univ_succ, Fin.val_zero, hd0]
        simp only [Fin.val_succ]
        have hodd_prod : Odd (∏ j : Fin k, d (j.val + 1)) :=
          Finset.prod_induction _ Odd (fun _ _ ha hb ↦ ha.mul hb) odd_one fun j _ ↦
            (hd_prime (j.val + 1)).odd_of_ne_two
              (by have hlt : d 0 < d (j.val + 1) := hd_strict (Nat.succ_pos j.val); omega)
        intro h4
        have h2 : 2 ∣ ∏ j : Fin k, d (j.val + 1) := by
          obtain ⟨t, ht⟩ := h4
          exact ⟨t, by omega⟩
        exact Nat.not_even_iff_odd.mpr hodd_prod (even_iff_two_dvd.mpr h2)
      let M := E ⊔ K₁
      have : FiniteDimensional ℚ E :=
        Module.finite_of_finrank_pos (by rw [hE_fin, hd2]; norm_num)
      have : FiniteDimensional ℚ M := IntermediateField.finiteDimensional_sup E K₁
      have hM_le : M ≤ K := sup_le hEK hK₁_le
      have hM_dvd_K : Module.finrank ℚ M ∣ Module.finrank ℚ K :=
        IntermediateField.finrank_dvd_of_le_right hM_le
      have h2_dvd_M : 2 ∣ Module.finrank ℚ M := by
        rw [← hK₁_fin]
        exact IntermediateField.finrank_dvd_of_le_right (le_sup_right : K₁ ≤ M)
      have hM_le4 : Module.finrank ℚ M ≤ 4 := by
        have := IntermediateField.finrank_sup_le E K₁; rw [hE_fin, hd2, hK₁_fin] at this; exact this
      have hM_fin : Module.finrank ℚ M = 2 := by
        obtain ⟨t, ht⟩ := h2_dvd_M
        have hpos : 0 < Module.finrank ℚ M := Module.finrank_pos
        rcases (by omega : t = 1 ∨ t = 2) with rfl | rfl
        · omega
        · rw [ht] at hM_dvd_K; exact absurd hM_dvd_K hnot4_K
      have hE_eq_K₁ : E = K₁ :=
        (IntermediateField.eq_of_le_of_finrank_eq le_sup_left (by rw [hE_fin, hd2, hM_fin])).trans
          (IntermediateField.eq_of_le_of_finrank_eq le_sup_right (by rw [hK₁_fin, hM_fin])).symm
      have hK₁_le_Z : K₁ ≤ Z := hE_eq_K₁ ▸ hEF.trans inf_le_left
      have : Algebra K₁ Z := (IntermediateField.inclusion hK₁_le_Z).toRingHom.toAlgebra
      have : NumberField Z := NumberField.of_module_finite ℚ Z
      have hdvd_discr : (NumberField.discr K₁).natAbs ∣ (NumberField.discr Z).natAbs :=
        Int.natAbs_dvd_natAbs.mpr (NumberField.discr_dvd_discr K₁ Z)
      have hp0_dvd : p 0 ∣ (NumberField.discr K₁).natAbs := by
        simpa [hd0] using prime_pow_dvd_discr_of_root_div (hd_prime 0) (hp_prime 0) (hq_prime 0)
          (hpq_ne 0) (hK₁_fin.trans hd0.symm) (mem_kummerField_succ_self α 0) (hα 0)
      have hq0_dvd : q 0 ∣ (NumberField.discr K₁).natAbs := by
        simpa [hd0] using prime_pow_dvd_discr_of_root_div (hd_prime 0) (hq_prime 0) (hp_prime 0)
          (hpq_ne 0).symm (hK₁_fin.trans hd0.symm) (inv_mem (mem_kummerField_succ_self α 0))
          (by rw [inv_pow, hα 0, inv_div])
      have hp0_di : p 0 = d i := (Nat.prime_dvd_prime_iff_eq (hp_prime 0) (hd_prime i)).mp
        (IsCyclotomicExtension.Rat.prime_dvd_of_dvd_natAbs_discr Z (d i) (hp_prime 0)
          (dvd_trans hp0_dvd hdvd_discr))
      have hq0_di : q 0 = d i := (Nat.prime_dvd_prime_iff_eq (hq_prime 0) (hd_prime i)).mp
        (IsCyclotomicExtension.Rat.prime_dvd_of_dvd_natAbs_discr Z (d i) (hq_prime 0)
          (dvd_trans hq0_dvd hdvd_discr))
      exact hpq_distinct 0 0 (hp0_di.trans hq0_di.symm)
    · classical
      let s : Finset ℕ := (Finset.range i).erase r.val
      let F₀ := IntermediateField.adjoin ℚ (α '' (s : Set ℕ))
      have hF₀_le : F₀ ≤ K := by
        rw [IntermediateField.adjoin_le_iff]; rintro x hx
        rcases hx with ⟨j, hj, rfl⟩
        exact mem_kummerField_of_lt α (Finset.mem_range.mp (Finset.mem_of_mem_erase hj))
      have hF₀_fin : Module.finrank ℚ F₀ = ∏ j ∈ s, d j :=
        finrank_adjoin_subset_eq_prod hd_prime hd_strict hp_prime hq_prime hα hpq_ne s
      have hr_not_s : r.val ∉ s := Finset.notMem_erase r.val (Finset.range i)
      have hcop_F₀E : Nat.Coprime (Module.finrank ℚ F₀) (Module.finrank ℚ E) := by
        rw [hF₀_fin, hE_fin, Nat.coprime_prod_left_iff]
        exact fun j hj ↦ (Nat.coprime_primes (hd_prime j) (hd_prime r.val)).mpr
          (hd_strict.injective.ne (fun h ↦ hr_not_s (h ▸ hj)))
      have hF₀E_eq : F₀ ⊔ E = K :=
        IntermediateField.eq_of_le_of_finrank_eq (sup_le hF₀_le hEK) <| by
          rw [(IntermediateField.LinearDisjoint.of_finrank_coprime hcop_F₀E).finrank_sup,
            hF₀_fin, hE_fin,
            Finset.prod_erase_mul (Finset.range i) d (Finset.mem_range.mpr r.isLt),
            finrank_kummerField_eq_prod hd_prime hd_strict hp_prime hq_prime hα hpq_ne i,
            Fin.prod_univ_eq_prod_range]
      let L_adj : IntermediateField F₀ (AlgebraicClosure ℚ) :=
        IntermediateField.adjoin F₀ (E : Set (AlgebraicClosure ℚ))
      have hK_eq_adjoin : L_adj.restrictScalars ℚ = K := by
        rw [← hF₀E_eq]
        refine le_antisymm ?_ (sup_le (fun x hx ↦ IntermediateField.algebraMap_mem L_adj ⟨x, hx⟩)
          (IntermediateField.subset_adjoin F₀ _))
        intro x hx
        refine IntermediateField.adjoin_induction (F := F₀) (motive := fun z _ ↦ z ∈ F₀ ⊔ E)
          (fun _ hz ↦ (le_sup_right : E ≤ F₀ ⊔ E) hz)
          (fun y ↦ (le_sup_left : F₀ ≤ F₀ ⊔ E) y.2)
          (fun _ _ _ _ ha hb ↦ add_mem ha hb) (fun _ _ ha ↦ inv_mem ha)
          (fun _ _ _ _ ha hb ↦ mul_mem ha hb) hx
      have hαr_pow : (α r.val) ^ (d r.val) ∈ F₀ := by
        rw [hα r.val]
        exact div_mem (IntermediateField.natCast_mem _ (p r.val))
          (IntermediateField.natCast_mem _ (q r.val))
      have hmin_αr : minpoly F₀ (α r.val) =
          Polynomial.X ^ (d r.val) - Polynomial.C (⟨(α r.val) ^ (d r.val), hαr_pow⟩ : F₀) := by
        let P : F₀[X] :=
          Polynomial.X ^ (d r.val) - Polynomial.C (⟨(α r.val) ^ (d r.val), hαr_pow⟩ : F₀)
        have hint : IsIntegral F₀ (α r.val) := (isIntegral_qbar (α r.val)).tower_top
        have hdvd : minpoly F₀ (α r.val) ∣ P := minpoly.dvd F₀ (α r.val) <| by
          simp only [P, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]; exact sub_self _
        have hF₀α_eq : (F₀⟮α r.val⟯).restrictScalars ℚ = K := by
          dsimp only [K]
          rw [restrictScalars_adjoinSimple_eq_sup, ← IntermediateField.adjoin_union,
            kummerField_eq_adjoin_range]
          congr 1; ext x
          simp only [Set.mem_union, Set.mem_image, Finset.mem_coe, Set.mem_singleton_iff,
            Set.mem_range, s, Finset.mem_erase, Finset.mem_range]
          constructor
          · rintro (⟨j, ⟨_, hji⟩, rfl⟩ | rfl)
            · exact ⟨⟨j, hji⟩, rfl⟩
            · exact ⟨r, rfl⟩
          · rintro ⟨j, rfl⟩
            by_cases hjr : j.val = r.val
            · exact .inr (congrArg α hjr)
            · exact .inl ⟨j.val, ⟨hjr, j.isLt⟩, rfl⟩
        have hF₀α_fin : Module.finrank F₀ (F₀⟮α r.val⟯) = d r.val := by
          have hmul := Module.finrank_mul_finrank ℚ F₀ (F₀⟮α r.val⟯)
          have h2 : Module.finrank ℚ (F₀⟮α r.val⟯) = Module.finrank ℚ K := by rw [← hF₀α_eq]; rfl
          rw [h2, hF₀_fin,
            finrank_kummerField_eq_prod hd_prime hd_strict hp_prime hq_prime hα hpq_ne i,
            Fin.prod_univ_eq_prod_range,
            ← Finset.prod_erase_mul (Finset.range i) d (Finset.mem_range.mpr r.isLt)] at hmul
          exact Nat.eq_of_mul_eq_mul_left (Finset.prod_pos fun j _ ↦ (hd_prime j).pos) hmul
        exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint)
          (Polynomial.monic_X_pow_sub_C _ (hd_prime r.val).ne_zero) hdvd
          (by rw [Polynomial.natDegree_X_pow_sub_C, ← IntermediateField.adjoin.finrank hint,
            hF₀α_fin])).symm
      have hsplits_L : ((minpoly F₀ (α r.val)).map (algebraMap F₀ L_adj)).Splits := by
        refine IntermediateField.splits_of_mem_adjoin F₀ (AlgebraicClosure ℚ) (L := L_adj)
          (S := (E : Set (AlgebraicClosure ℚ))) (fun x hx ↦ ?_) ?_
        · refine ⟨(isIntegral_qbar x).tower_top, ?_⟩
          have hEL : E ≤ L_adj.restrictScalars ℚ := hK_eq_adjoin.symm ▸ hEK
          have hK_splits : ((minpoly ℚ x).map (algebraMap ℚ L_adj)).Splits := by
            have h1 := (hgal_E.to_normal.splits' (⟨x, hx⟩ : E)).map
              (IntermediateField.inclusion hEL).toRingHom
            have hmin_eq : minpoly ℚ (⟨x, hx⟩ : E) = minpoly ℚ x :=
              IntermediateField.minpoly_eq (⟨x, hx⟩ : E)
            rw [hmin_eq, Polynomial.map_map] at h1
            exact h1
          have hdvd_map := Polynomial.map_dvd (algebraMap F₀ L_adj)
            (minpoly.dvd_map_of_isScalarTower ℚ F₀ x)
          rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq ℚ F₀ L_adj] at hdvd_map
          exact Polynomial.Splits.of_dvd hK_splits
            (Polynomial.map_ne_zero (minpoly.ne_zero (isIntegral_qbar x))) hdvd_map
        · change α r.val ∈ L_adj.restrictScalars ℚ
          rw [hK_eq_adjoin]; exact mem_kummerField_of_lt α r.isLt
      have hsplits_K :
          ((minpoly F₀ (α r.val)).map (IntermediateField.inclusion hF₀_le).toRingHom).Splits := by
        let eLK : L_adj ≃+* K := (IntermediateField.equivOfEq hK_eq_adjoin).toRingEquiv
        have hcomp : eLK.toRingHom.comp (algebraMap F₀ L_adj) =
            (IntermediateField.inclusion hF₀_le).toRingHom := by
          ext y; rfl
        rw [← hcomp, ← Polynomial.map_map]
        exact hsplits_L.map eLK.toRingHom
      have hαr_ne : α r.val ≠ 0 := fun h0 ↦ by
        have hp_eq := hα r.val
        rw [h0, zero_pow (hd_prime r.val).ne_zero, eq_comm, div_eq_zero_iff] at hp_eq
        rcases hp_eq with hp0 | hq0
        · exact (hp_prime r.val).ne_zero (Nat.cast_eq_zero.mp hp0)
        · exact (hq_prime r.val).ne_zero (Nat.cast_eq_zero.mp hq0)
      obtain ⟨b, hb_mem, hb_ne, hb_pow⟩ := split_X_pow_sub_of_splits_minpoly
        hF₀_le (hd_prime r.val).two_le hαr_pow hαr_ne hmin_αr hsplits_K
      let ω : K := ⟨b / α r.val, div_mem hb_mem (mem_kummerField_of_lt α r.isLt)⟩
      have hω_pow : ω ^ (d r.val) = 1 := Subtype.ext <| by
        change (b / α r.val) ^ (d r.val) = 1; rw [div_pow, hb_pow, div_self (pow_ne_zero _ hαr_ne)]
      have hω_ne : ω ≠ 1 := fun h1 ↦
        hb_ne ((div_eq_one_iff_eq hαr_ne).mp (congrArg Subtype.val h1 : b / α r.val = 1))
      obtain ⟨φ⟩ := kummerField_real_embedding hd_prime hd_strict hp_prime hq_prime hα hpq_ne i
      have hφ_pow : (φ ω) ^ (d r.val) = 1 := by rw [← map_pow, hω_pow, map_one]
      have hφ_ne : φ ω ≠ 1 := fun h1 ↦ hω_ne (φ.injective (h1.trans (map_one φ).symm))
      exact hφ_ne (((hd_prime r.val).odd_of_ne_two hd2).strictMono_pow (R := ℝ).injective
        (hφ_pow.trans (one_pow (d r.val)).symm))
  have hfin_sup := (IntermediateField.LinearDisjoint.of_inf_eq_bot hinf_bot).finrank_sup
  rw [sup_comm, ← restrictScalars_adjoinSimple_eq_sup, hZ_fin] at hfin_sup
  have hmul := Module.finrank_mul_finrank ℚ K (K⟮ζ⟯)
  have h2 : Module.finrank ℚ (K⟮ζ⟯) = Module.finrank ℚ ((K⟮ζ⟯).restrictScalars ℚ) := rfl
  rw [h2, hfin_sup, mul_comm (d i - 1)] at hmul
  exact Nat.eq_of_mul_eq_mul_left Module.finrank_pos hmul

/-! ### Relative discriminant divisibility and root-of-product degree -/

/-- **Relative discriminant divisibility (`[Oka3, Lemma 3.2]`)**: if neither `p_i` nor `q_i` divides
`Δ_{K_i}`, then `(p_i q_i) ^ ([K_i : ℚ](d_i - 1))` divides `N(d_{K_i(ζ_{d_i}^k α_i) / K_i})`. -/
theorem pow_mul_dvd_absNorm_relDiscr_kummer (hpq_ne : ∀ i, p i ≠ q i)
    {i : ℕ} (hp_ndvd : ¬ p i ∣ (NumberField.discr (kummerField α i)).natAbs)
    (hq_ndvd : ¬ q i ∣ (NumberField.discr (kummerField α i)).natAbs)
    {ζ : AlgebraicClosure ℚ} (hζ : IsPrimitiveRoot ζ (d i))
    (k : ℕ) :
    (p i * q i) ^ (Module.finrank ℚ (kummerField α i) * (d i - 1)) ∣
      Ideal.absNorm
        (TauCeti.relDiscr (𝓞 (kummerField α i))
          (𝓞 ((kummerField α i)⟮ζ ^ k * α i⟯))) := by
  let K := kummerField α i
  let γ : AlgebraicClosure ℚ := ζ ^ k * α i
  let L : IntermediateField K (AlgebraicClosure ℚ) := K⟮γ⟯
  let E : IntermediateField ℚ (AlgebraicClosure ℚ) :=
    IntermediateField.adjoin ℚ ({γ} : Set (AlgebraicClosure ℚ))
  have : FiniteDimensional ℚ E := IntermediateField.adjoin.finiteDimensional (isIntegral_qbar γ)
  have : NumberField E := NumberField.of_module_finite ℚ E
  have hγ_pow : γ ^ (d i) = (p i : AlgebraicClosure ℚ) / (q i : AlgebraicClosure ℚ) := by
    dsimp only [γ]
    rw [mul_pow, ← pow_mul, mul_comm k (d i), pow_mul, hζ.pow_eq_one, one_pow, one_mul, hα i]
  have hE_fin : Module.finrank ℚ E = d i := by
    rw [← deg_def]
    exact deg_kummer_root (hp_prime i) (hq_prime i) (hpq_ne i) (hd_prime i).one_le hγ_pow
  have hcop : Nat.Coprime (Module.finrank ℚ K) (Module.finrank ℚ E) := by
    rw [finrank_kummerField_eq_prod hd_prime hd_strict hp_prime hq_prime hα hpq_ne i, hE_fin,
      Nat.coprime_fintype_prod_left_iff]
    exact fun j ↦ (Nat.coprime_primes (hd_prime j) (hd_prime i)).mpr (hd_strict j.isLt).ne
  have hL_eq : L.restrictScalars ℚ = K ⊔ E := restrictScalars_adjoinSimple_eq_sup K γ
  have hL_fin : Module.finrank ℚ L = Module.finrank ℚ K * d i := by
    have h1 : Module.finrank ℚ L = Module.finrank ℚ (L.restrictScalars ℚ) := rfl
    rw [h1, hL_eq, (IntermediateField.LinearDisjoint.of_finrank_coprime hcop).finrank_sup, hE_fin]
  have hKL_fin : Module.finrank K L = d i := by
    have hmul := Module.finrank_mul_finrank ℚ K L; rw [hL_fin] at hmul
    exact Nat.eq_of_mul_eq_mul_left Module.finrank_pos hmul
  have hEL : E ≤ L.restrictScalars ℚ := hL_eq ▸ le_sup_right
  let E' : IntermediateField ℚ L := E.restrict hEL
  let isoE : E' ≃ₐ[ℚ] E := (IntermediateField.restrictAlgEquiv hEL).symm
  have : FiniteDimensional ℚ E' := isoE.symm.toLinearEquiv.finiteDimensional
  have : NumberField E' := NumberField.of_module_finite ℚ E'
  have hE'L_fin : Module.finrank E' L = Module.finrank ℚ K := by
    have hmul := Module.finrank_mul_finrank ℚ E' L
    rw [isoE.toLinearEquiv.finrank_eq, hE_fin, hL_fin, mul_comm (Module.finrank ℚ K)] at hmul
    exact Nat.eq_of_mul_eq_mul_left (hd_prime i).pos hmul
  have hp_dvd_E : (p i) ^ (d i - 1) ∣ (NumberField.discr E).natAbs :=
    prime_pow_dvd_discr_of_root_div (hd_prime i) (hp_prime i) (hq_prime i) (hpq_ne i) hE_fin
      (IntermediateField.mem_adjoin_simple_self ℚ γ) hγ_pow
  have hq_dvd_E : (q i) ^ (d i - 1) ∣ (NumberField.discr E).natAbs :=
    prime_pow_dvd_discr_of_root_div (hd_prime i) (hq_prime i) (hp_prime i) (hpq_ne i).symm hE_fin
      (inv_mem (IntermediateField.mem_adjoin_simple_self ℚ γ)) (by rw [inv_pow, hγ_pow, inv_div])
  have hpq_dvd_E' : (p i * q i) ^ (d i - 1) ∣ (NumberField.discr E').natAbs := by
    rw [NumberField.discr_eq_discr_of_algEquiv E' isoE, mul_pow]
    exact (((Nat.coprime_primes (hp_prime i) (hq_prime i)).mpr (hpq_ne i)).pow
      (d i - 1) (d i - 1)).mul_dvd_of_dvd_of_dvd hp_dvd_E hq_dvd_E
  have hdvd_L : (p i * q i) ^ (Module.finrank ℚ K * (d i - 1)) ∣ (NumberField.discr L).natAbs := by
    rw [mul_comm (Module.finrank ℚ K), pow_mul, ← hE'L_fin,
      NumberField.natAbs_discr_eq_pow_mul_absNorm_relDiscr E' L]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hpq_dvd_E' _) _
  rw [NumberField.natAbs_discr_eq_pow_mul_absNorm_relDiscr K L, hKL_fin] at hdvd_L
  exact ((((hp_prime i).coprime_iff_not_dvd.mpr hp_ndvd).mul_left
    ((hq_prime i).coprime_iff_not_dvd.mpr hq_ndvd)).pow _ _).dvd_of_dvd_mul_left hdvd_L

/-- Exact algebraic degree `deg((∏_{j ≤ i} α_j)^{1/N}) = N * ∏_{j ≤ i} d_j`. -/
theorem deg_root_prod_kummer
    (hpq_distinct : ∀ i j, p i ≠ q j)
    (hp_inj : Function.Injective p)
    {N : ℕ} (hN : 1 ≤ N) (i : ℕ) {γ : AlgebraicClosure ℚ}
    (hγ : γ ^ N = ∏ j : Fin (i + 1), α j) :
    deg γ = N * ∏ j : Fin (i + 1), d j := by
  have hpq_ne : ∀ j, p j ≠ q j := fun j ↦ hpq_distinct j j
  let D : ℕ := ∏ j : Fin (i + 1), d j
  have hD_pos : 0 < D := Finset.prod_pos fun j _ ↦ (hd_prime j).pos
  have hN0 : N ≠ 0 := by omega
  let E := IntermediateField.adjoin ℚ ({γ} : Set (AlgebraicClosure ℚ))
  have : FiniteDimensional ℚ E := IntermediateField.adjoin.finiteDimensional (isIntegral_qbar γ)
  have : NumberField E := NumberField.of_module_finite ℚ E
  have hdeg_E : deg γ = Module.finrank ℚ E := deg_def γ
  have hupper : deg γ ≤ N * D := by
    let K := kummerField α (i + 1)
    have hprod_mem : (∏ j : Fin (i + 1), α j) ∈ K :=
      prod_mem fun j _ ↦ mem_kummerField_of_lt α j.isLt
    let L : IntermediateField K (AlgebraicClosure ℚ) := K⟮γ⟯
    have hKL_le : Module.finrank K L ≤ N := by
      rw [IntermediateField.adjoin.finrank (isIntegral_qbar γ).tower_top]
      let P_K : K[X] :=
        Polynomial.X ^ N - Polynomial.C (⟨∏ j : Fin (i + 1), α j, hprod_mem⟩ : K)
      have haeval : Polynomial.aeval γ P_K = 0 := by
        rw [Polynomial.aeval_sub, Polynomial.aeval_X_pow, Polynomial.aeval_C]
        change γ ^ N - ∏ j : Fin (i + 1), α j = 0
        rw [hγ, sub_self]
      exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd K γ haeval)
        (Polynomial.monic_X_pow_sub_C _ hN0).ne_zero).trans_eq (Polynomial.natDegree_X_pow_sub_C _)
    have hE_le : E ≤ L.restrictScalars ℚ := by
      rw [IntermediateField.adjoin_le_iff]
      intro x hx
      rw [Set.mem_singleton_iff.mp hx]
      exact IntermediateField.mem_adjoin_simple_self K γ
    have : FiniteDimensional ℚ (L.restrictScalars ℚ) :=
      instFiniteDimensionalKummerAdjoin α (i + 1) γ
    have hL_fin_eq : Module.finrank ℚ (L.restrictScalars ℚ) = Module.finrank ℚ L := rfl
    have hE_le_L : Module.finrank ℚ E ≤ Module.finrank ℚ L := by
      rw [← hL_fin_eq]
      exact Nat.le_of_dvd Module.finrank_pos (IntermediateField.finrank_dvd_of_le_right hE_le)
    rw [hdeg_E]
    calc Module.finrank ℚ E ≤ Module.finrank ℚ L := hE_le_L
      _ = Module.finrank ℚ K * Module.finrank K L := (Module.finrank_mul_finrank ℚ K L).symm
      _ ≤ D * N := by
        rw [finrank_kummerField_eq_prod hd_prime hd_strict hp_prime hq_prime hα hpq_ne (i + 1)]
        exact Nat.mul_le_mul_left D hKL_le
      _ = N * D := mul_comm D N
  have hlower_each : ∀ r : Fin (i + 1), N * d r ∣ Module.finrank ℚ E := by
    intro r
    let Q : ℕ := ∏ j : Fin (i + 1), (q j) ^ (D / d j)
    let P : ℕ := ∏ j : Fin (i + 1), (p j) ^ (D / d j)
    have hγ_ND : (Q : AlgebraicClosure ℚ) * γ ^ (N * D) = (P : AlgebraicClosure ℚ) := by
      rw [pow_mul, hγ, ← Finset.prod_pow]
      have hterm : ∀ j : Fin (i + 1),
          ((q j : AlgebraicClosure ℚ) ^ (D / d j)) * (α j) ^ D =
            (p j : AlgebraicClosure ℚ) ^ (D / d j) := fun j ↦ by
        have hdj : d j ∣ D := Finset.dvd_prod_of_mem (fun k : Fin (i + 1) ↦ d k) (Finset.mem_univ j)
        have hαD : (α j) ^ D =
            (p j : AlgebraicClosure ℚ) ^ (D / d j) / (q j : AlgebraicClosure ℚ) ^ (D / d j) := by
          conv_lhs => rw [← Nat.mul_div_cancel' hdj]
          rw [pow_mul, hα j, div_pow]
        rw [hαD, mul_div_cancel₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (hq_prime j).ne_zero))]
      calc (Q : AlgebraicClosure ℚ) * ∏ j : Fin (i + 1), (α j) ^ D
          = (∏ j : Fin (i + 1), (q j : AlgebraicClosure ℚ) ^ (D / d j)) *
              ∏ j : Fin (i + 1), (α j) ^ D := by simp [Q]
        _ = ∏ j : Fin (i + 1), ((q j : AlgebraicClosure ℚ) ^ (D / d j) * (α j) ^ D) :=
            (Finset.prod_mul_distrib).symm
        _ = ∏ j : Fin (i + 1), (p j : AlgebraicClosure ℚ) ^ (D / d j) :=
            Finset.prod_congr rfl fun j _ ↦ hterm j
        _ = (P : AlgebraicClosure ℚ) := by simp [P]
    let β : E := (Q : E) * IntermediateField.AdjoinSimple.gen ℚ γ
    have hβ_pow : β ^ (N * D) = (Q : E) ^ (N * D - 1) * (P : E) := by
      apply Subtype.ext
      change ((Q : AlgebraicClosure ℚ) * γ) ^ (N * D) =
        (Q : AlgebraicClosure ℚ) ^ (N * D - 1) * (P : AlgebraicClosure ℚ)
      have hND_ne : N * D ≠ 0 := Nat.mul_ne_zero hN0 hD_pos.ne'
      rw [mul_pow, ← pow_sub_one_mul hND_ne (Q : AlgebraicClosure ℚ), mul_assoc, hγ_ND]
    have hβ_int : IsIntegral ℤ β :=
      ⟨Polynomial.X ^ (N * D) - Polynomial.C ((Q : ℤ) ^ (N * D - 1) * (P : ℤ)),
        Polynomial.monic_X_pow_sub_C _ (Nat.mul_ne_zero hN0 hD_pos.ne'), by
          rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, map_mul, map_pow,
            map_natCast, map_natCast, hβ_pow, sub_self]⟩
    let β_O : 𝓞 E := ⟨β, hβ_int⟩
    have hO_eq : β_O ^ (N * D) = (Q : 𝓞 E) ^ (N * D - 1) * (P : 𝓞 E) :=
      Subtype.ext (by change β ^ (N * D) = (Q : E) ^ (N * D - 1) * (P : E); exact hβ_pow)
    let _ : Fact (p r).Prime := ⟨hp_prime r⟩
    let prℤ : Ideal ℤ := Ideal.span {((p r : ℕ) : ℤ)}
    have : Fintype (prℤ.primesOver (𝓞 E)) := (Algebra.QuasiFinite.finite_primesOver prℤ).fintype
    have hdvd_each_prime : ∀ Q_ideal : prℤ.primesOver (𝓞 E),
        N * d r ∣ Q_ideal.1.ramificationIdx ℤ * Q_ideal.1.inertiaDeg ℤ := by
      rintro ⟨Q_ideal, hQ_prime, hQ_over⟩
      let _ := hQ_prime; let _ := hQ_over
      let w := TauCeti.NumberField.heightOneSpectrumOfLiesOver (p r) Q_ideal
      have hw_as : w.asIdeal = Q_ideal :=
        TauCeti.NumberField.heightOneSpectrumOfLiesOver_asIdeal (p r) Q_ideal
      have : w.asIdeal.LiesOver (Ideal.span {((p r : ℕ) : ℤ)}) := hw_as ▸ hQ_over
      have hw_not_dvd : ∀ n : ℕ, ¬ p r ∣ n → w.intValuation (n : 𝓞 E) = 1 := fun n hn ↦ by
        refine le_antisymm (w.intValuation_le_one _) (not_lt.mp ?_)
        rw [w.intValuation_lt_one_iff_mem, hw_as]
        intro hnQ
        have hn_under : ((n : ℕ) : ℤ) ∈ Ideal.under ℤ Q_ideal := hnQ
        rw [← hQ_over.over, Ideal.mem_span_singleton, Int.ofNat_dvd] at hn_under
        exact hn hn_under
      have hw_Q : w.intValuation (Q : 𝓞 E) = 1 := hw_not_dvd Q fun hdvdQ ↦ by
        obtain ⟨j, _, hj⟩ := (Nat.prime_iff.mp (hp_prime r)).exists_mem_finset_dvd hdvdQ
        exact hpq_distinct r j ((Nat.prime_dvd_prime_iff_eq (hp_prime r) (hq_prime j)).mp
          ((hp_prime r).dvd_of_dvd_pow hj))
      have hw_P : w.intValuation (P : 𝓞 E) =
          WithZero.exp (-((Q_ideal.ramificationIdx ℤ * (D / d r) : ℕ) : ℤ)) := by
        have hP_cast : (P : 𝓞 E) = ∏ j : Fin (i + 1), (((p j) ^ (D / d j) : ℕ) : 𝓞 E) := by simp [P]
        rw [hP_cast, map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
        have hrest : ∏ j ∈ Finset.univ.erase r,
            w.intValuation (((p j) ^ (D / d j) : ℕ) : 𝓞 E) = 1 :=
          Finset.prod_eq_one fun j hj ↦ hw_not_dvd _ fun hdvdj ↦
            (Finset.ne_of_mem_erase hj).symm (Fin.ext (hp_inj
              ((Nat.prime_dvd_prime_iff_eq (hp_prime r) (hp_prime j)).mp
                ((hp_prime r).dvd_of_dvd_pow hdvdj))))
        rw [hrest, mul_one, Nat.cast_pow, map_pow,
          IsDedekindDomain.HeightOneSpectrum.intValuation_natCast_eq_exp_neg_ramificationIdx w,
          ← WithZero.exp_nsmul, Int.nsmul_eq_mul, Nat.cast_mul, hw_as, mul_neg, mul_comm]
      have hval_eq := congrArg w.intValuation hO_eq
      rw [map_pow, map_mul, map_pow, hw_Q, one_pow, one_mul, hw_P] at hval_eq
      have hβO_ne : β_O ≠ 0 := fun h0 ↦ by
        rw [h0, map_zero, zero_pow (Nat.mul_ne_zero hN0 hD_pos.ne')] at hval_eq
        exact WithZero.exp_ne_zero hval_eq.symm
      rw [w.intValuation_if_neg hβO_ne, ← WithZero.exp_nsmul, Int.nsmul_eq_mul, WithZero.exp_inj,
        mul_neg, neg_inj, ← Nat.cast_mul, Nat.cast_inj] at hval_eq
      set k := (Associates.mk w.asIdeal).count (Associates.mk (Ideal.span {β_O})).factors
      have hmul_D : (N * d r * k) * D = Q_ideal.ramificationIdx ℤ * D := by
        have hdr : d r ∣ D := Finset.dvd_prod_of_mem (fun k : Fin (i + 1) ↦ d k) (Finset.mem_univ r)
        calc (N * d r * k) * D = ((N * D) * k) * d r := by ring
          _ = (Q_ideal.ramificationIdx ℤ * (D / d r)) * d r := by rw [hval_eq]
          _ = Q_ideal.ramificationIdx ℤ * ((D / d r) * d r) := mul_assoc _ _ _
          _ = Q_ideal.ramificationIdx ℤ * D := by rw [Nat.div_mul_cancel hdr]
      exact dvd_mul_of_dvd_left ⟨k, (Nat.mul_right_cancel hD_pos hmul_D).symm⟩ _
    have hsum := Ideal.sum_ramification_inertia_eq_finrank prℤ (𝓞 E)
    rw [_root_.NumberField.RingOfIntegers.rank E] at hsum
    exact hsum ▸ Finset.dvd_sum fun Q_ideal _ ↦ hdvd_each_prime Q_ideal
  have hlower : N * D ≤ deg γ := by
    rw [hdeg_E]
    obtain ⟨M, hM⟩ : N ∣ Module.finrank ℚ E :=
      dvd_trans (dvd_mul_right N _) (hlower_each ⟨0, Nat.succ_pos i⟩)
    have hD_dvd_M : D ∣ M := by
      have hgen : ∀ s : Finset (Fin (i + 1)), (∏ r ∈ s, d r) ∣ M := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => exact one_dvd M
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha]
          have hcop : Nat.Coprime (d a) (∏ r ∈ s, d r) :=
            Nat.coprime_prod_right_iff.mpr fun r hr ↦
              (Nat.coprime_primes (hd_prime a) (hd_prime r)).mpr
                (hd_strict.injective.ne fun heq ↦ ha (Fin.ext heq ▸ hr))
          exact hcop.mul_dvd_of_dvd_of_dvd
            ((Nat.mul_dvd_mul_iff_left (by omega : 0 < N)).mp (hM ▸ hlower_each a)) ih
      exact hgen Finset.univ
    exact Nat.le_of_dvd Module.finrank_pos (hM ▸ Nat.mul_dvd_mul_left N hD_dvd_M)
  exact le_antisymm hupper hlower

end KummerCyclotomicSequence

/-! ### Existence of prime sequences `(d_i)`, `(p_i)`, `(q_i)` via Bertrand's postulate -/

private lemma tendsto_id_div_weight_atTop {w : ℕ → ℝ} (hw : IsWeight w)
    (hw1 : Tendsto (fun m : ℕ ↦ w m * Real.log m / m) atTop (𝓝 0)) :
    Tendsto (fun m : ℕ ↦ (m : ℝ) / w m) atTop atTop := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdiv_zero : Tendsto (fun m : ℕ ↦ w m / m) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hw1.div_const (Real.log 2)) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 2] with m hm
      exact div_nonneg (hw.pos (by omega)).le (Nat.cast_nonneg m)
    · filter_upwards [Filter.eventually_ge_atTop 2] with m hm
      have hwm : 0 ≤ w m := (hw.pos (by omega)).le
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      have hlog_ge : Real.log 2 ≤ Real.log m :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hm)
      calc w m / m = (w m * Real.log 2 / m) / Real.log 2 := by field_simp [hlog2_pos.ne']
        _ ≤ (w m * Real.log m / m) / Real.log 2 := by gcongr
  have hpos : ∀ᶠ m : ℕ in atTop, 0 < w m / m := by
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    exact div_pos (hw.pos hm) (Nat.cast_pos.mpr (by omega))
  have hinv : (fun m : ℕ ↦ (m : ℝ) / w m) = (fun m : ℕ ↦ w m / m)⁻¹ := by
    ext m; simp [inv_div]
  rw [hinv]
  exact Tendsto.inv_tendsto_nhdsGT_zero
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hdiv_zero hpos)

private lemma exists_bertrand_step {c : ℝ} (hc : 0 < c) {N : ℕ} (hN : 1 ≤ N)
    {w : ℕ → ℝ} (hw : IsWeight w)
    (hw1 : Tendsto (fun m : ℕ ↦ w m * Real.log m / m) atTop (𝓝 0))
    {d₀ : ℕ} (hd₀ : 1 ≤ d₀)
    (hw_mono : (∀ m₁ m₂, d₀ ≤ m₁ → m₁ ≤ m₂ → w m₁ ≤ w m₂) ∨
      (∀ m₁ m₂, d₀ ≤ m₁ → m₁ ≤ m₂ → w m₂ ≤ w m₁))
    {C : ℕ} (hcond2 : C = 1 ∨ Tendsto w atTop (𝓝 0) ∨ (∃ L_w > 0, Tendsto w atTop (𝓝 L_w)) ∨
      ∀ m₁ m₂, d₀ ≤ m₁ → m₁ ≤ m₂ → w m₂ / m₂ ≤ w m₁ / m₁)
    (M_min : ℕ) (hC : 1 ≤ C) (B_exp : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ d' p' q' : ℕ,
      d'.Prime ∧ M_min ≤ d' ∧ d₀ ≤ d' ∧
      B_exp ≤ Real.exp ((N * d' : ℝ) / w (C * d') * c) ∧
      (Tendsto w atTop (𝓝 0) → w (C * d') ≤ ε) ∧
      p'.Prime ∧
      Real.exp ((N * d' : ℝ) / w (C * d') * c) ≤ p' ∧
      (p' : ℝ) ≤ 2 * Real.exp ((N * d' : ℝ) / w (C * d') * c) ∧
      q'.Prime ∧ p' < q' ∧ q' < 2 * p' := by
  have hid_div := tendsto_id_div_weight_atTop hw hw1
  have hC_div : Tendsto (fun m : ℕ ↦ (m : ℝ) / w (C * m)) atTop atTop := by
    rcases hw_mono with hinc | hdec
    · rcases hcond2 with rfl | ht0 | ⟨L_w, hLw_pos, hLw_lim⟩ | hw_div_anti
      · simpa using hid_div
      · exfalso
        have hpos0 : 0 < w d₀ := hw.pos hd₀
        have hev : ∀ᶠ m : ℕ in atTop, w m < w d₀ := (tendsto_order.mp ht0).2 (w d₀) hpos0
        obtain ⟨m, hm1, hm2⟩ := (hev.and (Filter.eventually_ge_atTop d₀)).exists
        exact not_lt_of_ge (hinc d₀ m le_rfl hm2) hm1
      · have hCm_top : Tendsto (fun m : ℕ ↦ C * m) atTop atTop := Filter.tendsto_atTop_atTop.mpr
          fun b ↦ ⟨b, fun m hm ↦ le_trans hm (Nat.le_mul_of_pos_left m (by omega))⟩
        have hlimC : Tendsto (fun m : ℕ ↦ w (C * m)) atTop (𝓝 L_w) := hLw_lim.comp hCm_top
        have h2Lw : 0 < 2 * L_w := by linarith
        refine tendsto_atTop_mono' atTop ?_
          (Tendsto.atTop_div_const h2Lw tendsto_natCast_atTop_atTop)
        filter_upwards [(tendsto_order.mp hlimC).2 (2 * L_w) (by linarith),
          Filter.eventually_ge_atTop 1] with m hm hm1
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg m)
          (hw.pos (Nat.mul_pos (by omega) hm1)) hm.le
      · refine tendsto_atTop_mono' atTop ?_
          (Tendsto.const_mul_atTop (inv_pos.mpr (Nat.cast_pos.mpr (by omega : 0 < C))) hid_div)
        filter_upwards [Filter.eventually_ge_atTop d₀] with m hm
        have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
        have hC_pos : (0 : ℝ) < C := Nat.cast_pos.mpr (by omega)
        have hwCm_pos : 0 < w (C * m) := hw.pos (Nat.mul_pos (by omega) (by omega))
        have hw_anti := hw_div_anti m (C * m) hm (Nat.le_mul_of_pos_left m (by omega))
        rw [Nat.cast_mul, div_le_div_iff₀ (by positivity) hm_pos] at hw_anti
        calc (C : ℝ)⁻¹ * ((m : ℝ) / w m) = (m : ℝ) / ((C : ℝ) * w m) := by ring
          _ ≤ (m : ℝ) / w (C * m) := div_le_div_of_nonneg_left hm_pos.le hwCm_pos (by nlinarith)
    · refine tendsto_atTop_mono' atTop ?_ hid_div
      filter_upwards [Filter.eventually_ge_atTop d₀] with m hm
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg m)
        (hw.pos (Nat.mul_pos (by omega) (by omega)))
        (hdec m (C * m) hm (Nat.le_mul_of_pos_left m (by omega)))
  have hexp_top : Tendsto (fun m : ℕ ↦ Real.exp ((N * m : ℝ) / w (C * m) * c)) atTop atTop := by
    have hfn : (fun m : ℕ ↦ Real.exp ((N * m : ℝ) / w (C * m) * c)) =
        Real.exp ∘ (fun m : ℕ ↦ ((N : ℝ) * c) * ((m : ℝ) / w (C * m))) := by
      ext m; dsimp; ring_nf
    rw [hfn]
    exact Real.tendsto_exp_atTop.comp
      (Tendsto.const_mul_atTop (mul_pos (Nat.cast_pos.mpr (by omega)) hc) hC_div)
  have hev_eps : ∀ᶠ m : ℕ in atTop, Tendsto w atTop (𝓝 0) → w (C * m) ≤ ε := by
    by_cases ht0 : Tendsto w atTop (𝓝 0)
    · have hCm_top : Tendsto (fun m : ℕ ↦ C * m) atTop atTop := Filter.tendsto_atTop_atTop.mpr
        fun b ↦ ⟨b, fun m hm ↦ le_trans hm (Nat.le_mul_of_pos_left m (by omega))⟩
      filter_upwards [(tendsto_order.mp (ht0.comp hCm_top)).2 ε hε] with m hm _; exact hm.le
    · filter_upwards with _ h; exact absurd h ht0
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp
    ((Filter.eventually_ge_atTop M_min).and ((Filter.eventually_ge_atTop d₀).and
      ((hexp_top.eventually_ge_atTop (max 2 B_exp)).and hev_eps)))
  obtain ⟨d', hd'_ge, hd'_prime⟩ := Nat.exists_infinite_primes K₀
  obtain ⟨hM_min, hd₀_le, hmax_le, heps_le⟩ := hK₀ d' hd'_ge
  let X : ℝ := Real.exp ((N * d' : ℝ) / w (C * d') * c)
  have hX2 : 2 ≤ X := (le_max_left 2 B_exp).trans hmax_le
  have hceil_ge2 : 2 ≤ ⌈X⌉₊ := Nat.cast_le.mp (hX2.trans (Nat.le_ceil X))
  obtain ⟨p', hp'_prime, hn_lt_p', hp'_le_2n⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (⌈X⌉₊ - 1) (by omega)
  have hp'_le_2X : (p' : ℝ) ≤ 2 * X := by
    have hceil_lt : (⌈X⌉₊ : ℝ) < X + 1 := Nat.ceil_lt_add_one (by positivity)
    have hn_cast : ((⌈X⌉₊ - 1 : ℕ) : ℝ) = (⌈X⌉₊ : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ ⌈X⌉₊), Nat.cast_one]
    have hp'_cast : (p' : ℝ) ≤ 2 * ((⌈X⌉₊ - 1 : ℕ) : ℝ) := by exact_mod_cast hp'_le_2n
    linarith
  obtain ⟨q', hq'_prime, hp'_lt_q', hq'_le_2p'⟩ :=
    Nat.exists_prime_lt_and_le_two_mul p' hp'_prime.ne_zero
  have hq'_lt_2p' : q' < 2 * p' := lt_of_le_of_ne hq'_le_2p' fun heq ↦ by
    have h2_eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq'_prime).mp ⟨p', heq⟩; omega
  exact ⟨d', p', q', hd'_prime, hM_min, hd₀_le, (le_max_right 2 B_exp).trans hmax_le, heps_le,
    hp'_prime, (Nat.le_ceil X).trans (by exact_mod_cast (by omega : ⌈X⌉₊ ≤ p')), hp'_le_2X,
    hq'_prime, hp'_lt_q', hq'_lt_2p'⟩

/-- Auxiliary degree sequence `D_i` (`0`-indexed): `∏_{j ≤ i} d_j` if `lim_{d → ∞} w(d) = 0`,
and `d_i` otherwise. -/
noncomputable def explicitDegBound (w : ℕ → ℝ) (d : ℕ → ℕ) (i : ℕ) : ℕ :=
  @ite _ (Tendsto w atTop (𝓝 0)) (Classical.propDecidable _) (∏ j : Fin (i + 1), d j) (d i)

theorem explicitDegBound_def (w : ℕ → ℝ) (d : ℕ → ℕ) (i : ℕ) :
    explicitDegBound w d i =
      @ite _ (Tendsto w atTop (𝓝 0)) (Classical.propDecidable _)
        (∏ j : Fin (i + 1), d j) (d i) := by
  rfl

theorem explicitDegBound_of_tendsto_zero {w : ℕ → ℝ} (h : Tendsto w atTop (𝓝 0))
    (d : ℕ → ℕ) (i : ℕ) :
    explicitDegBound w d i = ∏ j : Fin (i + 1), d j := by
  rw [explicitDegBound_def]; split_ifs; rfl

theorem explicitDegBound_of_not_tendsto_zero {w : ℕ → ℝ} (h : ¬ Tendsto w atTop (𝓝 0))
    (d : ℕ → ℕ) (i : ℕ) :
    explicitDegBound w d i = d i := by
  rw [explicitDegBound_def]; split_ifs; rfl

@[simp]
theorem explicitDegBound_zero (w : ℕ → ℝ) (d : ℕ → ℕ) :
    explicitDegBound w d 0 = d 0 := by
  rw [explicitDegBound_def]; split_ifs
  · exact Fin.prod_univ_one (fun j : Fin 1 ↦ d j)
  · rfl

theorem explicitDegBound_pos (w : ℕ → ℝ) {d : ℕ → ℕ} (hd : ∀ j, 0 < d j) (i : ℕ) :
    0 < explicitDegBound w d i := by
  rw [explicitDegBound_def]; split_ifs
  · exact Finset.prod_pos fun j _ ↦ hd j
  · exact hd i

theorem le_explicitDegBound (w : ℕ → ℝ) {d : ℕ → ℕ} (hd : ∀ j, 1 ≤ d j) (i : ℕ) :
    d i ≤ explicitDegBound w d i := by
  rw [explicitDegBound_def]; split_ifs
  · exact Nat.le_of_dvd (Finset.prod_pos fun j _ ↦ hd j)
      (Finset.dvd_prod_of_mem (fun j : Fin (i + 1) ↦ d j) (Finset.mem_univ (Fin.last i)))
  · exact le_rfl

theorem explicitDegBound_le_prod (w : ℕ → ℝ) {d : ℕ → ℕ} (hd : ∀ j, 1 ≤ d j) (i : ℕ) :
    explicitDegBound w d i ≤ ∏ j : Fin (i + 1), d j := by
  rw [explicitDegBound_def]; split_ifs
  · exact le_rfl
  · exact Nat.le_of_dvd (Finset.prod_pos fun j _ ↦ hd j)
      (Finset.dvd_prod_of_mem (fun j : Fin (i + 1) ↦ d j) (Finset.mem_univ (Fin.last i)))

/-- Existence of strictly increasing prime sequences `(d_i)`, `(p_i)`, `(q_i)` (`0`-indexed)
satisfying the exponential growth, Bertrand-interval, and decay-ratio conditions whenever either
`N = 1`, `w` has a finite positive limit, or `w(m) / m` is non-increasing on `m ≥ d₀`. -/
theorem exists_explicit_prime_sequences_of_no_cond2 {c : ℝ} (hc : 0 < c) {N : ℕ} (hN : 1 ≤ N)
    {w : ℕ → ℝ} (hw : IsWeight w)
    (hw1 : Tendsto (fun m : ℕ ↦ w m * Real.log m / m) atTop (𝓝 0))
    {d₀ : ℕ} (hd₀ : 1 ≤ d₀)
    (hw_mono : (∀ m₁ m₂, d₀ ≤ m₁ → m₁ ≤ m₂ → w m₁ ≤ w m₂) ∨
      (∀ m₁ m₂, d₀ ≤ m₁ → m₁ ≤ m₂ → w m₂ ≤ w m₁))
    (hcond2 : N = 1 ∨ (∃ L_w > 0, Tendsto w atTop (𝓝 L_w)) ∨
      ∀ m₁ m₂, d₀ ≤ m₁ → m₁ ≤ m₂ → w m₂ / m₂ ≤ w m₁ / m₁) :
    ∃ d p q : ℕ → ℕ,
      (∀ i, (d i).Prime) ∧ StrictMono d ∧
      (∀ i, (p i).Prime) ∧ StrictMono p ∧
      (∀ i, (q i).Prime) ∧ StrictMono q ∧
      (∀ i j, p i ≠ q j) ∧
      d₀ ≤ d 0 ∧
      2 ≤ Real.exp ((N * d 0 : ℝ) / w (N * explicitDegBound w d 0) * c) ∧
      (∀ i, 4 * Real.exp ((N * d i : ℝ) / w (N * explicitDegBound w d i) * c) ≤
        Real.exp ((N * d (i + 1) : ℝ) / w (N * explicitDegBound w d (i + 1)) * c)) ∧
      (∀ i, Real.exp ((N * d i : ℝ) / w (N * explicitDegBound w d i) * c) ≤ p i ∧
        (p i : ℝ) ≤ 2 * Real.exp ((N * d i : ℝ) / w (N * explicitDegBound w d i) * c)) ∧
      (∀ i, p i < q i ∧ q i < 2 * p i) ∧
      (Tendsto w atTop (𝓝 0) →
        Tendsto (fun i ↦ ((i + 1 : ℕ) : ℝ) * w (N * explicitDegBound w d (i + 1)) /
          w (N * explicitDegBound w d i)) atTop (𝓝 0)) := by
  let D : (ℕ → ℕ) → ℕ → ℕ := explicitDegBound w
  let instDec := Classical.propDecidable (Tendsto w atTop (𝓝 0))
  have hcond2_0 : N = 1 ∨ Tendsto w atTop (𝓝 0) ∨ (∃ L_w > 0, Tendsto w atTop (𝓝 L_w)) ∨
      ∀ m₁ m₂, d₀ ≤ m₁ → m₁ ≤ m₂ → w m₂ / m₂ ≤ w m₁ / m₁ := by
    rcases hcond2 with h | h | h
    · exact .inl h
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
  have h0_ex := exists_bertrand_step hc hN hw hw1 hd₀ hw_mono hcond2_0 d₀ hN 2 zero_lt_one
  let d₀_val := Classical.choose h0_ex
  let p₀_val := Classical.choose (Classical.choose_spec h0_ex)
  let q₀_val := Classical.choose (Classical.choose_spec (Classical.choose_spec h0_ex))
  have h0_props := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h0_ex))
  have hstep_ex : ∀ (i : ℕ) (prev : ℕ × ℕ × ℕ × ℕ), 1 ≤ prev.2.1 →
      ∃ next : ℕ × ℕ × ℕ × ℕ,
        next.1.Prime ∧ prev.1 < next.1 ∧
        next.2.1 = (@ite _ (Tendsto w atTop (𝓝 0)) instDec (prev.2.1 * next.1) next.1) ∧
        1 ≤ next.2.1 ∧
        4 * Real.exp ((N * prev.1 : ℝ) / w (N * prev.2.1) * c) ≤
          Real.exp ((N * next.1 : ℝ) / w (N * next.2.1) * c) ∧
        (Tendsto w atTop (𝓝 0) →
          w (N * next.2.1) ≤ w (N * prev.2.1) / ((i + 2 : ℕ) : ℝ) ^ 2) ∧
        next.2.2.1.Prime ∧
        Real.exp ((N * next.1 : ℝ) / w (N * next.2.1) * c) ≤ next.2.2.1 ∧
        (next.2.2.1 : ℝ) ≤ 2 * Real.exp ((N * next.1 : ℝ) / w (N * next.2.1) * c) ∧
        next.2.2.2.Prime ∧ next.2.2.1 < next.2.2.2 ∧ next.2.2.2 < 2 * next.2.2.1 := by
    intro i prev hprev1
    let C : ℕ := @ite _ (Tendsto w atTop (𝓝 0)) instDec (N * prev.2.1) N
    have hC1 : 1 ≤ C := by
      dsimp only [C]; split_ifs
      · exact Nat.mul_pos (by omega) hprev1
      · exact hN
    have hcond2_C : C = 1 ∨ Tendsto w atTop (𝓝 0) ∨ (∃ L_w > 0, Tendsto w atTop (𝓝 L_w)) ∨
        ∀ m₁ m₂, d₀ ≤ m₁ → m₁ ≤ m₂ → w m₂ / m₂ ≤ w m₁ / m₁ := by
      rcases hcond2 with hN1 | hpos | hanti
      · by_cases ht0 : Tendsto w atTop (𝓝 0)
        · exact .inr (.inl ht0)
        · exact .inl (by dsimp only [C]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht0, hN1])
      · exact .inr (.inr (.inl hpos))
      · exact .inr (.inr (.inr hanti))
    have hw_prev_pos : 0 < w (N * prev.2.1) := hw.pos (Nat.mul_pos (by omega) hprev1)
    have hε_pos : 0 < w (N * prev.2.1) / ((i + 2 : ℕ) : ℝ) ^ 2 := by positivity
    obtain ⟨d', p', q', hd'p, hmin, _, hB, heps, hp'p, hXp, hp2X, hq'p, hpq, hq2p⟩ :=
      exists_bertrand_step hc hN hw hw1 hd₀ hw_mono hcond2_C (prev.1 + 1) hC1
        (4 * Real.exp ((N * prev.1 : ℝ) / w (N * prev.2.1) * c)) hε_pos
    let D' : ℕ := @ite _ (Tendsto w atTop (𝓝 0)) instDec (prev.2.1 * d') d'
    have hCD' : C * d' = N * D' := by dsimp only [C, D']; split_ifs <;> ring
    rw [hCD'] at hB heps hXp hp2X
    have hD'1 : 1 ≤ D' := by
      dsimp only [D']; split_ifs
      · exact Nat.mul_pos hprev1 hd'p.pos
      · exact hd'p.pos
    exact ⟨⟨d', D', p', q'⟩, hd'p, Nat.lt_of_succ_le hmin, rfl, hD'1,
      hB, heps, hp'p, hXp, hp2X, hq'p, hpq, hq2p⟩
  let seq : ℕ → Σ' state : ℕ × ℕ × ℕ × ℕ, 1 ≤ state.2.1 :=
    Nat.rec ⟨⟨d₀_val, d₀_val, p₀_val, q₀_val⟩, h0_props.1.pos⟩ fun i ih ↦
      ⟨Classical.choose (hstep_ex i ih.1 ih.2),
        (Classical.choose_spec (hstep_ex i ih.1 ih.2)).2.2.2.1⟩
  let d : ℕ → ℕ := fun i ↦ (seq i).1.1
  let p : ℕ → ℕ := fun i ↦ (seq i).1.2.2.1
  let q : ℕ → ℕ := fun i ↦ (seq i).1.2.2.2
  have hstep : ∀ i : ℕ,
      (d (i + 1)).Prime ∧ d i < d (i + 1) ∧
      (seq (i + 1)).1.2.1 =
        (@ite _ (Tendsto w atTop (𝓝 0)) instDec ((seq i).1.2.1 * d (i + 1)) (d (i + 1))) ∧
      1 ≤ (seq (i + 1)).1.2.1 ∧
      4 * Real.exp ((N * d i : ℝ) / w (N * (seq i).1.2.1) * c) ≤
        Real.exp ((N * d (i + 1) : ℝ) / w (N * (seq (i + 1)).1.2.1) * c) ∧
      (Tendsto w atTop (𝓝 0) →
        w (N * (seq (i + 1)).1.2.1) ≤ w (N * (seq i).1.2.1) / ((i + 2 : ℕ) : ℝ) ^ 2) ∧
      (p (i + 1)).Prime ∧
      Real.exp ((N * d (i + 1) : ℝ) / w (N * (seq (i + 1)).1.2.1) * c) ≤ p (i + 1) ∧
      (p (i + 1) : ℝ) ≤ 2 * Real.exp ((N * d (i + 1) : ℝ) / w (N * (seq (i + 1)).1.2.1) * c) ∧
      (q (i + 1)).Prime ∧ p (i + 1) < q (i + 1) ∧ q (i + 1) < 2 * p (i + 1) :=
    fun i ↦ Classical.choose_spec (hstep_ex i (seq i).1 (seq i).2)
  have hD_state : ∀ i : ℕ, (seq i).1.2.1 = D d i := fun i ↦ by
    induction i with
    | zero =>
      dsimp only [D]; rw [explicitDegBound_zero]; rfl
    | succ i ih =>
      obtain ⟨_, _, hD_eq, _⟩ := hstep i
      rw [hD_eq, ih]; dsimp only [D]
      by_cases ht0 : Tendsto w atTop (𝓝 0)
      · rw [explicitDegBound_of_tendsto_zero ht0, explicitDegBound_of_tendsto_zero ht0,
          ite_eq_left_iff.mpr fun h ↦ absurd ht0 h]
        exact (Fin.prod_univ_castSucc (fun j : Fin (i + 2) ↦ d j)).symm
      · rw [explicitDegBound_of_not_tendsto_zero ht0, explicitDegBound_of_not_tendsto_zero ht0,
          ite_eq_right_iff.mpr fun h ↦ absurd h ht0]
  have hD0 : D d 0 = d 0 := explicitDegBound_zero w d
  have hn1 : ∀ i, 4 * Real.exp ((N * d i : ℝ) / w (N * D d i) * c) ≤
      Real.exp ((N * d (i + 1) : ℝ) / w (N * D d (i + 1)) * c) := fun i ↦ by
    obtain ⟨_, _, _, _, hB, _⟩ := hstep i; rwa [hD_state i, hD_state (i + 1)] at hB
  have hn2 : ∀ i, Real.exp ((N * d i : ℝ) / w (N * D d i) * c) ≤ p i ∧
      (p i : ℝ) ≤ 2 * Real.exp ((N * d i : ℝ) / w (N * D d i) * c) := fun i ↦ by
    cases i with
    | zero => rw [hD0]; exact ⟨h0_props.2.2.2.2.2.2.1, h0_props.2.2.2.2.2.2.2.1⟩
    | succ i =>
      obtain ⟨_, _, _, _, _, _, _, hXp, hp2X, _⟩ := hstep i
      rw [hD_state (i + 1)] at hXp hp2X; exact ⟨hXp, hp2X⟩
  have hn3 : ∀ i, p i < q i ∧ q i < 2 * p i := fun i ↦ by
    cases i with
    | zero => exact ⟨h0_props.2.2.2.2.2.2.2.2.2.1, h0_props.2.2.2.2.2.2.2.2.2.2⟩
    | succ i => obtain ⟨_, _, _, _, _, _, _, _, _, _, hpq, hq2p⟩ := hstep i; exact ⟨hpq, hq2p⟩
  have hpq_step : ∀ i, q i < p (i + 1) := fun i ↦ by
    have hq2p : (q i : ℝ) < 2 * (p i : ℝ) := by exact_mod_cast (hn3 i).2
    exact Nat.cast_lt.mp <| calc
      (q i : ℝ) < 2 * (p i : ℝ) := hq2p
      _ ≤ 4 * Real.exp ((N * d i : ℝ) / w (N * D d i) * c) := by linarith [(hn2 i).2]
      _ ≤ Real.exp ((N * d (i + 1) : ℝ) / w (N * D d (i + 1)) * c) := hn1 i
      _ ≤ (p (i + 1) : ℝ) := (hn2 (i + 1)).1
  have hp_strict : StrictMono p := strictMono_nat_of_lt_succ fun i ↦ (hn3 i).1.trans (hpq_step i)
  have hq_strict : StrictMono q :=
    strictMono_nat_of_lt_succ fun i ↦ (hpq_step i).trans (hn3 (i + 1)).1
  refine ⟨d, p, q,
    fun i ↦ by cases i with | zero => exact h0_props.1 | succ i => exact (hstep i).1,
    strictMono_nat_of_lt_succ fun i ↦ (hstep i).2.1,
    fun i ↦ by
      cases i with
      | zero => exact h0_props.2.2.2.2.2.1
      | succ i => obtain ⟨_, _, _, _, _, _, hp'p, _⟩ := hstep i; exact hp'p,
    hp_strict,
    fun i ↦ by
      cases i with
      | zero => exact h0_props.2.2.2.2.2.2.2.2.1
      | succ i => obtain ⟨_, _, _, _, _, _, _, _, _, hq'p, _⟩ := hstep i; exact hq'p,
    hq_strict,
    fun i j heq ↦ by
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact ((hp_strict hij).trans (hn3 j).1).ne heq
      · exact (hn3 i).1.ne heq
      · exact ((hpq_step j).trans_le (hp_strict.monotone (Nat.succ_le_of_lt hji))).ne' heq,
    h0_props.2.2.1, by change 2 ≤ Real.exp ((N * d 0 : ℝ) / w (N * D d 0) * c); rw [hD0]
                       exact h0_props.2.2.2.1,
    hn1, hn2, hn3, ?_⟩
  intro ht0
  have h_inv : Tendsto (fun i : ℕ ↦ (1 : ℝ) / ((i + 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
  have hNpos : 0 < N := by omega
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds h_inv (fun i ↦ ?_) (fun i ↦ ?_)
  · have hwDi := hw.pos (hD_state i ▸ Nat.mul_pos hNpos (seq i).2)
    have hwDi1 := hw.pos (hD_state (i + 1) ▸ Nat.mul_pos hNpos (seq (i + 1)).2)
    positivity
  · have hwDi := hw.pos (hD_state i ▸ Nat.mul_pos hNpos (seq i).2)
    obtain ⟨_, _, _, _, _, heps, _⟩ := hstep i
    have heps' := heps ht0
    rw [hD_state i, hD_state (i + 1)] at heps'
    have hi2_pos : (0 : ℝ) < ((i + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos (i + 1))
    calc ((i + 1 : ℕ) : ℝ) * w (N * D d (i + 1)) / w (N * D d i)
        ≤ ((i + 1 : ℕ) : ℝ) * (w (N * D d i) / ((i + 2 : ℕ) : ℝ) ^ 2) / w (N * D d i) := by gcongr
      _ = ((i + 1 : ℕ) : ℝ) / ((i + 2 : ℕ) : ℝ) ^ 2 := by field_simp [hwDi.ne']
      _ ≤ ((i + 2 : ℕ) : ℝ) / ((i + 2 : ℕ) : ℝ) ^ 2 := by gcongr; norm_num
      _ = 1 / ((i + 2 : ℕ) : ℝ) := by field_simp [hi2_pos.ne']

/-- Existence of strictly increasing prime sequences `(d_i)`, `(p_i)`, `(q_i)` (`0`-indexed)
satisfying the exponential growth, Bertrand-interval, and decay-ratio conditions for any `c > 0`,
`N ≥ 1`, and weight `w` with `w(m) log(m) / m → 0` and `w(m) / m` non-increasing on `m ≥ d₀`. -/
theorem exists_explicit_prime_sequences {c : ℝ} (hc : 0 < c) {N : ℕ} (hN : 1 ≤ N)
    {w : ℕ → ℝ} (hw : IsWeight w)
    (hw1 : Tendsto (fun m : ℕ ↦ w m * Real.log m / m) atTop (𝓝 0))
    {d₀ : ℕ} (hd₀ : 1 ≤ d₀)
    (hw_mono : (∀ m₁ m₂, d₀ ≤ m₁ → m₁ ≤ m₂ → w m₁ ≤ w m₂) ∨
      (∀ m₁ m₂, d₀ ≤ m₁ → m₁ ≤ m₂ → w m₂ ≤ w m₁))
    (hw_div_anti : ∀ m₁ m₂, d₀ ≤ m₁ → m₁ ≤ m₂ → w m₂ / m₂ ≤ w m₁ / m₁) :
    ∃ d p q : ℕ → ℕ,
      (∀ i, (d i).Prime) ∧ StrictMono d ∧
      (∀ i, (p i).Prime) ∧ StrictMono p ∧
      (∀ i, (q i).Prime) ∧ StrictMono q ∧
      (∀ i j, p i ≠ q j) ∧
      d₀ ≤ d 0 ∧
      2 ≤ Real.exp ((N * d 0 : ℝ) / w (N * explicitDegBound w d 0) * c) ∧
      (∀ i, 4 * Real.exp ((N * d i : ℝ) / w (N * explicitDegBound w d i) * c) ≤
        Real.exp ((N * d (i + 1) : ℝ) / w (N * explicitDegBound w d (i + 1)) * c)) ∧
      (∀ i, Real.exp ((N * d i : ℝ) / w (N * explicitDegBound w d i) * c) ≤ p i ∧
        (p i : ℝ) ≤ 2 * Real.exp ((N * d i : ℝ) / w (N * explicitDegBound w d i) * c)) ∧
      (∀ i, p i < q i ∧ q i < 2 * p i) ∧
      (Tendsto w atTop (𝓝 0) →
        Tendsto (fun i ↦ ((i + 1 : ℕ) : ℝ) * w (N * explicitDegBound w d (i + 1)) /
          w (N * explicitDegBound w d i)) atTop (𝓝 0)) :=
  exists_explicit_prime_sequences_of_no_cond2 hc hN hw hw1 hd₀ hw_mono (.inr (.inr hw_div_anti))

/-! ### Kummer limit union, asymptotic discriminant coprimality, and shell height bound -/

/-- Interleaving and disjointness of `(p_i)` and `(q_i)` from the exponential growth and Bertrand
inequalities. -/
theorem prime_seq_strict_and_distinct {c : ℝ} {N₀ : ℕ} {w : ℕ → ℝ} {d p q : ℕ → ℕ}
    (hn1 : ∀ i, 4 * Real.exp ((N₀ * d i : ℝ) / w (N₀ * explicitDegBound w d i) * c) ≤
      Real.exp ((N₀ * d (i + 1) : ℝ) / w (N₀ * explicitDegBound w d (i + 1)) * c))
    (hn2 : ∀ i, Real.exp ((N₀ * d i : ℝ) / w (N₀ * explicitDegBound w d i) * c) ≤ p i ∧
      (p i : ℝ) ≤ 2 * Real.exp ((N₀ * d i : ℝ) / w (N₀ * explicitDegBound w d i) * c))
    (hn3 : ∀ i, p i < q i ∧ q i < 2 * p i) :
    (∀ i, q i < p (i + 1)) ∧ StrictMono p ∧ ∀ i j, p i ≠ q j := by
  have hqp : ∀ i, q i < p (i + 1) := fun i ↦ by
    have hq2p : (q i : ℝ) < 2 * (p i : ℝ) := by exact_mod_cast (hn3 i).2
    exact Nat.cast_lt.mp <| calc
      (q i : ℝ) < 2 * (p i : ℝ) := hq2p
      _ ≤ 4 * Real.exp ((N₀ * d i : ℝ) / w (N₀ * explicitDegBound w d i) * c) := by
          linarith [(hn2 i).2]
      _ ≤ Real.exp ((N₀ * d (i + 1) : ℝ) / w (N₀ * explicitDegBound w d (i + 1)) * c) := hn1 i
      _ ≤ (p (i + 1) : ℝ) := (hn2 (i + 1)).1
  have hp_strict : StrictMono p := strictMono_nat_of_lt_succ fun i ↦ (hn3 i).1.trans (hqp i)
  refine ⟨hqp, hp_strict, fun i j heq ↦ ?_⟩
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact ((hp_strict hij).trans (hn3 j).1).ne heq
  · exact (hn3 i).1.ne heq
  · exact ((hqp j).trans_le (hp_strict.monotone (Nat.succ_le_of_lt hji))).ne' heq

private lemma exists_isPrimitiveRoot_prime {m : ℕ} (hm : m.Prime) :
    ∃ ζ : AlgebraicClosure ℚ, IsPrimitiveRoot ζ m := by
  have : NeZero (m : AlgebraicClosure ℚ) := ⟨Nat.cast_ne_zero.mpr hm.ne_zero⟩
  have hdeg : (Polynomial.cyclotomic m (AlgebraicClosure ℚ)).degree ≠ 0 := by
    rw [Polynomial.degree_cyclotomic, Nat.totient_prime hm]
    have hne : m - 1 ≠ 0 := by have := hm.two_le; omega
    exact_mod_cast hne
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic m (AlgebraicClosure ℚ)) hdeg
  exact ⟨ζ, (Polynomial.isRoot_cyclotomic_iff (n := m) (R := AlgebraicClosure ℚ)).mp hζ⟩

/-- The bounded-degree set over `kummerLimit α` is the ascending union of the bounded-degree sets
over the finite Kummer stages `kummerField α i`. -/
theorem boundedDegreeSet_kummerLimit_eq_iUnion (α : ℕ → AlgebraicClosure ℚ) (M : ℕ) :
    Height.boundedDegreeSet (kummerLimit α) M =
      ⋃ i : ℕ, Height.boundedDegreeSet (kummerField α i) M := by
  ext a
  simp only [Set.mem_iUnion, Height.mem_boundedDegreeSet]
  constructor
  · intro ha
    let L := kummerLimit α
    let P : L[X] := minpoly L a
    have hP_int : IsIntegral L a := (isIntegral_qbar a).tower_top
    have hP_deg : P.natDegree ≤ M := by rwa [← IntermediateField.adjoin.finrank hP_int]
    have hcoeff_mem : ∀ k ∈ P.support,
        ∃ j : ℕ, (P.coeff k : AlgebraicClosure ℚ) ∈ kummerField α j :=
      fun k _ ↦ (mem_kummerLimit_iff_exists_mem_kummerField α).mp (P.coeff k).2
    classical
    choose idx hidx using hcoeff_mem
    let i : ℕ := P.support.attach.sup fun k ↦ idx k.1 k.2
    have hall : ∀ k : ℕ, (P.coeff k : AlgebraicClosure ℚ) ∈ kummerField α i := fun k ↦ by
      by_cases hk : k ∈ P.support
      · exact kummerField_mono α
          (Finset.le_sup (f := fun r : {r // r ∈ P.support} ↦ idx r.1 r.2)
            (Finset.mem_attach P.support ⟨k, hk⟩))
          (hidx k hk)
      · rw [Polynomial.notMem_support_iff.mp hk, ZeroMemClass.coe_zero]; exact zero_mem _
    let K := kummerField α i
    let Q : K[X] :=
      ∑ k ∈ Finset.range (P.natDegree + 1),
        Polynomial.monomial k ⟨(P.coeff k : AlgebraicClosure ℚ), hall k⟩
    have hQ_map : Q.map (IntermediateField.inclusion (kummerField_le_kummerLimit α i)).toRingHom =
        P := by
      dsimp only [Q]
      rw [Polynomial.map_sum]
      conv_rhs => rw [Polynomial.as_sum_range P]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Polynomial.map_monomial]
      exact congrArg (Polynomial.monomial k) (Subtype.ext rfl)
    have hQ_ne : Q ≠ 0 := fun h0 ↦
      minpoly.ne_zero hP_int (show P = 0 by rw [← hQ_map, h0, Polynomial.map_zero])
    have hQ_aeval : Polynomial.aeval a Q = 0 := by
      have hcomp : Polynomial.aeval a P = Polynomial.aeval a Q := by
        rw [← hQ_map, Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map]; rfl
      rw [← hcomp]; exact minpoly.aeval L a
    have hQ_deg : Q.natDegree = P.natDegree := by
      rw [← hQ_map]
      exact (Polynomial.natDegree_map_eq_of_injective
        (IntermediateField.inclusion (kummerField_le_kummerLimit α i)).injective Q).symm
    refine ⟨i, ?_⟩
    rw [IntermediateField.adjoin.finrank (isIntegral_qbar a).tower_top]
    exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd K a hQ_aeval) hQ_ne).trans
      (hQ_deg.trans_le hP_deg)
  · rintro ⟨i, hi⟩
    exact Height.mem_boundedDegreeSet.mp
      (Height.boundedDegreeSet_mono_field (kummerField_le_kummerLimit α i) M
        (Height.mem_boundedDegreeSet.mpr hi))

/-- If `w` is a weight with `w(m) log(m) / m → 0`, then `w(m) / m → 0`. -/
theorem tendsto_weight_div_id_zero {w : ℕ → ℝ} (hw : IsWeight w)
    (hw1 : Tendsto (fun m : ℕ ↦ w m * Real.log m / m) atTop (𝓝 0)) :
    Tendsto (fun m : ℕ ↦ w m / m) atTop (𝓝 0) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hw1.div_const (Real.log 2)) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 2] with m hm
    exact div_nonneg (hw.pos (by omega)).le (Nat.cast_nonneg m)
  · filter_upwards [Filter.eventually_ge_atTop 2] with m hm
    have hwm : 0 ≤ w m := (hw.pos (by omega)).le
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hlog_ge : Real.log 2 ≤ Real.log m :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hm)
    calc w m / m = (w m * Real.log 2 / m) / Real.log 2 := by field_simp [hlog2_pos.ne']
      _ ≤ (w m * Real.log m / m) / Real.log 2 := by gcongr

/-- Asymptotic vanishing `w(N₀ D_i) log(M d_i) / (N₀ d_i) → 0` for any weight `w` satisfying
`w(m) log(m) / m → 0`. -/
theorem tendsto_weight_mul_log_div_zero {w : ℕ → ℝ} (hw : IsWeight w)
    (hw1 : Tendsto (fun m : ℕ ↦ w m * Real.log m / m) atTop (𝓝 0))
    {d₀ : ℕ} (hd₀ : 1 ≤ d₀)
    (hw_mono : (∀ m₁ m₂, d₀ ≤ m₁ → m₁ ≤ m₂ → w m₁ ≤ w m₂) ∨
      (∀ m₁ m₂, d₀ ≤ m₁ → m₁ ≤ m₂ → w m₂ ≤ w m₁))
    {N₀ : ℕ} (hN₀ : 1 ≤ N₀) {d : ℕ → ℕ}
    (hd_prime : ∀ i, (d i).Prime) (hd_strict : StrictMono d) (hd_ge : d₀ ≤ d 0)
    (M : ℕ) (hM : 1 ≤ M) :
    Tendsto (fun i ↦ w (N₀ * explicitDegBound w d i) * Real.log (M * d i) / (N₀ * d i))
      atTop (𝓝 0) := by
  have hd_top : Tendsto d atTop atTop := hd_strict.tendsto_atTop
  have hNd_top : Tendsto (fun i ↦ N₀ * d i) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ by
      obtain ⟨k, hk⟩ := Filter.tendsto_atTop_atTop.mp hd_top b
      exact ⟨k, fun i hi ↦ (hk i hi).trans (Nat.le_mul_of_pos_left _ (by omega))⟩
  have hlog_bd : ∀ᶠ i : ℕ in atTop, Real.log (M * d i : ℝ) ≤ 2 * Real.log (d i) := by
    filter_upwards [tendsto_atTop.mp hd_top M] with i hMi
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
    have hdi_pos : (0 : ℝ) < d i := Nat.cast_pos.mpr (hd_prime i).pos
    rw [Real.log_mul hM_pos.ne' hdi_pos.ne']
    have hle : Real.log M ≤ Real.log (d i) := Real.log_le_log hM_pos (by exact_mod_cast hMi)
    linarith
  have hnn : ∀ᶠ i : ℕ in atTop,
      0 ≤ w (N₀ * explicitDegBound w d i) * Real.log (M * d i) / (N₀ * d i) :=
    Filter.Eventually.of_forall fun i ↦ by
      have hw_pos : 0 < w (N₀ * explicitDegBound w d i) :=
        hw.pos (Nat.mul_pos (by omega : 0 < N₀)
          (explicitDegBound_pos w (fun j ↦ (hd_prime j).pos) i))
      have hMd1 : (1 : ℝ) ≤ (M : ℝ) * (d i : ℝ) := by
        have h1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
        have h2 : (1 : ℝ) ≤ d i := by exact_mod_cast (hd_prime i).one_le
        nlinarith
      have hlog_nn : 0 ≤ Real.log ((M : ℝ) * (d i : ℝ)) := Real.log_nonneg hMd1
      positivity
  by_cases ht0 : Tendsto w atTop (𝓝 0)
  · have hdec : ∀ m₁ m₂, d₀ ≤ m₁ → m₁ ≤ m₂ → w m₂ ≤ w m₁ := by
      rcases hw_mono with hinc | hdec
      · exfalso
        have hev : ∀ᶠ m : ℕ in atTop, w m < w d₀ := (tendsto_order.mp ht0).2 (w d₀) (hw.pos hd₀)
        obtain ⟨m, hm1, hm2⟩ := (hev.and (Filter.eventually_ge_atTop d₀)).exists
        exact not_lt_of_ge (hinc d₀ m le_rfl hm2) hm1
      · exact hdec
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (hw1.comp hd_top).const_mul 2) hnn ?_
    filter_upwards [hlog_bd] with i hli
    have hdi : d₀ ≤ d i := hd_ge.trans (hd_strict.monotone (Nat.zero_le i))
    have hleD : d i ≤ N₀ * explicitDegBound w d i :=
      (le_explicitDegBound w (fun j ↦ (hd_prime j).one_le) i).trans
        (Nat.le_mul_of_pos_left _ (by omega))
    have hw_le : w (N₀ * explicitDegBound w d i) ≤ w (d i) := hdec _ _ hdi hleD
    have hwdi_nn : 0 ≤ w (d i) := (hw.pos (hd_prime i).one_le).le
    have hdi_pos : (0 : ℝ) < d i := Nat.cast_pos.mpr (hd_prime i).pos
    have hN₀_ge : (1 : ℝ) ≤ N₀ := by exact_mod_cast hN₀
    have hlog_nn : 0 ≤ Real.log (d i) := Real.log_nonneg (by exact_mod_cast (hd_prime i).one_le)
    have hlogMd_nn : 0 ≤ Real.log ((M : ℝ) * (d i : ℝ)) := Real.log_nonneg (by
      have h1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
      have h2 : (1 : ℝ) ≤ d i := by exact_mod_cast (hd_prime i).one_le
      nlinarith)
    calc w (N₀ * explicitDegBound w d i) * Real.log (M * d i) / (N₀ * d i)
        ≤ w (d i) * (2 * Real.log (d i)) / (1 * d i) := by gcongr
      _ = 2 * (w (d i) * Real.log (d i) / d i) := by ring
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (hw1.comp hNd_top).const_mul 2) hnn ?_
    filter_upwards [hlog_bd] with i hli
    simp only [explicitDegBound_of_not_tendsto_zero ht0]
    have hw_nn : 0 ≤ w (N₀ * d i) := (hw.pos (Nat.mul_pos (by omega : 0 < N₀) (hd_prime i).pos)).le
    have hdi_pos : (0 : ℝ) < d i := Nat.cast_pos.mpr (hd_prime i).pos
    have hlog_le : Real.log (d i) ≤ Real.log ((N₀ : ℝ) * d i) :=
      Real.log_le_log hdi_pos (le_mul_of_one_le_left hdi_pos.le (by exact_mod_cast hN₀))
    calc w (N₀ * d i) * Real.log (M * d i) / (N₀ * d i)
        ≤ w (N₀ * d i) * (2 * Real.log ((N₀ : ℝ) * d i)) / (N₀ * d i) := by gcongr; linarith
      _ = 2 * (w (N₀ * d i) * Real.log ((N₀ : ℝ) * d i) / ((N₀ : ℝ) * d i)) := by ring

/-- For all sufficiently large `i`, neither `p_i` nor `q_i` divides the discriminant of
`kummerField α i`. -/
theorem eventually_not_dvd_discr_kummerField
    {c : ℝ} (hc : 0 < c) {N₀ : ℕ} (hN₀ : 1 ≤ N₀)
    {w : ℕ → ℝ} (hw : IsWeight w)
    (hw1 : Tendsto (fun m : ℕ ↦ w m * Real.log m / m) atTop (𝓝 0))
    {d₀ : ℕ} (hd₀ : 1 ≤ d₀)
    (hw_mono : (∀ m₁ m₂, d₀ ≤ m₁ → m₁ ≤ m₂ → w m₁ ≤ w m₂) ∨
      (∀ m₁ m₂, d₀ ≤ m₁ → m₁ ≤ m₂ → w m₂ ≤ w m₁))
    {d p q : ℕ → ℕ} {α : ℕ → AlgebraicClosure ℚ}
    (hd_prime : ∀ i, (d i).Prime) (hd_strict : StrictMono d) (hd_ge : d₀ ≤ d 0)
    (hp_prime : ∀ i, (p i).Prime) (hq_prime : ∀ i, (q i).Prime)
    (hα : ∀ i, (α i) ^ (d i) = (p i : AlgebraicClosure ℚ) / (q i : AlgebraicClosure ℚ))
    (hn1 : ∀ i, 4 * Real.exp ((N₀ * d i : ℝ) / w (N₀ * explicitDegBound w d i) * c) ≤
      Real.exp ((N₀ * d (i + 1) : ℝ) / w (N₀ * explicitDegBound w d (i + 1)) * c))
    (hn2 : ∀ i, Real.exp ((N₀ * d i : ℝ) / w (N₀ * explicitDegBound w d i) * c) ≤ p i ∧
      (p i : ℝ) ≤ 2 * Real.exp ((N₀ * d i : ℝ) / w (N₀ * explicitDegBound w d i) * c))
    (hn3 : ∀ i, p i < q i ∧ q i < 2 * p i) :
    ∀ᶠ i : ℕ in atTop,
      ¬ p i ∣ (NumberField.discr (kummerField α i)).natAbs ∧
      ¬ q i ∣ (NumberField.discr (kummerField α i)).natAbs := by
  obtain ⟨hqp, hp_strict, _⟩ := prime_seq_strict_and_distinct hn1 hn2 hn3
  have hq_lt_p : ∀ {j i}, j < i → q j < p i := fun {j i} hji ↦
    (hqp j).trans_le (hp_strict.monotone (Nat.succ_le_of_lt hji))
  have hlim := tendsto_weight_mul_log_div_zero hw hw1 hd₀ hw_mono hN₀ hd_prime hd_strict hd_ge
    1 le_rfl
  filter_upwards [(tendsto_order.mp hlim).2 c hc] with i hi
  simp only [Nat.cast_one, one_mul] at hi
  have hwD_pos : 0 < w (N₀ * explicitDegBound w d i) :=
    hw.pos (Nat.mul_pos (by omega : 0 < N₀) (explicitDegBound_pos w (fun j ↦ (hd_prime j).pos) i))
  have hNd_pos : (0 : ℝ) < (N₀ * d i : ℝ) := by have := (hd_prime i).pos; positivity
  have hlog_lt : Real.log (d i) < (N₀ * d i : ℝ) / w (N₀ * explicitDegBound w d i) * c := by
    rw [div_lt_iff₀ hNd_pos] at hi
    rw [div_mul_eq_mul_div, lt_div_iff₀ hwD_pos]; linarith
  have hdi_lt_pi : d i < p i := Nat.cast_lt.mp <| calc
    (d i : ℝ) = Real.exp (Real.log (d i)) := (Real.exp_log (Nat.cast_pos.mpr (hd_prime i).pos)).symm
    _ < Real.exp ((N₀ * d i : ℝ) / w (N₀ * explicitDegBound w d i) * c) :=
        Real.exp_lt_exp.mpr hlog_lt
    _ ≤ (p i : ℝ) := (hn2 i).1
  have hpq_ne : ∀ j, p j ≠ q j := fun j ↦ (hn3 j).1.ne
  refine ⟨fun hdvd ↦ ?_, fun hdvd ↦ ?_⟩
  · obtain ⟨j, hji, heq | heq | heq⟩ := prime_dvd_discr_kummerField_mem hd_prime hd_strict
      hp_prime hq_prime hα hpq_ne i (hp_prime i) hdvd
    · exact ((hd_strict hji).trans hdi_lt_pi).ne' heq
    · exact (hp_strict hji).ne' heq
    · exact (hq_lt_p hji).ne' heq
  · obtain ⟨j, hji, heq | heq | heq⟩ := prime_dvd_discr_kummerField_mem hd_prime hd_strict
      hp_prime hq_prime hα hpq_ne i (hq_prime i) hdvd
    · exact ((hd_strict hji).trans (hdi_lt_pi.trans (hn3 i).1)).ne' heq
    · exact ((hp_strict hji).trans (hn3 i).1).ne' heq
    · exact ((hq_lt_p hji).trans (hn3 i).1).ne' heq

private lemma finrank_and_relDiscr_dvd_of_le
    {K : Type*} [Field K] [NumberField K] [Algebra K (AlgebraicClosure ℚ)]
    {F E : IntermediateField K (AlgebraicClosure ℚ)} [NumberField F] [NumberField E]
    (hFE : F ≤ E) :
    ∃ s : ℕ, 1 ≤ s ∧ Module.finrank K E = s * Module.finrank K F ∧
      (Ideal.absNorm (TauCeti.relDiscr (𝓞 K) (𝓞 F))) ^ s ∣
        Ideal.absNorm (TauCeti.relDiscr (𝓞 K) (𝓞 E)) := by
  let _ : Algebra F E := (IntermediateField.inclusion hFE).toRingHom.toAlgebra
  have : IsScalarTower K F E := IsScalarTower.of_algebraMap_eq fun _ ↦ Subtype.ext rfl
  have : IsScalarTower ℚ F E := IsScalarTower.of_algebraMap_eq fun _ ↦ Subtype.ext rfl
  have : FiniteDimensional K F := Module.Finite.of_restrictScalars_finite ℚ K F
  have : FiniteDimensional K E := Module.Finite.of_restrictScalars_finite ℚ K E
  have : FiniteDimensional F E := Module.Finite.of_restrictScalars_finite K F E
  refine ⟨Module.finrank F E, Module.finrank_pos,
    by rw [← Module.finrank_mul_finrank K F E, mul_comm],
    by rw [NumberField.absNorm_relDiscr_tower K F E]; exact dvd_mul_left _ _⟩

private lemma silverman_adjoin_lower_bound_of_dvd
    {K : Type*} [Field K] [NumberField K] [Algebra K (AlgebraicClosure ℚ)]
    {a : AlgebraicClosure ℚ} {s d p q : ℕ}
    (hs : 1 ≤ s) (hd : d.Prime) (hp : p.Prime) (hpq : p < q)
    (hKE : Module.finrank K K⟮a⟯ = s * d)
    [NumberField K⟮a⟯]
    (hdvd : (p * q) ^ (Module.finrank ℚ K * (d - 1) * s) ∣
      Ideal.absNorm (TauCeti.relDiscr (𝓞 K) (𝓞 K⟮a⟯)))
    {X : ℝ} (hX : Real.exp X ≤ p) :
    1 / (2 * ((s * d : ℝ) - 1)) * (2 * ((d : ℝ) - 1) * X / (d : ℝ) - Real.log (s * d : ℝ)) <
      NumberField.absLogHeight₁ a := by
  have hm_gt1 : 1 < Module.finrank K K⟮a⟯ := by rw [hKE]; have := hd.two_le; nlinarith
  have hsil := NumberField.silverman_lower_bound_absLogHeight₁_adjoin (K := K) (a := a) hm_gt1
  dsimp only at hsil
  have hKE_r : (Module.finrank K K⟮a⟯ : ℝ) = (s : ℝ) * (d : ℝ) := by exact_mod_cast hKE
  rw [hKE_r] at hsil
  have hexp_pos : 0 < Module.finrank ℚ K * (d - 1) * s :=
    Nat.mul_pos (Nat.mul_pos Module.finrank_pos (by have := hd.two_le; omega)) hs
  have hnorm_gt : (p : ℝ) ^ (2 * (Module.finrank ℚ K * (d - 1) * s)) <
      (Ideal.absNorm (TauCeti.relDiscr (𝓞 K) (𝓞 K⟮a⟯)) : ℝ) := by
    have h1 : (p : ℝ) ^ 2 < ((p * q : ℕ) : ℝ) := by
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
      have hpq_lt : (p : ℝ) < q := by exact_mod_cast hpq
      rw [sq, Nat.cast_mul]; gcongr
    have h2 : ((p : ℝ) ^ 2) ^ (Module.finrank ℚ K * (d - 1) * s) <
        ((p * q : ℕ) : ℝ) ^ (Module.finrank ℚ K * (d - 1) * s) :=
      pow_lt_pow_left₀ h1 (by positivity) hexp_pos.ne'
    have h3 : ((p * q : ℕ) : ℝ) ^ (Module.finrank ℚ K * (d - 1) * s) ≤
        (Ideal.absNorm (TauCeti.relDiscr (𝓞 K) (𝓞 K⟮a⟯)) : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (NumberField.absNorm_relDiscr_pos K K⟮a⟯) hdvd
    rw [← pow_mul] at h2; exact lt_of_lt_of_le h2 h3
  have hlog_gt : 2 * (Module.finrank ℚ K : ℝ) * ((d : ℝ) - 1) * (s : ℝ) * Real.log p <
      Real.log (Ideal.absNorm (TauCeti.relDiscr (𝓞 K) (𝓞 K⟮a⟯))) := by
    have hlp := Real.log_lt_log (pow_pos (Nat.cast_pos.mpr hp.pos) _) hnorm_gt
    rw [Real.log_pow] at hlp
    have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub hd.one_le, Nat.cast_one]
    push_cast [hd1] at hlp; linarith
  have hsd_sub_pos : (0 : ℝ) < (s : ℝ) * (d : ℝ) - 1 := by
    have h1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
    have h2 : (2 : ℝ) ≤ d := by exact_mod_cast hd.two_le
    nlinarith
  have hK_pos : (0 : ℝ) < Module.finrank ℚ K := Nat.cast_pos.mpr Module.finrank_pos
  have hs_rpos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hd_rpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd.pos
  have hlog_div_gt : 2 * ((d : ℝ) - 1) * Real.log p / (d : ℝ) <
      Real.log (Ideal.absNorm (TauCeti.relDiscr (𝓞 K) (𝓞 K⟮a⟯))) /
        (((s : ℝ) * (d : ℝ)) * (Module.finrank ℚ K : ℝ)) := by
    rw [lt_div_iff₀ (by positivity)]
    have heq : 2 * ((d : ℝ) - 1) * Real.log p / (d : ℝ) *
        ((s : ℝ) * (d : ℝ) * (Module.finrank ℚ K : ℝ)) =
        2 * (Module.finrank ℚ K : ℝ) * ((d : ℝ) - 1) * (s : ℝ) * Real.log p := by
      field_simp [hd_rpos.ne']
    rw [heq]; exact hlog_gt
  have hlogp_ge : X ≤ Real.log p := by
    have h := Real.log_le_log (Real.exp_pos X) hX; rwa [Real.log_exp] at h
  have hd1_nn : 0 ≤ (d : ℝ) - 1 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd.one_le
    linarith
  have hterm_ge : 2 * ((d : ℝ) - 1) * X / (d : ℝ) ≤ 2 * ((d : ℝ) - 1) * Real.log p / (d : ℝ) := by
    gcongr
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_left
    (sub_lt_sub_right (lt_of_le_of_lt hterm_ge hlog_div_gt) _) (by positivity)) hsil

/-- Silverman shell height lower bound: for `M < d_i` and `p_i, q_i ∤ |Δ_{K_i}|`, every
`a ∈ K_{i+1}^(M) \ K_i^(M)` admits `1 ≤ s ≤ M` with `s d_i ≤ deg a ≤ s ∏_{j ≤ i} d_j` and the
explicit lower bound on `h(a)`. -/
theorem kummer_shell_absLogHeight₁_gt
    {c : ℝ} {N₀ : ℕ} {w : ℕ → ℝ} {d p q : ℕ → ℕ} {α : ℕ → AlgebraicClosure ℚ}
    (hd_prime : ∀ i, (d i).Prime) (hd_strict : StrictMono d)
    (hp_prime : ∀ i, (p i).Prime) (hq_prime : ∀ i, (q i).Prime)
    (hα : ∀ i, (α i) ^ (d i) = (p i : AlgebraicClosure ℚ) / (q i : AlgebraicClosure ℚ))
    (hpq_distinct : ∀ i j, p i ≠ q j)
    (hn2_lo : ∀ i, Real.exp ((N₀ * d i : ℝ) / w (N₀ * explicitDegBound w d i) * c) ≤ p i)
    (hn3_lo : ∀ i, p i < q i)
    {M i : ℕ} (hMd : M < d i)
    (hp_ndvd : ¬ p i ∣ (NumberField.discr (kummerField α i)).natAbs)
    (hq_ndvd : ¬ q i ∣ (NumberField.discr (kummerField α i)).natAbs)
    {a : AlgebraicClosure ℚ}
    (ha_in : a ∈ Height.boundedDegreeSet (kummerField α (i + 1)) M)
    (ha_out : a ∉ Height.boundedDegreeSet (kummerField α i) M) :
    ∃ s : ℕ, 1 ≤ s ∧ s ≤ M ∧
      s * d i ≤ deg a ∧ deg a ≤ s * ∏ j : Fin (i + 1), d j ∧
      1 / (2 * ((s * d i : ℝ) - 1)) *
        (2 * (N₀ : ℝ) * ((d i : ℝ) - 1) / w (N₀ * explicitDegBound w d i) * c -
          Real.log (s * d i : ℝ)) < NumberField.absLogHeight₁ a := by
  have hpq_ne : ∀ j, p j ≠ q j := fun j ↦ hpq_distinct j j
  let K := kummerField α i
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_prime (hd_prime i)
  have hζ_deg : Module.finrank K K⟮ζ⟯ = d i - 1 :=
    finrank_kummerField_adjoin_zeta hd_prime hd_strict hp_prime hq_prime hα hpq_distinct i hζ
  have ha_in' : a ∈ Height.boundedDegreeSet ((K⟮α i⟯).restrictScalars ℚ) M := by
    rwa [← kummerField_succ]
  have hlt_deg : Module.finrank ((K⟮α i⟯).restrictScalars ℚ) ((K⟮α i⟯).restrictScalars ℚ)⟮a⟯ <
      Module.finrank K K⟮a⟯ :=
    lt_of_le_of_lt (Height.mem_boundedDegreeSet.mp ha_in')
      (not_le.mp (mt Height.mem_boundedDegreeSet.mpr ha_out))
  obtain ⟨k, _, hFE⟩ := exists_zeta_pow_mul_adjoin_le (hd_prime i) hMd hζ hζ_deg
    (pow_mem_kummerField hα i)
    (minpoly_kummerField_succ hd_prime hd_strict hp_prime hq_prime hα hpq_ne i) ha_in' hlt_deg
  let γ : AlgebraicClosure ℚ := ζ ^ k * α i
  let F : IntermediateField K (AlgebraicClosure ℚ) := K⟮γ⟯
  let E : IntermediateField K (AlgebraicClosure ℚ) := K⟮a⟯
  have : FiniteDimensional K F :=
    IntermediateField.adjoin.finiteDimensional (isIntegral_qbar γ).tower_top
  have : FiniteDimensional K E :=
    IntermediateField.adjoin.finiteDimensional (isIntegral_qbar a).tower_top
  have hKF : Module.finrank K F = d i := by
    have hγ_pow : γ ^ (d i) = (p i : AlgebraicClosure ℚ) / (q i : AlgebraicClosure ℚ) := by
      dsimp only [γ]
      rw [mul_pow, ← pow_mul, mul_comm k (d i), pow_mul, hζ.pow_eq_one, one_pow, one_mul, hα i]
    have hQγ : Module.finrank ℚ (IntermediateField.adjoin ℚ ({γ} : Set (AlgebraicClosure ℚ))) =
        d i := by
      rw [← deg_def]
      exact deg_kummer_root (hp_prime i) (hq_prime i) (hpq_ne i) (hd_prime i).one_le hγ_pow
    have hcop : Nat.Coprime (Module.finrank ℚ K)
        (Module.finrank ℚ (IntermediateField.adjoin ℚ ({γ} : Set (AlgebraicClosure ℚ)))) := by
      rw [finrank_kummerField_eq_prod hd_prime hd_strict hp_prime hq_prime hα hpq_ne i, hQγ,
        Nat.coprime_fintype_prod_left_iff]
      exact fun j ↦ (Nat.coprime_primes (hd_prime j) (hd_prime i)).mpr (hd_strict j.isLt).ne
    have hsup := (IntermediateField.LinearDisjoint.of_finrank_coprime hcop).finrank_sup
    rw [← restrictScalars_adjoinSimple_eq_sup, hQγ] at hsup
    have hmul := Module.finrank_mul_finrank ℚ K F
    change Module.finrank ℚ K * Module.finrank K F = Module.finrank ℚ (F.restrictScalars ℚ) at hmul
    rw [hsup] at hmul
    exact Nat.eq_of_mul_eq_mul_left Module.finrank_pos hmul
  obtain ⟨s, hs_pos, hKE', hdiscr_pow⟩ :=
    finrank_and_relDiscr_dvd_of_le (K := K) (F := F) (E := E) hFE
  have hKE : Module.finrank K E = s * d i := hKE'.trans (by rw [hKF])
  have hs_le_M : s ≤ M := by
    let K1 := kummerField α (i + 1)
    let E1 : IntermediateField K1 (AlgebraicClosure ℚ) := K1⟮a⟯
    have hE_le_E1 : E.restrictScalars ℚ ≤ E1.restrictScalars ℚ := by
      rw [restrictScalars_adjoinSimple_eq_sup, restrictScalars_adjoinSimple_eq_sup]
      exact sup_le_sup_right (kummerField_le_succ α i) _
    have : FiniteDimensional ℚ (E.restrictScalars ℚ) := instFiniteDimensionalKummerAdjoin α i a
    have : FiniteDimensional ℚ (E1.restrictScalars ℚ) :=
      instFiniteDimensionalKummerAdjoin α (i + 1) a
    have hfin_le : Module.finrank ℚ E ≤ Module.finrank ℚ E1 :=
      Nat.le_of_dvd Module.finrank_pos (IntermediateField.finrank_dvd_of_le_right hE_le_E1)
    rw [← Module.finrank_mul_finrank ℚ K E, ← Module.finrank_mul_finrank ℚ K1 E1, hKE] at hfin_le
    have hK1_fin : Module.finrank ℚ K1 = Module.finrank ℚ K * d i := by
      rw [finrank_kummerField_eq_prod hd_prime hd_strict hp_prime hq_prime hα hpq_ne (i + 1),
        finrank_kummerField_eq_prod hd_prime hd_strict hp_prime hq_prime hα hpq_ne i,
        Fin.prod_univ_castSucc]; rfl
    rw [hK1_fin, mul_assoc] at hfin_le
    have hstep1 : s * d i ≤ d i * Module.finrank K1 E1 :=
      Nat.le_of_mul_le_mul_left hfin_le Module.finrank_pos
    have hstep2 : s * d i ≤ M * d i := hstep1.trans (by
      rw [mul_comm]; exact Nat.mul_le_mul_right _ (Height.mem_boundedDegreeSet.mp ha_in))
    exact Nat.le_of_mul_le_mul_right hstep2 (hd_prime i).pos
  have hsd_le_deg : s * d i ≤ deg a := by
    rw [← hKE, IntermediateField.adjoin.finrank (isIntegral_qbar a).tower_top,
      deg_eq_minpoly_natDegree]
    exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd_map_of_isScalarTower ℚ K a)
      (Polynomial.map_ne_zero (minpoly.ne_zero (isIntegral_qbar a)))).trans_eq
      (Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ K).injective _)
  have hdeg_le : deg a ≤ s * ∏ j : Fin (i + 1), d j := by
    have : FiniteDimensional ℚ (E.restrictScalars ℚ) := instFiniteDimensionalKummerAdjoin α i a
    have h1 := deg_le_finrank_of_mem (K := E.restrictScalars ℚ)
      (IntermediateField.mem_adjoin_simple_self K a)
    change deg a ≤ Module.finrank ℚ E at h1
    rw [← Module.finrank_mul_finrank ℚ K E, hKE,
      finrank_kummerField_eq_prod hd_prime hd_strict hp_prime hq_prime hα hpq_ne i] at h1
    refine h1.trans_eq ?_
    rw [Fin.prod_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; ring
  have hdvd_F := pow_mul_dvd_absNorm_relDiscr_kummer hd_prime hd_strict hp_prime hq_prime hα
    hpq_ne hp_ndvd hq_ndvd hζ k
  have hdvd_E : (p i * q i) ^ (Module.finrank ℚ K * (d i - 1) * s) ∣
      Ideal.absNorm (TauCeti.relDiscr (𝓞 K) (𝓞 E)) := by
    rw [pow_mul]; exact (pow_dvd_pow_of_dvd hdvd_F s).trans hdiscr_pow
  have hsil := silverman_adjoin_lower_bound_of_dvd (K := K) (a := a) hs_pos (hd_prime i)
    (hp_prime i) (hn3_lo i) hKE hdvd_E (hn2_lo i)
  have hd_ne : (d i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hd_prime i).ne_zero
  have heq : 2 * ((d i : ℝ) - 1) * ((N₀ * d i : ℝ) / w (N₀ * explicitDegBound w d i) * c) /
      (d i : ℝ) = 2 * (N₀ : ℝ) * ((d i : ℝ) - 1) / w (N₀ * explicitDegBound w d i) * c := by
    field_simp [hd_ne]
  rw [heq] at hsil
  exact ⟨s, hs_pos, hs_le_M, hsd_le_deg, hdeg_le, hsil⟩

end Papers.arxiv_2308_03981
