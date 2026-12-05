module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Igor S. Sergeev, "An explicit finite $B_k$-sequence", arXiv:2304.03988 (2023-04-08 preprint),
https://arxiv.org/abs/2304.03988. Original paper copyright (c) 2023 Igor S. Sergeev, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical definitions, statements, and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.Combinatorics.Additive.HigherSidon
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.Finite.Trace

import Mathlib.FieldTheory.Finite.Extension
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Singer (1938) Modular Sidon Sequence

This module formalizes the classical Singer (1938) difference-set construction recalled in the
History section of Igor S. Sergeev, *An explicit finite $B_k$-sequence* (`arXiv:2304.03988v1`,
2023-04-08 preprint), on genuine finite-field carriers:

For a finite field `F` with $q$ elements, a degree-$3$ extension `E / F`, and a primitive element
`x : Eˣ`, the trace-zero exponents
$\{d \in \mathbb{Z}/(q^2 + q + 1)\mathbb{Z} \mid \mathrm{Tr}_{E/F}(x^d) = 0\}$
form a $(q + 1)$-element additive Sidon set (equivalently, $B_2[1]$-sequence) in
$\mathbb{Z}/(q^2 + q + 1)\mathbb{Z}$.

## Main declarations

* `singerFinset`: the trace-zero Singer subset in `ZMod (Fintype.card F ^ 2 + Fintype.card F + 1)`.
* `mem_singerFinset_iff`, `coe_singerFinset`: membership and set-coercion characterizations.
* `card_singerFinset`: cardinality `Fintype.card F + 1` of `singerFinset F E x`.
* `isAddSidon_singerFinset`, `isAddSidonOfOrder_singerFinset`: Singer's theorem establishing the
  additive Sidon and $B_2[1]$ properties.
* `exists_singer_sidon`: general existence of $(q + 1)$-element Singer Sidon sets in
  `ZMod (q ^ 2 + q + 1)` for every finite field `F`.
* `exists_singer_sidon_of_isPrimePow`: prime-power existence corollary over `q : ℕ` with
  `IsPrimePow q`.
* `singer_gf2_gf8`: concrete instantiation on `GF(2) ⊂ GF(8)` in `ZMod 7`.

## Source correspondence

Covers the Singer (1938) construction in the **History** section of
`main.tex` (`arXiv:2304.03988v1`):
* Trace-zero definition, cardinality $q + 1$, and Sidon property in $\mathbb{Z}_{q^2 + q + 1}$:
  `singerFinset`, `card_singerFinset`, `isAddSidon_singerFinset`, `exists_singer_sidon`,
  `exists_singer_sidon_of_isPrimePow`.
-/

public section

namespace Papers.arxiv_2304_03988

open Finset Polynomial

private lemma units_orderOf_eq_card_sub_one {E : Type*} [Field E] [Fintype E] {x : Eˣ}
    (hx : Subgroup.zpowers x = ⊤) : orderOf x = Fintype.card E - 1 := by
  classical
  rw [orderOf_eq_card_of_forall_mem_zpowers (fun u ↦ hx ▸ Subgroup.mem_top u),
    Nat.card_eq_fintype_card, Fintype.card_units]

/-! ### Singer (1938) Sidon Sequence -/

section Singer

variable (F E : Type*) [Field F] [Field E] [Fintype F] [Algebra F E]

/-- The Singer (1938) set in `ZMod (Fintype.card F ^ 2 + Fintype.card F + 1)` associated to a
degree-$3$ extension `E / F` of finite fields and a primitive element `x : Eˣ`, consisting of
all residues `d` such that `Algebra.trace F E ((x : E) ^ d.val) = 0`. -/
noncomputable def singerFinset (x : Eˣ) :
    Finset (ZMod (Fintype.card F ^ 2 + Fintype.card F + 1)) := by
  classical
  exact Finset.univ.filter fun d ↦ Algebra.trace F E ((x : E) ^ d.val) = 0

variable {F E}

/-- Membership characterization for `singerFinset`. -/
@[simp, grind =]
theorem mem_singerFinset_iff (x : Eˣ) (d : ZMod (Fintype.card F ^ 2 + Fintype.card F + 1)) :
    d ∈ singerFinset F E x ↔ Algebra.trace F E ((x : E) ^ d.val) = 0 := by
  classical
  simp [singerFinset]

/-- Set coercion characterization for `singerFinset`. -/
theorem coe_singerFinset (x : Eˣ) :
    (singerFinset F E x : Set (ZMod (Fintype.card F ^ 2 + Fintype.card F + 1))) =
      { d | Algebra.trace F E ((x : E) ^ d.val) = 0 } := by
  ext d
  simp

private lemma singer_card_eq_mul [Fintype E] (hk : Module.finrank F E = 3) :
    Fintype.card E - 1 = (Fintype.card F - 1) * (Fintype.card F ^ 2 + Fintype.card F + 1) := by
  have hcard : Fintype.card E = Fintype.card F ^ 3 := by
    rw [Module.card_eq_pow_finrank (K := F) (V := E), hk]
  rw [hcard]
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  zify [hq, show 1 ≤ Fintype.card F ^ 3 from Nat.one_le_pow 3 _ hq]
  ring

private lemma pow_card_eq_self_iff_mem_range (y : E) :
    y ^ Fintype.card F = y ↔ y ∈ Set.range (algebraMap F E) := by
  classical
  let q := Fintype.card F
  have hq : 1 < q := Fintype.one_lt_card
  let P : E[X] := X ^ q - X
  have hP_ne : P ≠ 0 := Polynomial.X_pow_sub_X_ne_zero hq
  have hP_deg : P.natDegree = q := Polynomial.natDegree_X_pow_sub_X hq
  let S : Finset E := Finset.univ.image (algebraMap F E)
  have hS_card : S.card = q := by
    rw [Finset.card_image_of_injective _ (algebraMap F E).injective, Finset.card_univ]
  have hS_sub : S ⊆ P.roots.toFinset := by
    intro z hz
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hz
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
    dsimp only [P, q]
    simp only [eval_sub, eval_pow, eval_X, ← map_pow, FiniteField.pow_card, sub_self]
  have hroots_card : P.roots.toFinset.card ≤ S.card := by
    calc P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' _
      _ = q := hP_deg
      _ = S.card := hS_card.symm
  have h_eq : S = P.roots.toFinset := Finset.eq_of_subset_of_card_le hS_sub hroots_card
  have hy_mem : y ^ q = y ↔ y ∈ P.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
    simp only [P, eval_sub, eval_pow, eval_X, sub_eq_zero]
  rw [hy_mem, ← h_eq]
  simp [S]

private lemma singer_pow_mem_range_iff [Finite E] {x : Eˣ} (hk : Module.finrank F E = 3)
    (hx : Subgroup.zpowers x = ⊤) (k : ℕ) :
    (x : E) ^ k ∈ Set.range (algebraMap F E) ↔
      (Fintype.card F ^ 2 + Fintype.card F + 1) ∣ k := by
  let _ : Fintype E := Fintype.ofFinite E
  let q := Fintype.card F
  have hq : 1 ≤ q := Fintype.card_pos
  have hqm1 : 0 < q - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  have hpow_iff : (x : E) ^ k ∈ Set.range (algebraMap F E) ↔ x ^ (k * (q - 1)) = 1 := by
    rw [← pow_card_eq_self_iff_mem_range]
    have h1 : ((x : E) ^ k) ^ q = (x : E) ^ k ↔ x ^ (k * q) = x ^ k := by
      rw [← pow_mul]
      constructor <;> intro h
      · apply Units.val_injective
        simpa only [Units.val_pow_eq_pow_val] using h
      · have hv := congrArg Units.val h
        simpa only [Units.val_pow_eq_pow_val] using hv
    change ((x : E) ^ k) ^ q = (x : E) ^ k ↔ x ^ (k * (q - 1)) = 1
    rw [h1]
    have hsplit : k * q = k * (q - 1) + k := by
      rw [Nat.mul_sub_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right k hq)]
    rw [hsplit, pow_add]
    exact ⟨fun h ↦ mul_right_cancel (h.trans (one_mul _).symm), fun h ↦ by rw [h, one_mul]⟩
  rw [hpow_iff, ← orderOf_dvd_iff_pow_eq_one, units_orderOf_eq_card_sub_one hx,
    singer_card_eq_mul hk, mul_comm k (q - 1), Nat.mul_dvd_mul_iff_left hqm1]

private lemma singer_zmod_pow_rel [Finite E] {x : Eˣ} (hk : Module.finrank F E = 3)
    (hx : Subgroup.zpowers x = ⊤) {a b : ℕ}
    (hab : (a : ZMod (Fintype.card F ^ 2 + Fintype.card F + 1)) =
      (b : ZMod (Fintype.card F ^ 2 + Fintype.card F + 1))) :
    ∃ c : Fˣ, (x : E) ^ a = algebraMap F E (c : F) * (x : E) ^ b := by
  set M := Fintype.card F ^ 2 + Fintype.card F + 1
  have hmod : a ≡ b [MOD M] := (ZMod.natCast_eq_natCast_iff a b M).mp hab
  rcases le_total b a with hba | hab_le
  · have hdvd : M ∣ a - b := (Nat.modEq_iff_dvd' hba).mp hmod.symm
    obtain ⟨c, hc⟩ := (singer_pow_mem_range_iff hk hx (a - b)).mpr hdvd
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [map_zero] at hc
      exact pow_ne_zero (a - b) x.ne_zero hc.symm
    refine ⟨Units.mk0 c hc0, ?_⟩
    rw [Units.val_mk0, hc, ← pow_add, Nat.sub_add_cancel hba]
  · have hdvd : M ∣ b - a := (Nat.modEq_iff_dvd' hab_le).mp hmod
    obtain ⟨c, hc⟩ := (singer_pow_mem_range_iff hk hx (b - a)).mpr hdvd
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [map_zero] at hc
      exact pow_ne_zero (b - a) x.ne_zero hc.symm
    refine ⟨(Units.mk0 c hc0)⁻¹, ?_⟩
    have hmul : (x : E) ^ (b - a) * (x : E) ^ a = (x : E) ^ b := by
      rw [← pow_add, Nat.sub_add_cancel hab_le]
    rw [Units.val_inv_eq_inv_val, Units.val_mk0, map_inv₀, hc, ← hmul, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero (b - a) x.ne_zero), one_mul]

omit [Fintype F] in
private lemma trace_ne_zero_of_finrank_three [Finite F] [Finite E]
    (hk : Module.finrank F E = 3) :
    Algebra.trace F E ≠ 0 := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  let _ : Fintype E := Fintype.ofFinite E
  intro h0
  let q := Fintype.card F
  have hq : 1 < q := Fintype.one_lt_card
  let P : E[X] := X ^ q ^ 2 + X ^ q + X
  have hq_lt : q < q ^ 2 := by nlinarith
  have hP_deg : P.natDegree = q ^ 2 := by
    have hdeg1 : (X ^ q + X : E[X]).natDegree = q := by
      rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp [hq]
    rw [show P = X ^ q ^ 2 + (X ^ q + X) by ring, natDegree_add_eq_left_of_natDegree_lt]
    · simp
    · rw [hdeg1, natDegree_X_pow]
      exact hq_lt
  have hP_pos : 0 < P.natDegree := by
    rw [hP_deg]
    positivity
  have hP_ne : P ≠ 0 := ne_zero_of_natDegree_gt hP_pos
  have hall_roots : (Finset.univ : Finset E) ⊆ P.roots.toFinset := by
    intro z _
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
    have htr := FiniteField.algebraMap_trace_eq_sum_pow F E z
    rw [h0, LinearMap.zero_apply, map_zero, hk, Nat.card_eq_fintype_card,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at htr
    simp only [P, eval_add, eval_pow, eval_X]
    linear_combination -htr
  have hle : Fintype.card E ≤ q ^ 2 := by
    calc Fintype.card E = (Finset.univ : Finset E).card := Finset.card_univ.symm
      _ ≤ P.roots.toFinset.card := Finset.card_le_card hall_roots
      _ ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' _
      _ = q ^ 2 := hP_deg
  have hcardE : Fintype.card E = q ^ 3 := by
    rw [Module.card_eq_pow_finrank (K := F) (V := E), hk]
  rw [hcardE] at hle
  have hlt : q ^ 2 < q ^ 3 := by nlinarith
  exact (lt_of_le_of_lt hle hlt).false

omit [Fintype F] in
private lemma finrank_ker_trace_eq_two [Finite F] [Finite E] (hk : Module.finrank F E = 3) :
    Module.finrank F (LinearMap.ker (Algebra.trace F E)) = 2 := by
  have hfin : Module.Finite F E := Module.finite_of_finrank_eq_succ hk
  have hne : Algebra.trace F E ≠ 0 := trace_ne_zero_of_finrank_three hk
  have hsurj : Function.Surjective (Algebra.trace F E) := by
    obtain ⟨z, hz⟩ := DFunLike.ne_iff.mp hne
    refine fun r ↦ ⟨(r * (Algebra.trace F E z)⁻¹) • z, ?_⟩
    rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hz, mul_one]
  have hr : Module.finrank F (LinearMap.range (Algebra.trace F E)) = 1 := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self]
  have hsum := LinearMap.finrank_range_add_finrank_ker (Algebra.trace F E)
  rw [hr, hk] at hsum
  omega

private lemma singer_eq_of_eq_algebraMap_mul [Finite E] {x : Eˣ} (hk : Module.finrank F E = 3)
    (hx : Subgroup.zpowers x = ⊤) {d₁ d₂ : ZMod (Fintype.card F ^ 2 + Fintype.card F + 1)}
    {r : F} (h : (x : E) ^ d₁.val = algebraMap F E r * (x : E) ^ d₂.val) :
    d₁ = d₂ := by
  let M := Fintype.card F ^ 2 + Fintype.card F + 1
  have hM_pos : 0 < M := by positivity
  have hM_ne : NeZero M := ⟨hM_pos.ne'⟩
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_mul] at h
    exact pow_ne_zero d₁.val x.ne_zero h
  rcases le_total d₂.val d₁.val with hle | hle
  · have hdiff : (x : E) ^ (d₁.val - d₂.val) = algebraMap F E r := by
      apply mul_right_cancel₀ (pow_ne_zero d₂.val x.ne_zero)
      rw [← pow_add, Nat.sub_add_cancel hle, h]
    have hdvd : M ∣ d₁.val - d₂.val :=
      (singer_pow_mem_range_iff hk hx (d₁.val - d₂.val)).mp ⟨r, hdiff.symm⟩
    have hlt : d₁.val - d₂.val < M := lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt d₁)
    exact ZMod.val_injective M (Nat.le_antisymm (Nat.sub_eq_zero_iff_le.mp
      (Nat.eq_zero_of_dvd_of_lt hdvd hlt)) hle)
  · have hdiff : (x : E) ^ (d₂.val - d₁.val) = algebraMap F E r⁻¹ := by
      apply mul_right_cancel₀ (pow_ne_zero d₁.val x.ne_zero)
      rw [← pow_add, Nat.sub_add_cancel hle, map_inv₀]
      apply mul_left_cancel₀ ((map_ne_zero (algebraMap F E)).mpr hr0)
      rw [← mul_assoc, mul_inv_cancel₀ ((map_ne_zero (algebraMap F E)).mpr hr0), one_mul, h]
    have hdvd : M ∣ d₂.val - d₁.val :=
      (singer_pow_mem_range_iff hk hx (d₂.val - d₁.val)).mp ⟨r⁻¹, hdiff.symm⟩
    have hlt : d₂.val - d₁.val < M := lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt d₂)
    exact ZMod.val_injective M (Nat.le_antisymm hle (Nat.sub_eq_zero_iff_le.mp
      (Nat.eq_zero_of_dvd_of_lt hdvd hlt)))

/-- **Cardinality of the Singer (1938) set**: for a degree-$3$ extension `E / F` of finite fields
and a primitive element `x : Eˣ`, `singerFinset F E x` has cardinality `Fintype.card F + 1`. -/
theorem card_singerFinset (x : Eˣ) (hk : Module.finrank F E = 3)
    (hx : Subgroup.zpowers x = ⊤) :
    (singerFinset F E x).card = Fintype.card F + 1 := by
  classical
  have hfin_mod : Module.Finite F E := Module.finite_of_finrank_eq_succ hk
  have hfin_E : Finite E := Module.finite_of_finite F
  let _ : Fintype E := Fintype.ofFinite E
  let q := Fintype.card F
  let M := q ^ 2 + q + 1
  have hq_gt : 1 < q := Fintype.one_lt_card
  have hqm1 : 0 < q - 1 := Nat.sub_pos_of_lt hq_gt
  have hM_pos : 0 < M := by positivity
  let H : Submodule F E := LinearMap.ker (Algebra.trace F E)
  have hker_fin : Module.finrank F H = 2 := finrank_ker_trace_eq_two hk
  have hH_card : Fintype.card H = q ^ 2 := by
    rw [Module.card_eq_pow_finrank (K := F) (V := H), hker_fin]
  let H_sub : Finset E := Finset.univ.filter fun e : E ↦ Algebra.trace F E e = 0
  have hH_sub_card : H_sub.card = q ^ 2 := by
    rw [← hH_card]
    refine (Finset.card_nbij (fun h : H ↦ (h : E)) ?_ ?_ ?_).symm
    · intro h _
      simp only [Finset.mem_coe, H_sub, Finset.mem_filter, Finset.mem_univ, true_and]
      exact h.2
    · exact fun _ _ _ _ heq ↦ Subtype.ext heq
    · intro e he
      simp only [Finset.mem_coe, H_sub, Finset.mem_filter, Finset.mem_univ, true_and] at he
      exact ⟨⟨e, he⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
  have hH_erase_card : (H_sub.erase 0).card = q ^ 2 - 1 := by
    rw [Finset.card_erase_of_mem (by simp [H_sub]), hH_sub_card]
  let H_units : Finset Eˣ := Finset.univ.filter fun u : Eˣ ↦ Algebra.trace F E (u : E) = 0
  have hH_units_card : H_units.card = q ^ 2 - 1 := by
    rw [← hH_erase_card]
    refine Finset.card_nbij (fun u : Eˣ ↦ (u : E)) ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_coe, H_units, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      simp only [Finset.mem_coe, Finset.mem_erase, H_sub, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact ⟨u.ne_zero, hu⟩
    · exact fun _ _ _ _ h ↦ Units.val_injective h
    · intro e he
      simp only [Finset.mem_coe, Finset.mem_erase, H_sub, Finset.mem_filter, Finset.mem_univ,
        true_and] at he
      refine ⟨Units.mk0 e he.1, ?_, rfl⟩
      simp only [Finset.mem_coe, H_units, Finset.mem_filter, Finset.mem_univ, true_and,
        Units.val_mk0]
      exact he.2
  let f : Fˣ × ZMod M → Eˣ := fun cd ↦ Units.map (algebraMap F E).toMonoidHom cd.1 * x ^ cd.2.val
  have hf_card : ((Finset.univ : Finset Fˣ) ×ˢ singerFinset F E x).card = H_units.card := by
    refine Finset.card_nbij f ?_ ?_ ?_
    · intro cd hcd
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, true_and,
        mem_singerFinset_iff] at hcd
      simp only [Finset.mem_coe, H_units, Finset.mem_filter, Finset.mem_univ, true_and, f,
        Units.val_mul, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
        Units.val_pow_eq_pow_val, ← Algebra.smul_def, map_smul, hcd, smul_zero]
    · intro cd₁ _ cd₂ _ h
      have hval : algebraMap F E (cd₁.1 : F) * (x : E) ^ cd₁.2.val =
          algebraMap F E (cd₂.1 : F) * (x : E) ^ cd₂.2.val := by
        have hv := congrArg Units.val h
        simpa only [f, Units.val_mul, Units.coe_map, RingHom.toMonoidHom_eq_coe,
          MonoidHom.coe_ofClass, Units.val_pow_eq_pow_val] using hv
      have hrel : (x : E) ^ cd₁.2.val =
          algebraMap F E ((cd₂.1 * cd₁.1⁻¹ : Fˣ) : F) * (x : E) ^ cd₂.2.val := by
        calc (x : E) ^ cd₁.2.val
            = algebraMap F E (cd₁.1⁻¹ : Fˣ) *
                (algebraMap F E (cd₁.1 : F) * (x : E) ^ cd₁.2.val) := by
              rw [← mul_assoc, ← map_mul, Units.val_inv_eq_inv_val,
                inv_mul_cancel₀ cd₁.1.ne_zero, map_one, one_mul]
          _ = algebraMap F E ((cd₂.1 * cd₁.1⁻¹ : Fˣ) : F) * (x : E) ^ cd₂.2.val := by
              rw [hval, Units.val_mul, map_mul]; ring
      have hd_eq : cd₁.2 = cd₂.2 := singer_eq_of_eq_algebraMap_mul hk hx hrel
      have hc_eq : cd₁.1 = cd₂.1 := by
        rw [hd_eq] at hval
        exact Units.val_injective ((algebraMap F E).injective
          (mul_right_cancel₀ (pow_ne_zero cd₂.2.val x.ne_zero) hval))
      exact Prod.ext hc_eq hd_eq
    · intro u hu
      simp only [Finset.mem_coe, H_units, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      obtain ⟨k, hk_pow⟩ := mem_powers_iff_mem_zpowers.mpr (hx ▸ Subgroup.mem_top u)
      let t := k / M
      let r := k % M
      have hk_split : k = M * t + r := (Nat.div_add_mod k M).symm
      obtain ⟨c₀, hc₀⟩ := (singer_pow_mem_range_iff hk hx (M * t)).mpr (dvd_mul_right M t)
      have hc₀_ne : c₀ ≠ 0 := by
        rintro rfl
        rw [map_zero] at hc₀
        exact pow_ne_zero (M * t) x.ne_zero hc₀.symm
      let c : Fˣ := Units.mk0 c₀ hc₀_ne
      let d : ZMod M := (r : ZMod M)
      have hd_val : d.val = r := ZMod.val_natCast_of_lt (Nat.mod_lt k hM_pos)
      have hf_eq : f (c, d) = u := by
        apply Units.val_injective
        simp only [f, Units.val_mul, Units.coe_map, RingHom.toMonoidHom_eq_coe,
          MonoidHom.coe_ofClass, Units.val_pow_eq_pow_val, c, Units.val_mk0, hc₀, hd_val,
          ← pow_add, ← hk_split]
        exact congrArg Units.val hk_pow
      have hd_mem : d ∈ singerFinset F E x := by
        rw [mem_singerFinset_iff]
        have htr_u : Algebra.trace F E (u : E) = 0 := hu
        rw [← hf_eq] at htr_u
        simp only [f, Units.val_mul, Units.coe_map, RingHom.toMonoidHom_eq_coe,
          MonoidHom.coe_ofClass, Units.val_pow_eq_pow_val, ← Algebra.smul_def, map_smul,
          smul_eq_mul] at htr_u
        exact (mul_eq_zero.mp htr_u).resolve_left c.ne_zero
      exact ⟨(c, d), Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_univ c, hd_mem⟩),
        hf_eq⟩
  rw [Finset.card_product, Finset.card_univ, Fintype.card_units, hH_units_card] at hf_card
  have hmul_eq : (q - 1) * (singerFinset F E x).card = (q - 1) * (q + 1) := by
    calc (q - 1) * (singerFinset F E x).card = q ^ 2 - 1 := hf_card
      _ = (q - 1) * (q + 1) := by
          zify [show 1 ≤ q from Fintype.card_pos,
            show 1 ≤ q ^ 2 from Nat.one_le_pow 2 q Fintype.card_pos]
          ring
  exact Nat.eq_of_mul_eq_mul_left hqm1 hmul_eq

omit [Fintype F] in
private lemma singer_mem_range_of_mul_closed [Finite E]
    (hk : Module.finrank F E = 3) {H : Submodule F E} (hker_fin : Module.finrank F H = 2)
    {a : E} (hmul_closed : ∀ h ∈ H, a * h ∈ H) :
    a ∈ Set.range (algebraMap F E) := by
  by_contra ha_not
  have hint : IsIntegral F a := Algebra.IsIntegral.isIntegral a
  have hdeg2 : 2 ≤ (minpoly F a).natDegree := by
    rw [minpoly.two_le_natDegree_iff hint]
    intro hmem
    exact ha_not (RingHom.mem_range.mpr hmem)
  have hdvd3 : (minpoly F a).natDegree ∣ 3 := hk ▸ minpoly.degree_dvd hint
  have hdeg3 : (minpoly F a).natDegree = 3 := by
    have hle : (minpoly F a).natDegree ≤ 3 := Nat.le_of_dvd (by decide) hdvd3
    interval_cases hdeg : (minpoly F a).natDegree <;> omega
  have hadj_top : IntermediateField.adjoin F {a} = ⊤ := by
    refine IntermediateField.eq_of_le_of_finrank_le le_top ?_
    rw [IntermediateField.finrank_top', IntermediateField.adjoin.finrank hint, hdeg3, hk]
  have halg_top : Algebra.adjoin F {a} = ⊤ := by
    have hsub := IntermediateField.adjoin_toSubalgebra (F := F) (E := E) {a}
    rw [hadj_top, IntermediateField.top_toSubalgebra] at hsub
    exact hsub.symm
  have hH_nontriv : ∃ h₀ ∈ H, h₀ ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have hbot : H = ⊥ := (Submodule.eq_bot_iff H).mpr hnone
    rw [hbot, finrank_bot] at hker_fin
    omega
  obtain ⟨h₀, hh₀, hh₀_ne⟩ := hH_nontriv
  have haeval_mem : ∀ P : F[X], Polynomial.aeval a P * h₀ ∈ H := by
    intro P
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ =>
      rw [map_add, add_mul]
      exact H.add_mem hP hQ
    | monomial n r =>
      induction n with
      | zero =>
        simpa only [pow_zero, monomial_zero_left, aeval_C, Algebra.smul_def,
          mul_one] using H.smul_mem r hh₀
      | succ n ih =>
        have hcomm : Polynomial.aeval a (monomial (n + 1) r) * h₀ =
            a * (Polynomial.aeval a (monomial n r) * h₀) := by
          rw [aeval_monomial, aeval_monomial, pow_succ]
          ring
        rw [hcomm]
        exact hmul_closed _ ih
  have hH_top : H = ⊤ := by
    rw [eq_top_iff]
    intro e _
    have hmem_alg : e * h₀⁻¹ ∈ Algebra.adjoin F {a} := halg_top ▸ Algebra.mem_top
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem_alg
    obtain ⟨P, hP⟩ := hmem_alg
    change Polynomial.aeval a P = e * h₀⁻¹ at hP
    have he_eq : e = Polynomial.aeval a P * h₀ := by
      rw [hP, mul_assoc, inv_mul_cancel₀ hh₀_ne, mul_one]
    rw [he_eq]
    exact haeval_mem P
  rw [hH_top, finrank_top, hk] at hker_fin
  omega

/-- **Singer (1938) theorem**: for any degree-$3$ extension `E / F` of finite fields and any
primitive element `x : Eˣ`, `singerFinset F E x` is an additive Sidon set in
`ZMod (Fintype.card F ^ 2 + Fintype.card F + 1)`. -/
theorem isAddSidon_singerFinset (x : Eˣ) (hk : Module.finrank F E = 3)
    (hx : Subgroup.zpowers x = ⊤) :
    Set.IsAddSidon
      (singerFinset F E x : Set (ZMod (Fintype.card F ^ 2 + Fintype.card F + 1))) := by
  classical
  have hfin_mod : Module.Finite F E := Module.finite_of_finrank_eq_succ hk
  have hfin_E : Finite E := Module.finite_of_finite F
  let _ : Fintype E := Fintype.ofFinite E
  let q := Fintype.card F
  let M := q ^ 2 + q + 1
  have hM_pos : 0 < M := by positivity
  have hM_ne : NeZero M := ⟨hM_pos.ne'⟩
  let H : Submodule F E := LinearMap.ker (Algebra.trace F E)
  have hker_fin : Module.finrank F H = 2 := finrank_ker_trace_eq_two hk
  intro d₁ hd₁ d₂ hd₂ d₃ hd₃ d₄ hd₄ hsum
  rw [Finset.mem_coe, mem_singerFinset_iff] at hd₁ hd₂ hd₃ hd₄
  set u₁ : E := (x : E) ^ d₁.val
  set u₂ : E := (x : E) ^ d₂.val
  set u₃ : E := (x : E) ^ d₃.val
  set u₄ : E := (x : E) ^ d₄.val
  have hu₁ : u₁ ≠ 0 := pow_ne_zero _ x.ne_zero
  have hu₂ : u₂ ≠ 0 := pow_ne_zero _ x.ne_zero
  have hu₃ : u₃ ≠ 0 := pow_ne_zero _ x.ne_zero
  have hcast_sum : ((d₁.val + d₂.val : ℕ) : ZMod M) = ((d₃.val + d₄.val : ℕ) : ZMod M) := by
    simpa only [Nat.cast_add, ZMod.natCast_zmod_val] using hsum
  obtain ⟨c, hc⟩ := singer_zmod_pow_rel hk hx hcast_sum
  have hmul_rel : u₁ * u₂ = (c : F) • (u₃ * u₄) := by
    simpa only [u₁, u₂, u₃, u₄, ← pow_add, Algebra.smul_def] using hc
  let H₁ : Submodule F E := H.map (Algebra.lmul F E u₁)
  let H₃ : Submodule F E := H.map (Algebra.lmul F E u₃)
  have hfin_H₁ : Module.finrank F H₁ = 2 := by
    have hinj : Function.Injective (Algebra.lmul F E u₁) := fun a b hab ↦
      mul_left_cancel₀ hu₁ (by simpa only [Algebra.coe_lmul_eq_mul,
        LinearMap.mul_apply'] using hab)
    rw [← hker_fin]
    exact (Submodule.equivMapOfInjective (Algebra.lmul F E u₁) hinj H).symm.finrank_eq
  have hfin_H₃ : Module.finrank F H₃ = 2 := by
    have hinj : Function.Injective (Algebra.lmul F E u₃) := fun a b hab ↦
      mul_left_cancel₀ hu₃ (by simpa only [Algebra.coe_lmul_eq_mul,
        LinearMap.mul_apply'] using hab)
    rw [← hker_fin]
    exact (Submodule.equivMapOfInjective (Algebra.lmul F E u₃) hinj H).symm.finrank_eq
  by_cases hH_eq : H₁ = H₃
  · have hmul_closed : ∀ h ∈ H, (u₁ / u₃) * h ∈ H := by
      intro h hh
      have hmem1 : u₁ * h ∈ H₁ := Submodule.mem_map.mpr ⟨h, hh, by simp⟩
      rw [hH_eq] at hmem1
      obtain ⟨h', hh', hh'_eq⟩ := Submodule.mem_map.mp hmem1
      have h_eq : (u₁ / u₃) * h = h' := by
        apply mul_left_cancel₀ hu₃
        rw [← mul_assoc, mul_div_cancel₀ _ hu₃]
        simpa only [Algebra.coe_lmul_eq_mul, LinearMap.mul_apply'] using hh'_eq.symm
      rwa [h_eq]
    obtain ⟨r, hr⟩ := singer_mem_range_of_mul_closed hk hker_fin hmul_closed
    have hu13 : u₁ = algebraMap F E r * u₃ := by rw [hr, div_mul_cancel₀ _ hu₃]
    have hd13 : d₁ = d₃ := singer_eq_of_eq_algebraMap_mul hk hx hu13
    have hd24 : d₂ = d₄ := add_left_cancel (hd13 ▸ hsum)
    exact Or.inl ⟨hd13, hd24⟩
  · have hH₁_fin : FiniteDimensional F H₁ := Module.finite_of_finrank_eq_succ hfin_H₁
    have hH₃_fin : FiniteDimensional F H₃ := Module.finite_of_finrank_eq_succ hfin_H₃
    have hsup_gt : 2 < Module.finrank F (H₁ ⊔ H₃ : Submodule F E) := by
      have hlt : H₁ < H₁ ⊔ H₃ := by
        refine lt_of_le_of_ne le_sup_left fun heq ↦ ?_
        exact hH_eq (Submodule.eq_of_le_of_finrank_eq (heq ▸ le_sup_right)
          (hfin_H₃.trans hfin_H₁.symm)).symm
      rw [← hfin_H₁]
      exact Submodule.finrank_lt_finrank_of_lt hlt
    have hsup_le : Module.finrank F (H₁ ⊔ H₃ : Submodule F E) ≤ 3 :=
      hk ▸ Submodule.finrank_le _
    have hinf_eq : Module.finrank F (H₁ ⊓ H₃ : Submodule F E) = 1 := by
      have hsum_dim := Submodule.finrank_sup_add_finrank_inf_eq H₁ H₃
      rw [show Module.finrank F (H₁ ⊔ H₃ : Submodule F E) = 3 by omega,
        hfin_H₁, hfin_H₃] at hsum_dim
      omega
    have h13_mem : u₁ * u₃ ∈ H₁ ⊓ H₃ :=
      Submodule.mem_inf.mpr
        ⟨Submodule.mem_map.mpr ⟨u₃, hd₃, by simp⟩,
          Submodule.mem_map.mpr ⟨u₁, hd₁, by simp [mul_comm]⟩⟩
    have h12_mem : u₁ * u₂ ∈ H₁ ⊓ H₃ :=
      Submodule.mem_inf.mpr
        ⟨Submodule.mem_map.mpr ⟨u₂, hd₂, by simp⟩,
          Submodule.mem_map.mpr ⟨(c : F) • u₄, H.smul_mem (c : F) hd₄, by
            simp [hmul_rel, Algebra.smul_def, mul_left_comm]⟩⟩
    have h13_ne : (⟨u₁ * u₃, h13_mem⟩ : ↥(H₁ ⊓ H₃)) ≠ 0 := fun h0 ↦
      mul_ne_zero hu₁ hu₃ (congrArg Subtype.val h0)
    obtain ⟨r, hr⟩ :=
      (finrank_eq_one_iff_of_ne_zero' ⟨u₁ * u₃, h13_mem⟩ h13_ne).mp hinf_eq
        ⟨u₁ * u₂, h12_mem⟩
    have hr_val : u₁ * u₂ = u₁ * (algebraMap F E r * u₃) := by
      have hv := congrArg Subtype.val hr
      simpa only [SetLike.val_smul, Algebra.smul_def, mul_left_comm] using hv.symm
    have hu23 : u₂ = algebraMap F E r * u₃ := mul_left_cancel₀ hu₁ hr_val
    have hd23 : d₂ = d₃ := singer_eq_of_eq_algebraMap_mul hk hx hu23
    have hd14 : d₁ = d₄ := add_right_cancel (hd23 ▸ hsum.trans (add_comm d₃ d₄))
    exact Or.inr ⟨hd14, hd23⟩

/-- The Singer (1938) set `singerFinset F E x` is an additive $B_2[1]$-sequence in
`ZMod (Fintype.card F ^ 2 + Fintype.card F + 1)`. -/
theorem isAddSidonOfOrder_singerFinset (x : Eˣ) (hk : Module.finrank F E = 3)
    (hx : Subgroup.zpowers x = ⊤) :
    Set.IsAddSidonOfOrder
      (singerFinset F E x : Set (ZMod (Fintype.card F ^ 2 + Fintype.card F + 1))) 2 1 :=
  Set.isAddSidonOfOrder_two_one_iff_isAddSidon.mpr (isAddSidon_singerFinset x hk hx)

end Singer

section SingerExistence

/-- **Existence of Singer (1938) Sidon sets**: every finite field `F` admits an additive Sidon set
in `ZMod (Fintype.card F ^ 2 + Fintype.card F + 1)` of cardinality `Fintype.card F + 1`. -/
theorem exists_singer_sidon (F : Type*) [Field F] [Fintype F] :
    ∃ A : Finset (ZMod (Fintype.card F ^ 2 + Fintype.card F + 1)),
      A.card = Fintype.card F + 1 ∧
        Set.IsAddSidon (A : Set (ZMod (Fintype.card F ^ 2 + Fintype.card F + 1))) := by
  obtain ⟨p, _⟩ := CharP.exists F
  have hp_prime : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  let E := FiniteField.Extension F p 3
  have hfin : Fintype E := Fintype.ofFinite E
  have hk : Module.finrank F E = 3 := FiniteField.finrank_extension F p 3
  obtain ⟨x, hx_gen⟩ := IsCyclic.exists_generator (α := Eˣ)
  have hx : Subgroup.zpowers x = ⊤ := eq_top_iff.mpr fun y _ ↦ hx_gen y
  exact ⟨singerFinset F E x, card_singerFinset x hk hx, isAddSidon_singerFinset x hk hx⟩

/-- **Singer (1938) theorem for arbitrary prime powers**: every prime power $q$ admits a
$(q + 1)$-element additive Sidon set in `ZMod (q ^ 2 + q + 1)`. -/
theorem exists_singer_sidon_of_isPrimePow {q : ℕ} (hq : IsPrimePow q) :
    ∃ A : Finset (ZMod (q ^ 2 + q + 1)),
      A.card = q + 1 ∧ Set.IsAddSidon (A : Set (ZMod (q ^ 2 + q + 1))) := by
  obtain ⟨p, m, hp, hm, hpm⟩ := (isPrimePow_def q).mp hq
  have : Fact p.Prime := ⟨hp.nat_prime⟩
  let F := GaloisField p m
  have _ : Fintype F := Fintype.ofFinite F
  have hcardF : Fintype.card F = q := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p m hm.ne', hpm]
  obtain ⟨A, hcard, hsidon⟩ := exists_singer_sidon F
  let e : ZMod (Fintype.card F ^ 2 + Fintype.card F + 1) ≃+ ZMod (q ^ 2 + q + 1) :=
    (ZMod.ringEquivCongr (by rw [hcardF])).toAddEquiv
  refine ⟨A.map e.toEquiv.toEmbedding, by simpa [hcardF] using hcard, ?_⟩
  intro x hx y hy z hz w hw hsum
  simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Equiv.coe_toEmbedding] at hx hy hz hw
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  obtain ⟨c, hc, rfl⟩ := hz
  obtain ⟨d, hd, rfl⟩ := hw
  have hsum' : a + b = c + d := e.injective (by simpa [map_add] using hsum)
  rcases hsidon ha hb hc hd hsum' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

/-- Concrete Singer (1938) instantiation on `GF(2) = ZMod 2` and `GF(8) = GaloisField 2 3`,
producing a $3$-element additive Sidon set in `ZMod 7`. -/
theorem singer_gf2_gf8 :
    ∃ (x : (GaloisField 2 3)ˣ)
      (A : Finset (ZMod (Fintype.card (ZMod 2) ^ 2 + Fintype.card (ZMod 2) + 1))),
      Subgroup.zpowers x = ⊤ ∧
      A = singerFinset (ZMod 2) (GaloisField 2 3) x ∧
      A.card = 3 ∧
      Set.IsAddSidon (A : Set (ZMod (Fintype.card (ZMod 2) ^ 2 + Fintype.card (ZMod 2) + 1))) := by
  have hk : Module.finrank (ZMod 2) (GaloisField 2 3) = 3 :=
    GaloisField.finrank 2 (by decide : (3 : ℕ) ≠ 0)
  obtain ⟨x, hx_gen⟩ := IsCyclic.exists_generator (α := (GaloisField 2 3)ˣ)
  have hx : Subgroup.zpowers x = ⊤ := eq_top_iff.mpr fun y _ ↦ hx_gen y
  refine ⟨x, singerFinset (ZMod 2) (GaloisField 2 3) x, hx, rfl, ?_,
    isAddSidon_singerFinset x hk hx⟩
  simpa [ZMod.card] using card_singerFinset (F := ZMod 2) (E := GaloisField 2 3) x hk hx

end SingerExistence

end Papers.arxiv_2304_03988

end
