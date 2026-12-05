module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Asrorov, U. Bekbaev, I. Rakhimov,
   "Classification of Frobenius algebra structures on two-dimensional vector space over any base
   field", arXiv:2308.05246, https://arxiv.org/abs/2308.05246. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.TwoDimAlgebra.Basic
public import Papers.arxiv_2308_05246.AssocProperties
public import Papers.arxiv_2308_05246.CanonicalModels
public import Papers.arxiv_2308_05246.Defs

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Classification of Two-Dimensional Associative Algebras Across All Characteristics

Complete classification up to non-unital algebra isomorphism (and `GL (Fin 2) F` basis change on
`StructMatrix F`) of nontrivial two-dimensional associative algebras over arbitrary fields across
all characteristics, proved under standard Lean axioms.

## Main declarations

- Abstract classification theorems: `exists_algEquiv_charNe2`, `exists_algEquiv_char2`,
  `exists_algEquiv_char3`.
- Structure-matrix orbit classification theorems: `structMatrix_charNe2`, `structMatrix_char2`,
  `structMatrix_char3`.
- Isomorphism-class quotients and unique-class theorems: `assocRawCharNe2Mat`, `assocCharNe2Setoid`,
  `AssocClassCharNe2`, `nonempty_algEquiv_assocRawCharNe2Mat_iff`, `existsUnique_algClass_charNe2`,
  `assocRawChar2Mat`, `assocChar2Setoid`, `AssocClassChar2`,
  `nonempty_algEquiv_assocRawChar2Mat_iff`, `existsUnique_algClass_char2`, `assocRawChar3Mat`,
  `assocChar3Setoid`, `AssocClassChar3`, `nonempty_algEquiv_assocRawChar3Mat_iff`,
  `existsUnique_algClass_char3`.

## Source correspondence

- `main.tex` Section 2 (`Char0`, `Char2`, `Char3`).
-/

public section

namespace Papers.arxiv_2308_05246

open TwoDimAlgebra TwoDimAlgebra.StructMatrix

/-! ### Basis-pair and structural classification helpers -/

section ClassificationCore

private theorem linearIndependent_of_pair {F A : Type*} [Field F] [AddCommGroup A] [Module F A]
    {e w : A} (hli : ∀ a b : F, a • e + b • w = 0 → a = 0 ∧ b = 0) :
    LinearIndependent F ![e, w] :=
  linearIndependent_fin2.mpr
    ⟨fun hw ↦ one_ne_zero (hli 0 1 (by simp at hw; simp [hw])).2,
     fun a ha ↦ one_ne_zero (neg_eq_zero.mp (hli (-1) a (by simp at ha; simp [ha])).1)⟩

private theorem span_pair_eq_top {F A : Type*} [Field F] [AddCommGroup A] [Module F A]
    (hdim : Module.finrank F A = 2) {e w : A}
    (hli : ∀ a b : F, a • e + b • w = 0 → a = 0 ∧ b = 0) : Submodule.span F {e, w} = ⊤ := by
  have : Module.Finite F A := Module.finite_of_finrank_pos (by omega)
  have hcard : Fintype.card (Fin 2) = Module.finrank F A := by rw [Fintype.card_fin, hdim]
  let hli' := linearIndependent_of_pair hli
  let b := basisOfLinearIndependentOfCardEqFinrank hli' hcard
  have hb0 : b 0 = e := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli' hcard) 0
  have hb1 : b 1 = w := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli' hcard) 1
  rw [eq_top_iff]; intro x _
  have hx := b.sum_repr x; rw [Fin.sum_univ_two, hb0, hb1] at hx; rw [← hx]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

private theorem algEquiv_structMatrix_of_mul_eq {F A : Type*} [Field F]
    [NonUnitalNonAssocRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    (hdim : Module.finrank F A = 2) (M : StructMatrix F) (e w : A)
    (hli : ∀ a b : F, a • e + b • w = 0 → a = 0 ∧ b = 0)
    (h11 : e * e = M.α₁ • e + M.β₁ • w) (h12 : e * w = M.α₂ • e + M.β₂ • w)
    (h21 : w * e = M.α₃ • e + M.β₃ • w) (h22 : w * w = M.α₄ • e + M.β₄ • w) :
    Nonempty (A ≃ₙₐ[F] M.Alg) := by
  have : Module.Finite F A := Module.finite_of_finrank_pos (by omega)
  have hcard : Fintype.card (Fin 2) = Module.finrank F A := by rw [Fintype.card_fin, hdim]
  let hli' := linearIndependent_of_pair hli
  let b : Module.Basis (Fin 2) F A := basisOfLinearIndependentOfCardEqFinrank hli' hcard
  have hb0 : b 0 = e := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli' hcard) 0
  have hb1 : b 1 = w := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli' hcard) 1
  have h11' : b 0 * b 0 = M.α₁ • b 0 + M.β₁ • b 1 := by rw [hb0, hb1, h11]
  have h12' : b 0 * b 1 = M.α₂ • b 0 + M.β₂ • b 1 := by rw [hb0, hb1, h12]
  have h21' : b 1 * b 0 = M.α₃ • b 0 + M.β₃ • b 1 := by rw [hb0, hb1, h21]
  have h22' : b 1 * b 1 = M.α₄ • b 0 + M.β₄ • b 1 := by rw [hb0, hb1, h22]
  have hM : StructMatrix.ofBasis b = M := by
    ext
    · change b.repr (b 0 * b 0) 0 = M.α₁; rw [h11']; simp
    · change b.repr (b 0 * b 1) 0 = M.α₂; rw [h12']; simp
    · change b.repr (b 1 * b 0) 0 = M.α₃; rw [h21']; simp
    · change b.repr (b 1 * b 1) 0 = M.α₄; rw [h22']; simp
    · change b.repr (b 0 * b 0) 1 = M.β₁; rw [h11']; simp
    · change b.repr (b 0 * b 1) 1 = M.β₂; rw [h12']; simp
    · change b.repr (b 1 * b 0) 1 = M.β₃; rw [h21']; simp
    · change b.repr (b 1 * b 1) 1 = M.β₄; rw [h22']; simp
  rw [← hM]; exact ⟨StructMatrix.ofBasisAlgEquiv b⟩

private theorem exists_complement_of_ne_zero {F A : Type*} [Field F] [AddCommGroup A] [Module F A]
    (hdim : Module.finrank F A = 2) {u : A} (hu0 : u ≠ 0) :
    ∃ v : A, ∀ a b : F, a • u + b • v = 0 → a = 0 ∧ b = 0 := by
  have hnot : ∃ v : A, v ∉ Submodule.span F {u} := by
    by_contra hall; push Not at hall
    have htop : Submodule.span F {u} = ⊤ := eq_top_iff.mpr fun x _ ↦ hall x
    have h1 : Module.finrank F (Submodule.span F {u}) = 1 := finrank_span_singleton hu0
    rw [htop, finrank_top, hdim] at h1; omega
  obtain ⟨v, hv⟩ := hnot; refine ⟨v, fun a b hab ↦ ?_⟩
  by_cases hb : b = 0
  · exact ⟨(smul_eq_zero.mp (by simpa [hb] using hab)).resolve_right hu0, hb⟩
  · exfalso; apply hv; rw [Submodule.mem_span_singleton]; refine ⟨-(b⁻¹ * a), ?_⟩
    have h1 : b • v = (-a) • u := by rw [neg_smul, eq_neg_iff_add_eq_zero, add_comm]; exact hab
    calc -(b⁻¹ * a) • u = b⁻¹ • ((-a) • u) := by module
      _ = b⁻¹ • (b • v) := by rw [← h1]
      _ = v := by rw [smul_smul, inv_mul_cancel₀ hb, one_smul]

private theorem ne_zero_of_isTwoSidedUnit {F A : Type*} [Field F] [NonUnitalNonAssocRing A]
    [Module F A] (hdim : Module.finrank F A = 2) {u : A} (hu : IsTwoSidedUnit u) : u ≠ 0 := by
  rw [isTwoSidedUnit_iff] at hu; intro h0
  have : Subsingleton A := ⟨fun x y ↦
    (by simpa [h0] using (hu x).1 : 0 = x).symm.trans (by simpa [h0] using (hu y).1)⟩
  have : Module.finrank F A = 0 := Module.finrank_zero_of_subsingleton; omega

private theorem exists_algEquiv_unital_charNe2 {F A : Type*} [Field F]
    [NonUnitalNonAssocRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    (h2 : (2 : F) ≠ 0) (hdim : Module.finrank F A = 2) (hu : IsUnitalAlg A) :
    ∃ α₄ : F, Nonempty (A ≃ₙₐ[F] (algA3_half_a4_half α₄).Alg) := by
  rw [isUnitalAlg_iff] at hu; obtain ⟨u, hu⟩ := hu
  obtain ⟨v, hli_uv⟩ := exists_complement_of_ne_zero hdim (ne_zero_of_isTwoSidedUnit hdim hu)
  rw [isTwoSidedUnit_iff] at hu
  obtain ⟨d, c, hvv⟩ : ∃ d c : F, d • u + c • v = v * v :=
    Submodule.mem_span_pair.mp (span_pair_eq_top hdim hli_uv ▸ Submodule.mem_top)
  let v₁ : A := (2 : F)⁻¹ • u; let v₂ : A := v - (c * (2 : F)⁻¹) • u
  have hli_v : ∀ a b : F, a • v₁ + b • v₂ = 0 → a = 0 ∧ b = 0 := fun a b hab ↦ by
    have hab' : (a * (2 : F)⁻¹ - b * (c * (2 : F)⁻¹)) • u + b • v = 0 := by
      dsimp only [v₁, v₂] at hab; rw [← hab]; module
    obtain ⟨h1, h2'⟩ := hli_uv _ _ hab'
    rw [h2', zero_mul, sub_zero, mul_eq_zero] at h1
    exact ⟨h1.resolve_right (inv_ne_zero h2), h2'⟩
  refine ⟨2 * d + c ^ 2 * (2 : F)⁻¹, algEquiv_structMatrix_of_mul_eq hdim
    (algA3_half_a4_half (2 * d + c ^ 2 * (2 : F)⁻¹)) v₁ v₂ hli_v
    (by simp [v₁, smul_mul_assoc, mul_smul_comm, (hu u).1, smul_smul])
    (by simp [v₁, smul_mul_assoc, (hu v₂).1]) (by simp [v₁, mul_smul_comm, (hu v₂).2]) ?_⟩
  simp only [algA3_half_a4_half_entries, zero_smul, add_zero]; dsimp only [v₁, v₂]
  rw [sub_mul, mul_sub, mul_sub, smul_mul_assoc, mul_smul_comm, mul_smul_comm, smul_mul_assoc,
    (hu v).2, (hu v).1, (hu u).1, ← hvv, smul_smul, smul_smul]
  have htwo : (2 : F) * (2 : F)⁻¹ = 1 := mul_inv_cancel₀ h2
  have h1 : (2 * d + c ^ 2 * (2 : F)⁻¹) * (2 : F)⁻¹ = d + c * (2 : F)⁻¹ * (c * (2 : F)⁻¹) := by
    linear_combination d * htwo + (c ^ 2 * (2 : F)⁻¹ * (2 : F)⁻¹ - (c * (2 : F)⁻¹) ^ 2) * htwo
  have h2' : c - c * (2 : F)⁻¹ - c * (2 : F)⁻¹ = 0 := by linear_combination -c * htwo
  rw [h1]
  calc d • u + c • v - (c * (2 : F)⁻¹) • v -
        ((c * (2 : F)⁻¹) • v - (c * (2 : F)⁻¹ * (c * (2 : F)⁻¹)) • u)
      = (d + c * (2 : F)⁻¹ * (c * (2 : F)⁻¹)) • u +
          (c - c * (2 : F)⁻¹ - c * (2 : F)⁻¹) • v := by module
    _ = (d + c * (2 : F)⁻¹ * (c * (2 : F)⁻¹)) • u := by rw [h2', zero_smul, add_zero]

private theorem exists_algEquiv_unital_char2 {F A : Type*} [Field F]
    [NonUnitalNonAssocRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    (hdim : Module.finrank F A = 2) (hu : IsUnitalAlg A) :
    (∃ β₁ : F, Nonempty (A ≃ₙₐ[F] (algA4_2 β₁).Alg)) ∨
      (∃ β₁ : F, Nonempty (A ≃ₙₐ[F] (algA11_2 β₁).Alg)) := by
  rw [isUnitalAlg_iff] at hu; obtain ⟨u, hu⟩ := hu
  obtain ⟨v, hli_uv⟩ := exists_complement_of_ne_zero hdim (ne_zero_of_isTwoSidedUnit hdim hu)
  rw [isTwoSidedUnit_iff] at hu
  obtain ⟨d, c, hvv⟩ : ∃ d c : F, d • u + c • v = v * v :=
    Submodule.mem_span_pair.mp (span_pair_eq_top hdim hli_uv ▸ Submodule.mem_top)
  by_cases hc : c = 0
  · exact Or.inr ⟨d, algEquiv_structMatrix_of_mul_eq hdim (algA11_2 d) v u
      (fun a b hab ↦ (hli_uv b a (by rw [add_comm]; exact hab)).symm)
      (by simp [← hvv, hc]) (by simp [(hu v).2]) (by simp [(hu v).1]) (by simp [(hu u).1])⟩
  · left; let v₁ : A := c⁻¹ • v
    have hli_v : ∀ a b : F, a • v₁ + b • u = 0 → a = 0 ∧ b = 0 := fun a b hab ↦ by
      have hab' : b • u + (a * c⁻¹) • v = 0 := by dsimp only [v₁] at hab; rw [← hab]; module
      obtain ⟨hb, ha⟩ := hli_uv b (a * c⁻¹) hab'
      exact ⟨(mul_eq_zero.mp ha).resolve_right (inv_ne_zero hc), hb⟩
    refine ⟨c⁻¹ * c⁻¹ * d, algEquiv_structMatrix_of_mul_eq hdim (algA4_2 (c⁻¹ * c⁻¹ * d))
      v₁ u hli_v ?_ (by simp [(hu v₁).2]) (by simp [(hu v₁).1]) (by simp [(hu u).1])⟩
    simp only [algA4_2_entries]; dsimp only [v₁]
    rw [smul_mul_assoc, mul_smul_comm, ← hvv, smul_add, smul_add, one_smul, add_comm,
      smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ hc, mul_one, smul_smul, smul_smul]

private theorem nonunital_of_idempotent {F A : Type*} [Field F]
    [NonUnitalNonAssocRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    (hassoc : ∀ x y z : A, (x * y) * z = x * (y * z)) (hdim : Module.finrank F A = 2)
    (hnu : ¬ IsUnitalAlg A) {e : A} (he0 : e ≠ 0) (hee : e * e = e) :
    Nonempty (A ≃ₙₐ[F] (algA3_100 F).Alg) ∨ Nonempty (A ≃ₙₐ[F] (algA3_101 F).Alg) ∨
      (∃ e' w : A, (∀ a b : F, a • e' + b • w = 0 → a = 0 ∧ b = 0) ∧
        e' * e' = e' ∧ e' * w = 0 ∧ w * e' = w ∧ w * w = 0) := by
  have : Module.Finite F A := Module.finite_of_finrank_pos (by omega)
  let L : A →ₗ[F] A := ⟨⟨fun x ↦ e * x, mul_add e⟩, fun r x ↦ mul_smul_comm r e x⟩
  have hrk := LinearMap.finrank_range_add_finrank_ker L; rw [hdim] at hrk
  have hpos : 0 < Module.finrank F (LinearMap.range L) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨e, e, hee⟩, fun h ↦ he0 (congrArg Subtype.val h)⟩
  by_cases hfull : Module.finrank F (LinearMap.range L) = 2
  · have htop : LinearMap.range L = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [hfull, hdim])
    have hleft : ∀ x : A, e * x = x := fun x ↦ by
      obtain ⟨y, hy⟩ := LinearMap.mem_range.mp (htop ▸ Submodule.mem_top (x := x))
      have hy' : e * y = x := hy
      rw [← hy', ← hassoc, hee]
    obtain ⟨v, hv⟩ : ∃ v : A, v * e ≠ v := by
      by_contra hall; push Not at hall
      exact hnu <| (isUnitalAlg_iff A).mpr ⟨e, (isTwoSidedUnit_iff e).mpr fun x ↦ ⟨hleft x, hall x⟩⟩
    let w : A := v - v * e; have hw0 : w ≠ 0 := fun h ↦ hv (sub_eq_zero.mp h).symm
    have hwe : w * e = 0 := by dsimp only [w]; rw [sub_mul, hassoc, hee, sub_self]
    have hww : w * w = 0 :=
      (congrArg (w * ·) (hleft w).symm).trans ((hassoc w e w).symm.trans (by rw [hwe, zero_mul]))
    have hli : ∀ a b : F, a • e + b • w = 0 → a = 0 ∧ b = 0 := fun a b hab ↦ by
      have habR := congrArg (· * e) hab
      simp only [add_mul, smul_mul_assoc, hee, hwe, smul_zero, add_zero, zero_mul] at habR
      have ha : a = 0 := (smul_eq_zero.mp habR).resolve_right he0
      exact ⟨ha, (smul_eq_zero.mp (by simpa [ha] using hab)).resolve_right hw0⟩
    exact Or.inr <| Or.inl <| algEquiv_structMatrix_of_mul_eq hdim (algA3_101 F) e w hli
      (by simp [algA3_101_entries, hee]) (by simp [algA3_101_entries, hleft w])
      (by simp [algA3_101_entries, hwe]) (by simp [algA3_101_entries, hww])
  · have hker1 : Module.finrank F (LinearMap.ker L) = 1 := by omega
    obtain ⟨w, hwk, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (p := LinearMap.ker L) (fun h ↦ by rw [h, finrank_bot] at hker1; omega)
    have hew : e * w = 0 := hwk
    have hli : ∀ a b : F, a • e + b • w = 0 → a = 0 ∧ b = 0 := fun a b hab ↦ by
      have habL := congrArg (e * ·) hab
      simp only [mul_add, mul_smul_comm, hee, hew, smul_zero, add_zero, mul_zero] at habL
      have ha : a = 0 := (smul_eq_zero.mp habL).resolve_right he0
      exact ⟨ha, (smul_eq_zero.mp (by simpa [ha] using hab)).resolve_right hw0⟩
    have hkerspan : Submodule.span F {w} = LinearMap.ker L := Submodule.eq_of_le_of_finrank_eq
      ((Submodule.span_singleton_le_iff_mem w _).mpr hwk) (by rw [finrank_span_singleton hw0,
        hker1])
    obtain ⟨γ, hγ⟩ := Submodule.mem_span_singleton.mp (hkerspan ▸
      (show w * e ∈ LinearMap.ker L from by change e * (w * e) = 0; rw [← hassoc, hew, zero_mul]))
    have hγsq : γ * γ = γ := by
      have h1 := hassoc w e e
      rw [← hγ, hee, smul_mul_assoc, ← hγ, smul_smul] at h1
      exact sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, h1, sub_self])).resolve_right hw0)
    rcases mul_eq_zero.mp (show γ * (γ - 1) = 0 by linear_combination hγsq) with rfl | h1
    · have hwe : w * e = 0 := by simpa using hγ.symm
      obtain ⟨l, m, hww⟩ : ∃ l m : F, l • e + m • w = w * w :=
        Submodule.mem_span_pair.mp (span_pair_eq_top hdim hli ▸ Submodule.mem_top)
      have hl0 : l = 0 := by
        have h1 := (hassoc e w w).symm
        rw [hew, zero_mul, ← hww, mul_add, mul_smul_comm, mul_smul_comm, hee, hew,
          smul_zero, add_zero] at h1
        exact (smul_eq_zero.mp h1).resolve_right he0
      have hm0 : m = 0 := by
        by_contra hm; let w' : A := m⁻¹ • w
        have hww' : w' * w' = w' := by
          dsimp only [w']; rw [smul_mul_assoc, mul_smul_comm, ← hww, hl0, zero_smul, zero_add,
            smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ hm, mul_one]
        have hew' : e * w' = 0 := by dsimp only [w']; rw [mul_smul_comm, hew, smul_zero]
        have hw'e : w' * e = 0 := by dsimp only [w']; rw [smul_mul_assoc, hwe, smul_zero]
        have hspan' : Submodule.span F {e, w'} = ⊤ := span_pair_eq_top hdim fun a b hab ↦ by
          have hab' : a • e + (b * m⁻¹) • w = 0 := by dsimp only [w'] at hab; rw [← hab]; module
          obtain ⟨ha, hb⟩ := hli a (b * m⁻¹) hab'
          exact ⟨ha, (mul_eq_zero.mp hb).resolve_right (inv_ne_zero hm)⟩
        apply hnu; rw [isUnitalAlg_iff]; refine ⟨e + w', (isTwoSidedUnit_iff _).mpr fun x ↦ ?_⟩
        obtain ⟨r, s, rfl⟩ := Submodule.mem_span_pair.mp (hspan' ▸ Submodule.mem_top (x := x))
        exact ⟨by simp only [add_mul, mul_add, mul_smul_comm, hee, hew', hw'e, hww', add_zero,
            zero_add],
          by simp only [add_mul, mul_add, smul_mul_assoc, hee, hw'e, hew', hww', smul_zero,
            add_zero, zero_add]⟩
      have hww0 : w * w = 0 := by rw [← hww, hl0, hm0, zero_smul, zero_smul, add_zero]
      exact Or.inl <| algEquiv_structMatrix_of_mul_eq hdim (algA3_100 F) e w hli
        (by simp [algA3_100_entries, hee]) (by simp [algA3_100_entries, hew])
        (by simp [algA3_100_entries, hwe]) (by simp [algA3_100_entries, hww0])
    · have hwe : w * e = w := by simpa [sub_eq_zero.mp h1] using hγ.symm
      exact Or.inr <| Or.inr ⟨e, w, hli, hee, hew, hwe,
        (congrArg (· * w) hwe.symm).trans ((hassoc w e w).trans (by rw [hew, mul_zero]))⟩

private theorem nonunital_of_no_idempotent {F A : Type*} [Field F]
    [NonUnitalNonAssocRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    (hassoc : ∀ x y z : A, (x * y) * z = x * (y * z)) (hdim : Module.finrank F A = 2)
    (hnz : NonAssocAlgebra.IsNonZeroMul A) (hnu : ¬ IsUnitalAlg A)
    (hid : ¬ ∃ e : A, e ≠ 0 ∧ e * e = e) : Nonempty (A ≃ₙₐ[F] (algA13 F).Alg) := by
  rw [NonAssocAlgebra.isNonZeroMul_iff] at hnz
  have hsq : ∃ a : A, a * a ≠ 0 := by
    by_contra hzero; push Not at hzero; obtain ⟨a, b, hab⟩ := hnz
    have hli : ∀ r s : F, r • a + s • b = 0 → r = 0 ∧ s = 0 := fun r s hrs ↦ by
      by_cases hs : s = 0
      · refine ⟨?_, hs⟩
        by_contra hr
        exact hab (by rw [(smul_eq_zero.mp (by simpa [hs] using hrs : r • a = 0)).resolve_left hr,
          zero_mul])
      · exfalso; apply hab
        have hb : b = (-s⁻¹ * r) • a := by
          have := congrArg (s⁻¹ • ·) hrs
          rw [smul_add, smul_zero, smul_smul, smul_smul, inv_mul_cancel₀ hs, one_smul] at this
          rw [eq_neg_of_add_eq_zero_right this]; module
        rw [hb, mul_smul_comm, hzero a, smul_zero]
    obtain ⟨c₁, c₂, hcab⟩ :=
      Submodule.mem_span_pair.mp (span_pair_eq_top hdim hli ▸ Submodule.mem_top (x := a * b))
    have hc2 : c₂ = 0 := by
      have h1 := hassoc a a b
      rw [hzero a, zero_mul, ← hcab, mul_add, mul_smul_comm, mul_smul_comm, hzero a,
        smul_zero, zero_add] at h1
      exact (smul_eq_zero.mp h1.symm).resolve_right hab
    have hc1 : c₁ = 0 := by
      have h1 := (hassoc a b b).symm
      rw [hzero b, mul_zero, ← hcab, add_mul, smul_mul_assoc, smul_mul_assoc, hzero b,
        smul_zero, add_zero] at h1
      exact (smul_eq_zero.mp h1.symm).resolve_right hab
    exact hab (by rw [← hcab, hc1, hc2, zero_smul, zero_smul, add_zero])
  obtain ⟨a, haa⟩ := hsq
  have hli : ∀ r s : F, r • a + s • (a * a) = 0 → r = 0 ∧ s = 0 := fun r s hrs ↦ by
    by_cases hs : s = 0
    · exact ⟨(smul_eq_zero.mp (by simpa [hs] using hrs : r • a = 0)).resolve_right fun ha ↦
        haa (by rw [ha, zero_mul]), hs⟩
    · exfalso; let μ : F := -(s⁻¹ * r)
      have haac : a * a = μ • a := by
        have := congrArg (s⁻¹ • ·) hrs
        rw [smul_add, smul_zero, smul_smul, smul_smul, inv_mul_cancel₀ hs, one_smul] at this
        rw [eq_neg_of_add_eq_zero_right this]; dsimp only [μ]; module
      have hμ0 : μ ≠ 0 := fun hμ ↦ haa (by rw [haac, hμ, zero_smul])
      apply hid; refine ⟨μ⁻¹ • a, fun h ↦ haa
        (by rw [(smul_eq_zero.mp h).resolve_left (inv_ne_zero hμ0), zero_mul]), ?_⟩
      rw [smul_mul_assoc, mul_smul_comm, haac, smul_smul, smul_smul,
        mul_assoc, inv_mul_cancel₀ hμ0, mul_one]
  obtain ⟨c₁, c₂, hc12⟩ :=
    Submodule.mem_span_pair.mp (span_pair_eq_top hdim hli ▸ Submodule.mem_top (x := (a * a) * a))
  have hc1 : c₁ = 0 := by
    by_contra hc1; let u : A := c₁⁻¹ • (a * a - c₂ • a)
    have hua : u * a = a := by
      dsimp only [u]; rw [smul_mul_assoc, sub_mul, smul_mul_assoc, ← hc12, add_sub_cancel_right,
        smul_smul, inv_mul_cancel₀ hc1, one_smul]
    have hau : a * u = a := by
      dsimp only [u]; rw [mul_smul_comm, mul_sub, mul_smul_comm, ← hassoc, ← hc12,
        add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hc1, one_smul]
    apply hnu; rw [isUnitalAlg_iff]; refine ⟨u, (isTwoSidedUnit_iff u).mpr fun x ↦ ?_⟩
    obtain ⟨r, s, rfl⟩ :=
      Submodule.mem_span_pair.mp (span_pair_eq_top hdim hli ▸ Submodule.mem_top (x := x))
    exact ⟨by rw [mul_add, mul_smul_comm, mul_smul_comm, hua, ← hassoc, hua],
      by rw [add_mul, smul_mul_assoc, smul_mul_assoc, hau, hassoc, hau]⟩
  have ha3 : (a * a) * a = c₂ • (a * a) := by rw [← hc12, hc1, zero_smul, zero_add]
  have hc2 : c₂ = 0 := by
    by_contra hc2; have hcc : c₂ * c₂ ≠ 0 := mul_ne_zero hc2 hc2
    apply hid; refine ⟨(c₂ * c₂)⁻¹ • (a * a),
      fun h ↦ haa ((smul_eq_zero.mp h).resolve_left (inv_ne_zero hcc)), ?_⟩
    calc ((c₂ * c₂)⁻¹ • (a * a)) * ((c₂ * c₂)⁻¹ • (a * a))
          = ((c₂ * c₂)⁻¹ * (c₂ * c₂)⁻¹) • (a * ((a * a) * a)) := by
            rw [smul_mul_assoc, mul_smul_comm, smul_smul, hassoc a a (a * a), ← hassoc a a a]
        _ = ((c₂ * c₂)⁻¹ * (c₂ * c₂)⁻¹) • ((c₂ * c₂) • (a * a)) := by
            rw [ha3, mul_smul_comm, ← hassoc, ha3]; simp only [smul_smul, mul_assoc]
        _ = (c₂ * c₂)⁻¹ • (a * a) := by rw [smul_smul, mul_assoc, inv_mul_cancel₀ hcc, mul_one]
  have h00 : (a * a) * a = 0 := by rw [ha3, hc2, zero_smul]
  exact algEquiv_structMatrix_of_mul_eq hdim (algA13 F) a (a * a) hli
    (by simp [algA13_entries]) (by simp [algA13_entries, ← hassoc, h00])
    (by simp [algA13_entries, h00]) (by simp [algA13_entries, ← hassoc, h00, zero_mul])

end ClassificationCore

/-! ### Classification theorems across all characteristics -/

section ClassificationTheorems

variable {F : Type*} [Field F]

/-- Classification of nontrivial 2D associative algebras over `F` with `(2 : F) ≠ 0`. -/
theorem exists_algEquiv_charNe2 {A : Type*} [NonUnitalRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] (h2 : (2 : F) ≠ 0)
    (hdim : Module.finrank F A = 2) (hnz : NonAssocAlgebra.IsNonZeroMul A) :
    Nonempty (A ≃ₙₐ[F] (algA3_100 F).Alg) ∨ Nonempty (A ≃ₙₐ[F] (algA3_101 F).Alg) ∨
      Nonempty (A ≃ₙₐ[F] (algA3_half00 F).Alg) ∨
      (∃ α₄ : F, Nonempty (A ≃ₙₐ[F] (algA3_half_a4_half α₄).Alg)) ∨
      Nonempty (A ≃ₙₐ[F] (algA13 F).Alg) := by
  by_cases hu : IsUnitalAlg A
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inl <| exists_algEquiv_unital_charNe2 h2 hdim hu
  · by_cases hid : ∃ e : A, e ≠ 0 ∧ e * e = e
    · obtain ⟨e, he0, hee⟩ := hid
      rcases nonunital_of_idempotent mul_assoc hdim hu he0 hee with
        h | h | ⟨e', w, hli, hee', hew, hwe, hww⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · refine Or.inr <| Or.inr <| Or.inl ?_
        let v₁ : A := (2 : F)⁻¹ • e'
        have hli' : ∀ a b : F, a • v₁ + b • w = 0 → a = 0 ∧ b = 0 := fun a b hab ↦ by
          have hab' : (a * (2 : F)⁻¹) • e' + b • w = 0 := by
            dsimp only [v₁] at hab; rw [← hab]; module
          obtain ⟨ha, hb⟩ := hli (a * (2 : F)⁻¹) b hab'
          exact ⟨(mul_eq_zero.mp ha).resolve_right (inv_ne_zero h2), hb⟩
        exact algEquiv_structMatrix_of_mul_eq hdim (algA3_half00 F) v₁ w hli'
          (by simp only [algA3_half00_entries, zero_smul, add_zero]; dsimp only [v₁]
              rw [smul_mul_assoc, mul_smul_comm, hee', smul_smul])
          (by simp [v₁, smul_mul_assoc, hew]) (by simp [v₁, mul_smul_comm, hwe]) (by simp [hww])
    · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        nonunital_of_no_idempotent mul_assoc hdim hnz hu hid

/-- `StructMatrix` orbit classification for `(2 : F) ≠ 0`. -/
theorem structMatrix_charNe2 (M : StructMatrix F) (hassoc : IsAssocStruct M)
    (hnz : NonAssocAlgebra.IsNonZeroMul M.Alg) (h2 : (2 : F) ≠ 0) :
    (∃ g : GL (Fin 2) F, M.changeBasis g = algA3_100 F) ∨
      (∃ g : GL (Fin 2) F, M.changeBasis g = algA3_101 F) ∨
      (∃ g : GL (Fin 2) F, M.changeBasis g = algA3_half00 F) ∨
      (∃ α₄ : F, ∃ g : GL (Fin 2) F, M.changeBasis g = algA3_half_a4_half α₄) ∨
      (∃ g : GL (Fin 2) F, M.changeBasis g = algA13 F) := by
  let conv := fun N ↦ (nonempty_algEquiv_iff_exists_changeBasis M N).mp
  rcases @exists_algEquiv_charNe2 F _ M.Alg (nonUnitalRingOfIsAssocStruct M hassoc) _ _ _
      h2 M.finrank_alg hnz with h | h | h | ⟨α₄, h⟩ | h
  exacts [Or.inl (conv _ h), Or.inr (Or.inl (conv _ h)), Or.inr (Or.inr (Or.inl (conv _ h))),
    Or.inr (Or.inr (Or.inr (Or.inl ⟨α₄, conv _ h⟩))),
    Or.inr (Or.inr (Or.inr (Or.inr (conv _ h))))]

/-- Classification of nontrivial 2D associative algebras over any field `F` into the
characteristic-2 canonical families (pairwise disjointness and parameter equivalences in
`AssocProperties.lean` use `(2 : F) = 0`). -/
theorem exists_algEquiv_char2 {A : Type*} [NonUnitalRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A]
    (hdim : Module.finrank F A = 2) (hnz : NonAssocAlgebra.IsNonZeroMul A) :
    Nonempty (A ≃ₙₐ[F] (algA3_2_100 F).Alg) ∨ Nonempty (A ≃ₙₐ[F] (algA3_2_101 F).Alg) ∨
      (∃ β₁ : F, Nonempty (A ≃ₙₐ[F] (algA4_2 β₁).Alg)) ∨
      Nonempty (A ≃ₙₐ[F] (algA6_2 F).Alg) ∨
      (∃ β₁ : F, Nonempty (A ≃ₙₐ[F] (algA11_2 β₁).Alg)) ∨
      Nonempty (A ≃ₙₐ[F] (algA12_2 F).Alg) := by
  by_cases hu : IsUnitalAlg A
  · rcases exists_algEquiv_unital_char2 hdim hu with ⟨β₁, h⟩ | ⟨β₁, h⟩
    exacts [Or.inr (Or.inr (Or.inl ⟨β₁, h⟩)), Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨β₁, h⟩))))]
  · by_cases hid : ∃ e : A, e ≠ 0 ∧ e * e = e
    · obtain ⟨e, he0, hee⟩ := hid
      rcases nonunital_of_idempotent mul_assoc hdim hu he0 hee with
        h | h | ⟨e', w, hli, hee', hew, hwe, hww⟩
      exacts [Or.inl h, Or.inr (Or.inl h), Or.inr <| Or.inr <| Or.inr <| Or.inl <|
        algEquiv_structMatrix_of_mul_eq hdim (algA6_2 F) e' w hli
          (by simp [algA6_2_entries, hee']) (by simp [algA6_2_entries, hew])
          (by simp [algA6_2_entries, hwe]) (by simp [algA6_2_entries, hww])]
    · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        nonunital_of_no_idempotent mul_assoc hdim hnz hu hid

/-- `StructMatrix` orbit classification into the characteristic-2 canonical families. -/
theorem structMatrix_char2 (M : StructMatrix F) (hassoc : IsAssocStruct M)
    (hnz : NonAssocAlgebra.IsNonZeroMul M.Alg) :
    (∃ g : GL (Fin 2) F, M.changeBasis g = algA3_2_100 F) ∨
      (∃ g : GL (Fin 2) F, M.changeBasis g = algA3_2_101 F) ∨
      (∃ β₁ : F, ∃ g : GL (Fin 2) F, M.changeBasis g = algA4_2 β₁) ∨
      (∃ g : GL (Fin 2) F, M.changeBasis g = algA6_2 F) ∨
      (∃ β₁ : F, ∃ g : GL (Fin 2) F, M.changeBasis g = algA11_2 β₁) ∨
      (∃ g : GL (Fin 2) F, M.changeBasis g = algA12_2 F) := by
  let conv := fun N ↦ (nonempty_algEquiv_iff_exists_changeBasis M N).mp
  rcases @exists_algEquiv_char2 F _ M.Alg (nonUnitalRingOfIsAssocStruct M hassoc) _ _ _
      M.finrank_alg hnz with h | h | ⟨β₁, h⟩ | h | ⟨β₁, h⟩ | h
  exacts [Or.inl (conv _ h), Or.inr (Or.inl (conv _ h)),
    Or.inr (Or.inr (Or.inl ⟨β₁, conv _ h⟩)), Or.inr (Or.inr (Or.inr (Or.inl (conv _ h)))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨β₁, conv _ h⟩)))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (conv _ h)))))]

/-- Classification of nontrivial 2D associative algebras over `F` with `(3 : F) = 0`. -/
theorem exists_algEquiv_char3 {A : Type*} [NonUnitalRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] (h3 : (3 : F) = 0)
    (hdim : Module.finrank F A = 2) (hnz : NonAssocAlgebra.IsNonZeroMul A) :
    Nonempty (A ≃ₙₐ[F] (algA3_3_100 F).Alg) ∨ Nonempty (A ≃ₙₐ[F] (algA3_3_101 F).Alg) ∨
      Nonempty (A ≃ₙₐ[F] (algA3_3_200 F).Alg) ∨
      (∃ α₄ : F, Nonempty (A ≃ₙₐ[F] (algA3_3_2a42 α₄).Alg)) ∨
      Nonempty (A ≃ₙₐ[F] (algA13_3 F).Alg) := by
  rw [algA3_3_200_eq_algA3_half00 h3, funext (algA3_3_2a42_eq_algA3_half_a4_half h3)]
  exact exists_algEquiv_charNe2 (two_ne_zero_of_three_eq_zero h3) hdim hnz

/-- `StructMatrix` orbit classification for `(3 : F) = 0`. -/
theorem structMatrix_char3 (M : StructMatrix F) (hassoc : IsAssocStruct M)
    (hnz : NonAssocAlgebra.IsNonZeroMul M.Alg) (h3 : (3 : F) = 0) :
    (∃ g : GL (Fin 2) F, M.changeBasis g = algA3_3_100 F) ∨
      (∃ g : GL (Fin 2) F, M.changeBasis g = algA3_3_101 F) ∨
      (∃ g : GL (Fin 2) F, M.changeBasis g = algA3_3_200 F) ∨
      (∃ α₄ : F, ∃ g : GL (Fin 2) F, M.changeBasis g = algA3_3_2a42 α₄) ∨
      (∃ g : GL (Fin 2) F, M.changeBasis g = algA13_3 F) := by
  rw [algA3_3_200_eq_algA3_half00 h3, funext (algA3_3_2a42_eq_algA3_half_a4_half h3)]
  exact structMatrix_charNe2 M hassoc hnz (two_ne_zero_of_three_eq_zero h3)

end ClassificationTheorems

/-! ### Canonical isomorphism-class quotients and unique-class theorems -/

section QuotientHelpers

variable {F : Type*} [Field F]

private theorem not_nonempty_algEquiv_symm {M N : StructMatrix F}
    (h : ¬ Nonempty (M.Alg ≃ₙₐ[F] N.Alg)) : ¬ Nonempty (N.Alg ≃ₙₐ[F] M.Alg) :=
  fun ⟨e⟩ ↦ h ⟨e.symm⟩

private theorem not_algEquiv_fin4 {M : Fin 4 → StructMatrix F} {N : StructMatrix F}
    (h0 : ¬ Nonempty ((M 0).Alg ≃ₙₐ[F] N.Alg)) (h1 : ¬ Nonempty ((M 1).Alg ≃ₙₐ[F] N.Alg))
    (h2 : ¬ Nonempty ((M 2).Alg ≃ₙₐ[F] N.Alg)) (h3 : ¬ Nonempty ((M 3).Alg ≃ₙₐ[F] N.Alg))
    (i : Fin 4) : ¬ Nonempty ((M i).Alg ≃ₙₐ[F] N.Alg) := by
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
    first | exact h0 | exact h1 | exact h2 | exact h3

private theorem nonempty_algEquiv_fin4_iff {M : Fin 4 → StructMatrix F}
    (h01 : ¬ Nonempty ((M 0).Alg ≃ₙₐ[F] (M 1).Alg)) (h02 : ¬ Nonempty ((M 0).Alg ≃ₙₐ[F] (M 2).Alg))
    (h03 : ¬ Nonempty ((M 0).Alg ≃ₙₐ[F] (M 3).Alg)) (h12 : ¬ Nonempty ((M 1).Alg ≃ₙₐ[F] (M 2).Alg))
    (h13 : ¬ Nonempty ((M 1).Alg ≃ₙₐ[F] (M 3).Alg)) (h23 : ¬ Nonempty ((M 2).Alg ≃ₙₐ[F] (M 3).Alg))
    (i j : Fin 4) : Nonempty ((M i).Alg ≃ₙₐ[F] (M j).Alg) ↔ i = j := by
  suffices ∀ a b : Fin 4, a < b → ¬ Nonempty ((M a).Alg ≃ₙₐ[F] (M b).Alg) by
    rcases lt_trichotomy i j with h | rfl | h
    · exact iff_of_false (this i j h) h.ne
    · exact iff_of_true ⟨NonUnitalAlgEquiv.refl F _⟩ rfl
    · exact iff_of_false (not_nonempty_algEquiv_symm (this j i h)) h.ne'
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one] at hab ⊢ <;>
    first | exact absurd hab (by decide) | exact h01 | exact h02 | exact h03 |
      exact h12 | exact h13 | exact h23

private theorem existsUnique_quotient {A α : Type*} [NonUnitalNonAssocRing A] [Module F A]
    (s : Setoid α) (mat : α → StructMatrix F)
    (hex : ∃ x : α, Nonempty (A ≃ₙₐ[F] (mat x).Alg))
    (hiff : ∀ x y : α, Nonempty ((mat x).Alg ≃ₙₐ[F] (mat y).Alg) ↔ s.r x y) :
    ∃! c : Quotient s, Nonempty (A ≃ₙₐ[F] (mat c.out).Alg) := by
  obtain ⟨x, ⟨ex⟩⟩ := hex
  refine ⟨Quotient.mk s x, ?_, fun c' ⟨ec'⟩ ↦
    Quotient.out_eq c' ▸ Quotient.sound ((hiff c'.out x).mp ⟨ec'.symm.trans ex⟩)⟩
  obtain ⟨eout⟩ := (hiff x _).mpr (Quotient.exact (Quotient.out_eq (Quotient.mk s x)).symm)
  exact ⟨ex.trans eout⟩

end QuotientHelpers

section QuotientDefs

/-- Canonical structure-constants matrix family indexed by `Fin 4 ⊕ F` for `(2 : F) ≠ 0`. -/
@[expose] def assocRawCharNe2Mat (F : Type*) [Field F] : Fin 4 ⊕ F → StructMatrix F
  | Sum.inl 0 => algA3_100 F | Sum.inl 1 => algA3_101 F
  | Sum.inl 2 => algA3_half00 F | Sum.inl 3 => algA13 F
  | Sum.inr α₄ => algA3_half_a4_half α₄

/-- Setoid on `Fin 4 ⊕ F` identifying canonical `(2 : F) ≠ 0` algebra parameters. -/
@[expose] def assocCharNe2Setoid (F : Type*) [Field F] : Setoid (Fin 4 ⊕ F) where
  r
    | Sum.inl i, Sum.inl j => i = j
    | Sum.inr α₄, Sum.inr α'₄ => ∃ r : F, r ≠ 0 ∧ α'₄ = r ^ 2 * α₄
    | _, _ => False
  iseqv :=
    { refl := fun x ↦ by rcases x with i | α₄; exacts [rfl, ⟨1, one_ne_zero, by ring⟩]
      symm := fun {x y} h ↦ by
        rcases x with i | α₄ <;> rcases y with j | α'₄ <;> try exact False.elim h
        · exact h.symm
        · rcases h with ⟨r, hr, rfl⟩; exact ⟨r⁻¹, inv_ne_zero hr, by field_simp⟩
      trans := fun {x y z} h₁ h₂ ↦ by
        rcases x with i | α₁ <;> rcases y with j | α₂ <;> rcases z with k | α₃ <;>
          (try exact False.elim h₁) <;> try exact False.elim h₂
        · exact h₁.trans h₂
        · rcases h₁ with ⟨r₁, hr₁, rfl⟩; rcases h₂ with ⟨r₂, hr₂, rfl⟩
          exact ⟨r₂ * r₁, mul_ne_zero hr₂ hr₁, by ring⟩ }

/-- Canonical isomorphism classes of nontrivial 2D associative algebras over `F` (`2 ≠ 0`). -/
abbrev AssocClassCharNe2 (F : Type*) [Field F] := Quotient (assocCharNe2Setoid F)

/-- Canonical structure-constants matrix family indexed by `Fin 4 ⊕ F ⊕ F` for `(2 : F) = 0`. -/
@[expose] def assocRawChar2Mat (F : Type*) [Field F] : Fin 4 ⊕ F ⊕ F → StructMatrix F
  | Sum.inl 0 => algA3_2_100 F | Sum.inl 1 => algA3_2_101 F
  | Sum.inl 2 => algA6_2 F | Sum.inl 3 => algA12_2 F
  | Sum.inr (Sum.inl β₁) => algA4_2 β₁ | Sum.inr (Sum.inr β₁) => algA11_2 β₁

/-- Setoid on `Fin 4 ⊕ F ⊕ F` identifying canonical `(2 : F) = 0` algebra parameters. -/
@[expose] def assocChar2Setoid (F : Type*) [Field F] : Setoid (Fin 4 ⊕ F ⊕ F) where
  r x y := ((2 : F) = 0 ∧ match x, y with
    | Sum.inl i, Sum.inl j => i = j
    | Sum.inr (Sum.inl β₁), Sum.inr (Sum.inl β'₁) => ∃ r : F, β'₁ = β₁ + r + r ^ 2
    | Sum.inr (Sum.inr β₁), Sum.inr (Sum.inr β'₁) => ∃ q r : F, q ≠ 0 ∧ β'₁ = q ^ 2 * β₁ + r ^ 2
    | _, _ => False) ∨ ((2 : F) ≠ 0 ∧ x = y)
  iseqv :=
    { refl := fun x ↦ (em ((2 : F) = 0)).elim (fun h2 ↦ Or.inl ⟨h2, by
        rcases x with i | (β₁ | β₁) <;>
          first | exact rfl | exact ⟨1, 0, one_ne_zero, by simp⟩ | exact ⟨0, by simp⟩⟩)
        (fun h2 ↦ Or.inr ⟨h2, rfl⟩)
      symm := fun {x y} h ↦ h.elim (fun ⟨h2, h⟩ ↦ Or.inl ⟨h2, by
        rcases x with i | (β₁ | β₁) <;> rcases y with j | (β'₁ | β'₁) <;> try exact False.elim h
        · exact h.symm
        · obtain ⟨r, rfl⟩ := h; exact ⟨r, by linear_combination -r * h2 - r ^ 2 * h2⟩
        · obtain ⟨q, r, hq, rfl⟩ := h
          refine ⟨q⁻¹, q⁻¹ * r, inv_ne_zero hq, mul_left_cancel₀ (pow_ne_zero 2 hq) ?_⟩
          field_simp [hq]; linear_combination -r ^ 2 * h2⟩) (fun ⟨h2, h⟩ ↦ Or.inr ⟨h2, h.symm⟩)
      trans := fun {x y z} h₁ h₂ ↦ by
        rcases h₁ with ⟨h2, h₁⟩ | ⟨_, rfl⟩
        · rcases h₂ with ⟨_, h₂⟩ | ⟨h2', rfl⟩
          · refine Or.inl ⟨h2, ?_⟩
            rcases x with i | (β₁ | β₁) <;> rcases y with j | (β₂ | β₂) <;>
              rcases z with k | (β₃ | β₃) <;> (try exact False.elim h₁) <;> try exact False.elim h₂
            · exact h₁.trans h₂
            · obtain ⟨r₁, rfl⟩ := h₁; obtain ⟨r₂, rfl⟩ := h₂
              exact ⟨r₁ + r₂, by linear_combination -(r₁ * r₂) * h2⟩
            · obtain ⟨q₁, r₁, hq₁, rfl⟩ := h₁; obtain ⟨q₂, r₂, hq₂, rfl⟩ := h₂
              exact ⟨q₂ * q₁, q₂ * r₁ + r₂, mul_ne_zero hq₂ hq₁,
                by linear_combination -(q₂ * r₁ * r₂) * h2⟩
          · exact absurd h2 h2'
        · exact h₂ }

/-- Canonical isomorphism classes of nontrivial 2D associative algebras over `F` (`2 = 0`). -/
abbrev AssocClassChar2 (F : Type*) [Field F] := Quotient (assocChar2Setoid F)

/-- Canonical structure-constants matrix family indexed by `Fin 4 ⊕ F` for `(3 : F) = 0`. -/
@[expose] def assocRawChar3Mat (F : Type*) [Field F] : Fin 4 ⊕ F → StructMatrix F
  | Sum.inl 0 => algA3_3_100 F | Sum.inl 1 => algA3_3_101 F
  | Sum.inl 2 => algA3_3_200 F | Sum.inl 3 => algA13_3 F
  | Sum.inr α₄ => algA3_3_2a42 α₄

/-- Setoid on `Fin 4 ⊕ F` identifying canonical `(3 : F) = 0` algebra parameters. -/
@[expose] def assocChar3Setoid (F : Type*) [Field F] : Setoid (Fin 4 ⊕ F) where
  r := (assocCharNe2Setoid F).r
  iseqv := (assocCharNe2Setoid F).iseqv

/-- Canonical isomorphism classes of nontrivial 2D associative algebras over `F` (`3 = 0`). -/
abbrev AssocClassChar3 (F : Type*) [Field F] := Quotient (assocChar3Setoid F)

end QuotientDefs

section QuotientTheorems

variable {F : Type*} [Field F]

/-- Exact isomorphism criterion for `assocRawCharNe2Mat` when `(2 : F) ≠ 0`. -/
theorem nonempty_algEquiv_assocRawCharNe2Mat_iff (h2 : (2 : F) ≠ 0) (x y : Fin 4 ⊕ F) :
    Nonempty ((assocRawCharNe2Mat F x).Alg ≃ₙₐ[F] (assocRawCharNe2Mat F y).Alg) ↔
      (assocCharNe2Setoid F).r x y := by
  have hni : ∀ (i : Fin 4) (α : F), ¬ Nonempty ((assocRawCharNe2Mat F (Sum.inl i)).Alg ≃ₙₐ[F]
      (algA3_half_a4_half α).Alg) := fun i α ↦ by
    have d := pairwise_disjoint_charNe2 h2 α
    exact not_algEquiv_fin4 (M := fun k ↦ assocRawCharNe2Mat F (Sum.inl k))
      d.2.2.1 d.2.2.2.2.2.1 d.2.2.2.2.2.2.2.1 (not_nonempty_algEquiv_symm d.2.2.2.2.2.2.2.2.2) i
  rcases x with i | α₄ <;> rcases y with j | α'₄
  · have d := pairwise_disjoint_charNe2 h2 (0 : F)
    exact nonempty_algEquiv_fin4_iff (M := fun k ↦ assocRawCharNe2Mat F (Sum.inl k))
      d.1 d.2.1 d.2.2.2.1 d.2.2.2.2.1 d.2.2.2.2.2.2.1 d.2.2.2.2.2.2.2.2.1 i j
  exacts [iff_of_false (hni i α'₄) id, iff_of_false (not_nonempty_algEquiv_symm (hni j α₄)) id,
    algEquiv_algA3_half_a4_half_iff h2 α₄ α'₄]

/-- Unique-class classification of nontrivial 2D associative algebras over `F` (`2 ≠ 0`). -/
theorem existsUnique_algClass_charNe2 {A : Type*} [NonUnitalRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] (h2 : (2 : F) ≠ 0)
    (hdim : Module.finrank F A = 2) (hnz : NonAssocAlgebra.IsNonZeroMul A) :
    ∃! c : AssocClassCharNe2 F, Nonempty (A ≃ₙₐ[F] (assocRawCharNe2Mat F c.out).Alg) := by
  refine existsUnique_quotient (assocCharNe2Setoid F) (assocRawCharNe2Mat F)
    ?_ (nonempty_algEquiv_assocRawCharNe2Mat_iff h2)
  rcases exists_algEquiv_charNe2 h2 hdim hnz with h | h | h | ⟨α₄, h⟩ | h
  exacts [⟨Sum.inl 0, h⟩, ⟨Sum.inl 1, h⟩, ⟨Sum.inl 2, h⟩, ⟨Sum.inr α₄, h⟩, ⟨Sum.inl 3, h⟩]

/-- Exact isomorphism criterion for `assocRawChar2Mat` when `(2 : F) = 0`. -/
theorem nonempty_algEquiv_assocRawChar2Mat_iff (h2 : (2 : F) = 0) (x y : Fin 4 ⊕ F ⊕ F) :
    Nonempty ((assocRawChar2Mat F x).Alg ≃ₙₐ[F] (assocRawChar2Mat F y).Alg) ↔
      (assocChar2Setoid F).r x y := by
  have hni : ∀ (i : Fin 4) (z : F ⊕ F), ¬ Nonempty ((assocRawChar2Mat F (Sum.inl i)).Alg ≃ₙₐ[F]
      (assocRawChar2Mat F (Sum.inr z)).Alg) := fun i z ↦ by
    rcases z with β | β
    · have d := pairwise_disjoint_char2 h2 β (0 : F)
      exact not_algEquiv_fin4 (M := fun k ↦ assocRawChar2Mat F (Sum.inl k)) d.2.1
        d.2.2.2.2.2.1 (not_nonempty_algEquiv_symm d.2.2.2.2.2.2.2.2.2.1)
        (not_nonempty_algEquiv_symm d.2.2.2.2.2.2.2.2.2.2.2.1) i
    · have d := pairwise_disjoint_char2 h2 (0 : F) β
      exact not_algEquiv_fin4 (M := fun k ↦ assocRawChar2Mat F (Sum.inl k)) d.2.2.2.1
        d.2.2.2.2.2.2.2.1 d.2.2.2.2.2.2.2.2.2.2.2.2.1
        (not_nonempty_algEquiv_symm d.2.2.2.2.2.2.2.2.2.2.2.2.2.2) i
  change _ ↔ ((2 : F) = 0 ∧ _) ∨ ((2 : F) ≠ 0 ∧ _)
  simp only [h2, ne_eq, not_true_eq_false, false_and, or_false, true_and]
  rcases x with i | (β₁ | β₁) <;> rcases y with j | (β'₁ | β'₁)
  · have d := pairwise_disjoint_char2 h2 (0 : F) (0 : F)
    exact nonempty_algEquiv_fin4_iff (M := fun k ↦ assocRawChar2Mat F (Sum.inl k))
      d.1 d.2.2.1 d.2.2.2.2.1 d.2.2.2.2.2.2.1 d.2.2.2.2.2.2.2.2.1
      d.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i j
  exacts [iff_of_false (hni i (Sum.inl β'₁)) id, iff_of_false (hni i (Sum.inr β'₁)) id,
    iff_of_false (not_nonempty_algEquiv_symm (hni j (Sum.inl β₁))) id,
    algEquiv_algA4_2_iff h2 β₁ β'₁,
    iff_of_false (pairwise_disjoint_char2 h2 β₁ β'₁).2.2.2.2.2.2.2.2.2.2.1 id,
    iff_of_false (not_nonempty_algEquiv_symm (hni j (Sum.inr β₁))) id,
    iff_of_false
      (not_nonempty_algEquiv_symm (pairwise_disjoint_char2 h2 β'₁ β₁).2.2.2.2.2.2.2.2.2.2.1) id,
    algEquiv_algA11_2_iff h2 β₁ β'₁]

/-- Unique-class classification of nontrivial 2D associative algebras over `F` (`2 = 0`). -/
theorem existsUnique_algClass_char2 {A : Type*} [NonUnitalRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] (h2 : (2 : F) = 0)
    (hdim : Module.finrank F A = 2) (hnz : NonAssocAlgebra.IsNonZeroMul A) :
    ∃! c : AssocClassChar2 F, Nonempty (A ≃ₙₐ[F] (assocRawChar2Mat F c.out).Alg) := by
  refine existsUnique_quotient (assocChar2Setoid F) (assocRawChar2Mat F)
    ?_ (nonempty_algEquiv_assocRawChar2Mat_iff h2)
  rcases exists_algEquiv_char2 hdim hnz with h | h | ⟨β₁, h⟩ | h | ⟨β₁, h⟩ | h
  exacts [⟨Sum.inl 0, h⟩, ⟨Sum.inl 1, h⟩, ⟨Sum.inr (Sum.inl β₁), h⟩, ⟨Sum.inl 2, h⟩,
    ⟨Sum.inr (Sum.inr β₁), h⟩, ⟨Sum.inl 3, h⟩]

/-- Exact isomorphism criterion for `assocRawChar3Mat` when `(3 : F) = 0`. -/
theorem nonempty_algEquiv_assocRawChar3Mat_iff (h3 : (3 : F) = 0) (x y : Fin 4 ⊕ F) :
    Nonempty ((assocRawChar3Mat F x).Alg ≃ₙₐ[F] (assocRawChar3Mat F y).Alg) ↔
      (assocChar3Setoid F).r x y := by
  have h3eq : ∀ z : Fin 4 ⊕ F, assocRawChar3Mat F z = assocRawCharNe2Mat F z
    | Sum.inl i => by fin_cases i <;>
        simp [assocRawChar3Mat, assocRawCharNe2Mat, algA3_3_200_eq_algA3_half00 h3]
    | Sum.inr α₄ => by simp [assocRawChar3Mat, assocRawCharNe2Mat,
      algA3_3_2a42_eq_algA3_half_a4_half h3]
  rw [h3eq x, h3eq y]
  exact nonempty_algEquiv_assocRawCharNe2Mat_iff (two_ne_zero_of_three_eq_zero h3) x y

/-- Unique-class classification of nontrivial 2D associative algebras over `F` (`3 = 0`). -/
theorem existsUnique_algClass_char3 {A : Type*} [NonUnitalRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] (h3 : (3 : F) = 0)
    (hdim : Module.finrank F A = 2) (hnz : NonAssocAlgebra.IsNonZeroMul A) :
    ∃! c : AssocClassChar3 F, Nonempty (A ≃ₙₐ[F] (assocRawChar3Mat F c.out).Alg) := by
  refine existsUnique_quotient (assocChar3Setoid F) (assocRawChar3Mat F)
    ?_ (nonempty_algEquiv_assocRawChar3Mat_iff h3)
  rcases exists_algEquiv_char3 h3 hdim hnz with h | h | h | ⟨α₄, h⟩ | h
  exacts [⟨Sum.inl 0, h⟩, ⟨Sum.inl 1, h⟩, ⟨Sum.inl 2, h⟩, ⟨Sum.inr α₄, h⟩, ⟨Sum.inl 3, h⟩]

end QuotientTheorems

end Papers.arxiv_2308_05246
