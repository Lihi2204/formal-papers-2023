module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard F. Bartels, "Generalized Loewy
   length of Cohen-Macaulay local and graded rings", arXiv:2308.14932v3,
   https://arxiv.org/abs/2308.14932, DOI: https://doi.org/10.1016/j.jalgebra.2024.05.003.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_14932.AuslanderIndex
public import TauCeti.RingTheory.Ideal.AssociatedGraded

import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Nakayama

/-!
# Generalized Loewy Length Upper Bounds in Dimension One

This module formalizes Section 2 of Richard F. Bartels, *Generalized Loewy length of
Cohen-Macaulay local and graded rings* (`arXiv:2308.14932v3`), under standard Lean axioms on
canonical commutative-algebraic carriers:

1. **Graded multiplication maps and direct-sum splitting**:
   `gradedPieceMulMap`, `submoduleQuotientMulMap`, and the direct-sum decomposition of
   $(\mathfrak{m}^{s+t-1}, x) / x\mathfrak{m}^s$ as
   $R / \mathfrak{m}^s \oplus (\mathfrak{m}^{s+t-1}, x) / xR$
   (`quotient_sup_span_linearEquiv` and `quotient_sup_span_linearEquiv_of_submoduleQuotient`).
2. **Principal-sum rigidity and upper bounds**:
   `span_singleton_eq_of_sup_eq_of_not_isPrincipal`,
   `gll_le_auslanderIndex_add_sub_one`, and `maximalIdeal_pow_le_span_of_not_isPrincipal`.
3. **Associated-graded specialization and two-sided bounds**:
   `gradedPieceMulMap_injective_of_associatedGraded_isRegular`,
   `isSMulRegular_of_associatedGraded_isRegular`,
   `auslanderIndex_le_gll_and_gll_le_add_sub_one`,
   `auslanderIndex_le_gll_and_gll_le_add_sub_one_of_isIwanagaGorenstein`, and
   `maximalIdeal_pow_le_span_of_associatedGraded_isRegular`.

## Main declarations

- `Papers.arxiv_2308_14932.gradedPieceMulMap`,
  `Papers.arxiv_2308_14932.submoduleQuotientMulMap`,
  `Papers.arxiv_2308_14932.gradedPieceMulMap_injective_iff`,
  `Papers.arxiv_2308_14932.submoduleQuotientMulMap_injective_iff`
- `Papers.arxiv_2308_14932.quotient_sup_span_linearEquiv`,
  `Papers.arxiv_2308_14932.quotient_sup_span_linearEquiv_of_submoduleQuotient`,
  `Papers.arxiv_2308_14932.span_singleton_eq_of_sup_eq_of_not_isPrincipal`,
  `Papers.arxiv_2308_14932.gll_le_auslanderIndex_add_sub_one`,
  `Papers.arxiv_2308_14932.maximalIdeal_pow_le_span_of_not_isPrincipal`
- `Papers.arxiv_2308_14932.gradedPieceMulMap_injective_of_associatedGraded_isRegular`,
  `Papers.arxiv_2308_14932.isSMulRegular_of_associatedGraded_isRegular`,
  `Papers.arxiv_2308_14932.auslanderIndex_le_gll_and_gll_le_add_sub_one`,
  `Papers.arxiv_2308_14932.auslanderIndex_le_gll_and_gll_le_add_sub_one_of_isIwanagaGorenstein`,
  `Papers.arxiv_2308_14932.maximalIdeal_pow_le_span_of_associatedGraded_isRegular`

## Source correspondence

- Section 2 (`main.tex`, lines 134–158):
  - Lemma 2.1: `quotient_sup_span_linearEquiv`,
    `quotient_sup_span_linearEquiv_of_submoduleQuotient`.
  - Lemma 2.2 (generalized to arbitrary `x, y : R` without requiring `x, y ∈ 𝔪`):
    `span_singleton_eq_of_sup_eq_of_not_isPrincipal`.
  - Theorem 2.3: `gll_le_auslanderIndex_add_sub_one`,
    `maximalIdeal_pow_le_span_of_not_isPrincipal`.
  - Definition 2.4: reuses `Module.traceIdeal`.
  - Corollary 2.5: `auslanderIndex_le_gll_and_gll_le_add_sub_one`,
    `auslanderIndex_le_gll_and_gll_le_add_sub_one_of_isIwanagaGorenstein`,
    `maximalIdeal_pow_le_span_of_associatedGraded_isRegular`.
-/

public section

namespace Papers.arxiv_2308_14932

open IsLocalRing
open scoped DirectSum

universe u

section GradedPieceMul

variable {R : Type u} [CommRing R]

/-- The `R`-linear map `I.GradedPiece (i - 1) →ₗ[R] I.GradedPiece (i + t - 1)` induced by
multiplication by `x ∈ I ^ t` for `1 ≤ i`. -/
@[expose] noncomputable def gradedPieceMulMap (I : Ideal R) {t : ℕ} {x : R} (hx : x ∈ I ^ t)
    {i : ℕ} (hi : 1 ≤ i) :
    I.GradedPiece (i - 1) →ₗ[R] I.GradedPiece (i + t - 1) :=
  Submodule.mapQ
    (Submodule.comap (I ^ (i - 1)).subtype (I ^ (i - 1 + 1)))
    (Submodule.comap (I ^ (i + t - 1)).subtype (I ^ (i + t - 1 + 1)))
    { toFun := fun a ↦ ⟨x * a.1,
        (by omega : t + (i - 1) = i + t - 1) ▸ Ideal.mul_mem_pow_add hx a.2⟩
      map_add' := fun a b ↦ Subtype.ext (mul_add x a.1 b.1)
      map_smul' := fun r a ↦ Subtype.ext (mul_smul_comm r x a.1) }
    fun a ha ↦ by
      have ha' : a.1 ∈ I ^ (i - 1 + 1) := ha
      have hdeg : t + (i - 1 + 1) = i + t - 1 + 1 := by omega
      change x * a.1 ∈ I ^ (i + t - 1 + 1)
      exact hdeg ▸ Ideal.mul_mem_pow_add hx ha'

@[simp, grind =]
theorem gradedPieceMulMap_mk (I : Ideal R) {t : ℕ} {x : R} (hx : x ∈ I ^ t) {i : ℕ}
    (hi : 1 ≤ i) (a : ↥(I ^ (i - 1))) :
    gradedPieceMulMap I hx hi (Submodule.Quotient.mk a) =
      Submodule.Quotient.mk ⟨x * a.1,
        (by omega : t + (i - 1) = i + t - 1) ▸ Ideal.mul_mem_pow_add hx a.2⟩ := by
  rfl

/-- Concrete submodule-quotient multiplication map
`(I ^ (i - 1) ⧸ I ^ i) →ₗ[R] (I ^ (i + t - 1) ⧸ I ^ (i + t))` induced by `x ∈ I ^ t` for `1 ≤ i`. -/
@[expose] noncomputable def submoduleQuotientMulMap (I : Ideal R) {t : ℕ} {x : R} (hx : x ∈ I ^ t)
    {i : ℕ} (hi : 1 ≤ i) :
    (↥(I ^ (i - 1)) ⧸ Submodule.comap (I ^ (i - 1)).subtype (I ^ i)) →ₗ[R]
      (↥(I ^ (i + t - 1)) ⧸ Submodule.comap (I ^ (i + t - 1)).subtype (I ^ (i + t))) :=
  Submodule.mapQ
    (Submodule.comap (I ^ (i - 1)).subtype (I ^ i))
    (Submodule.comap (I ^ (i + t - 1)).subtype (I ^ (i + t)))
    { toFun := fun a ↦ ⟨x * a.1,
        (by omega : t + (i - 1) = i + t - 1) ▸ Ideal.mul_mem_pow_add hx a.2⟩
      map_add' := fun a b ↦ Subtype.ext (mul_add x a.1 b.1)
      map_smul' := fun r a ↦ Subtype.ext (mul_smul_comm r x a.1) }
    fun a ha ↦ by
      have ha' : a.1 ∈ I ^ i := ha
      have hdeg : t + i = i + t := by omega
      change x * a.1 ∈ I ^ (i + t)
      exact hdeg ▸ Ideal.mul_mem_pow_add hx ha'

@[simp, grind =]
theorem submoduleQuotientMulMap_mk (I : Ideal R) {t : ℕ} {x : R} (hx : x ∈ I ^ t) {i : ℕ}
    (hi : 1 ≤ i) (a : ↥(I ^ (i - 1))) :
    submoduleQuotientMulMap I hx hi (Submodule.Quotient.mk a) =
      Submodule.Quotient.mk ⟨x * a.1,
        (by omega : t + (i - 1) = i + t - 1) ▸ Ideal.mul_mem_pow_add hx a.2⟩ := by
  rfl

/-- Injectivity of `gradedPieceMulMap` iff `∀ a ∈ I ^ (i - 1), x * a ∈ I ^ (i + t) → a ∈ I ^ i`. -/
theorem gradedPieceMulMap_injective_iff (I : Ideal R) {t : ℕ} {x : R} (hx : x ∈ I ^ t) {i : ℕ}
    (hi : 1 ≤ i) :
    Function.Injective (gradedPieceMulMap I hx hi) ↔
      ∀ a ∈ I ^ (i - 1), x * a ∈ I ^ (i + t) → a ∈ I ^ i := by
  have hi1 : i - 1 + 1 = i := Nat.sub_add_cancel hi
  have hit : i + t - 1 + 1 = i + t := by omega
  rw [injective_iff_map_eq_zero]
  refine ⟨fun hinj a ha hxa ↦ ?_, fun hcond q hq ↦ ?_⟩
  · have hq0 : gradedPieceMulMap I hx hi (Submodule.Quotient.mk ⟨a, ha⟩) = 0 := by
      rw [gradedPieceMulMap_mk, Ideal.gradedPiece_mk_eq_zero_iff, hit]; exact hxa
    have ha0 := (Ideal.gradedPiece_mk_eq_zero_iff ⟨a, ha⟩).mp (hinj _ hq0)
    rwa [hi1] at ha0
  · obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [gradedPieceMulMap_mk, Ideal.gradedPiece_mk_eq_zero_iff, hit] at hq
    rw [Ideal.gradedPiece_mk_eq_zero_iff, hi1]
    exact hcond a.1 a.2 hq

/-- Injectivity of `submoduleQuotientMulMap` is equivalent to injectivity of `gradedPieceMulMap`. -/
theorem submoduleQuotientMulMap_injective_iff (I : Ideal R) {t : ℕ} {x : R} (hx : x ∈ I ^ t)
    {i : ℕ} (hi : 1 ≤ i) :
    Function.Injective (submoduleQuotientMulMap I hx hi) ↔
      Function.Injective (gradedPieceMulMap I hx hi) := by
  rw [gradedPieceMulMap_injective_iff, injective_iff_map_eq_zero]
  refine ⟨fun hinj a ha hxa ↦ ?_, fun hcond q hq ↦ ?_⟩
  · have hq0 : submoduleQuotientMulMap I hx hi (Submodule.Quotient.mk ⟨a, ha⟩) = 0 := by
      rw [submoduleQuotientMulMap_mk, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
      exact hxa
    exact Submodule.mem_comap.mp ((Submodule.Quotient.mk_eq_zero _).mp (hinj _ hq0))
  · obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [submoduleQuotientMulMap_mk, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at hq
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    exact hcond a.1 a.2 hq

end GradedPieceMul

private lemma mem_span_singleton_mul_iff {R : Type u} [CommRing R] (x : R) (L : Ideal R) (z : R) :
    z ∈ Ideal.span {x} * L ↔ ∃ y ∈ L, z = x * y := by
  refine ⟨fun hz ↦ ?_,
    fun ⟨y, hy, hzy⟩ ↦ hzy ▸ Ideal.mul_mem_mul (Ideal.mem_span_singleton_self x) hy⟩
  refine Submodule.mul_induction_on hz (fun u hu v hv ↦ ?_) (fun a b ⟨y₁, hy₁, ha⟩ ⟨y₂, hy₂, hb⟩ ↦
    ⟨y₁ + y₂, L.add_mem hy₁ hy₂, by rw [ha, hb, mul_add]⟩)
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hu
  exact ⟨c * v, L.mul_mem_left c hv, mul_assoc x c v⟩

private lemma exists_nakayama_complement_ideal {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {s t : ℕ} (ht : 1 ≤ t) (x : R) :
    ∃ L : Ideal R, L ≤ maximalIdeal R ^ (s + t - 1) ∧
      maximalIdeal R ^ (s + t - 1) ≤
        (Ideal.span {x} ⊓ maximalIdeal R ^ (s + t - 1)) ⊔ L ∧
      ∀ l ∈ L, l ∈ Ideal.span {x} → l ∈ maximalIdeal R ^ (s + t) := by
  let 𝔪 := maximalIdeal R
  let M_p : Ideal R := 𝔪 ^ (s + t - 1)
  have hst : s + t - 1 + 1 = s + t := by
    rw [Nat.add_sub_assoc ht s, Nat.add_assoc, Nat.sub_add_cancel ht]
  let N_next : Submodule R ↥M_p := Submodule.comap M_p.subtype (𝔪 ^ (s + t - 1 + 1))
  let P := ↥M_p ⧸ N_next
  have htor : Module.IsTorsionBySet R P 𝔪 := fun q ⟨m, hm⟩ ↦ by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective N_next q
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
      Submodule.subtype_apply, SetLike.val_smul, smul_eq_mul, pow_succ']
    exact Ideal.mul_mem_mul hm y.2
  let _ : Module (ResidueField R) P := htor.module
  let I_int : Ideal R := Ideal.span {x} ⊓ M_p
  let W_R : Submodule R P := (Submodule.comap M_p.subtype I_int).map N_next.mkQ
  let W : Submodule (ResidueField R) P :=
    { W_R with
      smul_mem' := fun c p hp ↦ by
        obtain ⟨r, rfl⟩ := residue_surjective c
        exact W_R.smul_mem r hp }
  obtain ⟨V, hWV⟩ := Submodule.exists_isCompl W
  choose rep hrep using fun v : V ↦ Submodule.Quotient.mk_surjective N_next v.1
  let L : Ideal R := Ideal.span {r : R | ∃ v : V, (rep v : R) = r}
  have hL_le_Mp : L ≤ M_p := by
    rw [Ideal.span_le]; rintro _ ⟨v, rfl⟩; exact (rep v).2
  have hL_in_V : ∀ l : R, ∀ hl : l ∈ L, N_next.mkQ ⟨l, hL_le_Mp hl⟩ ∈ V := fun l hl ↦ by
    refine Submodule.span_induction (p := fun r hr ↦ N_next.mkQ ⟨r, hL_le_Mp hr⟩ ∈ V)
      (fun r ⟨v, hv⟩ ↦ ?_) ?_
      (fun r₁ r₂ hr₁ hr₂ h₁ h₂ ↦ ?_) (fun a r hr h₁ ↦ ?_) hl
    · have heq : (⟨r, hL_le_Mp (Ideal.subset_span ⟨v, hv⟩)⟩ : ↥M_p) = rep v := Subtype.ext hv.symm
      change Submodule.Quotient.mk ⟨r, _⟩ ∈ V
      rw [heq, hrep v]; exact v.2
    · change N_next.mkQ (0 : ↥M_p) ∈ V
      rw [map_zero]; exact V.zero_mem
    · change N_next.mkQ (⟨r₁, hL_le_Mp hr₁⟩ + ⟨r₂, hL_le_Mp hr₂⟩) ∈ V
      rw [map_add]; exact V.add_mem h₁ h₂
    · change N_next.mkQ (a • ⟨r, hL_le_Mp hr⟩) ∈ V
      rw [LinearMap.map_smul]
      exact V.smul_mem (residue R a) h₁
  have hMp_le_sup : M_p ≤ (I_int ⊔ L) ⊔ 𝔪 • M_p := fun y hy ↦ by
    have htopV : N_next.mkQ ⟨y, hy⟩ ∈ W ⊔ V := hWV.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨w, hw, v, hv, hwv⟩ :=
      (Submodule.mem_sup : N_next.mkQ ⟨y, hy⟩ ∈ W ⊔ V ↔ _).mp htopV
    obtain ⟨yw, hyw_mem, hyw_mk⟩ := Submodule.mem_map.mp hw
    let yv : ↥M_p := rep ⟨v, hv⟩
    have hyv_mk : N_next.mkQ yv = v := hrep ⟨v, hv⟩
    have hdiff_zero : N_next.mkQ (⟨y, hy⟩ - (yw + yv)) = 0 := by
      rw [map_sub, map_add, hyw_mk, hyv_mk, hwv, sub_self]
    have hdiff_mem : y - (yw.1 + yv.1) ∈ 𝔪 • M_p := by
      have hm : y - (yw.1 + yv.1) ∈ 𝔪 ^ (s + t - 1 + 1) :=
        (Submodule.Quotient.mk_eq_zero N_next).mp hdiff_zero
      rwa [pow_succ', ← smul_eq_mul] at hm
    have hy_u : yw.1 + yv.1 ∈ I_int ⊔ L :=
      Submodule.add_mem_sup hyw_mem (Ideal.subset_span ⟨⟨v, hv⟩, rfl⟩)
    exact (add_sub_cancel (yw.1 + yv.1) y) ▸ Submodule.add_mem_sup hy_u hdiff_mem
  have hMp_le_IL : M_p ≤ I_int ⊔ L :=
    Submodule.le_of_le_smul_of_le_jacobson (IsNoetherian.noetherian M_p)
      (ringJacobson_eq_maximalIdeal R).ge hMp_le_sup
  refine ⟨L, hL_le_Mp, hMp_le_IL, fun l hl hlx ↦ ?_⟩
  have hl_Mp : l ∈ M_p := hL_le_Mp hl
  have hmk_W : N_next.mkQ ⟨l, hl_Mp⟩ ∈ W := Submodule.mem_map_of_mem ⟨hlx, hl_Mp⟩
  have hmk_V : N_next.mkQ ⟨l, hl_Mp⟩ ∈ V := hL_in_V l hl
  have hmem_bot : N_next.mkQ ⟨l, hl_Mp⟩ ∈ (⊥ : Submodule (ResidueField R) P) :=
    hWV.inf_eq_bot ▸ ⟨hmk_W, hmk_V⟩
  have hmk0 : N_next.mkQ ⟨l, hl_Mp⟩ = 0 := (Submodule.mem_bot (ResidueField R)).mp hmem_bot
  have hm : l ∈ 𝔪 ^ (s + t - 1 + 1) := (Submodule.Quotient.mk_eq_zero N_next).mp hmk0
  rwa [hst] at hm

private lemma exists_isCompl_quotient_sup_span {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) {x : R}
    (hx_mem : x ∈ maximalIdeal R ^ t) (hx_notMem : x ∉ maximalIdeal R ^ (t + 1))
    (hinj : ∀ (i : ℕ) (hi : 1 ≤ i), i ≤ s →
      Function.Injective (gradedPieceMulMap (maximalIdeal R) hx_mem hi)) :
    let J : Ideal R := maximalIdeal R ^ (s + t - 1) ⊔ Ideal.span {x}
    let K : Submodule R ↥J := Submodule.comap J.subtype (Ideal.span {x} * maximalIdeal R ^ s)
    let N_x : Submodule R ↥J := Submodule.comap J.subtype (Ideal.span {x})
    ∃ B : Submodule R (↥J ⧸ K), IsCompl (N_x.map K.mkQ) B := by
  intro J K N_x
  obtain ⟨L, hL_Mp, hMp_le, hL_int⟩ := exists_nakayama_complement_ideal (s := s) ht x
  let A : Submodule R (↥J ⧸ K) := N_x.map K.mkQ
  let B : Submodule R (↥J ⧸ K) := (Submodule.comap J.subtype L).map K.mkQ
  refine ⟨B, ⟨?_, ?_⟩⟩
  · rw [disjoint_iff, eq_bot_iff]
    intro q ⟨hqA, hqB⟩
    obtain ⟨zx, hzx, rfl⟩ := Submodule.mem_map.mp hqA
    obtain ⟨zl, hzl, hzl_eq⟩ := Submodule.mem_map.mp hqB
    have hzx_span : zx.1 ∈ Ideal.span {x} := hzx
    obtain ⟨a, ha_eq⟩ := Ideal.mem_span_singleton.mp hzx_span
    have hdiff_K : zx - zl ∈ K := by
      rw [← Submodule.Quotient.mk_eq_zero]
      change K.mkQ (zx - zl) = 0
      rw [map_sub, hzl_eq, sub_self]
    obtain ⟨y, hy_ms, hxy_eq⟩ :=
      (mem_span_singleton_mul_iff x (maximalIdeal R ^ s) (zx.1 - zl.1)).mp hdiff_K
    have hl_eq : zl.1 = x * (a - y) := by
      have : x * a - zl.1 = x * y := by rw [← ha_eq]; exact hxy_eq
      linear_combination -this
    have hxa_mem_st : x * (a - y) ∈ maximalIdeal R ^ (s + t) :=
      hl_eq ▸ hL_int zl.1 hzl (Ideal.mem_span_singleton.mpr ⟨a - y, hl_eq⟩)
    have ha1 : a - y ∈ maximalIdeal R := by
      have hts : t + 1 ≤ s + t := by rw [Nat.add_comm t 1]; exact Nat.add_le_add_right hs t
      have hxa_t1 : x * (a - y) ∈ maximalIdeal R ^ (t + 1) :=
        Ideal.pow_le_pow_right hts hxa_mem_st
      by_contra hnot_m
      obtain ⟨u, hu⟩ := notMem_maximalIdeal.mp hnot_m
      have hx_in : x ∈ maximalIdeal R ^ (t + 1) := by
        have hmul := (maximalIdeal R ^ (t + 1)).mul_mem_right (↑u⁻¹ : R) hxa_t1
        have hux : x * (a - y) * ↑u⁻¹ = x := by rw [← hu, mul_assoc, Units.mul_inv, mul_one]
        rwa [hux] at hmul
      exact hx_notMem hx_in
    have hind : ∀ k : ℕ, k + 1 ≤ s → a - y ∈ maximalIdeal R ^ (k + 1) := fun k ↦ by
      induction k with
      | zero => intro _; rwa [pow_one]
      | succ k ih =>
        intro hk2
        have hay_k1 : a - y ∈ maximalIdeal R ^ (k + 1) := ih (Nat.le_of_succ_le hk2)
        have hi1 : 1 ≤ k + 2 := by omega
        have hxa_kt : x * (a - y) ∈ maximalIdeal R ^ ((k + 2) + t - 1 + 1) :=
          Ideal.pow_le_pow_right (by omega) hxa_mem_st
        have hq0 : gradedPieceMulMap (maximalIdeal R) hx_mem hi1
            (Submodule.Quotient.mk ⟨a - y, hay_k1⟩) =
            gradedPieceMulMap (maximalIdeal R) hx_mem hi1 0 := by
          rw [map_zero, gradedPieceMulMap_mk, Ideal.gradedPiece_mk_eq_zero_iff]
          exact hxa_kt
        exact (Ideal.gradedPiece_mk_eq_zero_iff ⟨a - y, hay_k1⟩).mp (hinj (k + 2) hi1 hk2 hq0)
    have hay_s : a - y ∈ maximalIdeal R ^ s := by
      have hs_eq : s - 1 + 1 = s := Nat.sub_add_cancel hs
      exact hs_eq ▸ hind (s - 1) hs_eq.le
    have ha_s : a ∈ maximalIdeal R ^ s := by
      have hadd := (maximalIdeal R ^ s).add_mem hay_s hy_ms
      rwa [sub_add_cancel] at hadd
    exact (Submodule.Quotient.mk_eq_zero K).mpr
      ((mem_span_singleton_mul_iff x (maximalIdeal R ^ s) zx.1).mpr ⟨a, ha_s, ha_eq⟩)
  · rw [codisjoint_iff, eq_top_iff]
    intro q _
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective K q
    obtain ⟨m, hm, rx, hrx, hz_eq⟩ := Submodule.mem_sup.mp z.2
    obtain ⟨wi, hwi, wl, hwl, hm_eq⟩ := Submodule.mem_sup.mp (hMp_le hm)
    have hzx : rx + wi ∈ Ideal.span {x} := Ideal.add_mem _ hrx hwi.1
    have hzl : wl ∈ J := Ideal.mem_sup_left (hL_Mp hwl)
    have hzx_J : rx + wi ∈ J := Ideal.mem_sup_right hzx
    have hz_decomp : z = ⟨rx + wi, hzx_J⟩ + ⟨wl, hzl⟩ :=
      Subtype.ext (by dsimp; rw [← hz_eq, ← hm_eq]; ring)
    change K.mkQ z ∈ A ⊔ B
    rw [hz_decomp, map_add]
    exact Submodule.add_mem_sup (Submodule.mem_map_of_mem hzx) (Submodule.mem_map_of_mem hwl)

/-- Direct-sum decomposition of $(\mathfrak{m}^{s+t-1}, x) / x\mathfrak{m}^s$ as
$R / \mathfrak{m}^s \oplus (\mathfrak{m}^{s+t-1}, x) / xR$ when `x ∈ 𝔪^t \ 𝔪^(t+1)` is `R`-regular
and multiplication by `x` is injective on `Ideal.GradedPiece (maximalIdeal R) (i - 1)` for
`1 ≤ i ≤ s`. -/
noncomputable def quotient_sup_span_linearEquiv {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) {x : R}
    (hx_mem : x ∈ maximalIdeal R ^ t) (hx_notMem : x ∉ maximalIdeal R ^ (t + 1))
    (hx_reg : IsSMulRegular R x)
    (hinj : ∀ (i : ℕ) (hi : 1 ≤ i), i ≤ s →
      Function.Injective (gradedPieceMulMap (maximalIdeal R) hx_mem hi)) :
    (↥(maximalIdeal R ^ (s + t - 1) ⊔ Ideal.span {x}) ⧸
        Submodule.comap (maximalIdeal R ^ (s + t - 1) ⊔ Ideal.span {x}).subtype
          (Ideal.span {x} * maximalIdeal R ^ s)) ≃ₗ[R]
      (R ⧸ maximalIdeal R ^ s) ×
        (↥(maximalIdeal R ^ (s + t - 1) ⊔ Ideal.span {x}) ⧸
          Submodule.comap (maximalIdeal R ^ (s + t - 1) ⊔ Ideal.span {x}).subtype
            (Ideal.span {x})) := by
  let 𝔪 := maximalIdeal R
  let J : Ideal R := 𝔪 ^ (s + t - 1) ⊔ Ideal.span {x}
  let K : Submodule R ↥J := Submodule.comap J.subtype (Ideal.span {x} * 𝔪 ^ s)
  let N_x : Submodule R ↥J := Submodule.comap J.subtype (Ideal.span {x})
  let Q := ↥J ⧸ K
  let Q_right := ↥J ⧸ N_x
  have hKN_x : K ≤ N_x := fun z hz ↦ Ideal.mul_le_left hz
  let A : Submodule R Q := N_x.map K.mkQ
  let φ₀ : R →ₗ[R] ↥J :=
    (LinearMap.mulLeft R x).codRestrict J fun r ↦
      Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨r, rfl⟩)
  let φ : R →ₗ[R] Q := K.mkQ.comp φ₀
  have hrange_φ : LinearMap.range φ = A := by
    ext q
    simp only [A, Submodule.mem_map, LinearMap.mem_range, φ, LinearMap.comp_apply]
    refine ⟨fun ⟨r, hr⟩ ↦ ⟨φ₀ r, Ideal.mem_span_singleton.mpr ⟨r, rfl⟩, hr⟩, ?_⟩
    rintro ⟨z, hz, rfl⟩
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hz
    exact ⟨r, congrArg K.mkQ (Subtype.ext hr.symm)⟩
  have hker_φ : LinearMap.ker φ = 𝔪 ^ s := by
    ext r
    rw [LinearMap.mem_ker]
    change K.mkQ (φ₀ r) = 0 ↔ r ∈ 𝔪 ^ s
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    change x * r ∈ Ideal.span {x} * 𝔪 ^ s ↔ r ∈ 𝔪 ^ s
    rw [mem_span_singleton_mul_iff]
    exact ⟨fun ⟨y, hy, hxy⟩ ↦ (hx_reg hxy) ▸ hy, fun hr ↦ ⟨r, hr, rfl⟩⟩
  let eA : (R ⧸ 𝔪 ^ s) ≃ₗ[R] A :=
    (Submodule.quotEquivOfEq (𝔪 ^ s) (LinearMap.ker φ) hker_φ.symm).trans
      (φ.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hrange_φ))
  have hexCompl := exists_isCompl_quotient_sup_span hs ht hx_mem hx_notMem hinj
  let B : Submodule R Q := Classical.choose hexCompl
  have hCompl : IsCompl A B := Classical.choose_spec hexCompl
  let barψ : Q →ₗ[R] Q_right := Submodule.factor hKN_x
  have hker_barψ : LinearMap.ker barψ = A := by
    ext q
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective K q
    rw [LinearMap.mem_ker]
    change Submodule.Quotient.mk z = (0 : Q_right) ↔ Submodule.Quotient.mk z ∈ A
    rw [Submodule.Quotient.mk_eq_zero]
    refine ⟨fun hz ↦ ⟨z, hz, rfl⟩, ?_⟩
    rintro ⟨z', hz', hzz'⟩
    have hdiff : z' - z ∈ K := (Submodule.Quotient.eq K).mp hzz'
    have hz_eq : z = z' - (z' - z) := by abel
    rw [hz_eq]; exact N_x.sub_mem hz' (hKN_x hdiff)
  have hB_bij : Function.Bijective (barψ.domRestrict B) := by
    refine ⟨?_, fun w ↦ ?_⟩
    · rw [injective_iff_map_eq_zero]
      intro b hb
      have hbA : b.1 ∈ A := hker_barψ ▸ hb
      have hb0 : b.1 ∈ (⊥ : Submodule R Q) := hCompl.inf_eq_bot ▸ ⟨hbA, b.2⟩
      exact Subtype.ext ((Submodule.mem_bot R).mp hb0)
    · obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective N_x w
      have htop_q : K.mkQ z ∈ A ⊔ B := hCompl.sup_eq_top ▸ Submodule.mem_top
      obtain ⟨qa, hqa, qb, hqb, hqab⟩ := Submodule.mem_sup.mp htop_q
      refine ⟨⟨qb, hqb⟩, ?_⟩
      have hqa0 : barψ qa = 0 := LinearMap.mem_ker.mp (hker_barψ.symm ▸ hqa)
      calc
        barψ.domRestrict B ⟨qb, hqb⟩ = barψ qa + barψ qb := by rw [hqa0, zero_add]; rfl
        _ = barψ (K.mkQ z) := by rw [← map_add, hqab]
        _ = Submodule.Quotient.mk z := rfl
  let eB : B ≃ₗ[R] Q_right := LinearEquiv.ofBijective (barψ.domRestrict B) hB_bij
  exact (Submodule.prodEquivOfIsCompl A B hCompl).symm.trans (eA.symm.prodCongr eB)

/-- Concrete submodule-quotient phrasing of `quotient_sup_span_linearEquiv`, assuming injectivity
of `submoduleQuotientMulMap (maximalIdeal R) hx_mem hi` for `1 ≤ i ≤ s`. -/
noncomputable def quotient_sup_span_linearEquiv_of_submoduleQuotient {R : Type u} [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) {x : R}
    (hx_mem : x ∈ maximalIdeal R ^ t) (hx_notMem : x ∉ maximalIdeal R ^ (t + 1))
    (hx_reg : IsSMulRegular R x)
    (hinj : ∀ (i : ℕ) (hi : 1 ≤ i), i ≤ s →
      Function.Injective (submoduleQuotientMulMap (maximalIdeal R) hx_mem hi)) :
    (↥(maximalIdeal R ^ (s + t - 1) ⊔ Ideal.span {x}) ⧸
        Submodule.comap (maximalIdeal R ^ (s + t - 1) ⊔ Ideal.span {x}).subtype
          (Ideal.span {x} * maximalIdeal R ^ s)) ≃ₗ[R]
      (R ⧸ maximalIdeal R ^ s) ×
        (↥(maximalIdeal R ^ (s + t - 1) ⊔ Ideal.span {x}) ⧸
          Submodule.comap (maximalIdeal R ^ (s + t - 1) ⊔ Ideal.span {x}).subtype
            (Ideal.span {x})) :=
  quotient_sup_span_linearEquiv hs ht hx_mem hx_notMem hx_reg fun i hi his ↦
    (submoduleQuotientMulMap_injective_iff (maximalIdeal R) hx_mem hi).mp (hinj i hi his)

/-- Principal-sum rigidity over a commutative local ring: if `I` is a non-principal ideal of `R`
and `Ideal.span {x} ⊔ I = Ideal.span {y}`, then `Ideal.span {x} = Ideal.span {y}`. -/
theorem span_singleton_eq_of_sup_eq_of_not_isPrincipal {R : Type u} [CommRing R] [IsLocalRing R]
    {I : Ideal R} {x y : R}
    (hsup : Ideal.span {x} ⊔ I = Ideal.span {y}) (hnprinc : ¬ I.IsPrincipal) :
    Ideal.span {x} = Ideal.span {y} := by
  have hy_mem : y ∈ Ideal.span {x} ⊔ I := hsup.symm ▸ Ideal.mem_span_singleton_self y
  obtain ⟨ux, hux, z, hzI, hy_eq⟩ := Submodule.mem_sup.mp hy_mem
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hux
  have hx_mem_y : x ∈ Ideal.span {y} := hsup ▸ Ideal.mem_sup_left (Ideal.mem_span_singleton_self x)
  obtain ⟨c, hx_eq⟩ := Ideal.mem_span_singleton.mp hx_mem_y
  have hc_unit : IsUnit c := by
    by_contra hc_not_unit
    have hc_max : c ∈ maximalIdeal R := by
      by_contra hc_not_max
      exact hc_not_unit (notMem_maximalIdeal.mp hc_not_max)
    have h1_not_max : 1 - a * c ∉ maximalIdeal R := fun h1ac ↦ by
      have h1_mem : (1 : R) ∈ maximalIdeal R := by
        have hadd := (maximalIdeal R).add_mem h1ac (Ideal.mul_mem_left _ a hc_max)
        rwa [sub_add_cancel] at hadd
      exact (maximalIdeal.isMaximal R).ne_top (Ideal.eq_top_of_isUnit_mem _ h1_mem isUnit_one)
    obtain ⟨u, hu⟩ := notMem_maximalIdeal.mp h1_not_max
    have h_rel : (1 - a * c) * y = z := by
      calc
        (1 - a * c) * y = y - a * (y * c) := by ring
        _ = y - a * x := by rw [← hx_eq]
        _ = z := by have : x * a + z = y := hy_eq; linear_combination -this
    have hy_in_I : y ∈ I := by
      have hmul := I.mul_mem_left (↑u⁻¹ : R) hzI
      have huy : (↑u⁻¹ : R) * z = y := by rw [← h_rel, ← hu, ← mul_assoc, Units.inv_mul, one_mul]
      rwa [huy] at hmul
    have hI_eq_y : I = Ideal.span {y} :=
      le_antisymm (le_sup_right.trans_eq hsup) ((Ideal.span_singleton_le_iff_mem _).mpr hy_in_I)
    exact hnprinc ⟨⟨y, hI_eq_y⟩⟩
  refine le_antisymm (le_sup_left.trans_eq hsup) ?_
  rw [Ideal.span_singleton_le_iff_mem]
  obtain ⟨u, rfl⟩ := hc_unit
  exact Ideal.mem_span_singleton.mpr ⟨↑u⁻¹, by rw [hx_eq, mul_assoc, Units.mul_inv, mul_one]⟩

private lemma exists_parameter_eq_sup_of_auslanderIndex {R : Type u} [CommRing R] [IsLocalRing R]
    [TauCeti.Ring.IsCohenMacaulay R] (hd : ringKrullDim R = 1)
    (hfin : HasFiniteAuslanderIndex R) {t : ℕ} (ht : 1 ≤ t) {x : R}
    (hx_mem : x ∈ maximalIdeal R ^ t) (hx_notMem : x ∉ maximalIdeal R ^ (t + 1))
    (hx_reg : IsSMulRegular R x)
    (hinj : ∀ (i : ℕ) (hi : 1 ≤ i), i ≤ auslanderIndex R →
      Function.Injective (gradedPieceMulMap (maximalIdeal R) hx_mem hi)) :
    ∃ y ∈ maximalIdeal R, IsListSystemOfParameters R [y] ∧
      maximalIdeal R ^ (auslanderIndex R + t - 1) ⊔ Ideal.span {x} = Ideal.span {y} := by
  set s := auslanderIndex R
  have hs1 : 1 ≤ s := one_le_auslanderIndex hfin
  have hdelta_s : auslanderDelta R (R ⧸ maximalIdeal R ^ s) = 1 :=
    auslanderDelta_quotient_pow_auslanderIndex hfin
  let J : Ideal R := maximalIdeal R ^ (s + t - 1) ⊔ Ideal.span {x}
  have : Module.Finite R J := Module.Finite.of_fg (IsNoetherian.noetherian J)
  have hx_max : x ∈ maximalIdeal R := Ideal.pow_le_self (Nat.ne_zero_of_lt ht) hx_mem
  have hst_ne : s + t - 1 ≠ 0 := by omega
  have hJ_le : J ≤ maximalIdeal R :=
    sup_le (Ideal.pow_le_self hst_ne) ((Ideal.span_singleton_le_iff_mem _).mpr hx_max)
  let e := quotient_sup_span_linearEquiv hs1 ht hx_mem hx_notMem hx_reg hinj
  let Q_right := ↥J ⧸ Submodule.comap J.subtype (Ideal.span {x})
  let proj : ↥J →ₗ[R] R ⧸ maximalIdeal R ^ s :=
    (LinearMap.fst R (R ⧸ maximalIdeal R ^ s) Q_right).comp
      (e.toLinearMap.comp (Submodule.mkQ _))
  have hproj_surj : Function.Surjective proj :=
    (LinearMap.fst_surjective (R := R) (M := R ⧸ maximalIdeal R ^ s) (M₂ := Q_right)).comp
      (e.surjective.comp (Submodule.mkQ_surjective _))
  have hdelta_pos : 0 < auslanderDelta R J := by
    have hle := auslanderDelta_le_of_surjective proj hproj_surj
    rw [hdelta_s] at hle
    exact Nat.lt_of_lt_of_le Nat.zero_lt_one hle
  obtain ⟨y, hy_max, _, hy_sop, hJ_eq⟩ :=
    exists_span_singleton_isSystemOfParameters_of_auslanderDelta_pos hd hJ_le hdelta_pos
  exact ⟨y, hy_max, hy_sop, hJ_eq⟩

/-- Over a one-dimensional Cohen-Macaulay local ring `(R, 𝔪)` of finite Auslander index, if
`1 ≤ t`, `x ∈ 𝔪 ^ t \ 𝔪 ^ (t + 1)` is `R`-regular, and multiplication by `x` is injective on
`𝔪.GradedPiece (i - 1)` for `1 ≤ i ≤ auslanderIndex R`, then
`gll R ≤ auslanderIndex R + t - 1`. -/
theorem gll_le_auslanderIndex_add_sub_one {R : Type u} [CommRing R] [IsLocalRing R]
    [TauCeti.Ring.IsCohenMacaulay R] (hd : ringKrullDim R = 1)
    (hfin : HasFiniteAuslanderIndex R) {t : ℕ} (ht : 1 ≤ t) {x : R}
    (hx_mem : x ∈ maximalIdeal R ^ t) (hx_notMem : x ∉ maximalIdeal R ^ (t + 1))
    (hx_reg : IsSMulRegular R x)
    (hinj : ∀ (i : ℕ) (hi : 1 ≤ i), i ≤ auslanderIndex R →
      Function.Injective (gradedPieceMulMap (maximalIdeal R) hx_mem hi)) :
    gll R ≤ auslanderIndex R + t - 1 := by
  obtain ⟨y, _, hy_sop, hJ_eq⟩ :=
    exists_parameter_eq_sup_of_auslanderIndex hd hfin ht hx_mem hx_notMem hx_reg hinj
  have hs1 : 1 ≤ auslanderIndex R := one_le_auslanderIndex hfin
  have hst1 : 1 ≤ auslanderIndex R + t - 1 := by omega
  refine gll_le_of_isGllWitnessAt hst1 ⟨hy_sop, ?_⟩
  rw [Ideal.ofList_singleton, ← hJ_eq]
  exact le_sup_left

/-- Under the hypotheses of `gll_le_auslanderIndex_add_sub_one`, if
`maximalIdeal R ^ (auslanderIndex R + t - 1)` is not principal, then
`maximalIdeal R ^ (auslanderIndex R + t - 1) ≤ Ideal.span {x}`. -/
theorem maximalIdeal_pow_le_span_of_not_isPrincipal {R : Type u} [CommRing R] [IsLocalRing R]
    [TauCeti.Ring.IsCohenMacaulay R] (hd : ringKrullDim R = 1)
    (hfin : HasFiniteAuslanderIndex R) {t : ℕ} (ht : 1 ≤ t) {x : R}
    (hx_mem : x ∈ maximalIdeal R ^ t) (hx_notMem : x ∉ maximalIdeal R ^ (t + 1))
    (hx_reg : IsSMulRegular R x)
    (hinj : ∀ (i : ℕ) (hi : 1 ≤ i), i ≤ auslanderIndex R →
      Function.Injective (gradedPieceMulMap (maximalIdeal R) hx_mem hi))
    (hnprinc : ¬ (maximalIdeal R ^ (auslanderIndex R + t - 1)).IsPrincipal) :
    maximalIdeal R ^ (auslanderIndex R + t - 1) ≤ Ideal.span {x} := by
  obtain ⟨y, _, _, hJ_eq⟩ :=
    exists_parameter_eq_sup_of_auslanderIndex hd hfin ht hx_mem hx_notMem hx_reg hinj
  have hsup : Ideal.span {x} ⊔ maximalIdeal R ^ (auslanderIndex R + t - 1) = Ideal.span {y} :=
    sup_comm (maximalIdeal R ^ (auslanderIndex R + t - 1)) (Ideal.span {x}) ▸ hJ_eq
  have hxy : Ideal.span {x} = Ideal.span {y} :=
    span_singleton_eq_of_sup_eq_of_not_isPrincipal hsup hnprinc
  exact le_sup_left.trans_eq (hJ_eq.trans hxy.symm)

/-- If `Ideal.AssociatedGraded.mk I t ⟨x, hx_mem⟩` is regular in `I.AssociatedGraded`, then
`gradedPieceMulMap I hx_mem hi` is injective in every degree `i ≥ 1`. -/
theorem gradedPieceMulMap_injective_of_associatedGraded_isRegular {R : Type u} [CommRing R]
    {I : Ideal R} {t : ℕ} {x : R} (hx_mem : x ∈ I ^ t)
    (hgr_reg : _root_.IsRegular (Ideal.AssociatedGraded.mk I t ⟨x, hx_mem⟩))
    {i : ℕ} (hi : 1 ≤ i) :
    Function.Injective (gradedPieceMulMap I hx_mem hi) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  have hdeg : t + (i - 1) = i + t - 1 := by omega
  have hmul0 :
      Ideal.AssociatedGraded.mk I t ⟨x, hx_mem⟩ * Ideal.AssociatedGraded.mk I (i - 1) a =
        Ideal.AssociatedGraded.mk I t ⟨x, hx_mem⟩ * 0 := by
    rw [mul_zero, Ideal.AssociatedGraded.mk_mul_mk, Ideal.AssociatedGraded.mk_congr hdeg,
      Ideal.AssociatedGraded.mk_apply, ← gradedPieceMulMap_mk I hx_mem hi a, hq, map_zero]
  have hmk0 : Ideal.AssociatedGraded.mk I (i - 1) a = 0 := hgr_reg.left hmul0
  rw [Ideal.AssociatedGraded.mk_apply] at hmk0
  exact DirectSum.of_injective (i - 1) (hmk0.trans (map_zero _).symm)

/-- Over a Noetherian local ring `(R, 𝔪)`, if `Ideal.AssociatedGraded.mk 𝔪 t ⟨x, hx_mem⟩` is
regular in `𝔪.AssociatedGraded`, then `x` is `R`-regular (via Krull's intersection theorem). -/
theorem isSMulRegular_of_associatedGraded_isRegular {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {t : ℕ} {x : R} (hx_mem : x ∈ maximalIdeal R ^ t)
    (hgr_reg : _root_.IsRegular (Ideal.AssociatedGraded.mk (maximalIdeal R) t ⟨x, hx_mem⟩)) :
    IsSMulRegular R x := by
  let 𝔪 := maximalIdeal R
  have hkrull : ⨅ n : ℕ, 𝔪 ^ n = ⊥ :=
    Ideal.iInf_pow_eq_bot_of_isLocalRing 𝔪 (maximalIdeal.isMaximal R).ne_top
  intro r₁ r₂ hr
  have hxa : x * (r₁ - r₂) = 0 := by
    change x * r₁ = x * r₂ at hr; rw [mul_sub, hr, sub_self]
  have hmem_all : ∀ n : ℕ, r₁ - r₂ ∈ 𝔪 ^ n := fun n ↦ by
    induction n with
    | zero => exact 𝔪.mem_pow_zero (r₁ - r₂)
    | succ n ih =>
      have hmul0 :
          Ideal.AssociatedGraded.mk 𝔪 t ⟨x, hx_mem⟩ *
              Ideal.AssociatedGraded.mk 𝔪 n ⟨r₁ - r₂, ih⟩ =
            Ideal.AssociatedGraded.mk 𝔪 t ⟨x, hx_mem⟩ * 0 := by
        rw [mul_zero, Ideal.AssociatedGraded.mk_mul_mk, Ideal.AssociatedGraded.mk_eq_zero_iff]
        change x * (r₁ - r₂) ∈ 𝔪 ^ (t + n + 1)
        rw [hxa]; exact (𝔪 ^ (t + n + 1)).zero_mem
      have hmk0 : Ideal.AssociatedGraded.mk 𝔪 n ⟨r₁ - r₂, ih⟩ = 0 := hgr_reg.left hmul0
      exact (Ideal.AssociatedGraded.mk_eq_zero_iff ⟨r₁ - r₂, ih⟩).mp hmk0
  have hbot : r₁ - r₂ ∈ (⊥ : Ideal R) := hkrull ▸ Ideal.mem_iInf.mpr hmem_all
  exact sub_eq_zero.mp ((Submodule.mem_bot R).mp hbot)

/-- Two-sided bounds on generalized Loewy length over a one-dimensional Cohen-Macaulay local ring
`(R, 𝔪)` admitting a canonical module `ω` with `𝔪 ≤ Module.traceIdeal R ω`: if `1 ≤ t`,
`x ∈ 𝔪 ^ t \ 𝔪 ^ (t + 1)`, and `Ideal.AssociatedGraded.mk 𝔪 t ⟨x, hx_mem⟩` is regular in
`𝔪.AssociatedGraded`, then `HasFiniteAuslanderIndex R`, `auslanderIndex R ≤ gll R`, and
`gll R ≤ auslanderIndex R + t - 1`. -/
theorem auslanderIndex_le_gll_and_gll_le_add_sub_one {R : Type u} [CommRing R] [IsLocalRing R]
    [TauCeti.Ring.IsCohenMacaulay R] (hd : ringKrullDim R = 1)
    {ω : Type u} [AddCommGroup ω] [Module R ω] (hω : IsCMCanonicalModule R ω)
    (htrace : maximalIdeal R ≤ Module.traceIdeal R ω) {t : ℕ} (ht : 1 ≤ t) {x : R}
    (hx_mem : x ∈ maximalIdeal R ^ t) (hx_notMem : x ∉ maximalIdeal R ^ (t + 1))
    (hgr_reg : _root_.IsRegular (Ideal.AssociatedGraded.mk (maximalIdeal R) t ⟨x, hx_mem⟩)) :
    HasFiniteAuslanderIndex R ∧ auslanderIndex R ≤ gll R ∧
      gll R ≤ auslanderIndex R + t - 1 := by
  obtain ⟨hfin, hle⟩ :=
    hasFiniteAuslanderIndex_and_le_gll_of_maximalIdeal_le_traceIdeal hd hω htrace
  refine ⟨hfin, hle, gll_le_auslanderIndex_add_sub_one hd hfin ht hx_mem hx_notMem
    (isSMulRegular_of_associatedGraded_isRegular hx_mem hgr_reg)
    (fun _ hi _ ↦ gradedPieceMulMap_injective_of_associatedGraded_isRegular hx_mem hgr_reg hi)⟩

/-- Gorenstein specialization of `auslanderIndex_le_gll_and_gll_le_add_sub_one`. -/
theorem auslanderIndex_le_gll_and_gll_le_add_sub_one_of_isIwanagaGorenstein
    {R : Type u} [CommRing R] [IsLocalRing R] [TauCeti.IsIwanagaGorenstein R]
    (hd : ringKrullDim R = 1) {t : ℕ} (ht : 1 ≤ t) {x : R}
    (hx_mem : x ∈ maximalIdeal R ^ t) (hx_notMem : x ∉ maximalIdeal R ^ (t + 1))
    (hgr_reg : _root_.IsRegular (Ideal.AssociatedGraded.mk (maximalIdeal R) t ⟨x, hx_mem⟩)) :
    HasFiniteAuslanderIndex R ∧ auslanderIndex R ≤ gll R ∧
      gll R ≤ auslanderIndex R + t - 1 := by
  have : IsNoetherianRing R := TauCeti.IsIwanagaGorenstein.isNoetherianRing (A := R)
  have : TauCeti.Ring.IsCohenMacaulay R :=
    TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing.mpr
      (TauCeti.IsIwanagaGorenstein.isCohenMacaulayModule_self (R := R))
  exact auslanderIndex_le_gll_and_gll_le_add_sub_one hd
    (isCMCanonicalModule_self_of_isIwanagaGorenstein R)
    (by rw [Module.traceIdeal_self]; exact le_top) ht hx_mem hx_notMem hgr_reg

/-- Principal-containment consequence of a regular initial form in `𝔪.AssociatedGraded`. -/
theorem maximalIdeal_pow_le_span_of_associatedGraded_isRegular {R : Type u} [CommRing R]
    [IsLocalRing R] [TauCeti.Ring.IsCohenMacaulay R] (hd : ringKrullDim R = 1)
    (hfin : HasFiniteAuslanderIndex R) {t : ℕ} (ht : 1 ≤ t) {x : R}
    (hx_mem : x ∈ maximalIdeal R ^ t) (hx_notMem : x ∉ maximalIdeal R ^ (t + 1))
    (hgr_reg : _root_.IsRegular (Ideal.AssociatedGraded.mk (maximalIdeal R) t ⟨x, hx_mem⟩))
    (hnprinc : ¬ (maximalIdeal R ^ (auslanderIndex R + t - 1)).IsPrincipal) :
    maximalIdeal R ^ (auslanderIndex R + t - 1) ≤ Ideal.span {x} :=
  maximalIdeal_pow_le_span_of_not_isPrincipal hd hfin ht hx_mem hx_notMem
    (isSMulRegular_of_associatedGraded_isRegular hx_mem hgr_reg)
    (fun _ hi _ ↦ gradedPieceMulMap_injective_of_associatedGraded_isRegular hx_mem hgr_reg hi)
    hnprinc

end Papers.arxiv_2308_14932
