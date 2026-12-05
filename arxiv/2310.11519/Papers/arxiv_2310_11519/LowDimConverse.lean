module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farhodjon Arzikulov, Utkirbek Khakimov,
   "On some counterparts of Rickart $*$-algebras", arXiv:2310.11519v1,
   https://arxiv.org/abs/2310.11519. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_11519/README.md.
-/

public import Papers.arxiv_2310_11519.Classification
public import Papers.arxiv_2310_11519.Defs
public import Papers.arxiv_2310_11519.LowDimSemisimple
public import Papers.arxiv_2310_11519.NilpotentTheory

import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Converse Characterizations for Two-Dimensional Split Levi Subalgebras (`arXiv:2310.11519v1`)

Converse structure characterizations for almost inner Rickart associative algebras `A = S ⊕ N`
from `arXiv:2310.11519v1` whose semisimple Levi subalgebra `S = F p₁ ⊕ F p₂` is two-dimensional
and split, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `innerQuadAnn_p1_eq_peirceCorner_p2_of_case2`: Peirce annihilator symmetry under Case 2.
- `theorem_2_converse_case1`, `theorem_2_converse_case2`, `theorem_2_converse`,
  `theorem_2_converse_basis`: converse characterizations for split two-dimensional semisimple
  Levi subalgebras (`Case 1` and `Case 2`).

## Source correspondence

- `main.tex` (`arXiv:2310.11519v1`): L652–659, L870–1005
  (`theorem_2_converse*`, `innerQuadAnn_p1_eq_peirceCorner_p2_of_case2`).
-/

public section

namespace Papers.arxiv_2310_11519

private theorem mem_span_of_mem_conv {F A : Type*} [CommRing F] [NonUnitalRing A] [Module F A]
    {N : NonUnitalSubalgebra F A} {s : Set A} (hspan : Submodule.span F s = N.toSubmodule)
    {x : A} (hx : x ∈ N) : x ∈ Submodule.span F s :=
  hspan.symm ▸ (show x ∈ N.toSubmodule from hx)

private theorem mem_pair_span_decomp_conv {F A : Type*} [CommRing F] [AddCommGroup A] [Module F A]
    {p₁ p₂ s : A} (hs : s ∈ Submodule.span F ({p₁, p₂} : Set A)) :
    ∃ c₁ c₂ : F, s = c₁ • p₁ + c₂ • p₂ := by
  rw [Submodule.span_insert] at hs
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hs
  obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.mp hu
  obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.mp hv
  exact ⟨c₁, c₂, rfl⟩

private theorem pair_coord_eq_zero_conv {F A : Type*} [Field F] [NonUnitalRing A] [Module F A]
    [SMulCommClass F A A] {p₁ p₂ : A} (hp₁0 : p₁ ≠ 0) (hp₂0 : p₂ ≠ 0)
    (hp₁_id : IsIdempotentElem p₁) (hp₂_id : IsIdempotentElem p₂)
    (hp₁₂ : p₁ * p₂ = 0) (hp₂₁ : p₂ * p₁ = 0) {c₁ c₂ : F} (h : c₁ • p₁ + c₂ • p₂ = 0) :
    c₁ = 0 ∧ c₂ = 0 := by
  have h1 : c₁ • p₁ = 0 := by
    simpa [mul_add, mul_smul_comm, hp₁_id.eq, hp₁₂] using congrArg (p₁ * ·) h
  have h2 : c₂ • p₂ = 0 := by
    simpa [mul_add, mul_smul_comm, hp₂_id.eq, hp₂₁] using congrArg (p₂ * ·) h
  exact ⟨(smul_eq_zero.mp h1).resolve_right hp₁0, (smul_eq_zero.mp h2).resolve_right hp₂0⟩

private theorem add_idempotent_of_orthog_conv {A : Type*} [NonUnitalRing A] {p₁ p₂ : A}
    (hp₁_id : IsIdempotentElem p₁) (hp₂_id : IsIdempotentElem p₂)
    (hp₁₂ : p₁ * p₂ = 0) (hp₂₁ : p₂ * p₁ = 0) : IsIdempotentElem (p₁ + p₂) := by
  rw [isIdempotentElem_iff, add_mul, mul_add, mul_add, hp₁_id.eq, hp₁₂, hp₂₁, hp₂_id.eq,
    add_zero, zero_add]

private theorem sqSet_pair_span_iff_conv {F A : Type*} [CommRing F] [NonUnitalRing A] [Module F A]
    [SMulCommClass F A A] [IsScalarTower F A A] {S : NonUnitalSubalgebra F A} {p₁ p₂ : A}
    (hp₁S : p₁ ∈ S) (hp₂S : p₂ ∈ S) (hp₁_id : IsIdempotentElem p₁) (hp₂_id : IsIdempotentElem p₂)
    (hp₁₂ : p₁ * p₂ = 0) (hp₂₁ : p₂ * p₁ = 0)
    (hS_span : Submodule.span F ({p₁, p₂} : Set A) = S.toSubmodule) {y : A} :
    y ∈ sqSet (S : Set A) ↔ ∃ ν ρ : F, y = (ν * ν) • p₁ + (ρ * ρ) • p₂ := by
  rw [mem_sqSet_iff]
  refine ⟨fun ⟨s, hs, hy⟩ ↦ ?_, fun ⟨ν, ρ, hy⟩ ↦ ?_⟩
  · obtain ⟨ν, ρ, rfl⟩ := mem_pair_span_decomp_conv (mem_span_of_mem_conv hS_span hs)
    refine ⟨ν, ρ, hy ▸ ?_⟩
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hp₁_id.eq, hp₂_id.eq,
      hp₁₂, hp₂₁, smul_zero, add_zero, zero_add, smul_smul]
  · refine ⟨ν • p₁ + ρ • p₂, add_mem (S.toSubmodule.smul_mem ν hp₁S)
      (S.toSubmodule.smul_mem ρ hp₂S), hy ▸ ?_⟩
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hp₁_id.eq, hp₂_id.eq,
      hp₁₂, hp₂₁, smul_zero, add_zero, zero_add, smul_smul]

private theorem peirce_pair_inter_S_sq {F A : Type*} [Field F] [NonUnitalRing A] [Module F A]
    [SMulCommClass F A A] [IsScalarTower F A A] {p₁ p₂ : A} (hp₁0 : p₁ ≠ 0) (hp₂0 : p₂ ≠ 0)
    (hp₁_id : IsIdempotentElem p₁) (hp₂_id : IsIdempotentElem p₂)
    (hp₁₂ : p₁ * p₂ = 0) (hp₂₁ : p₂ * p₁ = 0) (ν ρ : F) :
    ((ν * ν) • p₁ + (ρ * ρ) • p₂ ∈ peirceCorner p₁ ↔ ρ = 0) ∧
      ((ν * ν) • p₁ + (ρ * ρ) • p₂ ∈ peirceCorner p₂ ↔ ν = 0) ∧
      ((ν * ν) • p₁ + (ρ * ρ) • p₂ ∈ peirceCorner (p₁ + p₂)) := by
  have h1 : ∀ {q₁ q₂ : A} (hq₂0 : q₂ ≠ 0) (hq₁_id : IsIdempotentElem q₁)
      (hq₁₂ : q₁ * q₂ = 0) (c₁ c₂ : F),
      (c₁ * c₁) • q₁ + (c₂ * c₂) • q₂ ∈ peirceCorner q₁ ↔ c₂ = 0 := by
    intro q₁ q₂ hq₂0 hq₁_id hq₁₂ c₁ c₂
    rw [mem_peirceCorner_iff_mul_eq hq₁_id]
    refine ⟨fun ⟨hl, _⟩ ↦ ?_,
      fun hc₂ ↦ by subst hc₂; simp [mul_smul_comm, smul_mul_assoc, hq₁_id.eq]⟩
    rw [mul_add, mul_smul_comm, mul_smul_comm, hq₁_id.eq, hq₁₂, smul_zero, add_zero] at hl
    have hcp : (c₂ * c₂) • q₂ = 0 := by
      have hsub : (c₁ * c₁) • q₁ + (c₂ * c₂) • q₂ - (c₁ * c₁) • q₁ = 0 := by rw [← hl, sub_self]
      rwa [add_sub_cancel_left] at hsub
    exact mul_self_eq_zero.mp ((smul_eq_zero.mp hcp).resolve_right hq₂0)
  refine ⟨h1 hp₂0 hp₁_id hp₁₂ ν ρ, ?_, ?_⟩
  · rw [add_comm ((ν * ν) • p₁) ((ρ * ρ) • p₂)]; exact h1 hp₁0 hp₂_id hp₂₁ ρ ν
  · rw [mem_peirceCorner_iff_mul_eq (add_idempotent_of_orthog_conv hp₁_id hp₂_id hp₁₂ hp₂₁)]
    refine ⟨?_, ?_⟩ <;>
      simp [add_mul, mul_add, mul_smul_comm, smul_mul_assoc, hp₁_id.eq, hp₂_id.eq, hp₁₂, hp₂₁]

private theorem orthog_sandwich_idempotent {F A : Type*} [CommRing F] [NonUnitalRing A]
    [Module F A] [SMulCommClass F A A] [IsScalarTower F A A] {q₁ q₂ : A}
    (hq₁_id : IsIdempotentElem q₁) (hq₁₂ : q₁ * q₂ = 0) (hq₂₁ : q₂ * q₁ = 0) (c₁ c₂ : F) (a : A) :
    (c₁ • q₁ + c₂ • q₂ + a) * q₁ * (c₁ • q₁ + c₂ • q₂ + a) =
      (c₁ * c₁) • q₁ + (c₁ • (q₁ * a + a * q₁) + a * q₁ * a) := by
  have hzq : (c₁ • q₁ + c₂ • q₂ + a) * q₁ = c₁ • q₁ + a * q₁ := by
    simp only [add_mul, smul_mul_assoc, hq₁_id.eq, hq₂₁, smul_zero, add_zero]
  rw [hzq, add_mul, mul_add, mul_add, mul_add, mul_add, smul_mul_assoc, mul_smul_comm,
    hq₁_id.eq, smul_smul, smul_mul_assoc, mul_smul_comm, hq₁₂, smul_zero, smul_zero, add_zero,
    mul_smul_comm, mul_assoc a q₁ q₁, hq₁_id.eq, mul_smul_comm, mul_assoc a q₁ q₂, hq₁₂,
    mul_zero, smul_zero, add_zero, smul_mul_assoc, smul_add]
  abel

private theorem innerQuadAnn_single_eq_peirceCorner_of_case2 {F A : Type*} [Field F]
    [NonUnitalRing A] [Module F A] [SMulCommClass F A A] [IsScalarTower F A A]
    {S N : NonUnitalSubalgebra F A} {q₁ q₂ : A}
    (hq₁S : q₁ ∈ S) (hq₂S : q₂ ∈ S) (hq₁0 : q₁ ≠ 0) (hq₂0 : q₂ ≠ 0)
    (hq₁_id : IsIdempotentElem q₁) (hq₂_id : IsIdempotentElem q₂)
    (hq₁₂ : q₁ * q₂ = 0) (hq₂₁ : q₂ * q₁ = 0)
    (hS_span : Submodule.span F ({q₁, q₂} : Set A) = S.toSubmodule)
    (h22 : ∀ x ∈ N, (q₁ + q₂) * (x * x) = x * x ∧ (x * x) * (q₁ + q₂) = x * x)
    (h25 : ∀ x ∈ N, q₁ * (x * x) * q₁ = 0 → q₁ * (x * x) * q₂ + q₂ * (x * x) * q₁ = 0) :
    innerQuadAnn ({q₁} : Set A) ∩ (sqSet (S : Set A) ∪ sqSet (N : Set A)) =
      peirceCorner q₂ ∩ (sqSet (S : Set A) ∪ sqSet (N : Set A)) := by
  ext y; simp only [Set.mem_inter_iff, mem_innerQuadAnn_singleton_iff]
  refine ⟨fun ⟨hann, hsq⟩ ↦ ⟨?_, hsq⟩, fun ⟨hp, hsq⟩ ↦ ⟨?_, hsq⟩⟩
  · rcases hsq with hyS | hyN
    · obtain ⟨ν, ρ, rfl⟩ :=
        (sqSet_pair_span_iff_conv hq₁S hq₂S hq₁_id hq₂_id hq₁₂ hq₂₁ hS_span).mp hyS
      rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, hq₁_id.eq, hq₁_id.eq,
        mul_smul_comm, smul_mul_assoc, hq₁₂, zero_mul, smul_zero, add_zero] at hann
      have hν0 : ν = 0 := mul_self_eq_zero.mp ((smul_eq_zero.mp hann).resolve_right hq₁0)
      exact (peirce_pair_inter_S_sq hq₁0 hq₂0 hq₁_id hq₂_id hq₁₂ hq₂₁ ν ρ).2.1.mpr hν0
    · obtain ⟨x, hx, rfl⟩ := mem_sqSet_iff.mp hyN
      obtain ⟨hl, hr⟩ := h22 x hx
      have hdecomp : x * x =
          q₁ * (x * x) * q₁ + (q₁ * (x * x) * q₂ + q₂ * (x * x) * q₁) + q₂ * (x * x) * q₂ := by
        calc x * x = (q₁ + q₂) * (x * x) * (q₁ + q₂) := by rw [hl, hr]
          _ = q₁ * (x * x) * q₁ + (q₁ * (x * x) * q₂ + q₂ * (x * x) * q₁) +
                q₂ * (x * x) * q₂ := by simp only [add_mul, mul_add]; abel
      rw [hann, h25 x hx hann, add_zero, zero_add] at hdecomp
      exact mem_peirceCorner_iff.mpr ⟨x * x, hdecomp.symm⟩
  · obtain ⟨a, rfl⟩ := mem_peirceCorner_iff.mp hp
    rw [← mul_assoc q₁ (q₂ * a) q₂, ← mul_assoc q₁ q₂ a, hq₁₂, zero_mul, zero_mul, zero_mul]

/-- Under the four-corner Peirce identity `(p₁ + p₂) * (x * x) = (x * x) * (p₁ + p₂) = x * x` and
the off-diagonal vanishing implication on `N`, the inner quadratic annihilator of `p₁` (resp.
`p₂`) intersected with `S^2 ∪ N^2` equals `peirceCorner p₂ ∩ (S^2 ∪ N^2)` (resp.
`peirceCorner p₁ ∩ (S^2 ∪ N^2)`), without requiring `N` to be commutative. -/
theorem innerQuadAnn_p1_eq_peirceCorner_p2_of_case2 {F A : Type*} [Field F] [NonUnitalRing A]
    [Module F A] [SMulCommClass F A A] [IsScalarTower F A A]
    {S N : NonUnitalSubalgebra F A} {p₁ p₂ : A}
    (hp₁S : p₁ ∈ S) (hp₂S : p₂ ∈ S) (hp₁0 : p₁ ≠ 0) (hp₂0 : p₂ ≠ 0)
    (hp₁_id : IsIdempotentElem p₁) (hp₂_id : IsIdempotentElem p₂)
    (hp₁₂ : p₁ * p₂ = 0) (hp₂₁ : p₂ * p₁ = 0)
    (hS_span : Submodule.span F ({p₁, p₂} : Set A) = S.toSubmodule)
    (h22 : ∀ x ∈ N, (p₁ + p₂) * (x * x) = x * x ∧ (x * x) * (p₁ + p₂) = x * x)
    (h25 : ∀ x ∈ N, (p₁ * (x * x) * p₁ = 0 ∨ p₂ * (x * x) * p₂ = 0) →
      p₁ * (x * x) * p₂ + p₂ * (x * x) * p₁ = 0) :
    (innerQuadAnn ({p₁} : Set A) ∩ (sqSet (S : Set A) ∪ sqSet (N : Set A)) =
      peirceCorner p₂ ∩ (sqSet (S : Set A) ∪ sqSet (N : Set A))) ∧
    (innerQuadAnn ({p₂} : Set A) ∩ (sqSet (S : Set A) ∪ sqSet (N : Set A)) =
      peirceCorner p₁ ∩ (sqSet (S : Set A) ∪ sqSet (N : Set A))) :=
  ⟨innerQuadAnn_single_eq_peirceCorner_of_case2 hp₁S hp₂S hp₁0 hp₂0 hp₁_id hp₂_id hp₁₂ hp₂₁
    hS_span h22 (fun x hx h0 ↦ h25 x hx (Or.inl h0)),
    innerQuadAnn_single_eq_peirceCorner_of_case2 hp₂S hp₁S hp₂0 hp₁0 hp₂_id hp₁_id hp₂₁ hp₁₂
      (by rwa [Set.pair_comm]) (fun x hx ↦ by rw [add_comm p₂ p₁]; exact h22 x hx)
      (fun x hx h0 ↦ by rw [add_comm]; exact h25 x hx (Or.inr h0))⟩

/-- First-case converse for two-dimensional split semisimple Levi decompositions: over any field
of characteristic not `2`, if `S = F p₁ ⊕ F p₂` is spanned by two nonzero orthogonal idempotents
`p₁, p₂ ∈ S`, `A = S ⊕ N`, and a spanning family `b : ι → A` of `N` satisfies
`IsPeirce2Case1Basis N p₁ p₂ b` (not even requiring `N` to be commutative or `N^2 = 0`), then `N`
is a nilpotent two-sided ideal and `A` satisfies existential Condition (B) and is an almost inner
Rickart algebra. -/
theorem theorem_2_converse_case1 {F A ι : Type*} [Field F] [NonUnitalRing A] [Module F A]
    [SMulCommClass F A A] [IsScalarTower F A A]
    {S N : NonUnitalSubalgebra F A} {p₁ p₂ : A} {b : ι → A} (h2 : (2 : F) ≠ 0)
    (hp₁S : p₁ ∈ S) (hp₂S : p₂ ∈ S) (hp₁0 : p₁ ≠ 0) (hp₂0 : p₂ ≠ 0)
    (hp₁_id : IsIdempotentElem p₁) (hp₂_id : IsIdempotentElem p₂)
    (hp₁₂ : p₁ * p₂ = 0) (hp₂₁ : p₂ * p₁ = 0)
    (hS_span : Submodule.span F ({p₁, p₂} : Set A) = S.toSubmodule)
    (hSN : IsCompl S.toSubmodule N.toSubmodule)
    (hb_span : Submodule.span F (Set.range b) = N.toSubmodule)
    (hRel : IsPeirce2Case1Basis N p₁ p₂ b) :
    IsTwoSided N ∧ IsNilpotentSubalg N ∧
      SatisfiesExistentialConditionB S N ∧ IsAlmostInnerRickart S N := by
  obtain ⟨h11, h12, h13, h14, _⟩ := isPeirce2Case1Basis_iff.mp hRel
  have htriple := triple_mul_eq_zero_of_span hb_span h11
  have hNnil := isNilpotentSubalg_of_triple_mul_eq_zero htriple
  have hp₁_peirce := mul_peirce_eq_of_span hb_span h12
  have hap₁a := sandwich_eq_zero_of_anticomm_span h2 hb_span h13
  have hp₁_mul_N := mul_mem_of_span hb_span (fun i ↦ ⟨(h14 i).1, (h14 i).2.1⟩)
  have hp₂_mul_N := mul_mem_of_span hb_span (fun i ↦ ⟨(h14 i).2.2.1, (h14 i).2.2.2⟩)
  have hN2 : IsTwoSided N :=
    isTwoSided_of_span_sup hS_span hSN (by
      rintro g (rfl | rfl) x hx <;> [exact hp₁_mul_N x hx; exact hp₂_mul_N x hx])
  have hp₂_sq : ∀ u ∈ N, p₂ * (u * u) = 0 ∧ (u * u) * p₂ = 0 := by
    intro u hu; obtain ⟨hl, hr⟩ := hp₁_peirce u hu u hu
    exact ⟨by rw [← hl, ← mul_assoc p₂ p₁ _, hp₂₁, zero_mul],
      by rw [← hr, mul_assoc _ p₁ p₂, hp₁₂, mul_zero]⟩
  have h_N_quad : ∀ (r₁ r₂ : F) {a u : A}, a ∈ N → u ∈ N →
      (r₁ • p₁ + r₂ • p₂ + a) * (u * u) * (r₁ • p₁ + r₂ • p₂ + a) = (r₁ * r₁) • (u * u) := by
    intro r₁ r₂ a u ha hu
    obtain ⟨hl₁, hr₁⟩ := hp₁_peirce u hu u hu; obtain ⟨hl₂, hr₂⟩ := hp₂_sq u hu
    have hauu : a * (u * u) = 0 := by rw [← mul_assoc a u u]; exact htriple a ha u hu u hu
    have huua : (u * u) * a = 0 := htriple u hu u hu a ha
    have hleft : (r₁ • p₁ + r₂ • p₂ + a) * (u * u) = r₁ • (u * u) := by
      rw [add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, hl₁, hl₂, hauu, smul_zero,
        add_zero, add_zero]
    simp only [hleft, mul_add, smul_mul_assoc, mul_smul_comm, hr₁, hr₂, huua, smul_smul,
      smul_zero, add_zero]
  have h_S_quad : ∀ (r₁ r₂ ν ρ : F) {a : A}, a ∈ N →
      ((r₁ • p₁ + r₂ • p₂ + a) * ((ν * ν) • p₁ + (ρ * ρ) • p₂) * (r₁ • p₁ + r₂ • p₂ + a) = 0 ↔
        ν * r₁ = 0 ∧ ρ * r₂ = 0 ∧
          ((ν * ν) * r₁) • (p₁ * a + a * p₁) +
            (ρ * ρ) • (r₂ • (p₂ * a + a * p₂) + a * p₂ * a) = 0) := by
    intro r₁ r₂ ν ρ a ha
    have hzp₁z : (r₁ • p₁ + r₂ • p₂ + a) * p₁ * (r₁ • p₁ + r₂ • p₂ + a) =
        (r₁ * r₁) • p₁ + r₁ • (p₁ * a + a * p₁) := by
      rw [orthog_sandwich_idempotent hp₁_id hp₁₂ hp₂₁ r₁ r₂ a, hap₁a a ha, add_zero]
    have hzp₂z : (r₁ • p₁ + r₂ • p₂ + a) * p₂ * (r₁ • p₁ + r₂ • p₂ + a) =
        (r₂ * r₂) • p₂ + (r₂ • (p₂ * a + a * p₂) + a * p₂ * a) := by
      rw [add_comm (r₁ • p₁) (r₂ • p₂)]
      exact orthog_sandwich_idempotent hp₂_id hp₂₁ hp₁₂ r₂ r₁ a
    have hlin : ∀ w : A, w * ((ν * ν) • p₁ + (ρ * ρ) • p₂) * w =
        (ν * ν) • (w * p₁ * w) + (ρ * ρ) • (w * p₂ * w) := fun w ↦ by
      rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc]
    set sPart : A := ((ν * ν) * (r₁ * r₁)) • p₁ + ((ρ * ρ) * (r₂ * r₂)) • p₂
    set nPart : A := ((ν * ν) * r₁) • (p₁ * a + a * p₁) +
      (ρ * ρ) • (r₂ • (p₂ * a + a * p₂) + a * p₂ * a)
    have hexp : (r₁ • p₁ + r₂ • p₂ + a) * ((ν * ν) • p₁ + (ρ * ρ) • p₂) *
        (r₁ • p₁ + r₂ • p₂ + a) = sPart + nPart := by
      simp only [hlin, hzp₁z, hzp₂z]; dsimp [sPart, nPart]
      simp only [smul_add, smul_smul]; abel
    rw [hexp]
    have hs_mem : sPart ∈ S.toSubmodule :=
      add_mem (S.toSubmodule.smul_mem _ hp₁S) (S.toSubmodule.smul_mem _ hp₂S)
    have hn_mem : nPart ∈ N.toSubmodule :=
      add_mem (N.toSubmodule.smul_mem _ (add_mem (hN2.mul_mem_left p₁ ha)
        (hN2.mul_mem_right ha p₁))) (N.toSubmodule.smul_mem _ (add_mem
          (N.toSubmodule.smul_mem _ (add_mem (hN2.mul_mem_left p₂ ha) (hN2.mul_mem_right ha p₂)))
          (hN2.mul_mem_right (hN2.mul_mem_right ha p₂) a)))
    constructor
    · intro hsum0
      have hs0 : sPart = 0 := by
        have hmem : sPart ∈ S.toSubmodule ⊓ N.toSubmodule :=
          ⟨hs_mem, by rw [eq_neg_of_add_eq_zero_left hsum0]; exact neg_mem hn_mem⟩
        rwa [hSN.disjoint.eq_bot, Submodule.mem_bot] at hmem
      have hn0 : nPart = 0 := by rwa [hs0, zero_add] at hsum0
      obtain ⟨hc₁, hc₂⟩ := pair_coord_eq_zero_conv hp₁0 hp₂0 hp₁_id hp₂_id hp₁₂ hp₂₁ hs0
      exact ⟨mul_self_eq_zero.mp (by linear_combination hc₁),
        mul_self_eq_zero.mp (by linear_combination hc₂), hn0⟩
    · rintro ⟨hνr₁, hρr₂, hn0⟩
      have hc₁ : (ν * ν) * (r₁ * r₁) = 0 := by linear_combination (ν * r₁) * hνr₁
      have hc₂ : (ρ * ρ) * (r₂ * r₂) = 0 := by linear_combination (ρ * r₂) * hρr₂
      have hs0 : sPart = 0 := by simp [sPart, hc₁, hc₂]
      rw [hs0, hn0, add_zero]
  have hsum_id := add_idempotent_of_orthog_conv hp₁_id hp₂_id hp₁₂ hp₂₁
  have hsqS := fun {y : A} ↦
    sqSet_pair_span_iff_conv hp₁S hp₂S hp₁_id hp₂_id hp₁₂ hp₂₁ hS_span (y := y)
  have h_w0 : ∀ z : A,
      (∀ ν ρ : F, z * ((ν * ν) • p₁ + (ρ * ρ) • p₂) * z = 0 → ν = 0 ∧ ρ = 0) →
      (∀ u ∈ N, z * (u * u) * z = 0 → u * u = 0) →
      innerQuadAnn ({z} : Set A) ∩ (sqSet (S : Set A) ∪ sqSet (N : Set A)) =
        peirceCorner (0 : A) ∩ (sqSet (S : Set A) ∪ sqSet (N : Set A)) := by
    intro z hzS hzN; ext y
    simp only [Set.mem_inter_iff, mem_innerQuadAnn_singleton_iff, mem_peirceCorner_iff, zero_mul]
    refine ⟨fun ⟨hann, hsq⟩ ↦ ⟨⟨0, ?_⟩, hsq⟩,
      fun ⟨⟨_, hy0⟩, hsq⟩ ↦ ⟨by rw [← hy0]; simp, hsq⟩⟩
    rcases hsq with hyS | hyN
    · obtain ⟨ν, ρ, rfl⟩ := hsqS.mp hyS; obtain ⟨rfl, rfl⟩ := hzS ν ρ hann; simp
    · obtain ⟨u, hu, rfl⟩ := mem_sqSet_iff.mp hyN; exact (hzN u hu hann).symm
  have h_wp₁ : ∀ z : A,
      (∀ ν ρ : F, z * ((ν * ν) • p₁ + (ρ * ρ) • p₂) * z = 0 ↔ ρ = 0) →
      (∀ u ∈ N, z * (u * u) * z = 0) →
      innerQuadAnn ({z} : Set A) ∩ (sqSet (S : Set A) ∪ sqSet (N : Set A)) =
        peirceCorner p₁ ∩ (sqSet (S : Set A) ∪ sqSet (N : Set A)) := by
    intro z hzS hzN; ext y; simp only [Set.mem_inter_iff, mem_innerQuadAnn_singleton_iff]
    refine ⟨fun ⟨hann, hsq⟩ ↦ ⟨?_, hsq⟩, fun ⟨hp, hsq⟩ ↦ ⟨?_, hsq⟩⟩
    · rcases hsq with hyS | hyN
      · obtain ⟨ν, ρ, rfl⟩ := hsqS.mp hyS
        exact (peirce_pair_inter_S_sq hp₁0 hp₂0 hp₁_id hp₂_id hp₁₂ hp₂₁ ν ρ).1.mpr
          ((hzS ν ρ).mp hann)
      · obtain ⟨u, hu, rfl⟩ := mem_sqSet_iff.mp hyN
        exact (mem_peirceCorner_iff_mul_eq hp₁_id).mpr (hp₁_peirce u hu u hu)
    · rcases hsq with hyS | hyN
      · obtain ⟨ν, ρ, rfl⟩ := hsqS.mp hyS
        exact (hzS ν ρ).mpr
          ((peirce_pair_inter_S_sq hp₁0 hp₂0 hp₁_id hp₂_id hp₁₂ hp₂₁ ν ρ).1.mp hp)
      · obtain ⟨u, hu, rfl⟩ := mem_sqSet_iff.mp hyN; exact hzN u hu
  have hEB : SatisfiesExistentialConditionB S N := by
    rw [satisfiesExistentialConditionB_iff]; intro x
    obtain ⟨s, hs, aN, haN, rfl⟩ :=
      Submodule.mem_sup.mp (hSN.sup_eq_top ▸ (Submodule.mem_top : x ∈ ⊤))
    have ha : aN ∈ N := haN
    obtain ⟨r₁, r₂, rfl⟩ := mem_pair_span_decomp_conv (mem_span_of_mem_conv hS_span hs)
    by_cases hr₁ : r₁ = 0 <;> by_cases hr₂ : r₂ = 0
    · by_cases hap₂a : aN * p₂ * aN = 0
      · refine ⟨p₁ + p₂, add_mem hp₁S hp₂S, hsum_id, ?_⟩
        ext y; simp only [Set.mem_inter_iff, mem_innerQuadAnn_singleton_iff]
        refine ⟨fun ⟨_, hsq⟩ ↦ ⟨?_, hsq⟩, fun ⟨_, hsq⟩ ↦ ⟨?_, hsq⟩⟩
        · rcases hsq with hyS | hyN
          · obtain ⟨ν, ρ, rfl⟩ := hsqS.mp hyS
            exact (peirce_pair_inter_S_sq hp₁0 hp₂0 hp₁_id hp₂_id hp₁₂ hp₂₁ ν ρ).2.2
          · obtain ⟨u, hu, rfl⟩ := mem_sqSet_iff.mp hyN
            rw [mem_peirceCorner_iff_mul_eq hsum_id, add_mul, mul_add,
              (hp₁_peirce u hu u hu).1, (hp₁_peirce u hu u hu).2, (hp₂_sq u hu).1,
              (hp₂_sq u hu).2, add_zero]
            exact ⟨rfl, rfl⟩
        · rcases hsq with hyS | hyN
          · obtain ⟨ν, ρ, rfl⟩ := hsqS.mp hyS
            rw [h_S_quad r₁ r₂ ν ρ ha]; simp [hr₁, hr₂, hap₂a]
          · obtain ⟨u, hu, rfl⟩ := mem_sqSet_iff.mp hyN
            rw [h_N_quad r₁ r₂ ha hu, hr₁, zero_mul, zero_smul]
      · refine ⟨p₁, hp₁S, hp₁_id, h_wp₁ _ (fun ν ρ ↦ ?_) (fun u hu ↦ ?_)⟩
        · rw [h_S_quad r₁ r₂ ν ρ ha]
          refine ⟨fun h ↦ ?_, fun hρ ↦ by simp [hr₁, hr₂, hρ]⟩
          have hρp : (ρ * ρ) • (aN * p₂ * aN) = 0 := by simpa [hr₁, hr₂] using h.2.2
          exact mul_self_eq_zero.mp ((smul_eq_zero.mp hρp).resolve_right hap₂a)
        · rw [h_N_quad r₁ r₂ ha hu, hr₁, zero_mul, zero_smul]
    · refine ⟨p₁, hp₁S, hp₁_id, h_wp₁ _ (fun ν ρ ↦ ?_) (fun u hu ↦ ?_)⟩
      · rw [h_S_quad r₁ r₂ ν ρ ha]
        exact ⟨fun h ↦ (mul_eq_zero.mp h.2.1).resolve_right hr₂, fun hρ ↦ by simp [hr₁, hρ]⟩
      · rw [h_N_quad r₁ r₂ ha hu, hr₁, zero_mul, zero_smul]
    · by_cases hap₂a : aN * p₂ * aN = 0
      · refine ⟨p₂, hp₂S, hp₂_id, ?_⟩
        ext y; simp only [Set.mem_inter_iff, mem_innerQuadAnn_singleton_iff]
        refine ⟨fun ⟨hann, hsq⟩ ↦ ⟨?_, hsq⟩, fun ⟨hp, hsq⟩ ↦ ⟨?_, hsq⟩⟩
        · rcases hsq with hyS | hyN
          · obtain ⟨ν, ρ, rfl⟩ := hsqS.mp hyS
            rw [h_S_quad r₁ r₂ ν ρ ha] at hann
            exact (peirce_pair_inter_S_sq hp₁0 hp₂0 hp₁_id hp₂_id hp₁₂ hp₂₁ ν ρ).2.1.mpr
              ((mul_eq_zero.mp hann.1).resolve_right hr₁)
          · obtain ⟨u, hu, rfl⟩ := mem_sqSet_iff.mp hyN
            rw [h_N_quad r₁ r₂ ha hu] at hann
            rw [(smul_eq_zero.mp hann).resolve_left (mul_ne_zero hr₁ hr₁)]
            exact zero_mem_peirceCorner p₂
        · rcases hsq with hyS | hyN
          · obtain ⟨ν, ρ, rfl⟩ := hsqS.mp hyS
            have hν0 := (peirce_pair_inter_S_sq hp₁0 hp₂0 hp₁_id hp₂_id hp₁₂ hp₂₁ ν ρ).2.1.mp hp
            rw [h_S_quad r₁ r₂ ν ρ ha]; simp [hν0, hr₂, hap₂a]
          · obtain ⟨u, hu, rfl⟩ := mem_sqSet_iff.mp hyN
            obtain ⟨hl₂, _⟩ := (mem_peirceCorner_iff_mul_eq hp₂_id).mp hp
            rw [(hp₂_sq u hu).1] at hl₂; rw [← hl₂, mul_zero, zero_mul]
      · refine ⟨0, zero_mem S, isIdempotentElem_iff.mpr (zero_mul 0),
          h_w0 _ (fun ν ρ hann ↦ ?_) (fun u hu hann ↦ ?_)⟩
        · rw [h_S_quad r₁ r₂ ν ρ ha] at hann
          have hν0 : ν = 0 := (mul_eq_zero.mp hann.1).resolve_right hr₁
          have hρp : (ρ * ρ) • (aN * p₂ * aN) = 0 := by simpa [hν0, hr₂] using hann.2.2
          exact ⟨hν0, mul_self_eq_zero.mp ((smul_eq_zero.mp hρp).resolve_right hap₂a)⟩
        · rw [h_N_quad r₁ r₂ ha hu] at hann
          exact (smul_eq_zero.mp hann).resolve_left (mul_ne_zero hr₁ hr₁)
    · refine ⟨0, zero_mem S, isIdempotentElem_iff.mpr (zero_mul 0),
        h_w0 _ (fun ν ρ hann ↦ ?_) (fun u hu hann ↦ ?_)⟩
      · rw [h_S_quad r₁ r₂ ν ρ ha] at hann
        exact ⟨(mul_eq_zero.mp hann.1).resolve_right hr₁,
          (mul_eq_zero.mp hann.2.1).resolve_right hr₂⟩
      · rw [h_N_quad r₁ r₂ ha hu] at hann
        exact (smul_eq_zero.mp hann).resolve_left (mul_ne_zero hr₁ hr₁)
  exact ⟨hN2, hNnil, hEB, hEB.isAlmostInnerRickart⟩

/-- Second-case converse for two-dimensional split semisimple Levi decompositions: over any field
of characteristic not `2`, if `S = F p₁ ⊕ F p₂` is spanned by two nonzero orthogonal idempotents
`p₁, p₂ ∈ S`, `N` is a commutative two-sided ideal with `A = S ⊕ N`, and a spanning family
`b : ι → A` of `N` satisfies `IsPeirce2Case2ConverseBasis N p₁ p₂ b`, then `N` is nilpotent with
`N * N = 0` and `A` satisfies existential Condition (B) and is an almost inner Rickart algebra. -/
theorem theorem_2_converse_case2 {F A ι : Type*} [Field F] [NonUnitalRing A] [Module F A]
    [SMulCommClass F A A] [IsScalarTower F A A]
    {S N : NonUnitalSubalgebra F A} {p₁ p₂ : A} {b : ι → A} (h2 : (2 : F) ≠ 0)
    (hp₁S : p₁ ∈ S) (hp₂S : p₂ ∈ S) (hp₁0 : p₁ ≠ 0) (hp₂0 : p₂ ≠ 0)
    (hp₁_id : IsIdempotentElem p₁) (hp₂_id : IsIdempotentElem p₂)
    (hp₁₂ : p₁ * p₂ = 0) (hp₂₁ : p₂ * p₁ = 0)
    (hS_span : Submodule.span F ({p₁, p₂} : Set A) = S.toSubmodule)
    (hN2 : IsTwoSided N) (hNcomm : IsCommSubalg N) (hSN : IsCompl S.toSubmodule N.toSubmodule)
    (hb_span : Submodule.span F (Set.range b) = N.toSubmodule)
    (hRel : IsPeirce2Case2ConverseBasis N p₁ p₂ b) :
    IsNilpotentSubalg N ∧ (∀ x ∈ N, ∀ y ∈ N, x * y = 0) ∧
      SatisfiesExistentialConditionB S N ∧ IsAlmostInnerRickart S N := by
  obtain ⟨_, h22, h23, _, _⟩ := isPeirce2Case2ConverseBasis_iff.mp hRel
  have hsum_peirce := mul_peirce_eq_of_span hb_span h22
  have hsum_ann := sandwich_eq_zero_of_anticomm_span h2 hb_span h23
  have hmul0 : ∀ x ∈ N, ∀ y ∈ N, x * y = 0 :=
    comm_nilradical_sq_eq_zero h2 hN2 hNcomm (fun a ha ↦ (hsum_peirce a ha a ha).1) hsum_ann
  have hNnil := isNilpotentSubalg_of_triple_mul_eq_zero
    (fun u hu v hv _ _ ↦ by rw [hmul0 u hu v hv, zero_mul])
  have h1_rel : IsPeirce2Case1Basis N p₁ p₂ b := by
    refine (peirce2_both_cases_of_mul_eq_zero hN2 hmul0 (fun i ↦ ?_)).1
    have hmem : b i ∈ N.toSubmodule := hb_span ▸ Submodule.subset_span ⟨i, rfl⟩
    exact hmem
  have hconv1 := theorem_2_converse_case1 h2 hp₁S hp₂S hp₁0 hp₂0 hp₁_id hp₂_id hp₁₂ hp₂₁
    hS_span hSN hb_span h1_rel
  exact ⟨hNnil, hmul0, hconv1.2.2.1, hconv1.2.2.2⟩

/-- Combined converse for two-dimensional split semisimple Levi decompositions: if either
`IsPeirce2Case1Basis` or `IsPeirce2Case2ConverseBasis` holds on a spanning family `b` of a
commutative two-sided radical `N` over a field of characteristic not `2`, then `A = S ⊕ N`
satisfies existential Condition (B) and is an almost inner Rickart algebra. -/
theorem theorem_2_converse {F A ι : Type*} [Field F] [NonUnitalRing A] [Module F A]
    [SMulCommClass F A A] [IsScalarTower F A A]
    {S N : NonUnitalSubalgebra F A} {p₁ p₂ : A} {b : ι → A} (h2 : (2 : F) ≠ 0)
    (hp₁S : p₁ ∈ S) (hp₂S : p₂ ∈ S) (hp₁0 : p₁ ≠ 0) (hp₂0 : p₂ ≠ 0)
    (hp₁_id : IsIdempotentElem p₁) (hp₂_id : IsIdempotentElem p₂)
    (hp₁₂ : p₁ * p₂ = 0) (hp₂₁ : p₂ * p₁ = 0)
    (hS_span : Submodule.span F ({p₁, p₂} : Set A) = S.toSubmodule)
    (hN2 : IsTwoSided N) (hNcomm : IsCommSubalg N) (hSN : IsCompl S.toSubmodule N.toSubmodule)
    (hb_span : Submodule.span F (Set.range b) = N.toSubmodule)
    (hRel : IsPeirce2Case1Basis N p₁ p₂ b ∨ IsPeirce2Case2ConverseBasis N p₁ p₂ b) :
    SatisfiesExistentialConditionB S N ∧ IsAlmostInnerRickart S N := by
  rcases hRel with h1 | h2rel
  · have hc := theorem_2_converse_case1 h2 hp₁S hp₂S hp₁0 hp₂0 hp₁_id hp₂_id hp₁₂ hp₂₁
      hS_span hSN hb_span h1
    exact ⟨hc.2.2.1, hc.2.2.2⟩
  · have hc := theorem_2_converse_case2 h2 hp₁S hp₂S hp₁0 hp₂0 hp₁_id hp₂_id hp₁₂ hp₂₁
      hS_span hN2 hNcomm hSN hb_span h2rel
    exact ⟨hc.2.2.1, hc.2.2.2⟩

/-- Basis-indexed specialization of `theorem_2_converse` for any `F`-basis `B` of `↥N`. -/
theorem theorem_2_converse_basis {F A ι : Type*} [Field F] [NonUnitalRing A] [Module F A]
    [SMulCommClass F A A] [IsScalarTower F A A]
    {S N : NonUnitalSubalgebra F A} {p₁ p₂ : A} (h2 : (2 : F) ≠ 0)
    (hp₁S : p₁ ∈ S) (hp₂S : p₂ ∈ S) (hp₁0 : p₁ ≠ 0) (hp₂0 : p₂ ≠ 0)
    (hp₁_id : IsIdempotentElem p₁) (hp₂_id : IsIdempotentElem p₂)
    (hp₁₂ : p₁ * p₂ = 0) (hp₂₁ : p₂ * p₁ = 0)
    (hS_span : Submodule.span F ({p₁, p₂} : Set A) = S.toSubmodule)
    (hN2 : IsTwoSided N) (hNcomm : IsCommSubalg N) (hSN : IsCompl S.toSubmodule N.toSubmodule)
    (B : Module.Basis ι F ↥N)
    (hRel : IsPeirce2Case1Basis N p₁ p₂ (fun i ↦ (B i : A)) ∨
      IsPeirce2Case2ConverseBasis N p₁ p₂ (fun i ↦ (B i : A))) :
    SatisfiesExistentialConditionB S N ∧ IsAlmostInnerRickart S N :=
  theorem_2_converse h2 hp₁S hp₂S hp₁0 hp₂0 hp₁_id hp₂_id hp₁₂ hp₂₁ hS_span hN2 hNcomm hSN
    (basis_coe_span_eq N B) hRel

end Papers.arxiv_2310_11519
