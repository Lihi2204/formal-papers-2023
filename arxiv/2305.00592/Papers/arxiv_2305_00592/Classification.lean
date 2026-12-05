module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. A. Kurdachenko, O. O. Pypka, M. M.
   Semko, "Automorphism groups of some 3-dimensional Leibniz algebras", arXiv:2305.00592 (v1),
   https://arxiv.org/abs/2305.00592v1. Original paper copyright (c) 2023 L. A. Kurdachenko,
   O. O. Pypka, M. M. Semko, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Papers.arxiv_2305_00592.Preliminaries

/-!
# Three-Dimensional Nilpotent Left Leibniz Classifications and Subalgebra Decomposition of `Lei3`

This module formalizes the isomorphism classification theorems for the three types of
three-dimensional nilpotent non-Lie left Leibniz algebras over an arbitrary field `F` from
Section 2 of L. A. Kurdachenko, O. O. Pypka, and M. M. Semko, *Automorphism groups of some
3-dimensional Leibniz algebras* (`main.tex`, lines 96–119,
`arXiv:2305.00592v1`), together with the semidirect decomposition `Lei3 F = A ⊕ B` and
automorphism-invariant subalgebras used in Section 3.

## Main declarations

- `Lei1.nonempty_leibnizEquiv_of_hasNilpotencyClass_three`: every 3-dimensional left Leibniz
  `F`-algebra of nilpotency class `3` is isomorphic to `Lei1 F`.
- `Lei2.nonempty_leibnizEquiv_of_hasNilpotencyClass_two_center_two`: every 3-dimensional left
  Leibniz `F`-algebra of nilpotency class `2` with `2`-dimensional center is non-Lie and
  isomorphic to `Lei2 F`.
- `Lei3.finrank_center`, `Lei3.idealA`, `Lei3.idealAEquivCyclic`,
  `Lei3.subalgB`, `Lei3.not_isLeftIdeal_subalgB`,
  `Lei3.isCompl_idealA_subalgB`, `Lei3.isAutInvariant_leftCenter`, `Lei3.isAutInvariant_derived`,
  `Lei3.isAutInvariant_center`, `Lei3.nonempty_leibnizEquiv_of_hasNilpotencyClass_two_center_one`,
  `Lei3.finrank_hasNilpotencyClass_center_annihilator`: invariants, decomposition, automorphism
  invariance, isomorphism classification, and joint satisfiability check for `Lei3 F`.

## Source correspondence

- `main.tex`, lines 96–101 (`arXiv:2305.00592v1`):
  `Lei1.nonempty_leibnizEquiv_of_hasNilpotencyClass_three`.
- `main.tex`, lines 103–108 (`arXiv:2305.00592v1`):
  `Lei2.nonempty_leibnizEquiv_of_hasNilpotencyClass_two_center_two`.
- `main.tex`, lines 112–119 (`arXiv:2305.00592v1`):
  `Lei3.finrank_center`, `Lei3.idealA`, `Lei3.subalgB`, `Lei3.idealAEquivCyclic`,
  `Lei3.isCompl_idealA_subalgB`, `Lei3.nonempty_leibnizEquiv_of_hasNilpotencyClass_two_center_one`,
  `Lei3.finrank_hasNilpotencyClass_center_annihilator`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_00592

universe u v

section ClassificationHelpers

private theorem lie_left_leibniz_eq {L : Type v} [LeftLeibnizRing L] (x y z : L) :
    ⁅⁅x, y⁆, z⁆ = ⁅x, ⁅y, z⁆⁆ - ⁅y, ⁅x, z⁆⁆ :=
  eq_sub_of_add_eq (LeftLeibnizRing.leibniz_lie x y z).symm

private theorem derived_bracket_le_lowerCentralSeries_two {R : Type u} {L : Type v} [CommRing R]
    [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] :
    LeftLeibnizAlgebra.bracketSubmodule R L (LeftLeibnizAlgebra.bracketSubmodule R L ⊤ ⊤) ⊤ ≤
      LeftLeibnizAlgebra.lowerCentralSeries R L 2 := by
  rw [LeftLeibnizAlgebra.bracketSubmodule_le_iff]; intro u hu z _
  have hsub : LeftLeibnizAlgebra.bracketSubmodule R L ⊤ ⊤ ≤
      Submodule.comap ((LeftLeibnizAlgebra.bracketBil R L).flip z)
        (LeftLeibnizAlgebra.lowerCentralSeries R L 2) := by
    rw [LeftLeibnizAlgebra.bracketSubmodule_le_iff]; intro x _ y _
    rw [Submodule.mem_comap, LinearMap.flip_apply, LeftLeibnizAlgebra.bracketBil_apply,
      lie_left_leibniz_eq, LeftLeibnizAlgebra.lowerCentralSeries_two,
      LeftLeibnizAlgebra.derivedIdeal_toSubmodule]
    exact Submodule.sub_mem _
      (LeftLeibnizAlgebra.lie_mem_bracketSubmodule (R := R) (L := L)
        Submodule.mem_top (Submodule.mem_top : ⁅y, z⁆ ∈ (⊤ : Submodule R L)))
      (LeftLeibnizAlgebra.lie_mem_bracketSubmodule (R := R) (L := L)
        Submodule.mem_top (Submodule.mem_top : ⁅x, z⁆ ∈ (⊤ : Submodule R L)))
  exact hsub hu

private theorem lowerCentralSeries_two_eq_derived_bracket {R : Type u} {L : Type v} [CommRing R]
    [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] :
    LeftLeibnizAlgebra.lowerCentralSeries R L 3 =
      LeftLeibnizAlgebra.bracketSubmodule R L ⊤ (LeftLeibnizAlgebra.bracketSubmodule R L ⊤ ⊤) := by
  have h3 : (3 : Ordinal.{v}) = 2 + 1 := by norm_num
  have h12 : (1 : Ordinal.{v}) ≤ 2 := by norm_num
  rw [h3, LeftLeibnizAlgebra.lowerCentralSeries_add_one h12,
    LeftLeibnizAlgebra.lowerCentralSeries_two, LeftLeibnizAlgebra.derivedIdeal_toSubmodule]

private theorem lie_mem_center_of_lowerCentralSeries_three_eq_bot {R : Type u} {L : Type v}
    [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]
    (hbot : LeftLeibnizAlgebra.lowerCentralSeries R L 3 = ⊥) (x y : L) :
    ⁅x, y⁆ ∈ LeftLeibnizAlgebra.center R L := by
  rw [LeftLeibnizAlgebra.mem_center_iff]
  have hxy : ⁅x, y⁆ ∈ LeftLeibnizAlgebra.bracketSubmodule R L ⊤ ⊤ :=
    LeftLeibnizAlgebra.lie_mem_bracketSubmodule Submodule.mem_top Submodule.mem_top
  refine ⟨fun z ↦ ?_, fun z ↦ ?_⟩
  · have hmem : ⁅⁅x, y⁆, z⁆ ∈ LeftLeibnizAlgebra.bracketSubmodule R L
        (LeftLeibnizAlgebra.bracketSubmodule R L ⊤ ⊤) ⊤ :=
      LeftLeibnizAlgebra.lie_mem_bracketSubmodule hxy Submodule.mem_top
    have hsub : LeftLeibnizAlgebra.bracketSubmodule R L
        (LeftLeibnizAlgebra.bracketSubmodule R L ⊤ ⊤) ⊤ ≤
        LeftLeibnizAlgebra.bracketSubmodule R L ⊤
          (LeftLeibnizAlgebra.bracketSubmodule R L ⊤ ⊤) := by
      rw [LeftLeibnizAlgebra.bracketSubmodule_le_iff]; intro u hu w _
      have hcomm : LeftLeibnizAlgebra.bracketSubmodule R L ⊤ ⊤ ≤
          Submodule.comap ((LeftLeibnizAlgebra.bracketBil R L).flip w)
            (LeftLeibnizAlgebra.bracketSubmodule R L ⊤
              (LeftLeibnizAlgebra.bracketSubmodule R L ⊤ ⊤)) := by
        rw [LeftLeibnizAlgebra.bracketSubmodule_le_iff]; intro a _ b _
        rw [Submodule.mem_comap, LinearMap.flip_apply, LeftLeibnizAlgebra.bracketBil_apply,
          lie_left_leibniz_eq]
        exact Submodule.sub_mem _
          (LeftLeibnizAlgebra.lie_mem_bracketSubmodule (R := R) (L := L)
            Submodule.mem_top (LeftLeibnizAlgebra.lie_mem_bracketSubmodule
              Submodule.mem_top Submodule.mem_top))
          (LeftLeibnizAlgebra.lie_mem_bracketSubmodule (R := R) (L := L)
            Submodule.mem_top (LeftLeibnizAlgebra.lie_mem_bracketSubmodule
              Submodule.mem_top Submodule.mem_top))
      exact hcomm hu
    have h3 : LeftLeibnizAlgebra.bracketSubmodule R L ⊤
        (LeftLeibnizAlgebra.bracketSubmodule R L ⊤ ⊤) = ⊥ := by
      rwa [← lowerCentralSeries_two_eq_derived_bracket]
    exact (Submodule.mem_bot R).mp (h3 ▸ hsub hmem)
  · have h2 : ⁅z, ⁅x, y⁆⁆ ∈ (⊥ : Submodule R L) := by
      rw [← hbot, lowerCentralSeries_two_eq_derived_bracket]
      exact LeftLeibnizAlgebra.lie_mem_bracketSubmodule Submodule.mem_top hxy
    exact (Submodule.mem_bot R).mp h2

private theorem mem_span_singleton_sup_iff {F : Type u} [Field F] {L : Type v} [AddCommGroup L]
    [Module F L] {v : L} {U : Submodule F L} {x : L} :
    x ∈ (F ∙ v) ⊔ U ↔ ∃ (r : F) (u : L), u ∈ U ∧ r • v + u = x := by
  rw [Submodule.mem_sup]
  refine ⟨fun ⟨y, hy, u, hu, h⟩ ↦ ?_, fun ⟨r, u, hu, h⟩ ↦
    ⟨r • v, Submodule.smul_mem _ r (Submodule.mem_span_singleton_self v), u, hu, h⟩⟩
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
  exact ⟨r, u, hu, h⟩

private theorem sup_eq_top_of_finrank_two {F : Type u} [Field F] {L : Type v} [AddCommGroup L]
    [Module F L] [Module.Finite F L] (hdim : Module.finrank F L = 3) {U : Submodule F L}
    (hU : Module.finrank F U = 2) {e : L} (he : e ∉ U) : (F ∙ e) ⊔ U = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  have hlt : U < (F ∙ e) ⊔ U := lt_of_le_of_ne le_sup_right fun h ↦
    he (h ▸ Submodule.mem_sup_left (Submodule.mem_span_singleton_self e))
  have hgt := Submodule.finrank_lt_finrank_of_lt hlt
  have hle := Submodule.finrank_le ((F ∙ e) ⊔ U)
  omega

private theorem notMem_span_sup_of_notMem {F : Type u} [Field F] {L : Type v} [AddCommGroup L]
    [Module F L] {e₁ w e₃ : L} (he₁ : e₁ ∉ F ∙ e₃) (hw : w ∉ (F ∙ e₁) ⊔ (F ∙ e₃)) :
    e₁ ∉ (F ∙ w) ⊔ (F ∙ e₃) := by
  intro h; obtain ⟨r, u, hu, heq⟩ := mem_span_singleton_sup_iff.mp h
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hu
  by_cases hr : r = 0
  · rw [hr, zero_smul, zero_add] at heq
    exact he₁ (heq ▸ Submodule.smul_mem _ s (Submodule.mem_span_singleton_self e₃))
  · apply hw; have hw_eq : w = r⁻¹ • e₁ - (r⁻¹ * s) • e₃ := by
      have h' := congrArg (r⁻¹ • ·) (eq_sub_of_add_eq heq)
      simpa [smul_sub, smul_smul, inv_mul_cancel₀ hr] using h'
    rw [hw_eq]; exact Submodule.sub_mem _
      (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e₁)))
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e₃)))

private noncomputable def basisFin3OfFlag {F : Type u} [Field F] {L : Type v} [AddCommGroup L]
    [Module F L] (hdim : Module.finrank F L = 3) {e₁ e₂ e₃ : L}
    (he₁ : e₁ ∉ (F ∙ e₂) ⊔ (F ∙ e₃)) (he₂ : e₂ ∉ F ∙ e₃) (he₃ : e₃ ≠ 0) :
    Module.Basis (Fin 3) F L := by
  have hli : LinearIndependent F ![e₁, e₂, e₃] := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hsum : g 0 • e₁ + (g 1 • e₂ + g 2 • e₃) = 0 := by
      simpa [Fin.sum_univ_three, add_assoc] using hg
    have hg0 : g 0 = 0 := by
      by_contra h0; apply he₁
      have h1 : g 0 • e₁ = -(g 1 • e₂) + -(g 2 • e₃) :=
        (eq_neg_of_add_eq_zero_left hsum).trans (by abel)
      have heq := congrArg ((g 0)⁻¹ • ·) h1
      rw [smul_smul, inv_mul_cancel₀ h0, one_smul, smul_add, smul_neg, smul_neg, smul_smul,
        smul_smul] at heq
      rw [heq]; exact Submodule.add_mem_sup
        (Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e₂)))
        (Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e₃)))
    rw [hg0, zero_smul, zero_add] at hsum
    have hg1 : g 1 = 0 := by
      by_contra h1; apply he₂
      have heq := congrArg ((g 1)⁻¹ • ·) (eq_neg_of_add_eq_zero_left hsum)
      rw [smul_smul, inv_mul_cancel₀ h1, one_smul, smul_neg, smul_smul] at heq
      rw [heq]; exact Submodule.neg_mem _
        (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e₃))
    rw [hg1, zero_smul, zero_add] at hsum
    have hg2 : g 2 = 0 := (smul_eq_zero.mp hsum).resolve_right he₃
    intro i; fin_cases i <;> assumption
  exact basisOfLinearIndependentOfCardEqFinrank hli (by rw [Fintype.card_fin, hdim])

private noncomputable def leibnizEquivOfBasis {F : Type u} [Field F] {L : Type v} {M : Type u}
    [LeftLeibnizRing L] [LeftLeibnizAlgebra F L] [LeftLeibnizRing M] [LeftLeibnizAlgebra F M]
    (b : Module.Basis (Fin 3) F L) (b' : Module.Basis (Fin 3) F M)
    (hlie : ∀ i j : Fin 3, (b.equiv b' (Equiv.refl (Fin 3))) ⁅b i, b j⁆ = ⁅b' i, b' j⁆) :
    LeibnizEquiv F L M :=
  LeibnizEquiv.mkOfBasis b (b.equiv b' (Equiv.refl (Fin 3))) fun i j ↦ by simpa using hlie i j

end ClassificationHelpers

namespace Lei1

/-- Every `3`-dimensional left Leibniz `F`-algebra of nilpotency class `3` is isomorphic to
`Lei1 F`. -/
theorem nonempty_leibnizEquiv_of_hasNilpotencyClass_three (F : Type u) [Field F] (L : Type v)
    [LeftLeibnizRing L] [LeftLeibnizAlgebra F L] (hdim : Module.finrank F L = 3)
    (hnil : HasNilpotencyClass F L 3) :
    Nonempty (LeibnizEquiv F L (Lei1 F)) := by
  have _ : Module.Finite F L := FiniteDimensional.of_finrank_pos (by omega)
  obtain ⟨hg4, hg3_ne⟩ := hnil
  have h4 : ((3 + 1 : ℕ) : Ordinal.{v}) = (3 : Ordinal.{v}) + 1 := rfl
  have h13 : (1 : Ordinal.{v}) ≤ 3 := by norm_num
  rw [h4, LeftLeibnizAlgebra.lowerCentralSeries_add_one h13] at hg4
  have h3cast : ((3 : ℕ) : Ordinal.{v}) = 3 := rfl
  rw [h3cast] at hg3_ne
  let γ₂ := LeftLeibnizAlgebra.bracketSubmodule F L ⊤ ⊤
  let γ₃ := LeftLeibnizAlgebra.lowerCentralSeries F L 3
  have hγ₂_eq : LeftLeibnizAlgebra.lowerCentralSeries F L 2 = γ₂ := by
    rw [LeftLeibnizAlgebra.lowerCentralSeries_two, LeftLeibnizAlgebra.derivedIdeal_toSubmodule]
  have hγ₃_def : γ₃ = LeftLeibnizAlgebra.bracketSubmodule F L ⊤ γ₂ :=
    lowerCentralSeries_two_eq_derived_bracket
  have hγ₃_le_γ₂ : γ₃ ≤ γ₂ := by
    rw [← hγ₂_eq]
    have h23 : (2 : Ordinal.{v}) ≤ 3 := by exact_mod_cast (by omega : 2 ≤ 3)
    exact LeftLeibnizAlgebra.lowerDCentralSeries_antitone L
      (LeftLeibnizAlgebra.adSubalgebra F L) h23
  have h_lie_γ₃_right : ∀ (x : L), ∀ w ∈ γ₃, ⁅x, w⁆ = 0 := fun x w hw ↦
    (Submodule.mem_bot F).mp (hg4 ▸
      LeftLeibnizAlgebra.lie_mem_bracketSubmodule Submodule.mem_top hw)
  have h_γ₂_ab : ∀ u ∈ γ₂, ∀ v ∈ γ₂, ⁅u, v⁆ = 0 := fun u hu v hv ↦ by
    have hsub : γ₂ ≤ Submodule.comap ((LeftLeibnizAlgebra.bracketBil F L).flip v) ⊥ := by
      rw [LeftLeibnizAlgebra.bracketSubmodule_le_iff]; intro a _ b _
      rw [Submodule.mem_comap, LinearMap.flip_apply, LeftLeibnizAlgebra.bracketBil_apply,
        lie_left_leibniz_eq, Submodule.mem_bot,
        h_lie_γ₃_right a ⁅b, v⁆
          (hγ₃_def ▸ LeftLeibnizAlgebra.lie_mem_bracketSubmodule Submodule.mem_top hv),
        h_lie_γ₃_right b ⁅a, v⁆
          (hγ₃_def ▸ LeftLeibnizAlgebra.lie_mem_bracketSubmodule Submodule.mem_top hv),
        sub_self]
    exact (Submodule.mem_bot F).mp (hsub hu)
  have h_lie_γ₃_left : ∀ w ∈ γ₃, ∀ z : L, ⁅w, z⁆ = 0 := fun w hw z ↦ by
    have hsub : γ₃ ≤ Submodule.comap ((LeftLeibnizAlgebra.bracketBil F L).flip z) ⊥ := by
      rw [hγ₃_def, LeftLeibnizAlgebra.bracketSubmodule_le_iff]; intro a _ u hu
      have huz : ⁅u, z⁆ ∈ γ₃ := by
        have hmem : ⁅u, z⁆ ∈ LeftLeibnizAlgebra.bracketSubmodule F L γ₂ ⊤ :=
          LeftLeibnizAlgebra.lie_mem_bracketSubmodule hu Submodule.mem_top
        have hsub2 : LeftLeibnizAlgebra.bracketSubmodule F L γ₂ ⊤ ≤ γ₃ := by
          rw [hγ₃_def, LeftLeibnizAlgebra.bracketSubmodule_le_iff]; intro p hp q _
          have hc : γ₂ ≤ Submodule.comap ((LeftLeibnizAlgebra.bracketBil F L).flip q) γ₃ := by
            rw [LeftLeibnizAlgebra.bracketSubmodule_le_iff]; intro c _ d _
            rw [Submodule.mem_comap, LinearMap.flip_apply, LeftLeibnizAlgebra.bracketBil_apply,
              lie_left_leibniz_eq, hγ₃_def]
            exact Submodule.sub_mem _
              (LeftLeibnizAlgebra.lie_mem_bracketSubmodule (R := F) (L := L)
                Submodule.mem_top (LeftLeibnizAlgebra.lie_mem_bracketSubmodule
                  Submodule.mem_top Submodule.mem_top))
              (LeftLeibnizAlgebra.lie_mem_bracketSubmodule (R := F) (L := L)
                Submodule.mem_top (LeftLeibnizAlgebra.lie_mem_bracketSubmodule
                  Submodule.mem_top Submodule.mem_top))
          exact hγ₃_def ▸ Submodule.mem_comap.mp (hc hp)
        exact hsub2 hmem
      rw [Submodule.mem_comap, LinearMap.flip_apply, LeftLeibnizAlgebra.bracketBil_apply,
        lie_left_leibniz_eq, Submodule.mem_bot, h_lie_γ₃_right a ⁅u, z⁆ huz,
        h_γ₂_ab u hu ⁅a, z⁆
          (LeftLeibnizAlgebra.lie_mem_bracketSubmodule Submodule.mem_top Submodule.mem_top),
        sub_self]
    exact (Submodule.mem_bot F).mp (hsub hw)
  have hγ₃_lt_γ₂ : γ₃ < γ₂ := lt_of_le_of_ne hγ₃_le_γ₂ fun heq ↦ hg3_ne <| by
    have h4' : LeftLeibnizAlgebra.bracketSubmodule F L ⊤ γ₃ = ⊥ := hg4
    rwa [heq, ← hγ₃_def] at h4'
  have hγ₂_lt_top : γ₂ < ⊤ := lt_of_le_of_ne le_top fun heq ↦ hγ₃_lt_γ₂.ne <| by
    rw [hγ₃_def, heq]
    exact heq
  have hd3_pos : 0 < Module.finrank F γ₃ := by
    simpa using Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr hg3_ne)
  have hd3_lt_d2 := Submodule.finrank_lt_finrank_of_lt hγ₃_lt_γ₂
  have hd2_lt_3 : Module.finrank F γ₂ < 3 := by
    simpa [hdim] using Submodule.finrank_lt_finrank_of_lt hγ₂_lt_top
  obtain ⟨e₁, -, he₁_not_γ₂⟩ := IsConcreteLE.exists_of_lt hγ₂_lt_top
  have htop_eq : (F ∙ e₁) ⊔ γ₂ = ⊤ := sup_eq_top_of_finrank_two hdim (by omega) he₁_not_γ₂
  let e₂ : L := ⁅e₁, e₁⁆
  let e₃ : L := ⁅e₁, e₂⁆
  have he₂_mem_γ₂ : e₂ ∈ γ₂ :=
    LeftLeibnizAlgebra.lie_mem_bracketSubmodule Submodule.mem_top Submodule.mem_top
  have he₃_mem_γ₃ : e₃ ∈ γ₃ :=
    hγ₃_def ▸ LeftLeibnizAlgebra.lie_mem_bracketSubmodule Submodule.mem_top he₂_mem_γ₂
  have hγ₂_le : γ₂ ≤ (F ∙ e₂) ⊔ γ₃ := by
    rw [LeftLeibnizAlgebra.bracketSubmodule_le_iff]; intro x _ y _
    obtain ⟨r₁, u₁, hu₁, rfl⟩ :=
      mem_span_singleton_sup_iff.mp (htop_eq ▸ Submodule.mem_top : x ∈ (F ∙ e₁) ⊔ γ₂)
    obtain ⟨r₂, u₂, hu₂, rfl⟩ :=
      mem_span_singleton_sup_iff.mp (htop_eq ▸ Submodule.mem_top : y ∈ (F ∙ e₁) ⊔ γ₂)
    have hexp : ⁅r₁ • e₁ + u₁, r₂ • e₁ + u₂⁆ =
        (r₁ * r₂) • e₂ + r₁ • ⁅e₁, u₂⁆ + r₂ • ⁅u₁, e₁⁆ := by
      simp only [LeftLeibnizRing.add_lie, LeftLeibnizRing.lie_add, LeftLeibnizAlgebra.smul_lie,
        LeftLeibnizAlgebra.lie_smul, h_γ₂_ab u₁ hu₁ u₂ hu₂, smul_add, smul_smul, e₂]
      rw [mul_comm r₂ r₁]; abel
    rw [hexp]; refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e₂))
    · exact Submodule.mem_sup_right (Submodule.smul_mem _ _
        (hγ₃_def ▸ LeftLeibnizAlgebra.lie_mem_bracketSubmodule Submodule.mem_top hu₂))
    · have hu₁e₁ : ⁅u₁, e₁⁆ ∈ γ₃ := by
        have hc : γ₂ ≤ Submodule.comap ((LeftLeibnizAlgebra.bracketBil F L).flip e₁) γ₃ := by
          rw [LeftLeibnizAlgebra.bracketSubmodule_le_iff]; intro c _ d _
          rw [Submodule.mem_comap, LinearMap.flip_apply, LeftLeibnizAlgebra.bracketBil_apply,
            lie_left_leibniz_eq, hγ₃_def]
          exact Submodule.sub_mem _
            (LeftLeibnizAlgebra.lie_mem_bracketSubmodule (R := F) (L := L)
              Submodule.mem_top (LeftLeibnizAlgebra.lie_mem_bracketSubmodule
                Submodule.mem_top Submodule.mem_top))
            (LeftLeibnizAlgebra.lie_mem_bracketSubmodule (R := F) (L := L)
              Submodule.mem_top (LeftLeibnizAlgebra.lie_mem_bracketSubmodule
                Submodule.mem_top Submodule.mem_top))
        exact hγ₃_def ▸ Submodule.mem_comap.mp (hc hu₁)
      exact Submodule.mem_sup_right (Submodule.smul_mem _ _ hu₁e₁)
  have he₂_not_γ₃ : e₂ ∉ γ₃ := fun h ↦ hγ₃_lt_γ₂.ne
    (le_antisymm hγ₃_le_γ₂ (hγ₂_le.trans (sup_le ((Submodule.span_singleton_le_iff_mem e₂ γ₃).mpr h)
      le_rfl)))
  have hγ₃_le : γ₃ ≤ F ∙ e₃ := by
    rw [hγ₃_def, LeftLeibnizAlgebra.bracketSubmodule_le_iff]; intro x _ u hu
    obtain ⟨r, u₁, hu₁, rfl⟩ :=
      mem_span_singleton_sup_iff.mp (htop_eq ▸ Submodule.mem_top : x ∈ (F ∙ e₁) ⊔ γ₂)
    obtain ⟨s, w, hw, rfl⟩ := mem_span_singleton_sup_iff.mp (hγ₂_le hu)
    have huw : s • e₂ + w ∈ γ₂ := Submodule.add_mem _ (Submodule.smul_mem _ _ he₂_mem_γ₂)
      (hγ₃_le_γ₂ hw)
    rw [LeftLeibnizRing.add_lie, h_γ₂_ab u₁ hu₁ _ huw, add_zero, LeftLeibnizAlgebra.smul_lie,
      LeftLeibnizRing.lie_add, h_lie_γ₃_right e₁ w hw, add_zero, LeftLeibnizAlgebra.lie_smul,
      smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e₃)
  have he₃_ne : e₃ ≠ 0 := fun h0 ↦ hg3_ne (eq_bot_iff.mpr (hγ₃_le.trans (by simp [h0])))
  have he₃_mem_γ₂ : e₃ ∈ γ₂ := hγ₃_le_γ₂ he₃_mem_γ₃
  let b := basisFin3OfFlag hdim
    (fun h ↦ he₁_not_γ₂ ((sup_le ((Submodule.span_singleton_le_iff_mem e₂ γ₂).mpr he₂_mem_γ₂)
      ((Submodule.span_singleton_le_iff_mem e₃ γ₂).mpr he₃_mem_γ₂)) h))
    (fun h ↦ he₂_not_γ₃ ((Submodule.span_singleton_le_iff_mem e₃ γ₃).mpr he₃_mem_γ₃ h)) he₃_ne
  have hb0 : b 0 = e₁ := by simp [b, basisFin3OfFlag]
  have hb1 : b 1 = e₂ := by simp [b, basisFin3OfFlag]
  have hb2 : b 2 = e₃ := by simp [b, basisFin3OfFlag]
  have hφ1 : (b.equiv (Lei1.basis F) (Equiv.refl (Fin 3))) e₂ = a₂ := by rw [← hb1]; simp
  have hφ2 : (b.equiv (Lei1.basis F) (Equiv.refl (Fin 3))) e₃ = a₃ := by rw [← hb2]; simp
  have he₂_left : ∀ z : L, ⁅e₂, z⁆ = 0 := fun z ↦ LeftLeibnizRing.lie_self_lie e₁ z
  refine ⟨leibnizEquivOfBasis b (Lei1.basis F) fun i j ↦ ?_⟩
  fin_cases i <;> fin_cases j <;>
    simp [hb0, hb1, hb2, show ⁅e₁, e₁⁆ = e₂ from rfl, show ⁅e₁, e₂⁆ = e₃ from rfl, hφ1, hφ2,
      he₂_left, h_lie_γ₃_right _ _ he₃_mem_γ₃, h_lie_γ₃_left _ he₃_mem_γ₃]

end Lei1

namespace Lei2

/-- Every `3`-dimensional left Leibniz `F`-algebra of nilpotency class `2` whose two-sided center
has dimension `2` is non-Lie and isomorphic to `Lei2 F`. -/
theorem nonempty_leibnizEquiv_of_hasNilpotencyClass_two_center_two (F : Type u) [Field F]
    (L : Type v) [LeftLeibnizRing L] [LeftLeibnizAlgebra F L] (hdim : Module.finrank F L = 3)
    (hnil : HasNilpotencyClass F L 2)
    (hcenter : Module.finrank F (LeftLeibnizAlgebra.center F L) = 2) :
    (∃ x : L, ⁅x, x⁆ ≠ 0) ∧ Nonempty (LeibnizEquiv F L (Lei2 F)) := by
  have _ : Module.Finite F L := FiniteDimensional.of_finrank_pos (by omega)
  obtain ⟨hg3, hg2_ne⟩ := hnil
  have h3cast : ((2 + 1 : ℕ) : Ordinal.{v}) = 3 := rfl
  have h2cast : ((2 : ℕ) : Ordinal.{v}) = 2 := rfl
  rw [h3cast] at hg3
  rw [h2cast, LeftLeibnizAlgebra.lowerCentralSeries_two,
    LeftLeibnizAlgebra.derivedIdeal_toSubmodule] at hg2_ne
  let Z := (LeftLeibnizAlgebra.center F L).toSubmodule
  have hZ_lt_top : Z < ⊤ := lt_of_le_of_ne le_top fun htop ↦ by
    have h : Module.finrank F Z = 2 := hcenter; rw [htop, finrank_top, hdim] at h; omega
  obtain ⟨e₁, -, he₁_not_Z⟩ := IsConcreteLE.exists_of_lt hZ_lt_top
  have htop_eq : (F ∙ e₁) ⊔ Z = ⊤ := sup_eq_top_of_finrank_two hdim hcenter he₁_not_Z
  let e₃ : L := ⁅e₁, e₁⁆
  have he₃_ne : e₃ ≠ 0 := fun h0 ↦ hg2_ne <| by
    change ⁅e₁, e₁⁆ = 0 at h0
    rw [eq_bot_iff, LeftLeibnizAlgebra.bracketSubmodule_le_iff]; intro x _ y _
    obtain ⟨r₁, z₁, hz₁, rfl⟩ :=
      mem_span_singleton_sup_iff.mp (htop_eq ▸ Submodule.mem_top : x ∈ (F ∙ e₁) ⊔ Z)
    obtain ⟨r₂, z₂, hz₂, rfl⟩ :=
      mem_span_singleton_sup_iff.mp (htop_eq ▸ Submodule.mem_top : y ∈ (F ∙ e₁) ⊔ Z)
    rw [Submodule.mem_bot, LeftLeibnizRing.add_lie,
      (LeftLeibnizAlgebra.mem_center_iff.mp hz₁).1 _,
      add_zero, LeftLeibnizRing.lie_add, (LeftLeibnizAlgebra.mem_center_iff.mp hz₂).2 _, add_zero,
      LeftLeibnizAlgebra.smul_lie, LeftLeibnizAlgebra.lie_smul, h0, smul_zero, smul_zero]
  have he₃_mem_Z : e₃ ∈ Z := lie_mem_center_of_lowerCentralSeries_three_eq_bot hg3 e₁ e₁
  have hspan_lt_Z : F ∙ e₃ < Z := lt_of_le_of_ne
    ((Submodule.span_singleton_le_iff_mem e₃ Z).mpr he₃_mem_Z) fun heq ↦ by
      have h1 : Module.finrank F (F ∙ e₃) = 1 := finrank_span_singleton he₃_ne
      change F ∙ e₃ = (LeftLeibnizAlgebra.center F L).toSubmodule at heq
      change Module.finrank F (LeftLeibnizAlgebra.center F L).toSubmodule = 2 at hcenter
      rw [heq, hcenter] at h1; omega
  obtain ⟨e₂, he₂_mem_Z, he₂_not_span⟩ := IsConcreteLE.exists_of_lt hspan_lt_Z
  let b := basisFin3OfFlag hdim
    (fun h ↦ he₁_not_Z ((sup_le ((Submodule.span_singleton_le_iff_mem e₂ Z).mpr he₂_mem_Z)
      ((Submodule.span_singleton_le_iff_mem e₃ Z).mpr he₃_mem_Z)) h)) he₂_not_span he₃_ne
  have hb0 : b 0 = e₁ := by simp [b, basisFin3OfFlag]
  have hb1 : b 1 = e₂ := by simp [b, basisFin3OfFlag]
  have hb2 : b 2 = e₃ := by simp [b, basisFin3OfFlag]
  have hφ2 : (b.equiv (Lei2.basis F) (Equiv.refl (Fin 3))) e₃ = a₃ := by rw [← hb2]; simp
  have hz₂ := LeftLeibnizAlgebra.mem_center_iff.mp he₂_mem_Z
  have hz₃ := LeftLeibnizAlgebra.mem_center_iff.mp he₃_mem_Z
  refine ⟨⟨e₁, he₃_ne⟩, ⟨leibnizEquivOfBasis b (Lei2.basis F) fun i j ↦ ?_⟩⟩
  fin_cases i <;> fin_cases j <;>
    simp [hb0, hb1, hb2, show ⁅e₁, e₁⁆ = e₃ from rfl, hφ2, hz₂.1 _, hz₂.2 _, hz₃.1 _, hz₃.2 _]

end Lei2

namespace Lei3

/-- Over any field `F`, the two-sided center of `Lei3 F` has dimension `1`. -/
theorem finrank_center (F : Type u) [Field F] :
    Module.finrank F (LeftLeibnizAlgebra.center F (Lei3 F)) = 1 := by
  have ha3 : (a₃ : Lei3 F) ≠ 0 := fun h ↦ by have hc := congrArg Lei3.c₃ h; simp at hc
  change Module.finrank F (LeftLeibnizAlgebra.center F (Lei3 F)).toSubmodule = 1
  rw [center_eq, finrank_span_singleton ha3]

/-- Two-dimensional cyclic two-sided ideal `A = F a₁ ⊔ F a₃` of `Lei3 F`. -/
def idealA (F : Type u) [Field F] : LeftLeibnizIdeal F (Lei3 F) where
  toSubmodule := (F ∙ (a₁ : Lei3 F)) ⊔ (F ∙ (a₃ : Lei3 F))
  lie_mem_left' {x y} _ := by
    change ⁅x, y⁆ ∈ (F ∙ (a₁ : Lei3 F)) ⊔ (F ∙ (a₃ : Lei3 F))
    rw [lie_eq_smul_a₃]
    exact Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self a₃))
  lie_mem_right' {x y} _ := by
    change ⁅x, y⁆ ∈ (F ∙ (a₁ : Lei3 F)) ⊔ (F ∙ (a₃ : Lei3 F))
    rw [lie_eq_smul_a₃]
    exact Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self a₃))

theorem idealA_toSubmodule (F : Type u) [Field F] :
    (idealA F).toSubmodule = (F ∙ (a₁ : Lei3 F)) ⊔ (F ∙ (a₃ : Lei3 F)) := rfl

@[simp, grind =] theorem mem_idealA_iff {F : Type u} [Field F] {z : Lei3 F} :
    z ∈ idealA F ↔ z.c₂ = 0 := by
  change z ∈ (F ∙ (a₁ : Lei3 F)) ⊔ (F ∙ (a₃ : Lei3 F)) ↔ z.c₂ = 0
  refine ⟨fun hz ↦ ?_, fun h2 ↦ ?_⟩
  · obtain ⟨r, v, hv, rfl⟩ := mem_span_singleton_sup_iff.mp hz
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hv; simp
  · rw [show z = z.c₁ • a₁ + z.c₃ • a₃ by ext <;> simp [h2]]
    exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self a₁))
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self a₃))

/-- Explicit isomorphism of left Leibniz `F`-algebras between `Lei3.idealA F` and
`CyclicLeibniz F`. -/
def idealAEquivCyclic (F : Type u) [Field F] :
    LeibnizEquiv F (idealA F).toLeftLeibnizSubalgebra (CyclicLeibniz F) where
  toFun x := CyclicLeibniz.mk x.1.c₁ x.1.c₃
  invFun p := ⟨p.1 • a₁ + p.2 • a₃, by simp⟩
  left_inv x := Subtype.ext <| by have hx2 := mem_idealA_iff.mp x.2; ext <;> simp [hx2]
  right_inv _ := Prod.ext (by simp) (by simp)
  map_add' _ _ := Prod.ext rfl rfl
  map_smul' _ _ := Prod.ext rfl rfl
  map_lie' x y := Prod.ext rfl <| by
    have hy2 : y.1.c₂ = 0 := mem_idealA_iff.mp y.2
    change x.1.c₁ * (y.1.c₁ + y.1.c₂) = x.1.c₁ * y.1.c₁; rw [hy2, add_zero]

@[simp, grind =] theorem idealAEquivCyclic_apply (F : Type u) [Field F]
    (x : (idealA F).toLeftLeibnizSubalgebra) :
    idealAEquivCyclic F x = CyclicLeibniz.mk x.1.c₁ x.1.c₃ := rfl

/-- One-dimensional subalgebra `B = F ∙ a₂` of `Lei3 F`. -/
def subalgB (F : Type u) [Field F] : LeftLeibnizSubalgebra F (Lei3 F) where
  toSubmodule := F ∙ (a₂ : Lei3 F)
  lie_mem' {x y} hx _ := by
    change x ∈ F ∙ (a₂ : Lei3 F) at hx
    change ⁅x, y⁆ ∈ F ∙ (a₂ : Lei3 F)
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
    have h0 : ⁅r • (a₂ : Lei3 F), y⁆ = 0 := by ext <;> simp
    rw [h0]; exact Submodule.zero_mem _

theorem subalgB_toSubmodule (F : Type u) [Field F] :
    (subalgB F).toSubmodule = F ∙ (a₂ : Lei3 F) := rfl

/-- Over every field `F`, `subalgB F = F ∙ a₂` is not a two-sided ideal of `Lei3 F`. -/
theorem not_isLeftIdeal_subalgB (F : Type u) [Field F] :
    ⁅(a₁ : Lei3 F), a₂⁆ ∉ subalgB F := by
  rw [lie_a₁_a₂]
  change (a₃ : Lei3 F) ∉ F ∙ (a₂ : Lei3 F)
  intro h; obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp h
  have hc := congrArg Lei3.c₃ hr; simp at hc

/-- `Lei3 F` decomposes as the internal direct sum of the ideal `idealA F` and subalgebra
`subalgB F`. -/
theorem isCompl_idealA_subalgB (F : Type u) [Field F] :
    IsCompl (idealA F).toSubmodule (subalgB F).toSubmodule := by
  refine ⟨disjoint_iff_inf_le.mpr fun x ⟨hxA, hxB⟩ ↦ ?_, codisjoint_iff_le_sup.mpr fun x _ ↦ ?_⟩
  · obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hxB
    rw [Submodule.mem_bot]; ext <;> simp [mem_idealA_iff.mp hxA]
  · rw [show x = (x.c₁ • a₁ + x.c₃ • a₃) + x.c₂ • a₂ by ext <;> simp]
    exact Submodule.add_mem_sup (by simp)
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self a₂))

/-- `leftCenter F (Lei3 F)` is automorphism-invariant in `Lei3 F`. -/
theorem isAutInvariant_leftCenter (F : Type u) [Field F] :
    IsAutInvariant F (Lei3 F) (LeftLeibnizAlgebra.leftCenter F (Lei3 F)).toSubmodule :=
  LeftLeibnizAlgebra.map_leftCenter_toSubmodule

/-- `bracketSubmodule F (Lei3 F) ⊤ ⊤` is automorphism-invariant in `Lei3 F`. -/
theorem isAutInvariant_derived (F : Type u) [Field F] :
    IsAutInvariant F (Lei3 F) (LeftLeibnizAlgebra.bracketSubmodule F (Lei3 F) ⊤ ⊤) := fun f ↦ by
  rw [← LeftLeibnizAlgebra.derivedIdeal_toSubmodule]
  exact LeftLeibnizAlgebra.map_derivedIdeal_toSubmodule f

/-- `center F (Lei3 F)` is automorphism-invariant in `Lei3 F`. -/
theorem isAutInvariant_center (F : Type u) [Field F] :
    IsAutInvariant F (Lei3 F) (LeftLeibnizAlgebra.center F (Lei3 F)).toSubmodule :=
  LeftLeibnizAlgebra.map_center_toSubmodule

/-- Over any field `F`, `Lei3 F` has nilpotency class `2`. -/
theorem hasNilpotencyClass_two (F : Type u) [Field F] :
    HasNilpotencyClass F (Lei3 F) 2 := by
  rw [hasNilpotencyClass_iff]
  have h3 : ((2 + 1 : ℕ) : Ordinal.{u}) = (2 : Ordinal.{u}) + 1 := rfl
  have h2 : ((2 : ℕ) : Ordinal.{u}) = 2 := rfl
  have h12 : (1 : Ordinal.{u}) ≤ 2 := by norm_num
  rw [h3, LeftLeibnizAlgebra.lowerCentralSeries_add_one h12, h2,
    LeftLeibnizAlgebra.lowerCentralSeries_two, LeftLeibnizAlgebra.derivedIdeal_toSubmodule,
    derived_eq]
  refine ⟨?_, fun hbot ↦ one_ne_zero (α := F) (congrArg (fun x : Lei3 F ↦ x.c₃)
    ((Submodule.mem_bot F).mp (hbot ▸ Submodule.mem_span_singleton_self (a₃ : Lei3 F))))⟩
  rw [eq_bot_iff, LeftLeibnizAlgebra.bracketSubmodule_le_iff]
  intro x _ y hy
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
  rw [Submodule.mem_bot]; ext <;> simp

/-- Over any field `F`, `nilpotencyClass F (Lei3 F) = 2`. -/
theorem nilpotencyClass_eq (F : Type u) [Field F] :
    nilpotencyClass F (Lei3 F) = 2 :=
  nilpotencyClass_eq_of_hasNilpotencyClass F (Lei3 F) (hasNilpotencyClass_two F)

/-- Every `3`-dimensional left Leibniz `F`-algebra of nilpotency class `2` with `1`-dimensional
center that contains an element `a₁` with `⁅a₁, a₁⁆ ≠ 0` and abelian left annihilator
`Ann_L^left({a₁})` is isomorphic to `Lei3 F`. -/
theorem nonempty_leibnizEquiv_of_hasNilpotencyClass_two_center_one (F : Type u) [Field F]
    (L : Type v) [LeftLeibnizRing L] [LeftLeibnizAlgebra F L] (hdim : Module.finrank F L = 3)
    (hnil : HasNilpotencyClass F L 2)
    (hcenter : Module.finrank F (LeftLeibnizAlgebra.center F L) = 1)
    (hex : ∃ a₁ : L, ⁅a₁, a₁⁆ ≠ 0 ∧
      ∀ x ∈ leftAnnihilatorIn F L ⊤ {a₁},
        ∀ y ∈ leftAnnihilatorIn F L ⊤ {a₁}, ⁅x, y⁆ = 0) :
    Nonempty (LeibnizEquiv F L (Lei3 F)) := by
  have _ : Module.Finite F L := FiniteDimensional.of_finrank_pos (by omega)
  obtain ⟨hg3, _⟩ := hnil
  have h3cast : ((2 + 1 : ℕ) : Ordinal.{v}) = 3 := rfl
  rw [h3cast] at hg3
  obtain ⟨e₁, he₃_ne, hann_ab⟩ := hex
  let e₃ : L := ⁅e₁, e₁⁆
  have he₁_ne : e₁ ≠ 0 := fun h0 ↦ he₃_ne (by rw [h0, LeftLeibnizRing.zero_lie])
  let Z := (LeftLeibnizAlgebra.center F L).toSubmodule
  have he₃_mem_Z : e₃ ∈ Z := lie_mem_center_of_lowerCentralSeries_three_eq_bot hg3 e₁ e₁
  have hZ_eq : F ∙ e₃ = Z := Submodule.eq_of_le_of_finrank_eq
    ((Submodule.span_singleton_le_iff_mem e₃ Z).mpr he₃_mem_Z)
    (by rw [finrank_span_singleton he₃_ne]; exact hcenter.symm)
  have hz₃ := LeftLeibnizAlgebra.mem_center_iff.mp he₃_mem_Z
  have he₁_not_span : e₁ ∉ F ∙ e₃ := fun h ↦
    he₃_ne
      ((LeftLeibnizAlgebra.mem_center_iff.mp
        ((LeftLeibnizIdeal.mem_toSubmodule _).mp (hZ_eq ▸ h))).1 e₁)
  let A₁ : Submodule F L := (F ∙ e₁) ⊔ (F ∙ e₃)
  have hA₁_lt_top : A₁ < ⊤ := lt_of_le_of_ne le_top fun htop ↦ by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq (F ∙ e₁) (F ∙ e₃)
    change Module.finrank F A₁ + _ = _ at hsup
    rw [htop, finrank_top, hdim, finrank_span_singleton he₁_ne, finrank_span_singleton he₃_ne]
      at hsup
    omega
  obtain ⟨b₀, -, hb₀_not_A₁⟩ := IsConcreteLE.exists_of_lt hA₁_lt_top
  obtain ⟨γ, hγ⟩ := Submodule.mem_span_singleton.mp
    (hZ_eq.symm ▸ lie_mem_center_of_lowerCentralSeries_three_eq_bot hg3 b₀ e₁ : ⁅b₀, e₁⁆ ∈ F ∙ e₃)
  let b₁ : L := b₀ - γ • e₁
  have hb₁_lie_e₁ : ⁅b₁, e₁⁆ = 0 := by
    change ⁅b₀ - γ • e₁, e₁⁆ = 0
    rw [LeftLeibnizRing.sub_lie, LeftLeibnizAlgebra.smul_lie, ← hγ, sub_self]
  have hb₁_not_A₁ : b₁ ∉ A₁ := fun h ↦ hb₀_not_A₁ <| by
    rw [(sub_add_cancel b₀ (γ • e₁)).symm]
    exact Submodule.add_mem _ h
      (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e₁)))
  have hb₁_ann : b₁ ∈ leftAnnihilatorIn F L ⊤ {e₁} :=
    (mem_leftAnnihilatorIn F L).mpr
      ⟨LeftLeibnizSubalgebra.mem_top b₁, fun _ hm ↦ by rwa [Set.mem_singleton_iff.mp hm]⟩
  have hb₁_lie_b₁ : ⁅b₁, b₁⁆ = 0 := hann_ab b₁ hb₁_ann b₁ hb₁_ann
  let bPre := basisFin3OfFlag hdim (notMem_span_sup_of_notMem he₁_not_span hb₁_not_A₁)
    (fun h ↦ hb₁_not_A₁ (Submodule.mem_sup_right h)) he₃_ne
  have he₁b₁_ne : ⁅e₁, b₁⁆ ≠ 0 := fun h0 ↦ hb₁_not_A₁ <| Submodule.mem_sup_right <| by
    rw [hZ_eq, LeftLeibnizIdeal.mem_toSubmodule, LeftLeibnizAlgebra.mem_center_iff]
    have hL : LeftLeibnizAlgebra.bracketBil F L b₁ = 0 := bPre.ext fun i ↦ by
      fin_cases i <;> simp [bPre, basisFin3OfFlag, hb₁_lie_e₁, hb₁_lie_b₁, hz₃.2 b₁]
    have hR : (LeftLeibnizAlgebra.bracketBil F L).flip b₁ = 0 := bPre.ext fun i ↦ by
      fin_cases i <;> simp [bPre, basisFin3OfFlag, h0, hb₁_lie_b₁, hz₃.1 b₁]
    exact ⟨fun x ↦ DFunLike.congr_fun hL x, fun x ↦ DFunLike.congr_fun hR x⟩
  obtain ⟨lam, hlam⟩ := Submodule.mem_span_singleton.mp
    (hZ_eq.symm ▸ lie_mem_center_of_lowerCentralSeries_three_eq_bot hg3 e₁ b₁ : ⁅e₁, b₁⁆ ∈ F ∙ e₃)
  have hlam_ne : lam ≠ 0 := fun h0 ↦ he₁b₁_ne (by rw [← hlam, h0, zero_smul])
  let e₂ : L := lam⁻¹ • b₁
  have he₂_not_A₁ : e₂ ∉ A₁ := fun h ↦ hb₁_not_A₁ <| by
    have hb₁_eq : b₁ = lam • e₂ := by simp [e₂, smul_smul, mul_inv_cancel₀ hlam_ne]
    rw [hb₁_eq]; exact Submodule.smul_mem _ lam h
  let b := basisFin3OfFlag hdim (notMem_span_sup_of_notMem he₁_not_span he₂_not_A₁)
    (fun h ↦ he₂_not_A₁ (Submodule.mem_sup_right h)) he₃_ne
  have hb0 : b 0 = e₁ := by simp [b, basisFin3OfFlag]
  have hb1 : b 1 = e₂ := by simp [b, basisFin3OfFlag]
  have hb2 : b 2 = e₃ := by simp [b, basisFin3OfFlag]
  have hφ2 : (b.equiv (Lei3.basis F) (Equiv.refl (Fin 3))) e₃ = a₃ := by rw [← hb2]; simp
  have he₁₂ : ⁅e₁, e₂⁆ = e₃ := by
    change ⁅e₁, lam⁻¹ • b₁⁆ = e₃
    rw [LeftLeibnizAlgebra.lie_smul, ← hlam, smul_smul, inv_mul_cancel₀ hlam_ne, one_smul]
  have he₂₁ : ⁅e₂, e₁⁆ = 0 := by simp [e₂, hb₁_lie_e₁]
  have he₂₂ : ⁅e₂, e₂⁆ = 0 := by simp [e₂, hb₁_lie_b₁]
  refine ⟨leibnizEquivOfBasis b (Lei3.basis F) fun i j ↦ ?_⟩
  fin_cases i <;> fin_cases j <;>
    simp [hb0, hb1, hb2, show ⁅e₁, e₁⁆ = e₃ from rfl, he₁₂, hφ2, he₂₁, he₂₂, hz₃.1 _, hz₃.2 _]

/-- Converse sanity verification: `Lei3 F` jointly satisfies all four classification hypotheses of
`Lei3.nonempty_leibnizEquiv_of_hasNilpotencyClass_two_center_one` over every field `F`. -/
theorem finrank_hasNilpotencyClass_center_annihilator (F : Type u) [Field F] :
    Module.finrank F (Lei3 F) = 3 ∧
      HasNilpotencyClass F (Lei3 F) 2 ∧
      Module.finrank F (LeftLeibnizAlgebra.center F (Lei3 F)) = 1 ∧
      ∃ a : Lei3 F, ⁅a, a⁆ ≠ 0 ∧
        ∀ x ∈ leftAnnihilatorIn F (Lei3 F) ⊤ {a},
          ∀ y ∈ leftAnnihilatorIn F (Lei3 F) ⊤ {a}, ⁅x, y⁆ = 0 := by
  refine ⟨finrank_eq F, hasNilpotencyClass_two F, finrank_center F, a₁, ?_, ?_⟩
  · rw [lie_a₁_a₁]; exact fun h ↦ by have hc := congrArg Lei3.c₃ h; simp at hc
  · intro x hx y _
    have hc1 : x.c₁ = 0 := by
      simpa using congrArg c₃ (hx.2 a₁ rfl)
    ext <;> simp [hc1]

end Lei3

end Papers.arxiv_2305_00592
