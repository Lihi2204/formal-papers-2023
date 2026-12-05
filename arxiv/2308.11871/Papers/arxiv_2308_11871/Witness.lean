module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wajid Mannan, "Homotopy types of truncated
   projective resolutions", arXiv:2308.11871, https://arxiv.org/abs/2308.11871, DOI:
   https://doi.org/10.4310/HHA.2007.v9.n2.a16. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Quaternion
public import Papers.arxiv_2308_11871.Injective
public import Papers.arxiv_2308_11871.Projective

import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Non-Commutative Intended-Domain Witness over Rational Quaternions

This module establishes joint intended-domain non-vacuity for the projective and injective
stabilization theorems over the non-commutative division ring of rational quaternions `ℍ[ℚ]`
at truncation lengths `n = 2` (with nonzero differentials in every active degree and
non-isomorphic resolution terms) and `n = 0`.

## Main declarations

- `Papers.arxiv_2308_11871.mannanProjectiveStabilization_witness_pos`: non-degenerate `n = 2`
  witness over non-commutative `ℍ[ℚ]` simultaneously satisfying all hypotheses and conclusions of
  `mannanComparisonLemma` and `mannanProjectiveStabilization` with nonzero differentials and
  `IsEmpty (P.X 0 ≅ Q.X 0)` / `IsEmpty (P.X 1 ≅ Q.X 1)`.
- `Papers.arxiv_2308_11871.mannanProjectiveStabilization_witness_zero`: boundary `n = 0` witness
  over `ℍ[ℚ]` with `IsEmpty (P.X 0 ≅ Q.X 0)`.
- `Papers.arxiv_2308_11871.mannanInjectiveStabilization_witness_pos`: non-degenerate `n = 2` dual
  witness over `ℍ[ℚ]` simultaneously satisfying `mannanInjectiveStabilization` and
  `mannanInjectiveStabilizationOfLinearEquiv` with nonzero differentials and
  `IsEmpty (I.X 0 ≅ J.X 0)` / `IsEmpty (I.X 1 ≅ J.X 1)`.
- `Papers.arxiv_2308_11871.mannanInjectiveStabilization_witness_zero`: dual boundary `n = 0`
  witness over `ℍ[ℚ]` with `IsEmpty (I.X 0 ≅ J.X 0)`.

## Source correspondence

- `main.tex`:
  - Non-commutative unital base ring (`R`, line 81) and `n = 2` topological motivation
    (lines 58–61): verified over `R = ℍ[ℚ]`.
  - Section 1 Theorem (`thm`), Section 2 Lemma (`lemma`), and Section 3 Theorem (`thm`):
    non-vacuity verified jointly at `n = 2` and `n = 0`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_11871

open CategoryTheory Category Limits Quaternion

section WitnessHelpers

private lemma quaternionRat_not_comm : ∃ a b : ℍ[ℚ], a * b ≠ b * a := by
  refine ⟨⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ?_⟩
  intro h
  have hk := congrArg (fun x : ℍ[ℚ] ↦ x.imK) h
  norm_num [Quaternion.imK_mul] at hk

private lemma divisionRing_module_injective (D : Type*) [DivisionRing D]
    (Q : Type*) [AddCommGroup Q] [Module D Q] : Module.Injective D Q := by
  refine Module.Baer.injective fun I g ↦ ?_
  by_cases hI : I = ⊥
  · refine ⟨0, fun x hx ↦ ?_⟩
    subst hI
    rw [Submodule.mem_bot] at hx
    subst hx
    simp only [LinearMap.zero_apply]
    exact (g.map_zero).symm
  · obtain ⟨u, huI, hu0⟩ := (Submodule.ne_bot_iff I).mp hI
    have h1 : (1 : D) ∈ I := by
      rw [← inv_mul_cancel₀ hu0]
      exact I.mul_mem_left u⁻¹ huI
    refine ⟨LinearMap.toSpanSingleton D Q (g ⟨1, h1⟩), fun x hx ↦ ?_⟩
    simp only [LinearMap.toSpanSingleton_apply]
    have hEq : (⟨x, hx⟩ : I) = x • (⟨1, h1⟩ : I) := by
      ext
      simp only [SetLike.val_smul, smul_eq_mul, mul_one]
    rw [hEq, g.map_smul]

private lemma quaternion_op_ratCast_smul (q : ℚ) (a : ℍ[ℚ]) :
    MulOpposite.op (q : ℍ[ℚ]) • a = q • a := by
  change a * (q : ℍ[ℚ]) = q • a
  ext <;> simp [mul_comm]

private def oppositeSelfEquiv (R : Type*) [Ring R] : Rᵐᵒᵖ ≃ₗ[Rᵐᵒᵖ] R where
  toFun := MulOpposite.unop
  invFun := MulOpposite.op
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma projectiveRatQuaternionOpposite :
    Module.Projective (ℍ[ℚ])ᵐᵒᵖ ℍ[ℚ] :=
  Module.Projective.of_equiv' (oppositeSelfEquiv ℍ[ℚ])

private lemma quaternionPair_op_ratCast_smul (q : ℚ) (a : ℍ[ℚ] × ℍ[ℚ]) :
    MulOpposite.op (q : ℍ[ℚ]) • a = q • a := by
  ext <;> exact congrArg _ (quaternion_op_ratCast_smul q _)

private lemma quaternionTriple_op_ratCast_smul (q : ℚ) (a : ℍ[ℚ] × (ℍ[ℚ] × ℍ[ℚ])) :
    MulOpposite.op (q : ℍ[ℚ]) • a = q • a := by
  refine Prod.ext (quaternion_op_ratCast_smul q a.1)
    (Prod.ext (quaternion_op_ratCast_smul q a.2.1) (quaternion_op_ratCast_smul q a.2.2))

private lemma not_iso_of_finrank_ne {A B : Type} [AddCommGroup A] [AddCommGroup B]
    [Module (ℍ[ℚ])ᵐᵒᵖ A] [Module (ℍ[ℚ])ᵐᵒᵖ B] [Module ℚ A] [Module ℚ B]
    (hA : ∀ (q : ℚ) (a : A), MulOpposite.op (q : ℍ[ℚ]) • a = q • a)
    (hB : ∀ (q : ℚ) (b : B), MulOpposite.op (q : ℍ[ℚ]) • b = q • b)
    (hne : Module.finrank ℚ A ≠ Module.finrank ℚ B) :
    IsEmpty (ModuleCat.of (ℍ[ℚ])ᵐᵒᵖ A ≅ ModuleCat.of (ℍ[ℚ])ᵐᵒᵖ B) := by
  refine ⟨fun e ↦ hne ?_⟩
  let eQ : A ≃ₗ[ℚ] B :=
    { toFun := e.hom.hom
      invFun := e.inv.hom
      left_inv := fun a ↦ DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp e.hom_inv_id) a
      right_inv := fun b ↦ DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp e.inv_hom_id) b
      map_add' := fun x y ↦ e.hom.hom.map_add x y
      map_smul' := fun q a ↦ by
        simp only [RingHom.id_apply, ← hA q a, ← hB q (e.hom.hom a), e.hom.hom.map_smul] }
  exact eQ.finrank_eq

private lemma pair_not_iso_triple :
    IsEmpty
      (ModuleCat.of (ℍ[ℚ])ᵐᵒᵖ (ℍ[ℚ] × ℍ[ℚ]) ≅
        ModuleCat.of (ℍ[ℚ])ᵐᵒᵖ (ℍ[ℚ] × (ℍ[ℚ] × ℍ[ℚ]))) := by
  refine not_iso_of_finrank_ne quaternionPair_op_ratCast_smul quaternionTriple_op_ratCast_smul ?_
  simp only [Module.finrank_prod, Quaternion.finrank_eq_four]
  decide

private def projResObjP : ℕ → ModuleCat.{0} (ℍ[ℚ])ᵐᵒᵖ
  | 0 => ModuleCat.of (ℍ[ℚ])ᵐᵒᵖ (ℍ[ℚ] × ℍ[ℚ])
  | 1 => ModuleCat.of (ℍ[ℚ])ᵐᵒᵖ (ℍ[ℚ] × ℍ[ℚ])
  | _ => ModuleCat.of (ℍ[ℚ])ᵐᵒᵖ ℍ[ℚ]

private def projResDP : ∀ k, projResObjP (k + 1) ⟶ projResObjP k
  | 0 => ModuleCat.ofHom
      ((LinearMap.inr (ℍ[ℚ])ᵐᵒᵖ ℍ[ℚ] ℍ[ℚ]).comp (LinearMap.fst (ℍ[ℚ])ᵐᵒᵖ ℍ[ℚ] ℍ[ℚ]))
  | 1 => ModuleCat.ofHom (LinearMap.inr (ℍ[ℚ])ᵐᵒᵖ ℍ[ℚ] ℍ[ℚ])
  | _ => 0

private lemma projResP_sq : ∀ k, projResDP (k + 1) ≫ projResDP k = 0
  | 0 => by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro _
    exact Prod.ext rfl rfl
  | 1 => Limits.zero_comp
  | _ + 2 => Limits.zero_comp

private def projResP : ChainComplex (ModuleCat.{0} (ℍ[ℚ])ᵐᵒᵖ) ℕ :=
  ChainComplex.of projResObjP projResDP projResP_sq

private def projShiftMap :
    (ℍ[ℚ] × (ℍ[ℚ] × ℍ[ℚ])) →ₗ[(ℍ[ℚ])ᵐᵒᵖ] (ℍ[ℚ] × (ℍ[ℚ] × ℍ[ℚ])) where
  toFun v := (0, (v.1, v.2.1))
  map_add' _ _ := Prod.ext (add_zero 0).symm (Prod.ext rfl rfl)
  map_smul' r _ := Prod.ext (smul_zero r).symm (Prod.ext rfl rfl)

private def tripleInrMap : ℍ[ℚ] →ₗ[(ℍ[ℚ])ᵐᵒᵖ] (ℍ[ℚ] × (ℍ[ℚ] × ℍ[ℚ])) where
  toFun w := (0, (0, w))
  map_add' _ _ := Prod.ext (add_zero 0).symm (Prod.ext (add_zero 0).symm rfl)
  map_smul' r _ := Prod.ext (smul_zero r).symm (Prod.ext (smul_zero r).symm rfl)

private def projResObjQ : ℕ → ModuleCat.{0} (ℍ[ℚ])ᵐᵒᵖ
  | 0 => ModuleCat.of (ℍ[ℚ])ᵐᵒᵖ (ℍ[ℚ] × (ℍ[ℚ] × ℍ[ℚ]))
  | 1 => ModuleCat.of (ℍ[ℚ])ᵐᵒᵖ (ℍ[ℚ] × (ℍ[ℚ] × ℍ[ℚ]))
  | _ => ModuleCat.of (ℍ[ℚ])ᵐᵒᵖ ℍ[ℚ]

private def projResDQ : ∀ k, projResObjQ (k + 1) ⟶ projResObjQ k
  | 0 => ModuleCat.ofHom projShiftMap
  | 1 => ModuleCat.ofHom tripleInrMap
  | _ => 0

private lemma projResQ_sq : ∀ k, projResDQ (k + 1) ≫ projResDQ k = 0
  | 0 => by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro _
    exact Prod.ext rfl (Prod.ext rfl rfl)
  | 1 => Limits.zero_comp
  | _ + 2 => Limits.zero_comp

private def projResQ : ChainComplex (ModuleCat.{0} (ℍ[ℚ])ᵐᵒᵖ) ℕ :=
  ChainComplex.of projResObjQ projResDQ projResQ_sq

private def injResObjI : ℕ → ModuleCat.{0} (ℍ[ℚ])ᵐᵒᵖ
  | 0 => ModuleCat.of (ℍ[ℚ])ᵐᵒᵖ (ℍ[ℚ] × ℍ[ℚ])
  | 1 => ModuleCat.of (ℍ[ℚ])ᵐᵒᵖ (ℍ[ℚ] × ℍ[ℚ])
  | _ => ModuleCat.of (ℍ[ℚ])ᵐᵒᵖ ℍ[ℚ]

private def injResDI : ∀ k, injResObjI k ⟶ injResObjI (k + 1)
  | 0 => ModuleCat.ofHom
      ((LinearMap.inl (ℍ[ℚ])ᵐᵒᵖ ℍ[ℚ] ℍ[ℚ]).comp (LinearMap.snd (ℍ[ℚ])ᵐᵒᵖ ℍ[ℚ] ℍ[ℚ]))
  | 1 => ModuleCat.ofHom (LinearMap.snd (ℍ[ℚ])ᵐᵒᵖ ℍ[ℚ] ℍ[ℚ])
  | _ => 0

private lemma injResI_sq : ∀ k, injResDI k ≫ injResDI (k + 1) = 0
  | 0 => by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro _
    rfl
  | 1 => Limits.comp_zero
  | _ + 2 => Limits.comp_zero

private def injResI : CochainComplex (ModuleCat.{0} (ℍ[ℚ])ᵐᵒᵖ) ℕ :=
  CochainComplex.of injResObjI injResDI injResI_sq

private def injShiftMap :
    (ℍ[ℚ] × (ℍ[ℚ] × ℍ[ℚ])) →ₗ[(ℍ[ℚ])ᵐᵒᵖ] (ℍ[ℚ] × (ℍ[ℚ] × ℍ[ℚ])) where
  toFun v := (v.2.1, (v.2.2, 0))
  map_add' _ _ := Prod.ext rfl (Prod.ext rfl (add_zero 0).symm)
  map_smul' r _ := Prod.ext rfl (Prod.ext rfl (smul_zero r).symm)

private def tripleSndSndMap : (ℍ[ℚ] × (ℍ[ℚ] × ℍ[ℚ])) →ₗ[(ℍ[ℚ])ᵐᵒᵖ] ℍ[ℚ] :=
  (LinearMap.snd (ℍ[ℚ])ᵐᵒᵖ ℍ[ℚ] ℍ[ℚ]).comp (LinearMap.snd (ℍ[ℚ])ᵐᵒᵖ ℍ[ℚ] (ℍ[ℚ] × ℍ[ℚ]))

private def injResObjJ : ℕ → ModuleCat.{0} (ℍ[ℚ])ᵐᵒᵖ
  | 0 => ModuleCat.of (ℍ[ℚ])ᵐᵒᵖ (ℍ[ℚ] × (ℍ[ℚ] × ℍ[ℚ]))
  | 1 => ModuleCat.of (ℍ[ℚ])ᵐᵒᵖ (ℍ[ℚ] × (ℍ[ℚ] × ℍ[ℚ]))
  | _ => ModuleCat.of (ℍ[ℚ])ᵐᵒᵖ ℍ[ℚ]

private def injResDJ : ∀ k, injResObjJ k ⟶ injResObjJ (k + 1)
  | 0 => ModuleCat.ofHom injShiftMap
  | 1 => ModuleCat.ofHom tripleSndSndMap
  | _ => 0

private lemma injResJ_sq : ∀ k, injResDJ k ≫ injResDJ (k + 1) = 0
  | 0 => by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro _
    rfl
  | 1 => Limits.comp_zero
  | _ + 2 => Limits.comp_zero

private def injResJ : CochainComplex (ModuleCat.{0} (ℍ[ℚ])ᵐᵒᵖ) ℕ :=
  CochainComplex.of injResObjJ injResDJ injResJ_sq

end WitnessHelpers

section ProjectiveWitnesses

/-- Non-degenerate joint intended-domain witness over the non-commutative division ring `ℍ[ℚ]` at
truncation length `n = 2`, satisfying all hypotheses and conclusions of
`mannanComparisonLemma` and `mannanProjectiveStabilization` with nonzero differentials and
non-isomorphic complexes `P.X 0 ≇ Q.X 0`, `P.X 1 ≇ Q.X 1`. -/
theorem mannanProjectiveStabilization_witness_pos :
    (∃ a b : ℍ[ℚ], a * b ≠ b * a) ∧
    ∃ (P Q : ChainComplex (ModuleCat.{0} (ℍ[ℚ])ᵐᵒᵖ) ℕ)
      (ε : P.X 0 →ₗ[(ℍ[ℚ])ᵐᵒᵖ] ℍ[ℚ]) (ε' : Q.X 0 →ₗ[(ℍ[ℚ])ᵐᵒᵖ] ℍ[ℚ]),
      Function.Surjective ε ∧ Function.Surjective ε' ∧
      (0 < 2 → LinearMap.range (P.d 1 0).hom = LinearMap.ker ε) ∧
      (0 < 2 → LinearMap.range (Q.d 1 0).hom = LinearMap.ker ε') ∧
      (∀ k, 1 ≤ k → k < 2 →
        LinearMap.range (P.d (k + 1) k).hom = LinearMap.ker (P.d k (k - 1)).hom) ∧
      (∀ k, 1 ≤ k → k < 2 →
        LinearMap.range (Q.d (k + 1) k).hom = LinearMap.ker (Q.d k (k - 1)).hom) ∧
      (∀ i ≤ 2, Module.Projective (ℍ[ℚ])ᵐᵒᵖ (P.X i)) ∧
      (∀ i ≤ 2, Module.Projective (ℍ[ℚ])ᵐᵒᵖ (Q.X i)) ∧
      ε ≠ 0 ∧ ε' ≠ 0 ∧ P.d 1 0 ≠ 0 ∧ P.d 2 1 ≠ 0 ∧ Q.d 1 0 ≠ 0 ∧ Q.d 2 1 ≠ 0 ∧
      IsEmpty (P.X 0 ≅ Q.X 0) ∧ IsEmpty (P.X 1 ≅ Q.X 1) ∧
      (∀ i ≤ 2,
        Module.Projective (ℍ[ℚ])ᵐᵒᵖ ↥(stabilizeAltObj P.X Q.X i) ∧
          Module.Projective (ℍ[ℚ])ᵐᵒᵖ ↥(stabilizeAltObj Q.X P.X i)) ∧
      (∃ e : HomotopyEquiv (stabilizeTopChain P 2 (stabilizeAltObj Q.X P.X 2))
          (stabilizeTopChain Q 2 (stabilizeAltObj P.X Q.X 2)),
        e.hom.f 0 ≫
            (stabilizeTopChainXIsoLt Q 2 (stabilizeAltObj P.X Q.X 2) (by decide)).hom ≫
            ModuleCat.ofHom ε' =
          (stabilizeTopChainXIsoLt P 2 (stabilizeAltObj Q.X P.X 2) (by decide)).hom ≫
            ModuleCat.ofHom ε ∧
        e.inv.f 0 ≫
            (stabilizeTopChainXIsoLt P 2 (stabilizeAltObj Q.X P.X 2) (by decide)).hom ≫
            ModuleCat.ofHom ε =
          (stabilizeTopChainXIsoLt Q 2 (stabilizeAltObj P.X Q.X 2) (by decide)).hom ≫
            ModuleCat.ofHom ε') ∧
      (∃ (h : ∀ i ≤ 2,
          ↥(stabilizeAltObj P.X Q.X i ⊞ stabilizeAltObj Q.X P.X i) →ₗ[(ℍ[ℚ])ᵐᵒᵖ]
            ↥(stabilizeAltObj Q.X P.X i ⊞ stabilizeAltObj P.X Q.X i))
        (k : ∀ i ≤ 2,
          ↥(stabilizeAltObj Q.X P.X i ⊞ stabilizeAltObj P.X Q.X i) →ₗ[(ℍ[ℚ])ᵐᵒᵖ]
            ↥(stabilizeAltObj P.X Q.X i ⊞ stabilizeAltObj Q.X P.X i)),
        (∀ (i : ℕ) (hi : i ≤ 2),
          k i hi ∘ₗ h i hi = LinearMap.id ∧ h i hi ∘ₗ k i hi = LinearMap.id)) := by
  let ε : projResP.X 0 →ₗ[(ℍ[ℚ])ᵐᵒᵖ] ℍ[ℚ] := LinearMap.fst (ℍ[ℚ])ᵐᵒᵖ ℍ[ℚ] ℍ[ℚ]
  let ε' : projResQ.X 0 →ₗ[(ℍ[ℚ])ᵐᵒᵖ] ℍ[ℚ] := LinearMap.fst (ℍ[ℚ])ᵐᵒᵖ ℍ[ℚ] (ℍ[ℚ] × ℍ[ℚ])
  have hε : Function.Surjective ε := fun x ↦ ⟨(x, 0), rfl⟩
  have hε' : Function.Surjective ε' := fun x ↦ ⟨(x, (0, 0)), rfl⟩
  have hPd10 : projResP.d 1 0 = projResDP 0 := ChainComplex.of_d projResObjP projResDP 0
  have hPd21 : projResP.d 2 1 = projResDP 1 := ChainComplex.of_d projResObjP projResDP 1
  have hQd10 : projResQ.d 1 0 = projResDQ 0 := ChainComplex.of_d projResObjQ projResDQ 0
  have hQd21 : projResQ.d 2 1 = projResDQ 1 := ChainComplex.of_d projResObjQ projResDQ 1
  have hP₀ : 0 < 2 → LinearMap.range (projResP.d 1 0).hom = LinearMap.ker ε := fun _ ↦ by
    rw [hPd10]
    ext ⟨x, y⟩
    refine ⟨?_, fun hx ↦ ⟨(y, 0), ?_⟩⟩
    · rintro ⟨⟨a, b⟩, h⟩
      exact (congrArg Prod.fst h).symm
    · exact Prod.ext hx.symm rfl
  have hQ₀ : 0 < 2 → LinearMap.range (projResQ.d 1 0).hom = LinearMap.ker ε' := fun _ ↦ by
    rw [hQd10]
    ext ⟨x, y, z⟩
    refine ⟨?_, fun hx ↦ ⟨(y, (z, 0)), ?_⟩⟩
    · rintro ⟨⟨a, b, c⟩, h⟩
      exact (congrArg Prod.fst h).symm
    · exact Prod.ext hx.symm rfl
  have hP : ∀ k, 1 ≤ k → k < 2 →
      LinearMap.range (projResP.d (k + 1) k).hom = LinearMap.ker (projResP.d k (k - 1)).hom := by
    intro k hk1 hk2
    have hk : k = 1 := by omega
    subst hk
    rw [hPd21, hPd10]
    ext ⟨x, y⟩
    refine ⟨?_, fun h ↦ ⟨y, ?_⟩⟩
    · rintro ⟨w, hw⟩
      exact Prod.ext rfl (congrArg Prod.fst hw).symm
    · exact Prod.ext (congrArg Prod.snd h).symm rfl
  have hQ : ∀ k, 1 ≤ k → k < 2 →
      LinearMap.range (projResQ.d (k + 1) k).hom = LinearMap.ker (projResQ.d k (k - 1)).hom := by
    intro k hk1 hk2
    have hk : k = 1 := by omega
    subst hk
    rw [hQd21, hQd10]
    ext ⟨x, y, z⟩
    refine ⟨?_, fun h ↦ ⟨z, ?_⟩⟩
    · rintro ⟨w, h⟩
      rw [← h]
      rfl
    · have hx : x = 0 := congrArg (fun p ↦ p.2.1) h
      have hy : y = 0 := congrArg (fun p ↦ p.2.2) h
      exact Prod.ext hx.symm (Prod.ext hy.symm rfl)
  have hPproj : ∀ i ≤ 2, Module.Projective (ℍ[ℚ])ᵐᵒᵖ (projResP.X i) := fun i _ ↦ by
    let _ : Module.Projective (ℍ[ℚ])ᵐᵒᵖ ℍ[ℚ] := projectiveRatQuaternionOpposite
    rcases i with _ | _ | _
    · exact inferInstanceAs (Module.Projective (ℍ[ℚ])ᵐᵒᵖ (ℍ[ℚ] × ℍ[ℚ]))
    · exact inferInstanceAs (Module.Projective (ℍ[ℚ])ᵐᵒᵖ (ℍ[ℚ] × ℍ[ℚ]))
    · exact projectiveRatQuaternionOpposite
  have hQproj : ∀ i ≤ 2, Module.Projective (ℍ[ℚ])ᵐᵒᵖ (projResQ.X i) := fun i _ ↦ by
    let _ : Module.Projective (ℍ[ℚ])ᵐᵒᵖ ℍ[ℚ] := projectiveRatQuaternionOpposite
    rcases i with _ | _ | _
    · exact inferInstanceAs (Module.Projective (ℍ[ℚ])ᵐᵒᵖ (ℍ[ℚ] × (ℍ[ℚ] × ℍ[ℚ])))
    · exact inferInstanceAs (Module.Projective (ℍ[ℚ])ᵐᵒᵖ (ℍ[ℚ] × (ℍ[ℚ] × ℍ[ℚ])))
    · exact projectiveRatQuaternionOpposite
  have hε0 : ε ≠ 0 := fun h ↦ one_ne_zero (congrArg (fun f ↦ f (1, 0)) h)
  have hε'0 : ε' ≠ 0 := fun h ↦ one_ne_zero (congrArg (fun f ↦ f (1, (0, 0))) h)
  have hPd1 : projResP.d 1 0 ≠ 0 := fun h ↦ by
    rw [hPd10] at h
    exact one_ne_zero (congrArg (fun f ↦ (f.hom (1, 0)).2) h)
  have hPd2 : projResP.d 2 1 ≠ 0 := fun h ↦ by
    rw [hPd21] at h
    exact one_ne_zero (congrArg (fun f ↦ (f.hom (1 : ℍ[ℚ])).2) h)
  have hQd1 : projResQ.d 1 0 ≠ 0 := fun h ↦ by
    rw [hQd10] at h
    exact one_ne_zero (congrArg (fun f ↦ (f.hom (1, (0, 0))).2.1) h)
  have hQd2 : projResQ.d 2 1 ≠ 0 := fun h ↦ by
    rw [hQd21] at h
    exact one_ne_zero (congrArg (fun f ↦ (f.hom (1 : ℍ[ℚ])).2.2) h)
  have hIso0 : IsEmpty (projResP.X 0 ≅ projResQ.X 0) := pair_not_iso_triple
  have hIso1 : IsEmpty (projResP.X 1 ≅ projResQ.X 1) := pair_not_iso_triple
  obtain ⟨hAlt, e, hPos, _⟩ :=
    mannanProjectiveStabilization projResP projResQ 2 ε ε' hε hε' hP₀ hQ₀ hP hQ hPproj hQproj
  obtain ⟨hMap, kMap, hInv, _⟩ :=
    mannanComparisonLemma projResP projResQ 2 ε ε' hε hε' hP₀ hQ₀ hP hQ hPproj hQproj
  exact ⟨quaternionRat_not_comm, projResP, projResQ, ε, ε', hε, hε', hP₀, hQ₀, hP, hQ, hPproj,
    hQproj, hε0, hε'0, hPd1, hPd2, hQd1, hQd2, hIso0, hIso1, hAlt, ⟨e, hPos (by decide)⟩,
    ⟨hMap, kMap, hInv⟩⟩

/-- Boundary intended-domain witness over `ℍ[ℚ]` at truncation length `n = 0`, verifying
joint satisfiability of `mannanProjectiveStabilization` with non-isomorphic degree-`0` projective
modules `P.X 0 ≇ Q.X 0`. -/
theorem mannanProjectiveStabilization_witness_zero :
    (∃ a b : ℍ[ℚ], a * b ≠ b * a) ∧
    ∃ (P Q : ChainComplex (ModuleCat.{0} (ℍ[ℚ])ᵐᵒᵖ) ℕ)
      (ε : P.X 0 →ₗ[(ℍ[ℚ])ᵐᵒᵖ] ℍ[ℚ]) (ε' : Q.X 0 →ₗ[(ℍ[ℚ])ᵐᵒᵖ] ℍ[ℚ]),
      Function.Surjective ε ∧ Function.Surjective ε' ∧
      (0 < 0 → LinearMap.range (P.d 1 0).hom = LinearMap.ker ε) ∧
      (0 < 0 → LinearMap.range (Q.d 1 0).hom = LinearMap.ker ε') ∧
      (∀ k, 1 ≤ k → k < 0 →
        LinearMap.range (P.d (k + 1) k).hom = LinearMap.ker (P.d k (k - 1)).hom) ∧
      (∀ k, 1 ≤ k → k < 0 →
        LinearMap.range (Q.d (k + 1) k).hom = LinearMap.ker (Q.d k (k - 1)).hom) ∧
      (∀ i ≤ 0, Module.Projective (ℍ[ℚ])ᵐᵒᵖ (P.X i)) ∧
      (∀ i ≤ 0, Module.Projective (ℍ[ℚ])ᵐᵒᵖ (Q.X i)) ∧
      ε ≠ 0 ∧ ε' ≠ 0 ∧ IsEmpty (P.X 0 ≅ Q.X 0) ∧
      ∃ e : HomotopyEquiv (stabilizeTopChain P 0 (stabilizeAltObj Q.X P.X 0))
          (stabilizeTopChain Q 0 (stabilizeAltObj P.X Q.X 0)),
        e.hom.f 0 ≫ (stabilizeTopChainXIsoEq Q 0 (stabilizeAltObj P.X Q.X 0)).hom ≫
            biprod.fst ≫ ModuleCat.ofHom ε' =
          (stabilizeTopChainXIsoEq P 0 (stabilizeAltObj Q.X P.X 0)).hom ≫
            biprod.fst ≫ ModuleCat.ofHom ε ∧
        e.inv.f 0 ≫ (stabilizeTopChainXIsoEq P 0 (stabilizeAltObj Q.X P.X 0)).hom ≫
            biprod.fst ≫ ModuleCat.ofHom ε =
          (stabilizeTopChainXIsoEq Q 0 (stabilizeAltObj P.X Q.X 0)).hom ≫
            biprod.fst ≫ ModuleCat.ofHom ε' := by
  let ε : projResP.X 0 →ₗ[(ℍ[ℚ])ᵐᵒᵖ] ℍ[ℚ] := LinearMap.fst (ℍ[ℚ])ᵐᵒᵖ ℍ[ℚ] ℍ[ℚ]
  let ε' : projResQ.X 0 →ₗ[(ℍ[ℚ])ᵐᵒᵖ] ℍ[ℚ] := LinearMap.fst (ℍ[ℚ])ᵐᵒᵖ ℍ[ℚ] (ℍ[ℚ] × ℍ[ℚ])
  have hε : Function.Surjective ε := fun x ↦ ⟨(x, 0), rfl⟩
  have hε' : Function.Surjective ε' := fun x ↦ ⟨(x, (0, 0)), rfl⟩
  have hP₀ : 0 < 0 → LinearMap.range (projResP.d 1 0).hom = LinearMap.ker ε :=
    fun h ↦ absurd h (by decide)
  have hQ₀ : 0 < 0 → LinearMap.range (projResQ.d 1 0).hom = LinearMap.ker ε' :=
    fun h ↦ absurd h (by decide)
  have hP : ∀ k, 1 ≤ k → k < 0 →
      LinearMap.range (projResP.d (k + 1) k).hom = LinearMap.ker (projResP.d k (k - 1)).hom :=
    fun _ _ h ↦ absurd h (Nat.not_lt_zero _)
  have hQ : ∀ k, 1 ≤ k → k < 0 →
      LinearMap.range (projResQ.d (k + 1) k).hom = LinearMap.ker (projResQ.d k (k - 1)).hom :=
    fun _ _ h ↦ absurd h (Nat.not_lt_zero _)
  have hPproj : ∀ i ≤ 0, Module.Projective (ℍ[ℚ])ᵐᵒᵖ (projResP.X i) := fun i hi ↦ by
    let _ : Module.Projective (ℍ[ℚ])ᵐᵒᵖ ℍ[ℚ] := projectiveRatQuaternionOpposite
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
    subst hi0
    exact inferInstanceAs (Module.Projective (ℍ[ℚ])ᵐᵒᵖ (ℍ[ℚ] × ℍ[ℚ]))
  have hQproj : ∀ i ≤ 0, Module.Projective (ℍ[ℚ])ᵐᵒᵖ (projResQ.X i) := fun i hi ↦ by
    let _ : Module.Projective (ℍ[ℚ])ᵐᵒᵖ ℍ[ℚ] := projectiveRatQuaternionOpposite
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
    subst hi0
    exact inferInstanceAs (Module.Projective (ℍ[ℚ])ᵐᵒᵖ (ℍ[ℚ] × (ℍ[ℚ] × ℍ[ℚ])))
  have hε0 : ε ≠ 0 := fun h ↦ one_ne_zero (congrArg (fun f ↦ f (1, 0)) h)
  have hε'0 : ε' ≠ 0 := fun h ↦ one_ne_zero (congrArg (fun f ↦ f (1, (0, 0))) h)
  have hIso0 : IsEmpty (projResP.X 0 ≅ projResQ.X 0) := pair_not_iso_triple
  obtain ⟨_, e, _, hZero⟩ :=
    mannanProjectiveStabilization projResP projResQ 0 ε ε' hε hε' hP₀ hQ₀ hP hQ hPproj hQproj
  have hZ := hZero rfl
  simp only [HomologicalComplex.XIsoOfEq, eqToIso_refl, Iso.refl_hom, Category.id_comp] at hZ
  exact ⟨quaternionRat_not_comm, projResP, projResQ, ε, ε', hε, hε', hP₀, hQ₀, hP, hQ, hPproj,
    hQproj, hε0, hε'0, hIso0, e, hZ⟩

end ProjectiveWitnesses

section InjectiveWitnesses

/-- Non-degenerate joint intended-domain witness over the non-commutative division ring `ℍ[ℚ]` at
truncation length `n = 2`, satisfying all hypotheses and conclusions of
`mannanInjectiveStabilization` and `mannanInjectiveStabilizationOfLinearEquiv` with nonzero
differentials and non-isomorphic complexes `I.X 0 ≇ J.X 0`, `I.X 1 ≇ J.X 1`. -/
theorem mannanInjectiveStabilization_witness_pos :
    (∃ a b : ℍ[ℚ], a * b ≠ b * a) ∧
    ∃ (I J : CochainComplex (ModuleCat.{0} (ℍ[ℚ])ᵐᵒᵖ) ℕ)
      (η : ℍ[ℚ] →ₗ[(ℍ[ℚ])ᵐᵒᵖ] I.X 0) (η' : ℍ[ℚ] →ₗ[(ℍ[ℚ])ᵐᵒᵖ] J.X 0)
      (eI : ℍ[ℚ] ≃ₗ[(ℍ[ℚ])ᵐᵒᵖ] LinearMap.ker (I.d 0 1).hom)
      (eJ : ℍ[ℚ] ≃ₗ[(ℍ[ℚ])ᵐᵒᵖ] LinearMap.ker (J.d 0 1).hom),
      Function.Injective η ∧ Function.Injective η' ∧
      (0 < 2 → LinearMap.range η = LinearMap.ker (I.d 0 1).hom) ∧
      (0 < 2 → LinearMap.range η' = LinearMap.ker (J.d 0 1).hom) ∧
      (∀ k, 1 ≤ k → k < 2 →
        LinearMap.range (I.d (k - 1) k).hom = LinearMap.ker (I.d k (k + 1)).hom) ∧
      (∀ k, 1 ≤ k → k < 2 →
        LinearMap.range (J.d (k - 1) k).hom = LinearMap.ker (J.d k (k + 1)).hom) ∧
      (∀ i ≤ 2, Module.Injective (ℍ[ℚ])ᵐᵒᵖ (I.X i)) ∧
      (∀ i ≤ 2, Module.Injective (ℍ[ℚ])ᵐᵒᵖ (J.X i)) ∧
      η ≠ 0 ∧ η' ≠ 0 ∧ I.d 0 1 ≠ 0 ∧ I.d 1 2 ≠ 0 ∧ J.d 0 1 ≠ 0 ∧ J.d 1 2 ≠ 0 ∧
      IsEmpty (I.X 0 ≅ J.X 0) ∧ IsEmpty (I.X 1 ≅ J.X 1) ∧
      (∀ i ≤ 2,
        Module.Injective (ℍ[ℚ])ᵐᵒᵖ ↥(stabilizeAltObj I.X J.X i) ∧
          Module.Injective (ℍ[ℚ])ᵐᵒᵖ ↥(stabilizeAltObj J.X I.X i)) ∧
      (∃ e : HomotopyEquiv (stabilizeTopCochain I 2 (stabilizeAltObj J.X I.X 2))
          (stabilizeTopCochain J 2 (stabilizeAltObj I.X J.X 2)),
        ModuleCat.ofHom η ≫
            (stabilizeTopCochainXIsoLt I 2 (stabilizeAltObj J.X I.X 2) (by decide)).inv ≫
            e.hom.f 0 =
          ModuleCat.ofHom η' ≫
            (stabilizeTopCochainXIsoLt J 2 (stabilizeAltObj I.X J.X 2) (by decide)).inv ∧
        ModuleCat.ofHom η' ≫
            (stabilizeTopCochainXIsoLt J 2 (stabilizeAltObj I.X J.X 2) (by decide)).inv ≫
            e.inv.f 0 =
          ModuleCat.ofHom η ≫
            (stabilizeTopCochainXIsoLt I 2 (stabilizeAltObj J.X I.X 2) (by decide)).inv) ∧
      (∃ e : HomotopyEquiv (stabilizeTopCochain I 2 (stabilizeAltObj J.X I.X 2))
          (stabilizeTopCochain J 2 (stabilizeAltObj I.X J.X 2)),
        ModuleCat.ofHom ((LinearMap.ker (I.d 0 1).hom).subtype ∘ₗ eI.toLinearMap) ≫
            (stabilizeTopCochainXIsoLt I 2 (stabilizeAltObj J.X I.X 2) (by decide)).inv ≫
            e.hom.f 0 =
          ModuleCat.ofHom ((LinearMap.ker (J.d 0 1).hom).subtype ∘ₗ eJ.toLinearMap) ≫
            (stabilizeTopCochainXIsoLt J 2 (stabilizeAltObj I.X J.X 2) (by decide)).inv) := by
  let η : ℍ[ℚ] →ₗ[(ℍ[ℚ])ᵐᵒᵖ] injResI.X 0 := LinearMap.inl (ℍ[ℚ])ᵐᵒᵖ ℍ[ℚ] ℍ[ℚ]
  let η' : ℍ[ℚ] →ₗ[(ℍ[ℚ])ᵐᵒᵖ] injResJ.X 0 := LinearMap.inl (ℍ[ℚ])ᵐᵒᵖ ℍ[ℚ] (ℍ[ℚ] × ℍ[ℚ])
  have hη : Function.Injective η := LinearMap.inl_injective
  have hη' : Function.Injective η' := LinearMap.inl_injective
  have hId01 : injResI.d 0 1 = injResDI 0 := CochainComplex.of_d injResObjI injResDI 0
  have hId12 : injResI.d 1 2 = injResDI 1 := CochainComplex.of_d injResObjI injResDI 1
  have hJd01 : injResJ.d 0 1 = injResDJ 0 := CochainComplex.of_d injResObjJ injResDJ 0
  have hJd12 : injResJ.d 1 2 = injResDJ 1 := CochainComplex.of_d injResObjJ injResDJ 1
  have hI₀ : 0 < 2 → LinearMap.range η = LinearMap.ker (injResI.d 0 1).hom := fun _ ↦ by
    rw [hId01]
    ext ⟨x, y⟩
    refine ⟨?_, fun hy ↦ ⟨x, ?_⟩⟩
    · rintro ⟨a, h⟩
      exact Prod.ext (congrArg Prod.snd h).symm rfl
    · exact Prod.ext rfl (congrArg Prod.fst hy).symm
  have hJ₀ : 0 < 2 → LinearMap.range η' = LinearMap.ker (injResJ.d 0 1).hom := fun _ ↦ by
    rw [hJd01]
    ext ⟨x, y, z⟩
    refine ⟨?_, fun hv ↦ ?_⟩
    · rintro ⟨a, h⟩
      rw [← h]
      rfl
    · have hy : y = 0 := congrArg Prod.fst hv
      have hz : z = 0 := congrArg (fun p ↦ p.2.1) hv
      exact ⟨x, Prod.ext rfl (Prod.ext hy.symm hz.symm)⟩
  let eI : ℍ[ℚ] ≃ₗ[(ℍ[ℚ])ᵐᵒᵖ] LinearMap.ker (injResI.d 0 1).hom :=
    { toFun := fun x ↦ ⟨η x, by rw [← hI₀ (by decide)]; exact ⟨x, rfl⟩⟩
      invFun := fun v ↦ v.1.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨x, y⟩, hv⟩ ↦ by
        have hv' : (injResI.d 0 1).hom (x, y) = 0 := hv
        rw [hId01] at hv'
        have hy : y = 0 := congrArg Prod.fst hv'
        subst hy
        rfl
      map_add' := fun _ _ ↦ Subtype.ext (Prod.ext rfl (add_zero 0).symm)
      map_smul' := fun r _ ↦ Subtype.ext (Prod.ext rfl (smul_zero r).symm) }
  let eJ : ℍ[ℚ] ≃ₗ[(ℍ[ℚ])ᵐᵒᵖ] LinearMap.ker (injResJ.d 0 1).hom :=
    { toFun := fun x ↦ ⟨η' x, by rw [← hJ₀ (by decide)]; exact ⟨x, rfl⟩⟩
      invFun := fun v ↦ v.1.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨x, y, z⟩, hv⟩ ↦ by
        have hv' : (injResJ.d 0 1).hom (x, (y, z)) = 0 := hv
        rw [hJd01] at hv'
        have hy : y = 0 := congrArg Prod.fst hv'
        have hz : z = 0 := congrArg (fun p ↦ p.2.1) hv'
        subst hy hz
        rfl
      map_add' := fun _ _ ↦
        Subtype.ext (Prod.ext rfl (Prod.ext (add_zero 0).symm (add_zero 0).symm))
      map_smul' := fun r _ ↦
        Subtype.ext (Prod.ext rfl (Prod.ext (smul_zero r).symm (smul_zero r).symm)) }
  have hI : ∀ k, 1 ≤ k → k < 2 →
      LinearMap.range (injResI.d (k - 1) k).hom = LinearMap.ker (injResI.d k (k + 1)).hom := by
    intro k hk1 hk2
    have hk : k = 1 := by omega
    subst hk
    rw [hId01, hId12]
    ext ⟨x, y⟩
    refine ⟨?_, fun hy ↦ ⟨(0, x), ?_⟩⟩
    · rintro ⟨⟨a, b⟩, h⟩
      exact (congrArg Prod.snd h).symm
    · exact Prod.ext rfl hy.symm
  have hJ : ∀ k, 1 ≤ k → k < 2 →
      LinearMap.range (injResJ.d (k - 1) k).hom = LinearMap.ker (injResJ.d k (k + 1)).hom := by
    intro k hk1 hk2
    have hk : k = 1 := by omega
    subst hk
    rw [hJd01, hJd12]
    ext ⟨u, v, w⟩
    refine ⟨?_, fun hw ↦ ⟨(0, (u, v)), ?_⟩⟩
    · rintro ⟨a, h⟩
      rw [← h]
      rfl
    · exact Prod.ext rfl (Prod.ext rfl hw.symm)
  have hIinj : ∀ i ≤ 2, Module.Injective (ℍ[ℚ])ᵐᵒᵖ (injResI.X i) := fun _ _ ↦
    divisionRing_module_injective (ℍ[ℚ])ᵐᵒᵖ _
  have hJinj : ∀ i ≤ 2, Module.Injective (ℍ[ℚ])ᵐᵒᵖ (injResJ.X i) := fun _ _ ↦
    divisionRing_module_injective (ℍ[ℚ])ᵐᵒᵖ _
  have hη0 : η ≠ 0 := fun h ↦ one_ne_zero (congrArg (fun f ↦ (f 1).1) h)
  have hη'0 : η' ≠ 0 := fun h ↦ one_ne_zero (congrArg (fun f ↦ (f 1).1) h)
  have hId0 : injResI.d 0 1 ≠ 0 := fun h ↦ by
    rw [hId01] at h
    exact one_ne_zero (congrArg (fun f ↦ (f.hom (0, 1)).1) h)
  have hId1 : injResI.d 1 2 ≠ 0 := fun h ↦ by
    rw [hId12] at h
    have h1 : (1 : ℍ[ℚ]) = 0 :=
      congrArg (fun f ↦ (f.hom ((0, 1) : ℍ[ℚ] × ℍ[ℚ]) : ℍ[ℚ])) h
    exact one_ne_zero h1
  have hJd0 : injResJ.d 0 1 ≠ 0 := fun h ↦ by
    rw [hJd01] at h
    exact one_ne_zero (congrArg (fun f ↦ (f.hom (0, (1, 0))).1) h)
  have hJd1 : injResJ.d 1 2 ≠ 0 := fun h ↦ by
    rw [hJd12] at h
    have h1 : (1 : ℍ[ℚ]) = 0 :=
      congrArg (fun f ↦ (f.hom ((0, (0, 1)) : ℍ[ℚ] × (ℍ[ℚ] × ℍ[ℚ])) : ℍ[ℚ])) h
    exact one_ne_zero h1
  have hIso0 : IsEmpty (injResI.X 0 ≅ injResJ.X 0) := pair_not_iso_triple
  have hIso1 : IsEmpty (injResI.X 1 ≅ injResJ.X 1) := pair_not_iso_triple
  obtain ⟨hAlt, e₁, hPos, _⟩ :=
    mannanInjectiveStabilization injResI injResJ 2 η η' hη hη' hI₀ hJ₀ hI hJ hIinj hJinj
  obtain ⟨_, e₂, hLin⟩ :=
    mannanInjectiveStabilizationOfLinearEquiv injResI injResJ (by decide) eI eJ hI hJ hIinj hJinj
  exact ⟨quaternionRat_not_comm, injResI, injResJ, η, η', eI, eJ, hη, hη', hI₀, hJ₀, hI, hJ,
    hIinj, hJinj, hη0, hη'0, hId0, hId1, hJd0, hJd1, hIso0, hIso1, hAlt, ⟨e₁, hPos (by decide)⟩,
    ⟨e₂, hLin.1⟩⟩

/-- Dual boundary intended-domain witness over `ℍ[ℚ]` at truncation length `n = 0`, verifying
joint satisfiability of `mannanInjectiveStabilization` with non-isomorphic degree-`0` injective
modules `I.X 0 ≇ J.X 0`. -/
theorem mannanInjectiveStabilization_witness_zero :
    (∃ a b : ℍ[ℚ], a * b ≠ b * a) ∧
    ∃ (I J : CochainComplex (ModuleCat.{0} (ℍ[ℚ])ᵐᵒᵖ) ℕ)
      (η : ℍ[ℚ] →ₗ[(ℍ[ℚ])ᵐᵒᵖ] I.X 0) (η' : ℍ[ℚ] →ₗ[(ℍ[ℚ])ᵐᵒᵖ] J.X 0),
      Function.Injective η ∧ Function.Injective η' ∧
      (0 < 0 → LinearMap.range η = LinearMap.ker (I.d 0 1).hom) ∧
      (0 < 0 → LinearMap.range η' = LinearMap.ker (J.d 0 1).hom) ∧
      (∀ k, 1 ≤ k → k < 0 →
        LinearMap.range (I.d (k - 1) k).hom = LinearMap.ker (I.d k (k + 1)).hom) ∧
      (∀ k, 1 ≤ k → k < 0 →
        LinearMap.range (J.d (k - 1) k).hom = LinearMap.ker (J.d k (k + 1)).hom) ∧
      (∀ i ≤ 0, Module.Injective (ℍ[ℚ])ᵐᵒᵖ (I.X i)) ∧
      (∀ i ≤ 0, Module.Injective (ℍ[ℚ])ᵐᵒᵖ (J.X i)) ∧
      η ≠ 0 ∧ η' ≠ 0 ∧ IsEmpty (I.X 0 ≅ J.X 0) ∧
      ∃ e : HomotopyEquiv (stabilizeTopCochain I 0 (stabilizeAltObj J.X I.X 0))
          (stabilizeTopCochain J 0 (stabilizeAltObj I.X J.X 0)),
        ModuleCat.ofHom η ≫ biprod.inl ≫
            (stabilizeTopCochainXIsoEq I 0 (stabilizeAltObj J.X I.X 0)).inv ≫ e.hom.f 0 =
          ModuleCat.ofHom η' ≫ biprod.inl ≫
            (stabilizeTopCochainXIsoEq J 0 (stabilizeAltObj I.X J.X 0)).inv ∧
        ModuleCat.ofHom η' ≫ biprod.inl ≫
            (stabilizeTopCochainXIsoEq J 0 (stabilizeAltObj I.X J.X 0)).inv ≫ e.inv.f 0 =
          ModuleCat.ofHom η ≫ biprod.inl ≫
            (stabilizeTopCochainXIsoEq I 0 (stabilizeAltObj J.X I.X 0)).inv := by
  let η : ℍ[ℚ] →ₗ[(ℍ[ℚ])ᵐᵒᵖ] injResI.X 0 := LinearMap.inl (ℍ[ℚ])ᵐᵒᵖ ℍ[ℚ] ℍ[ℚ]
  let η' : ℍ[ℚ] →ₗ[(ℍ[ℚ])ᵐᵒᵖ] injResJ.X 0 := LinearMap.inl (ℍ[ℚ])ᵐᵒᵖ ℍ[ℚ] (ℍ[ℚ] × ℍ[ℚ])
  have hη : Function.Injective η := LinearMap.inl_injective
  have hη' : Function.Injective η' := LinearMap.inl_injective
  have hI₀ : 0 < 0 → LinearMap.range η = LinearMap.ker (injResI.d 0 1).hom :=
    fun h ↦ absurd h (by decide)
  have hJ₀ : 0 < 0 → LinearMap.range η' = LinearMap.ker (injResJ.d 0 1).hom :=
    fun h ↦ absurd h (by decide)
  have hI : ∀ k, 1 ≤ k → k < 0 →
      LinearMap.range (injResI.d (k - 1) k).hom = LinearMap.ker (injResI.d k (k + 1)).hom :=
    fun _ _ h ↦ absurd h (Nat.not_lt_zero _)
  have hJ : ∀ k, 1 ≤ k → k < 0 →
      LinearMap.range (injResJ.d (k - 1) k).hom = LinearMap.ker (injResJ.d k (k + 1)).hom :=
    fun _ _ h ↦ absurd h (Nat.not_lt_zero _)
  have hIinj : ∀ i ≤ 0, Module.Injective (ℍ[ℚ])ᵐᵒᵖ (injResI.X i) := fun _ _ ↦
    divisionRing_module_injective (ℍ[ℚ])ᵐᵒᵖ _
  have hJinj : ∀ i ≤ 0, Module.Injective (ℍ[ℚ])ᵐᵒᵖ (injResJ.X i) := fun _ _ ↦
    divisionRing_module_injective (ℍ[ℚ])ᵐᵒᵖ _
  have hη0 : η ≠ 0 := fun h ↦ one_ne_zero (congrArg (fun f ↦ (f 1).1) h)
  have hη'0 : η' ≠ 0 := fun h ↦ one_ne_zero (congrArg (fun f ↦ (f 1).1) h)
  have hIso0 : IsEmpty (injResI.X 0 ≅ injResJ.X 0) := pair_not_iso_triple
  obtain ⟨_, e, _, hZero⟩ :=
    mannanInjectiveStabilization injResI injResJ 0 η η' hη hη' hI₀ hJ₀ hI hJ hIinj hJinj
  have hZ := hZero rfl
  simp only [HomologicalComplex.XIsoOfEq, eqToIso_refl, Iso.refl_hom, Category.id_comp,
    Category.comp_id] at hZ
  exact ⟨quaternionRat_not_comm, injResI, injResJ, η, η', hη, hη', hI₀, hJ₀, hI, hJ, hIinj,
    hJinj, hη0, hη'0, hIso0, e, hZ⟩

end InjectiveWitnesses

end Papers.arxiv_2308_11871
