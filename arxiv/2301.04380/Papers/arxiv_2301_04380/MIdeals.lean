module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charalampos Magiatis, "Ideals with
   approximate unit in semicrossed products", arXiv:2301.04380,
   https://arxiv.org/abs/2301.04380v1, DOI: https://doi.org/10.4153/s0008439523000711. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.MStructure
public import Papers.arxiv_2301_04380.TwoSidedApproximateUnit

import PaperLib.Analysis.Normed.MStructureTransport
import PaperLib.Analysis.OperatorAlgebras.EffrosRuan

/-!
# $M$-Ideals in Unital Semicrossed Products

Characterization of $M$-ideals among associated ideals $\mathcal{I} \sim \{X_n\}_{n=0}^\infty$
of a unital semicrossed product $C(X) \times_\phi \mathbb{Z}_+$ (`[CompactSpace X]`), via the
Effros--Ruan $M$-ideal theorem and isometric transport, together with a concrete $M$-ideal
witness on `(OnePoint ℤ, onePointIntShiftHomeo)`, formalized in Lean with standard axioms:

1. **General Effros--Ruan transfer**: For any associated ideal `I ~ {Xₙ}` of
   `SemicrossedProduct X φ hφ` with `X` compact Hausdorff, `I.toSubmodule.IsMIdeal` holds if and
   only if `I` admits a contractive (equivalently, bounded) two-sided approximate unit
   (`isMIdeal_iff_hasContractiveApproximateUnit_of_isAssociatedIdeal`,
   `isMIdeal_iff_hasBoundedApproximateUnit_of_isAssociatedIdeal`).
2. **Corollary 2.7**: Under a proper continuous surjection `φ : X → X` on a
   compact Hausdorff space `X`, for every nonzero associated ideal `I ~ {Xₙ}`, the following are
   equivalent (`isMIdeal_tfae` and pairwise equivalences):
   - `I.toSubmodule.IsMIdeal`;
   - `I` has a bounded (equivalently, contractive) two-sided approximate unit;
   - `X_seq n = X_seq (n + 1)` for all `n : ℕ` and
     `φ '' (Set.univ \ X_seq 0) = Set.univ \ X_seq 0`.
3. **Concrete $M$-ideal witness**: On the infinite compact Hausdorff space `OnePoint ℤ` with
   shift homeomorphism `onePointIntShiftHomeo`, `onePointC0Ideal` is a nonzero proper $M$-ideal
   (`isMIdeal_onePointC0Ideal`, `onePointC0Ideal_mIdeal_witness`).

## Main declarations (in `Papers.arxiv_2301_04380.SemicrossedProduct`)

- `isMIdeal_iff_hasContractiveApproximateUnit_of_isAssociatedIdeal`
- `isMIdeal_iff_hasBoundedApproximateUnit_of_isAssociatedIdeal`
- `isMIdeal_tfae`
- `isMIdeal_iff_hasBoundedApproximateUnit`
- `isMIdeal_iff_hasContractiveApproximateUnit`
- `isMIdeal_iff_forall_eq_succ_and_image_compl`
- `isMIdeal_onePointC0Ideal`
- `onePointC0Ideal_mIdeal_witness`

## Source correspondence

- `main.tex` (`arXiv:2301.04380v1`), Section 2 (`lines 344–357`):
  - `lines 344–346` (Effros--Ruan reduction on associated ideals):
    `isMIdeal_iff_hasContractiveApproximateUnit_of_isAssociatedIdeal`,
    `isMIdeal_iff_hasBoundedApproximateUnit_of_isAssociatedIdeal`.
  -  (`lines 350–357`, Corollary 2.7):
    `isMIdeal_tfae`, `isMIdeal_iff_hasBoundedApproximateUnit`,
    `isMIdeal_iff_hasContractiveApproximateUnit`,
    `isMIdeal_iff_forall_eq_succ_and_image_compl`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2301_04380

open Filter Set
open scoped Topology OnePoint

universe u

namespace SemicrossedProduct

section MIdeals

variable {X : Type u} [TopologicalSpace X] [CompactSpace X] {φ : X → X}

private def pushToUnitalSubalgebra (hφ : IsProperMap φ)
    (I : NonUnitalSubalgebra ℂ (SemicrossedProduct X φ hφ)) :
    NonUnitalSubalgebra ℂ ↥(semicrossedUnitalSubalgebra X φ hφ) where
  carrier := {y | (unitalLinearIsometryEquiv hφ).symm y ∈ I}
  zero_mem' := by change (unitalLinearIsometryEquiv hφ).symm 0 ∈ I; rw [map_zero]; exact I.zero_mem
  add_mem' {a b} ha hb := by
    change (unitalLinearIsometryEquiv hφ).symm (a + b) ∈ I
    rw [map_add]
    exact I.add_mem ha hb
  mul_mem' {a b} ha hb := by
    change (unitalLinearIsometryEquiv hφ).symm (a * b) ∈ I
    exact I.mul_mem ha hb
  smul_mem' c {a} ha := by
    change (unitalLinearIsometryEquiv hφ).symm (c • a) ∈ I
    rw [map_smul]
    exact I.smul_mem c ha

private lemma pushToUnitalSubalgebra_toSubmodule (hφ : IsProperMap φ)
    (I : NonUnitalSubalgebra ℂ (SemicrossedProduct X φ hφ)) :
    (pushToUnitalSubalgebra hφ I).toSubmodule =
      I.toSubmodule.map
        (unitalLinearIsometryEquiv hφ :
          SemicrossedProduct X φ hφ →ₗ[ℂ] ↥(semicrossedUnitalSubalgebra X φ hφ)) := by
  ext y
  change (unitalLinearIsometryEquiv hφ).symm y ∈ I ↔
    ∃ x ∈ I, (unitalLinearIsometryEquiv hφ :
      SemicrossedProduct X φ hφ →ₗ[ℂ] ↥(semicrossedUnitalSubalgebra X φ hφ)) x = y
  refine ⟨fun hy ↦ ⟨(unitalLinearIsometryEquiv hφ).symm y, hy,
      (unitalLinearIsometryEquiv hφ).apply_symm_apply y⟩, ?_⟩
  rintro ⟨x, hx, rfl⟩
  change (unitalLinearIsometryEquiv hφ).symm (unitalLinearIsometryEquiv hφ x) ∈ I
  rwa [(unitalLinearIsometryEquiv hφ).symm_apply_apply]

private def idealPushLIE (hφ : IsProperMap φ)
    (I : NonUnitalSubalgebra ℂ (SemicrossedProduct X φ hφ)) :
    ↥I ≃ₗᵢ[ℂ] ↥(pushToUnitalSubalgebra hφ I) where
  toFun a := ⟨unitalLinearIsometryEquiv hφ a.1, by
    change (unitalLinearIsometryEquiv hφ).symm (unitalLinearIsometryEquiv hφ a.1) ∈ I
    rw [(unitalLinearIsometryEquiv hφ).symm_apply_apply]; exact a.2⟩
  invFun b := ⟨(unitalLinearIsometryEquiv hφ).symm b.1, b.2⟩
  left_inv _ := Subtype.ext ((unitalLinearIsometryEquiv hφ).symm_apply_apply _)
  right_inv _ := Subtype.ext ((unitalLinearIsometryEquiv hφ).apply_symm_apply _)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

private lemma idealPushLIE_mul (hφ : IsProperMap φ)
    (I : NonUnitalSubalgebra ℂ (SemicrossedProduct X φ hφ)) (a b : ↥I) :
    idealPushLIE hφ I (a * b) = idealPushLIE hφ I a * idealPushLIE hφ I b := by
  apply Subtype.ext
  apply Subtype.ext
  exact toCLM_mul hφ a.1 b.1

private lemma pushToUnitalSubalgebra_isMIdeal (hφ : IsProperMap φ)
    (I : NonUnitalSubalgebra ℂ (SemicrossedProduct X φ hφ)) :
    I.toSubmodule.IsMIdeal ↔ (pushToUnitalSubalgebra hφ I).toSubmodule.IsMIdeal := by
  have hmap := (unitalLinearIsometryEquiv hφ).isMIdeal_map (J := I.toSubmodule)
  rw [← pushToUnitalSubalgebra_toSubmodule hφ I] at hmap
  exact hmap.symm

private lemma pushToUnitalSubalgebra_hasContractiveApproximateUnit (hφ : IsProperMap φ)
    (I : NonUnitalSubalgebra ℂ (SemicrossedProduct X φ hφ)) :
    NormedRing.HasContractiveApproximateUnit ↥I ↔
      NormedRing.HasContractiveApproximateUnit ↥(pushToUnitalSubalgebra hφ I) :=
  LinearIsometryEquiv.hasContractiveApproximateUnit_iff (idealPushLIE hφ I)
    (idealPushLIE_mul hφ I)

private lemma unitalLinearIsometryEquiv_symm_mul (hφ : IsProperMap φ)
    (a b : ↥(semicrossedUnitalSubalgebra X φ hφ)) :
    (unitalLinearIsometryEquiv hφ).symm (a * b) =
      (unitalLinearIsometryEquiv hφ).symm a * (unitalLinearIsometryEquiv hφ).symm b :=
  toCLM_injective hφ (by
    rw [unitalLinearIsometryEquiv_symm_apply, toCLM_mul,
      unitalLinearIsometryEquiv_symm_apply, unitalLinearIsometryEquiv_symm_apply]
    rfl)

private lemma pushToUnitalSubalgebra_isClosed (hφ : IsProperMap φ)
    {I : NonUnitalSubalgebra ℂ (SemicrossedProduct X φ hφ)}
    (hI_closed : IsClosed (I : Set (SemicrossedProduct X φ hφ))) :
    IsClosed ((pushToUnitalSubalgebra hφ I :
      NonUnitalSubalgebra ℂ ↥(semicrossedUnitalSubalgebra X φ hφ)) :
      Set ↥(semicrossedUnitalSubalgebra X φ hφ)) := by
  have hset : ((pushToUnitalSubalgebra hφ I :
      NonUnitalSubalgebra ℂ ↥(semicrossedUnitalSubalgebra X φ hφ)) :
      Set ↥(semicrossedUnitalSubalgebra X φ hφ)) =
      (unitalLinearIsometryEquiv hφ).symm ⁻¹' (I : Set (SemicrossedProduct X φ hφ)) := rfl
  rw [hset]
  exact hI_closed.preimage (unitalLinearIsometryEquiv hφ).symm.continuous

private lemma pushToUnitalSubalgebra_twoSided (hφ : IsProperMap φ)
    {I : NonUnitalSubalgebra ℂ (SemicrossedProduct X φ hφ)}
    (hI_ideal : ∀ a ∈ I, ∀ b : SemicrossedProduct X φ hφ, a * b ∈ I ∧ b * a ∈ I) :
    ∀ a ∈ pushToUnitalSubalgebra hφ I, ∀ b : ↥(semicrossedUnitalSubalgebra X φ hφ),
      a * b ∈ pushToUnitalSubalgebra hφ I ∧ b * a ∈ pushToUnitalSubalgebra hφ I := by
  intro a ha b
  change (unitalLinearIsometryEquiv hφ).symm (a * b) ∈ I ∧
    (unitalLinearIsometryEquiv hφ).symm (b * a) ∈ I
  rw [unitalLinearIsometryEquiv_symm_mul, unitalLinearIsometryEquiv_symm_mul]
  exact hI_ideal ((unitalLinearIsometryEquiv hφ).symm a) ha ((unitalLinearIsometryEquiv hφ).symm b)

private lemma effrosRuan_semicrossed (hφ : IsProperMap φ)
    (J : NonUnitalSubalgebra ℂ ↥(semicrossedUnitalSubalgebra X φ hφ)) :
    J.toSubmodule.IsMIdeal ↔
      IsClosed (J : Set ↥(semicrossedUnitalSubalgebra X φ hφ)) ∧
        (∀ a ∈ J, ∀ b : ↥(semicrossedUnitalSubalgebra X φ hφ), a * b ∈ J ∧ b * a ∈ J) ∧
        NormedRing.HasContractiveApproximateUnit ↥J :=
  Subalgebra.isMIdeal_iff_isClosedTwoSidedIdeal_and_hasContractiveApproximateUnit
    (semicrossedUnitalSubalgebra X φ hφ) J

private lemma isMIdeal_iff_hasContractiveApproximateUnit_aux (hφ : IsProperMap φ)
    {I : NonUnitalSubalgebra ℂ (SemicrossedProduct X φ hφ)}
    (hI_closed : IsClosed (I : Set (SemicrossedProduct X φ hφ)))
    (hI_ideal : ∀ a ∈ I, ∀ b : SemicrossedProduct X φ hφ, a * b ∈ I ∧ b * a ∈ I) :
    I.toSubmodule.IsMIdeal ↔ NormedRing.HasContractiveApproximateUnit ↥I := by
  refine (pushToUnitalSubalgebra_isMIdeal hφ I).trans
    ((effrosRuan_semicrossed hφ (pushToUnitalSubalgebra hφ I)).trans ?_)
  refine ⟨fun ⟨_, _, h⟩ ↦ (pushToUnitalSubalgebra_hasContractiveApproximateUnit hφ I).mpr h,
    fun h ↦ ⟨pushToUnitalSubalgebra_isClosed hφ hI_closed,
      pushToUnitalSubalgebra_twoSided hφ hI_ideal,
      (pushToUnitalSubalgebra_hasContractiveApproximateUnit hφ I).mp h⟩⟩

/-- When `X` is compact, an associated ideal `I ~ {Xₙ}` of `SemicrossedProduct X φ hφ`
is an $M$-ideal if and only if it admits a contractive two-sided approximate unit. -/
theorem isMIdeal_iff_hasContractiveApproximateUnit_of_isAssociatedIdeal (hφ : IsProperMap φ)
    {I : NonUnitalSubalgebra ℂ (SemicrossedProduct X φ hφ)} {X_seq : ℕ → Set X}
    (hI : IsAssociatedIdeal hφ I X_seq) :
    I.toSubmodule.IsMIdeal ↔ NormedRing.HasContractiveApproximateUnit ↥I := by
  obtain ⟨hX, rfl⟩ := hI
  exact isMIdeal_iff_hasContractiveApproximateUnit_aux hφ
    (isClosed_idealOfSetSeq hφ hX)
    (fun a ha b ↦ ⟨mul_mem_right_idealOfSetSeq hφ hX ha b,
      mul_mem_left_idealOfSetSeq hφ hX ha b⟩)

variable [T2Space X]

/-- When `X` is compact Hausdorff, an associated ideal `I ~ {Xₙ}` of `SemicrossedProduct X φ hφ`
is an $M$-ideal if and only if it admits a bounded two-sided approximate unit. -/
theorem isMIdeal_iff_hasBoundedApproximateUnit_of_isAssociatedIdeal (hφ : IsProperMap φ)
    {I : NonUnitalSubalgebra ℂ (SemicrossedProduct X φ hφ)} {X_seq : ℕ → Set X}
    (hI : IsAssociatedIdeal hφ I X_seq) :
    I.toSubmodule.IsMIdeal ↔ NormedRing.HasBoundedApproximateUnit ↥I :=
  (isMIdeal_iff_hasContractiveApproximateUnit_of_isAssociatedIdeal hφ hI).trans
    (hasContractiveApproximateUnit_iff_hasBoundedApproximateUnit hφ hI)

/-- **Corollary 2.7, TFAE**: for a nonzero associated ideal `I ~ {Xₙ}` of the
unital semicrossed product `SemicrossedProduct X φ hφ` (`X` compact Hausdorff, `φ` proper
surjective), the following are equivalent:
1. `I` is an $M$-ideal;
2. `I` has a bounded two-sided approximate unit;
3. `I` has a contractive two-sided approximate unit;
4. `X_seq n = X_seq (n + 1)` for all `n : ℕ` and
   `φ '' (Set.univ \ X_seq 0) = Set.univ \ X_seq 0`. -/
theorem isMIdeal_tfae (hφ : IsProperMap φ) (hφ_surj : Function.Surjective φ)
    {I : NonUnitalSubalgebra ℂ (SemicrossedProduct X φ hφ)} {X_seq : ℕ → Set X}
    (hI : IsAssociatedIdeal hφ I X_seq) (hI_ne : I ≠ ⊥) :
    List.TFAE
      [I.toSubmodule.IsMIdeal,
       NormedRing.HasBoundedApproximateUnit ↥I,
       NormedRing.HasContractiveApproximateUnit ↥I,
       (∀ n : ℕ, X_seq n = X_seq (n + 1)) ∧
         φ '' (Set.univ \ X_seq 0) = Set.univ \ X_seq 0] := by
  have h12 : I.toSubmodule.IsMIdeal ↔ NormedRing.HasBoundedApproximateUnit ↥I :=
    isMIdeal_iff_hasBoundedApproximateUnit_of_isAssociatedIdeal hφ hI
  have h23 :
      NormedRing.HasBoundedApproximateUnit ↥I ↔ NormedRing.HasContractiveApproximateUnit ↥I :=
    (hasContractiveApproximateUnit_iff_hasBoundedApproximateUnit hφ hI).symm
  have h34 :
      NormedRing.HasContractiveApproximateUnit ↥I ↔
        (∀ n : ℕ, X_seq n = X_seq (n + 1)) ∧ φ '' (Set.univ \ X_seq 0) = Set.univ \ X_seq 0 :=
    hasContractiveApproximateUnit_iff hφ hφ_surj hI hI_ne
  tfae_have 1 ↔ 2 := h12
  tfae_have 2 ↔ 3 := h23
  tfae_have 3 ↔ 4 := h34
  tfae_finish

/-- Equivalence between being an $M$-ideal and having a bounded two-sided approximate unit
(Corollary 2.7). -/
theorem isMIdeal_iff_hasBoundedApproximateUnit (hφ : IsProperMap φ)
    (hφ_surj : Function.Surjective φ)
    {I : NonUnitalSubalgebra ℂ (SemicrossedProduct X φ hφ)} {X_seq : ℕ → Set X}
    (hI : IsAssociatedIdeal hφ I X_seq) (hI_ne : I ≠ ⊥) :
    I.toSubmodule.IsMIdeal ↔ NormedRing.HasBoundedApproximateUnit ↥I :=
  (isMIdeal_tfae hφ hφ_surj hI hI_ne).out 1 2

/-- Equivalence between being an $M$-ideal and having a contractive two-sided approximate unit
(Corollary 2.7). -/
theorem isMIdeal_iff_hasContractiveApproximateUnit (hφ : IsProperMap φ)
    (hφ_surj : Function.Surjective φ)
    {I : NonUnitalSubalgebra ℂ (SemicrossedProduct X φ hφ)} {X_seq : ℕ → Set X}
    (hI : IsAssociatedIdeal hφ I X_seq) (hI_ne : I ≠ ⊥) :
    I.toSubmodule.IsMIdeal ↔ NormedRing.HasContractiveApproximateUnit ↥I :=
  (isMIdeal_tfae hφ hφ_surj hI hI_ne).out 1 3

/-- Equivalence between being an $M$-ideal and invariance of `(X_seq, X \ X_seq 0)` (Corollary 2.7).
-/
theorem isMIdeal_iff_forall_eq_succ_and_image_compl (hφ : IsProperMap φ)
    (hφ_surj : Function.Surjective φ)
    {I : NonUnitalSubalgebra ℂ (SemicrossedProduct X φ hφ)} {X_seq : ℕ → Set X}
    (hI : IsAssociatedIdeal hφ I X_seq) (hI_ne : I ≠ ⊥) :
    I.toSubmodule.IsMIdeal ↔
      (∀ n : ℕ, X_seq n = X_seq (n + 1)) ∧
        φ '' (Set.univ \ X_seq 0) = Set.univ \ X_seq 0 :=
  (isMIdeal_iff_hasContractiveApproximateUnit hφ hφ_surj hI hI_ne).trans
    (hasContractiveApproximateUnit_iff hφ hφ_surj hI hI_ne)

end MIdeals

section OnePointMIdealWitness

/-- On the infinite compact Hausdorff dynamical system `(OnePoint ℤ, onePointIntShiftHomeo)`,
`onePointC0Ideal` is a nonzero proper $M$-ideal. -/
theorem isMIdeal_onePointC0Ideal : onePointC0Ideal.toSubmodule.IsMIdeal :=
  (isMIdeal_iff_hasContractiveApproximateUnit_of_isAssociatedIdeal
    onePointIntShiftHomeo.isProperMap isAssociatedIdeal_onePointC0Ideal).mpr
    hasContractiveApproximateUnit_onePointC0Ideal

/-- Joint non-vacuity witness on `(OnePoint ℤ, onePointIntShiftHomeo)` realizing all conclusions of
Corollary 2.7. -/
theorem onePointC0Ideal_mIdeal_witness :
    Infinite (OnePoint ℤ) ∧
      onePointC0Ideal ≠ ⊥ ∧
      onePointC0Ideal ≠ ⊤ ∧
      onePointC0Ideal.toSubmodule.IsMIdeal ∧
      NormedRing.HasContractiveApproximateUnit ↥onePointC0Ideal ∧
      NormedRing.HasBoundedApproximateUnit ↥onePointC0Ideal ∧
      (∀ n : ℕ, onePointInftyConstSeq n = onePointInftyConstSeq (n + 1)) ∧
      ⇑onePointIntShiftHomeo '' (Set.univ \ onePointInftyConstSeq 0) =
        Set.univ \ onePointInftyConstSeq 0 :=
  ⟨inferInstance, onePointC0Ideal_ne_bot, onePointC0Ideal_ne_top, isMIdeal_onePointC0Ideal,
    hasContractiveApproximateUnit_onePointC0Ideal, hasBoundedApproximateUnit_onePointC0Ideal,
    fun _ ↦ rfl, image_compl_onePointInftyConstSeq⟩

end OnePointMIdealWitness

end SemicrossedProduct

end Papers.arxiv_2301_04380
