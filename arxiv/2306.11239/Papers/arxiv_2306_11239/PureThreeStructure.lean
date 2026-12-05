module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogdan Chuzhinov, Andrey Vesnin,
   "Representations of flat virtual braids by automorphisms of free group", arXiv:2306.11239,
   https://arxiv.org/abs/2306.11239. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Coprod.Basic
public import Papers.arxiv_2306_11239.PurePresentation

import Mathlib.Tactic.Group
import TauCeti.GroupTheory.Presentation.Schreier.Presentation

/-!
# Three-Strand Structure of $FVP_3$, Strand Retraction to $\mathbb{F}_2$, and Decomposition of $X_3$

This module formalizes the three-generator presentation
$$FVP_3 \cong \langle a, b, c \mid [a, c] = 1 \rangle \cong \mathbb{Z}^2 * \mathbb{Z}$$
where $a = \lambda_{2,3}\lambda_{1,3}$, $b = \lambda_{2,3}$, and
$c = \lambda_{2,3}\lambda_{1,2}^{-1}$, the strand-forgetting retraction $FVP_n \to FVP_3$
together with the projection homomorphism $\psi_n : FVP_n \to \mathbb{F}_2$ sending
$a \mapsto x_0$, $b \mapsto x_1$, and $c \mapsto 1$, and the Reidemeister--Schreier free-product
decomposition
$$X_3 \cong (\mathbb{Z}^2 * \mathbb{F}_3) * \Gamma$$
where $\Gamma = \langle x, y, u, v, p, q \mid xy = uv, \, vu = pq, \, qp = yx \rangle$, in Lean
with standard axioms.

## Main declarations

- `Papers.arxiv_2306_11239.fvpThreeA`,
  `Papers.arxiv_2306_11239.fvpThreeB`,
  `Papers.arxiv_2306_11239.fvpThreeC`,
  `Papers.arxiv_2306_11239.fvpThreeEquiv`,
  `Papers.arxiv_2306_11239.fvpThreePresentedEquiv`: three-generator elements of $FVP_3$ and
  explicit group isomorphisms
  `FVP 3 ≃* (Multiplicative ℤ × Multiplicative ℤ) ∗ Multiplicative ℤ` and
  `FVPThreePresented ≃* FVP 3`.
- `Papers.arxiv_2306_11239.fvpRetractThree`,
  `Papers.arxiv_2306_11239.fvpThreePsi`,
  `Papers.arxiv_2306_11239.fvpToFreeGroupTwo`: strand-forgetting retraction
  `FVP n →* FVP 3` and homomorphism `FVP n →* FreeGroup (Fin 2)`.
- `Papers.arxiv_2306_11239.GammaGroup.mul_xy_eq_uv`,
  `Papers.arxiv_2306_11239.GammaGroup.mul_vu_eq_pq`,
  `Papers.arxiv_2306_11239.GammaGroup.mul_qp_eq_yx`: defining relations in `GammaGroup`.
- `Papers.arxiv_2306_11239.xThreeEquiv`: explicit free-product decomposition
  `XSubgroup 3 ≃* ((Multiplicative ℤ × Multiplicative ℤ) ∗ FreeGroup (Fin 3)) ∗ GammaGroup`.

## Source correspondence

- `main.tex` (`arXiv:2306.11239`):
  - Section 3: `fvpThreeA`, `fvpThreeB`, `fvpThreeC`, `fvpThreeEquiv`,
    `fvpThreePresentedEquiv`.
  - Section 3: `GammaGroup.mul_xy_eq_uv`, `GammaGroup.mul_vu_eq_pq`,
    `GammaGroup.mul_qp_eq_yx`, `xThreeEquiv`.
  - Section 4 (`\label{theorem3.2}` homomorphism $\psi$): `fvpThreePsi`, `fvpRetractThree`,
    `fvpToFreeGroupTwo`.

## Formalization Notes

None in the results formalized in this module.
-/

public section

open PaperLib.Braid
open PaperLib.Braid.FlatVirtualBraidGroup
open TauCeti.BraidGroup
open scoped Monoid.Coprod

namespace Papers.arxiv_2306_11239

/-! ### 1. Three-Generator Presentation of $FVP_3$ and Projection $\psi : FVP_n \to \mathbb{F}_2$ -/

section RankThreeFVP

/-- Pure generator $\lambda_{0,1} \in FVP_3$ ($1$-indexed $\lambda_{1,2}$). -/
noncomputable def fvpThreeLambda01 : FVP 3 :=
  ⟨lambda 0 1 (by decide), lambda_mem_FVP 0 1 (by decide)⟩

/-- Pure generator $\lambda_{0,2} \in FVP_3$ ($1$-indexed $\lambda_{1,3}$). -/
noncomputable def fvpThreeLambda02 : FVP 3 :=
  ⟨lambda 0 2 (by decide), lambda_mem_FVP 0 2 (by decide)⟩

/-- Pure generator $\lambda_{1,2} \in FVP_3$ ($1$-indexed $\lambda_{2,3}$). -/
noncomputable def fvpThreeLambda12 : FVP 3 :=
  ⟨lambda 1 2 (by decide), lambda_mem_FVP 1 2 (by decide)⟩

/-- Generator $a = \lambda_{2,3}\lambda_{1,3} \in FVP_3$
(0-indexed $\lambda_{1,2}\lambda_{0,2}$). -/
noncomputable def fvpThreeA : FVP 3 := fvpThreeLambda12 * fvpThreeLambda02

/-- Generator $b = \lambda_{2,3} \in FVP_3$ (0-indexed $\lambda_{1,2}$). -/
noncomputable def fvpThreeB : FVP 3 := fvpThreeLambda12

/-- Generator $c = \lambda_{2,3}\lambda_{1,2}^{-1} \in FVP_3$
(0-indexed $\lambda_{1,2}\lambda_{0,1}^{-1}$). -/
noncomputable def fvpThreeC : FVP 3 := fvpThreeLambda12 * fvpThreeLambda01⁻¹

lemma fvpThreeA_def : fvpThreeA = fvpThreeLambda12 * fvpThreeLambda02 := (rfl)
lemma fvpThreeB_def : fvpThreeB = fvpThreeLambda12 := (rfl)
lemma fvpThreeC_def : fvpThreeC = fvpThreeLambda12 * fvpThreeLambda01⁻¹ := (rfl)

/-- In `FVP 3`, $a = \lambda_{2,3}\lambda_{1,3}$ and $c = \lambda_{2,3}\lambda_{1,2}^{-1}$
commute. -/
theorem fvpThreeA_comm_fvpThreeC : fvpThreeA * fvpThreeC = fvpThreeC * fvpThreeA := by
  apply Subtype.ext
  simp only [fvpThreeA, fvpThreeC, fvpThreeLambda01, fvpThreeLambda02, fvpThreeLambda12,
    Subgroup.coe_mul, Subgroup.coe_inv]
  have htri := lambda_triangle (0 : Fin 3) 1 2 (by decide) (by decide)
  calc _ = lambda 1 2 (by decide) * (lambda 0 1 (by decide))⁻¹ *
        (lambda 0 1 (by decide) * lambda 0 2 (by decide) * lambda 1 2 (by decide)) *
        (lambda 0 1 (by decide))⁻¹ := by group
    _ = _ := by rw [htri]; group

private def coprodA : FVPThreeCoprod :=
  Monoid.Coprod.inl (Multiplicative.ofAdd 1, Multiplicative.ofAdd 0)
private def coprodC : FVPThreeCoprod :=
  Monoid.Coprod.inl (Multiplicative.ofAdd 0, Multiplicative.ofAdd 1)
private def coprodB : FVPThreeCoprod :=
  Monoid.Coprod.inr (Multiplicative.ofAdd 1)

private lemma coprodA_mul_coprodC : coprodA * coprodC = coprodC * coprodA := by
  simp only [coprodA, coprodC, ← map_mul, Prod.mk_mul_mk, ← ofAdd_add, add_zero, zero_add]

private def fvpPresentedThreeToCoprod : FVPPresented 3 →* FVPThreeCoprod :=
  PresentedGroup.toGroup
    (f := fun u : PurePair 3 ↦
      if u.1.1 = 0 ∧ u.1.2 = 1 then coprodC⁻¹ * coprodB
      else if u.1.1 = 0 ∧ u.1.2 = 2 then coprodB⁻¹ * coprodA
      else coprodB) <| by
    intro r hr
    rw [mem_fvpRelSet_iff] at hr
    rcases hr with ⟨u, v, h11, h12, h21, h22, rfl⟩ | ⟨k, i, j, hki, hij, rfl⟩
    · exfalso
      have hcard : ({u.1.1, u.1.2, v.1.1, v.1.2} : Finset (Fin 3)).card = 4 := by
        have hu := u.2.ne; have hv := v.2.ne
        simp [Finset.card_insert_of_notMem, hu, hv, h11, h12, h21, h22]
      have hle := Finset.card_le_univ ({u.1.1, u.1.2, v.1.1, v.1.2} : Finset (Fin 3))
      rw [hcard, Fintype.card_fin] at hle; omega
    · have hk0 : k = 0 := Fin.ext (by
        have := Fin.lt_def.mp hki; have := Fin.lt_def.mp hij; have := j.2; simp; omega)
      have hi1 : i = 1 := Fin.ext (by
        have := Fin.lt_def.mp hki; have := Fin.lt_def.mp hij; have := j.2; simp; omega)
      have hj2 : j = 2 := Fin.ext (by
        have := Fin.lt_def.mp hki; have := Fin.lt_def.mp hij; have := j.2; simp; omega)
      subst hk0 hi1 hj2
      simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      simp only [and_self, ↓reduceIte, show ¬((1 : Fin 3) = 0 ∧ (2 : Fin 3) = 1) by decide]
      apply mul_inv_eq_one.mpr
      have hcomm : coprodC⁻¹ * coprodA = coprodA * coprodC⁻¹ :=
        (Commute.inv_left coprodA_mul_coprodC.symm).eq
      calc (coprodC⁻¹ * coprodB) * (coprodB⁻¹ * coprodA) * coprodB
          = (coprodC⁻¹ * coprodA) * coprodB := by group
        _ = coprodB * (coprodB⁻¹ * coprodA) * (coprodC⁻¹ * coprodB) := by rw [hcomm]; group

private noncomputable def coprodToFVPThree : FVPThreeCoprod →* FVP 3 :=
  Monoid.Coprod.lift
    { toFun := fun p ↦ fvpThreeA ^ Multiplicative.toAdd p.1 * fvpThreeC ^ Multiplicative.toAdd p.2
      map_one' := by simp
      map_mul' := fun p q ↦ by
        simp only [Prod.fst_mul, Prod.snd_mul, toAdd_mul, zpow_add]
        have hcomm : Commute (fvpThreeA ^ Multiplicative.toAdd q.1)
            (fvpThreeC ^ Multiplicative.toAdd p.2) :=
          (Commute.zpow_left fvpThreeA_comm_fvpThreeC _).zpow_right _
        calc fvpThreeA ^ Multiplicative.toAdd p.1 *
              fvpThreeA ^ Multiplicative.toAdd q.1 *
              (fvpThreeC ^ Multiplicative.toAdd p.2 * fvpThreeC ^ Multiplicative.toAdd q.2)
            = fvpThreeA ^ Multiplicative.toAdd p.1 *
                (fvpThreeA ^ Multiplicative.toAdd q.1 * fvpThreeC ^ Multiplicative.toAdd p.2) *
                fvpThreeC ^ Multiplicative.toAdd q.2 := by group
          _ = _ := by rw [hcomm.eq]; group }
    { toFun := fun m ↦ fvpThreeB ^ Multiplicative.toAdd m
      map_one' := by simp
      map_mul' := fun x y ↦ by simp [toAdd_mul, zpow_add] }

/-- Explicit group isomorphism `FVP 3 ≃* (Multiplicative ℤ × Multiplicative ℤ) ∗ Multiplicative ℤ`
identifying $FVP_3 = \langle a, b, c \mid [a, c] = 1 \rangle$ with $\mathbb{Z}^2 * \mathbb{Z}$. -/
noncomputable def fvpThreeEquiv : FVP 3 ≃* FVPThreeCoprod :=
  (MonoidHom.toMulEquiv coprodToFVPThree
    (fvpPresentedThreeToCoprod.comp (fvpPresentedEquiv 3).symm.toMonoidHom)
    (by
      apply Monoid.Coprod.hom_ext
      · refine DFunLike.ext _ _ fun p ↦ ?_
        have hp : p = (Multiplicative.ofAdd 1, Multiplicative.ofAdd 0) ^ Multiplicative.toAdd p.1 *
            (Multiplicative.ofAdd 0, Multiplicative.ofAdd 1) ^ Multiplicative.toAdd p.2 := by
          ext <;> simp [← ofAdd_zsmul]
        rw [hp, map_mul, map_zpow, map_zpow, map_mul, map_zpow, map_zpow]
        congr 1 <;> congr 1
        · change fvpPresentedThreeToCoprod ((fvpPresentedEquiv 3).symm
            (coprodToFVPThree coprodA)) = coprodA
          simp only [coprodA, coprodToFVPThree, Monoid.Coprod.lift_apply_inl, MonoidHom.coe_mk,
            OneHom.coe_mk, toAdd_ofAdd, zpow_one, zpow_zero, mul_one, fvpThreeA, fvpThreeLambda12,
            fvpThreeLambda02, map_mul, fvpPresentedEquiv_symm_lambda, fvpPresentedThreeToCoprod,
            PresentedGroup.toGroup.of]
          simp [coprodB]
        · change fvpPresentedThreeToCoprod ((fvpPresentedEquiv 3).symm
            (coprodToFVPThree coprodC)) = coprodC
          simp only [coprodC, coprodToFVPThree, Monoid.Coprod.lift_apply_inl, MonoidHom.coe_mk,
            OneHom.coe_mk, toAdd_ofAdd, zpow_zero, zpow_one, one_mul, fvpThreeC, fvpThreeLambda12,
            fvpThreeLambda01, map_mul, map_inv, fvpPresentedEquiv_symm_lambda,
            fvpPresentedThreeToCoprod, PresentedGroup.toGroup.of]
          simp [coprodB]
      · refine DFunLike.ext _ _ fun m ↦ ?_
        have hm : m = Multiplicative.ofAdd 1 ^ Multiplicative.toAdd m := by
          rw [← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
        rw [hm, map_zpow, map_zpow]
        congr 1
        change fvpPresentedThreeToCoprod ((fvpPresentedEquiv 3).symm
          (coprodToFVPThree coprodB)) = coprodB
        simp only [coprodB, coprodToFVPThree, Monoid.Coprod.lift_apply_inr, MonoidHom.coe_mk,
          OneHom.coe_mk, toAdd_ofAdd, zpow_one, fvpThreeB, fvpThreeLambda12,
          fvpPresentedEquiv_symm_lambda, fvpPresentedThreeToCoprod, PresentedGroup.toGroup.of]
        simp)
    (by
      have hcomp : (coprodToFVPThree.comp fvpPresentedThreeToCoprod) =
          (fvpPresentedEquiv 3).toMonoidHom := by
        apply PresentedGroup.ext
        rintro ⟨⟨i, j⟩, hij⟩
        fin_cases i <;> fin_cases j <;> dsimp only at hij ⊢
        · exact absurd hij (lt_irrefl _)
        · change coprodToFVPThree (fvpPresentedThreeToCoprod
              (PresentedGroup.of ⟨(0, 1), by decide⟩)) =
            fvpPresentedEquiv 3 (PresentedGroup.of ⟨(0, 1), by decide⟩)
          ext
          simp [fvpPresentedThreeToCoprod, coprodToFVPThree, coprodB, coprodC, fvpThreeB,
            fvpThreeC, fvpThreeLambda01, fvpThreeLambda12]
        · change coprodToFVPThree (fvpPresentedThreeToCoprod
              (PresentedGroup.of ⟨(0, 2), by decide⟩)) =
            fvpPresentedEquiv 3 (PresentedGroup.of ⟨(0, 2), by decide⟩)
          ext
          simp [fvpPresentedThreeToCoprod, coprodToFVPThree, coprodA, coprodB, fvpThreeA,
            fvpThreeB, fvpThreeLambda02, fvpThreeLambda12]
        · exact absurd hij (by decide)
        · exact absurd hij (lt_irrefl _)
        · change coprodToFVPThree (fvpPresentedThreeToCoprod
              (PresentedGroup.of ⟨(1, 2), by decide⟩)) =
            fvpPresentedEquiv 3 (PresentedGroup.of ⟨(1, 2), by decide⟩)
          ext
          simp [fvpPresentedThreeToCoprod, coprodToFVPThree, coprodB, fvpThreeB, fvpThreeLambda12]
        · exact absurd hij (by decide)
        · exact absurd hij (by decide)
        · exact absurd hij (lt_irrefl _)
      refine DFunLike.ext _ _ fun p ↦ ?_
      have hp := DFunLike.congr_fun hcomp ((fvpPresentedEquiv 3).symm p)
      simpa using hp)).symm

@[simp, grind =]
theorem fvpThreeEquiv_fvpThreeA :
    fvpThreeEquiv fvpThreeA =
      Monoid.Coprod.inl (Multiplicative.ofAdd 1, Multiplicative.ofAdd 0) := by
  apply fvpThreeEquiv.symm.injective
  rw [MulEquiv.symm_apply_apply]
  change fvpThreeA = coprodToFVPThree coprodA
  simp [coprodToFVPThree, coprodA]

@[simp, grind =]
theorem fvpThreeEquiv_fvpThreeB :
    fvpThreeEquiv fvpThreeB = Monoid.Coprod.inr (Multiplicative.ofAdd 1) := by
  apply fvpThreeEquiv.symm.injective
  rw [MulEquiv.symm_apply_apply]
  change fvpThreeB = coprodToFVPThree coprodB
  simp [coprodToFVPThree, coprodB]

@[simp, grind =]
theorem fvpThreeEquiv_fvpThreeC :
    fvpThreeEquiv fvpThreeC =
      Monoid.Coprod.inl (Multiplicative.ofAdd 0, Multiplicative.ofAdd 1) := by
  apply fvpThreeEquiv.symm.injective
  rw [MulEquiv.symm_apply_apply]
  change fvpThreeC = coprodToFVPThree coprodC
  simp [coprodToFVPThree, coprodC]

private def fvpThreePresentedToCoprod : FVPThreePresented →* FVPThreeCoprod :=
  PresentedGroup.toGroup
    (f := fun | .a => coprodA | .b => coprodB | .c => coprodC) <| by
    intro r hr
    rw [fvpThreeRelSet_def, Set.mem_singleton_iff] at hr
    subst hr
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    calc coprodA * coprodC * (coprodC * coprodA)⁻¹
        = (coprodC * coprodA) * (coprodC * coprodA)⁻¹ := by rw [coprodA_mul_coprodC]
      _ = 1 := mul_inv_cancel _

private def coprodToFVPThreePresented : FVPThreeCoprod →* FVPThreePresented :=
  have hac : (PresentedGroup.of .a : FVPThreePresented) * PresentedGroup.of .c =
      PresentedGroup.of .c * PresentedGroup.of .a :=
    PresentedGroup.mk_eq_mk_of_mul_inv_mem (by rw [fvpThreeRelSet_def]; simp)
  Monoid.Coprod.lift
    { toFun := fun p ↦
        (PresentedGroup.of .a) ^ Multiplicative.toAdd p.1 *
          (PresentedGroup.of .c) ^ Multiplicative.toAdd p.2
      map_one' := by simp
      map_mul' := fun p q ↦ by
        simp only [Prod.fst_mul, Prod.snd_mul, toAdd_mul, zpow_add]
        have hcomm : Commute
            ((PresentedGroup.of .a : FVPThreePresented) ^ Multiplicative.toAdd q.1)
            ((PresentedGroup.of .c) ^ Multiplicative.toAdd p.2) :=
          (Commute.zpow_left hac _).zpow_right _
        calc _ = (PresentedGroup.of .a : FVPThreePresented) ^ Multiplicative.toAdd p.1 *
            ((PresentedGroup.of .a) ^ Multiplicative.toAdd q.1 *
              (PresentedGroup.of .c) ^ Multiplicative.toAdd p.2) *
            (PresentedGroup.of .c) ^ Multiplicative.toAdd q.2 := by group
          _ = _ := by rw [hcomm.eq]; group }
    { toFun := fun m ↦ (PresentedGroup.of .b) ^ Multiplicative.toAdd m
      map_one' := by simp
      map_mul' := fun x y ↦ by simp [toAdd_mul, zpow_add] }

/-- Explicit group isomorphism `FVPThreePresented ≃* FVP 3` identifying the presentation
$\langle a, b, c \mid [a, c] = 1 \rangle$ with $FVP_3$. -/
noncomputable def fvpThreePresentedEquiv : FVPThreePresented ≃* FVP 3 :=
  (MonoidHom.toMulEquiv fvpThreePresentedToCoprod coprodToFVPThreePresented
    (PresentedGroup.ext fun g ↦ by
      cases g <;> simp [fvpThreePresentedToCoprod, coprodToFVPThreePresented,
        coprodA, coprodB, coprodC])
    (Monoid.Coprod.hom_ext
      (DFunLike.ext _ _ fun p ↦ by
        have hp : p = (Multiplicative.ofAdd 1, Multiplicative.ofAdd 0) ^ Multiplicative.toAdd p.1 *
            (Multiplicative.ofAdd 0, Multiplicative.ofAdd 1) ^ Multiplicative.toAdd p.2 := by
          ext <;> simp [← ofAdd_zsmul]
        rw [hp, map_mul, map_zpow, map_zpow, map_mul, map_zpow, map_zpow]
        rfl)
      (DFunLike.ext _ _ fun m ↦ by
        have hm : m = Multiplicative.ofAdd 1 ^ Multiplicative.toAdd m := by
          rw [← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
        rw [hm, map_zpow, map_zpow]
        rfl))).trans fvpThreeEquiv.symm

@[simp, grind =]
theorem fvpThreePresentedEquiv_of_a :
    fvpThreePresentedEquiv (PresentedGroup.of .a) = fvpThreeA := by
  change fvpThreeEquiv.symm coprodA = fvpThreeA
  exact fvpThreeEquiv.symm_apply_eq.mpr fvpThreeEquiv_fvpThreeA.symm

@[simp, grind =]
theorem fvpThreePresentedEquiv_of_b :
    fvpThreePresentedEquiv (PresentedGroup.of .b) = fvpThreeB := by
  change fvpThreeEquiv.symm coprodB = fvpThreeB
  exact fvpThreeEquiv.symm_apply_eq.mpr fvpThreeEquiv_fvpThreeB.symm

@[simp, grind =]
theorem fvpThreePresentedEquiv_of_c :
    fvpThreePresentedEquiv (PresentedGroup.of .c) = fvpThreeC := by
  change fvpThreeEquiv.symm coprodC = fvpThreeC
  exact fvpThreeEquiv.symm_apply_eq.mpr fvpThreeEquiv_fvpThreeC.symm

@[simp, grind =]
theorem fvpThreePresentedEquiv_symm_fvpThreeA :
    fvpThreePresentedEquiv.symm fvpThreeA = PresentedGroup.of .a := by
  rw [← fvpThreePresentedEquiv_of_a, MulEquiv.symm_apply_apply]

@[simp, grind =]
theorem fvpThreePresentedEquiv_symm_fvpThreeB :
    fvpThreePresentedEquiv.symm fvpThreeB = PresentedGroup.of .b := by
  rw [← fvpThreePresentedEquiv_of_b, MulEquiv.symm_apply_apply]

@[simp, grind =]
theorem fvpThreePresentedEquiv_symm_fvpThreeC :
    fvpThreePresentedEquiv.symm fvpThreeC = PresentedGroup.of .c := by
  rw [← fvpThreePresentedEquiv_of_c, MulEquiv.symm_apply_apply]

/-- Homomorphism $\psi : FVP_3 \to \mathbb{F}_2$ sending $a \mapsto x_0$, $b \mapsto x_1$, and
$c \mapsto 1$. -/
noncomputable def fvpThreePsi : FVP 3 →* FreeGroup (Fin 2) :=
  let fZ2 : Multiplicative ℤ × Multiplicative ℤ →* FreeGroup (Fin 2) :=
    { toFun := fun p ↦ FreeGroup.of 0 ^ Multiplicative.toAdd p.1
      map_one' := by simp
      map_mul' := fun p q ↦ by simp only [Prod.fst_mul, toAdd_mul, zpow_add] }
  let fZ : Multiplicative ℤ →* FreeGroup (Fin 2) :=
    { toFun := fun m ↦ FreeGroup.of 1 ^ Multiplicative.toAdd m
      map_one' := by simp
      map_mul' := fun x y ↦ by simp only [toAdd_mul, zpow_add] }
  (Monoid.Coprod.lift fZ2 fZ).comp fvpThreeEquiv.toMonoidHom

@[simp, grind =]
theorem fvpThreePsi_fvpThreeA : fvpThreePsi fvpThreeA = FreeGroup.of 0 := by
  simp [fvpThreePsi]

@[simp, grind =]
theorem fvpThreePsi_fvpThreeB : fvpThreePsi fvpThreeB = FreeGroup.of 1 := by
  simp [fvpThreePsi]

@[simp, grind =]
theorem fvpThreePsi_fvpThreeC : fvpThreePsi fvpThreeC = 1 := by
  simp [fvpThreePsi]

/-- Strand-forgetting retraction `FVPPresented n →* FVPPresented 3` sending every generator
$\lambda_{i,j}$ with $j < 3$ to $\lambda_{i,j}$ in `FVPPresented 3` and every generator with
$j \ge 3$ to $1$. -/
def fvpPresentedRetractThree (n : ℕ) : FVPPresented n →* FVPPresented 3 :=
  PresentedGroup.toGroup
    (f := fun u : PurePair n ↦
      if hj : u.1.2.1 < 3 then
        PresentedGroup.of ⟨(⟨u.1.1.1, (Fin.lt_def.mp u.2).trans hj⟩, ⟨u.1.2.1, hj⟩),
          Fin.lt_def.mpr (Fin.lt_def.mp u.2)⟩
      else 1) <| by
    intro r hr
    rw [mem_fvpRelSet_iff] at hr
    rcases hr with ⟨u, v, h11, h12, h21, h22, rfl⟩ | ⟨k, i, j, hki, hij, rfl⟩
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      split_ifs with hu hv hv'
      · apply mul_inv_eq_one.mpr
        exact fvpPresented_comm _ _
          (fun h ↦ h11 (Fin.ext (by simpa using Fin.ext_iff.mp h)))
          (fun h ↦ h12 (Fin.ext (by simpa using Fin.ext_iff.mp h)))
          (fun h ↦ h21 (Fin.ext (by simpa using Fin.ext_iff.mp h)))
          (fun h ↦ h22 (Fin.ext (by simpa using Fin.ext_iff.mp h)))
      · simp
      · simp
      · simp
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      have hki_val := Fin.lt_def.mp hki
      have hij_val := Fin.lt_def.mp hij
      by_cases hj : j.1 < 3
      · have hi : i.1 < 3 := hij_val.trans hj
        split_ifs
        exact mul_inv_eq_one.mpr
          (fvpPresented_triangle ⟨k.1, hki_val.trans hi⟩ ⟨i.1, hi⟩ ⟨j.1, hj⟩
            (Fin.lt_def.mpr hki_val) (Fin.lt_def.mpr hij_val))
      · split_ifs <;> simp

/-- Strand-forgetting retraction `FVP n →* FVP 3` sending $\lambda_{i,j}$ ($j < 3$) to
$\lambda_{i,j} \in FVP_3$ and $\lambda_{i,j}$ ($j \ge 3$) to $1$. -/
noncomputable def fvpRetractThree (n : ℕ) : FVP n →* FVP 3 :=
  (fvpPresentedEquiv 3).toMonoidHom.comp
    ((fvpPresentedRetractThree n).comp (fvpPresentedEquiv n).symm.toMonoidHom)

theorem coe_fvpRetractThree_lambda_lt {n : ℕ} (i j : Fin n) (hij : i < j) (hj : j.1 < 3) :
    (fvpRetractThree n ⟨lambda i j hij, lambda_mem_FVP i j hij⟩ : FlatVirtualBraidGroup 3) =
      lambda ⟨i.1, (Fin.lt_def.mp hij).trans hj⟩ ⟨j.1, hj⟩
        (Fin.lt_def.mpr (Fin.lt_def.mp hij)) := by
  simp only [fvpRetractThree, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    fvpPresentedEquiv_symm_lambda, fvpPresentedRetractThree, PresentedGroup.toGroup.of]
  split_ifs
  exact coe_fvpPresentedEquiv_of _ _ _

theorem fvpRetractThree_lambda_ge {n : ℕ} (i j : Fin n) (hij : i < j) (hj : 3 ≤ j.1) :
    fvpRetractThree n ⟨lambda i j hij, lambda_mem_FVP i j hij⟩ = 1 := by
  have hnot : ¬j.1 < 3 := by omega
  simp only [fvpRetractThree, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    fvpPresentedEquiv_symm_lambda, fvpPresentedRetractThree, PresentedGroup.toGroup.of]
  split_ifs
  simp

/-- Projection homomorphism $\psi_n : FVP_n \to \mathbb{F}_2$ factoring through `fvpRetractThree n`
and `fvpThreePsi`. -/
noncomputable def fvpToFreeGroupTwo (n : ℕ) : FVP n →* FreeGroup (Fin 2) :=
  fvpThreePsi.comp (fvpRetractThree n)

lemma fvpToFreeGroupTwo_def (n : ℕ) :
    fvpToFreeGroupTwo n = fvpThreePsi.comp (fvpRetractThree n) := (rfl)

theorem fvpToFreeGroupTwo_lambda_01 {n : ℕ} (hn : 3 ≤ n) :
    fvpToFreeGroupTwo n
        ⟨lambda ⟨0, by omega⟩ ⟨1, by omega⟩ (Fin.lt_def.mpr (by simp)),
          lambda_mem_FVP _ _ _⟩ = FreeGroup.of 1 := by
  have hr : fvpRetractThree n
      ⟨lambda ⟨0, by omega⟩ ⟨1, by omega⟩ (Fin.lt_def.mpr (by simp)), lambda_mem_FVP _ _ _⟩ =
      fvpThreeC⁻¹ * fvpThreeB := by
    apply Subtype.ext
    rw [coe_fvpRetractThree_lambda_lt _ _ _ (by simp)]
    simp [fvpThreeC, fvpThreeB, fvpThreeLambda01, fvpThreeLambda12]
  rw [fvpToFreeGroupTwo, MonoidHom.comp_apply, hr, map_mul, map_inv, fvpThreePsi_fvpThreeC,
    fvpThreePsi_fvpThreeB, inv_one, one_mul]

theorem fvpToFreeGroupTwo_lambda_02 {n : ℕ} (hn : 3 ≤ n) :
    fvpToFreeGroupTwo n
        ⟨lambda ⟨0, by omega⟩ ⟨2, by omega⟩ (Fin.lt_def.mpr (by simp)),
          lambda_mem_FVP _ _ _⟩ = (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 := by
  have hr : fvpRetractThree n
      ⟨lambda ⟨0, by omega⟩ ⟨2, by omega⟩ (Fin.lt_def.mpr (by simp)), lambda_mem_FVP _ _ _⟩ =
      fvpThreeB⁻¹ * fvpThreeA := by
    apply Subtype.ext
    rw [coe_fvpRetractThree_lambda_lt _ _ _ (by simp)]
    simp [fvpThreeA, fvpThreeB, fvpThreeLambda02, fvpThreeLambda12]
  rw [fvpToFreeGroupTwo, MonoidHom.comp_apply, hr, map_mul, map_inv, fvpThreePsi_fvpThreeB,
    fvpThreePsi_fvpThreeA]

theorem fvpToFreeGroupTwo_lambda_12 {n : ℕ} (hn : 3 ≤ n) :
    fvpToFreeGroupTwo n
        ⟨lambda ⟨1, by omega⟩ ⟨2, by omega⟩ (Fin.lt_def.mpr (by simp)),
          lambda_mem_FVP _ _ _⟩ = FreeGroup.of 1 := by
  have hr : fvpRetractThree n
      ⟨lambda ⟨1, by omega⟩ ⟨2, by omega⟩ (Fin.lt_def.mpr (by simp)), lambda_mem_FVP _ _ _⟩ =
      fvpThreeB := by
    apply Subtype.ext
    rw [coe_fvpRetractThree_lambda_lt _ _ _ (by simp)]
    rfl
  rw [fvpToFreeGroupTwo, MonoidHom.comp_apply, hr, fvpThreePsi_fvpThreeB]

theorem fvpToFreeGroupTwo_lambda_ge {n : ℕ} (i j : Fin n) (hij : i < j) (hj : 3 ≤ j.1) :
    fvpToFreeGroupTwo n ⟨lambda i j hij, lambda_mem_FVP i j hij⟩ = 1 := by
  rw [fvpToFreeGroupTwo, MonoidHom.comp_apply, fvpRetractThree_lambda_ge i j hij hj, map_one]

end RankThreeFVP

/-! ### 2. Decomposition $X_3 \cong (\mathbb{Z}^2 * \mathbb{F}_3) * \Gamma$ -/

section RankThreeX

theorem GammaGroup.mul_xy_eq_uv :
    (PresentedGroup.of .x : GammaGroup) * PresentedGroup.of .y =
      PresentedGroup.of .u * PresentedGroup.of .v :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem (by rw [gammaRelSet_def]; simp)

theorem GammaGroup.mul_vu_eq_pq :
    (PresentedGroup.of .v : GammaGroup) * PresentedGroup.of .u =
      PresentedGroup.of .p * PresentedGroup.of .q :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem (by rw [gammaRelSet_def]; simp)

theorem GammaGroup.mul_qp_eq_yx :
    (PresentedGroup.of .q : GammaGroup) * PresentedGroup.of .p =
      PresentedGroup.of .y * PresentedGroup.of .x :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem (by rw [gammaRelSet_def]; simp)

private def abcWordRelSet : Set (TauCeti.PresentationWord FVPThreeGen) :=
  { [(.a, true), (.c, true), (.a, false), (.c, false)] }

private abbrev ABCPresented : Type := PresentedGroup (FreeGroup.mk '' abcWordRelSet)

private def abcToCoprod : ABCPresented →* FVPThreeCoprod :=
  PresentedGroup.toGroup
    (f := fun | .a => coprodA | .b => coprodB | .c => coprodC) <| by
    rintro _ ⟨w, hw, rfl⟩
    simp only [abcWordRelSet, Set.mem_singleton_iff] at hw
    subst hw
    simp only [FreeGroup.lift_mk, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      Bool.cond_true, Bool.cond_false, mul_one]
    calc coprodA * (coprodC * (coprodA⁻¹ * coprodC⁻¹))
        = (coprodA * coprodC) * coprodA⁻¹ * coprodC⁻¹ := by group
      _ = 1 := by rw [coprodA_mul_coprodC]; group

private def coprodToABC : FVPThreeCoprod →* ABCPresented :=
  have hac : (PresentedGroup.of .a : ABCPresented) * PresentedGroup.of .c =
      PresentedGroup.of .c * PresentedGroup.of .a := by
    have h1 : PresentedGroup.mk (FreeGroup.mk '' abcWordRelSet)
        (FreeGroup.mk [(.a, true), (.c, true), (.a, false), (.c, false)]) = 1 :=
      PresentedGroup.one_of_mem ⟨_, rfl, rfl⟩
    rw [PresentedGroup.mk_mk] at h1
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Bool.cond_true,
      Bool.cond_false, mul_one] at h1
    calc (PresentedGroup.of .a : ABCPresented) * PresentedGroup.of .c
        = (PresentedGroup.of .a * (PresentedGroup.of .c *
            ((PresentedGroup.of .a)⁻¹ * (PresentedGroup.of .c)⁻¹))) *
            (PresentedGroup.of .c * PresentedGroup.of .a) := by group
      _ = PresentedGroup.of .c * PresentedGroup.of .a := by rw [h1, one_mul]
  Monoid.Coprod.lift
    { toFun := fun p ↦
        (PresentedGroup.of .a) ^ Multiplicative.toAdd p.1 *
          (PresentedGroup.of .c) ^ Multiplicative.toAdd p.2
      map_one' := by simp
      map_mul' := fun p q ↦ by
        simp only [Prod.fst_mul, Prod.snd_mul, toAdd_mul, zpow_add]
        have hcomm : Commute ((PresentedGroup.of .a : ABCPresented) ^ Multiplicative.toAdd q.1)
            ((PresentedGroup.of .c) ^ Multiplicative.toAdd p.2) :=
          (Commute.zpow_left hac _).zpow_right _
        calc _ = (PresentedGroup.of .a : ABCPresented) ^ Multiplicative.toAdd p.1 *
            ((PresentedGroup.of .a) ^ Multiplicative.toAdd q.1 *
              (PresentedGroup.of .c) ^ Multiplicative.toAdd p.2) *
            (PresentedGroup.of .c) ^ Multiplicative.toAdd q.2 := by group
          _ = _ := by rw [hcomm.eq]; group }
    { toFun := fun m ↦ (PresentedGroup.of .b) ^ Multiplicative.toAdd m
      map_one' := by simp
      map_mul' := fun x y ↦ by simp [toAdd_mul, zpow_add] }

private noncomputable def abcEquivFVPThree : ABCPresented ≃* FVP 3 :=
  (MonoidHom.toMulEquiv abcToCoprod coprodToABC
    (PresentedGroup.ext fun g ↦ by cases g <;> simp [abcToCoprod, coprodToABC, coprodA, coprodB,
      coprodC])
    (Monoid.Coprod.hom_ext
      (DFunLike.ext _ _ fun p ↦ by
        have hp : p = (Multiplicative.ofAdd 1, Multiplicative.ofAdd 0) ^ Multiplicative.toAdd p.1 *
            (Multiplicative.ofAdd 0, Multiplicative.ofAdd 1) ^ Multiplicative.toAdd p.2 := by
          ext <;> simp [← ofAdd_zsmul]
        rw [hp, map_mul, map_zpow, map_zpow, map_mul, map_zpow, map_zpow]
        rfl)
      (DFunLike.ext _ _ fun m ↦ by
        have hm : m = Multiplicative.ofAdd 1 ^ Multiplicative.toAdd m := by
          rw [← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
        rw [hm, map_zpow, map_zpow]
        rfl))).trans fvpThreeEquiv.symm

/-- Six-state coset space encoding $S_3$ via the paper's Schreier transversal
$T = \{1, a, ab, c, cb, b\}$. -/
private inductive Coset3 : Type
  | t1 | tA | tAB | tC | tCB | tB
  deriving DecidableEq

/-- Permutation of `Coset3` induced by left multiplication by $a \in FVP_3$, so that
`actionPerm .a = permA⁻¹` matches right multiplication on coset representatives. -/
private def permA : Equiv.Perm Coset3 where
  toFun | .t1 => .tC | .tA => .t1 | .tAB => .tCB | .tC => .tA | .tCB => .tB | .tB => .tAB
  invFun | .t1 => .tA | .tA => .tC | .tAB => .tB | .tC => .t1 | .tCB => .tAB | .tB => .tCB
  left_inv q := by cases q <;> rfl
  right_inv q := by cases q <;> rfl

/-- Permutation of `Coset3` induced by left multiplication by $b \in FVP_3$. -/
private def permB : Equiv.Perm Coset3 where
  toFun | .t1 => .tB | .tA => .tAB | .tAB => .tA | .tC => .tCB | .tCB => .tC | .tB => .t1
  invFun | .t1 => .tB | .tA => .tAB | .tAB => .tA | .tC => .tCB | .tCB => .tC | .tB => .t1
  left_inv q := by cases q <;> rfl
  right_inv q := by cases q <;> rfl

/-- Permutation of `Coset3` induced by left multiplication by $c \in FVP_3$. -/
private def permC : Equiv.Perm Coset3 where
  toFun | .t1 => .tA | .tA => .tC | .tAB => .tB | .tC => .t1 | .tCB => .tAB | .tB => .tCB
  invFun | .t1 => .tC | .tA => .t1 | .tAB => .tCB | .tC => .tA | .tCB => .tB | .tB => .tAB
  left_inv q := by cases q <;> rfl
  right_inv q := by cases q <;> rfl

private def abcToPermCoset : ABCPresented →* Equiv.Perm Coset3 :=
  PresentedGroup.toGroup
    (f := fun | .a => permA | .b => permB | .c => permC) <| by
    rintro _ ⟨w, hw, rfl⟩
    simp only [abcWordRelSet, Set.mem_singleton_iff] at hw; subst hw
    ext q; cases q <;> rfl

private local instance instMulActionABCPresentedCoset3 : MulAction ABCPresented Coset3 :=
  MulAction.compHom Coset3 abcToPermCoset

private lemma coset_smul_def (g : ABCPresented) (q : Coset3) :
    g • q = abcToPermCoset g q := (rfl)

/-- Bijection `Coset3 ≃ Equiv.Perm (Fin 3)` sending each transversal label $t \in T$ to
$\nu_3(t) \in S_3$, so that `coset3EquivPerm (g • q) = coset3EquivPerm q * (ν_3(g))⁻¹`. -/
private def coset3EquivPerm : Coset3 ≃ Equiv.Perm (Fin 3) where
  toFun
    | .t1 => 1
    | .tA => Equiv.swap 1 2 * Equiv.swap 0 2
    | .tAB => (Equiv.swap 1 2 * Equiv.swap 0 2) * Equiv.swap 1 2
    | .tC => Equiv.swap 1 2 * Equiv.swap 0 1
    | .tCB => (Equiv.swap 1 2 * Equiv.swap 0 1) * Equiv.swap 1 2
    | .tB => Equiv.swap 1 2
  invFun π :=
    if π 0 = 0 then (if π 1 = 1 then .t1 else .tB)
    else if π 0 = 1 then (if π 1 = 0 then .tAB else .tA)
    else (if π 1 = 1 then .tCB else .tC)
  left_inv q := by cases q <;> decide
  right_inv π := by fin_cases π <;> decide

private def permMulRightCoset (π : Equiv.Perm (Fin 3)) : Equiv.Perm Coset3 :=
  coset3EquivPerm.trans ((Equiv.mulRight π).trans coset3EquivPerm.symm)

private lemma permMulRightCoset_apply (π : Equiv.Perm (Fin 3)) (q : Coset3) :
    permMulRightCoset π q = coset3EquivPerm.symm (coset3EquivPerm q * π) := (rfl)

private noncomputable def abcToPermViaNu : ABCPresented →* Equiv.Perm Coset3 where
  toFun g := permMulRightCoset (virtPermHom 3 (abcEquivFVPThree g : FlatVirtualBraidGroup 3))⁻¹
  map_one' := by
    apply Equiv.Perm.ext
    intro u
    simp only [map_one, Subgroup.coe_one, inv_one, Equiv.Perm.one_apply, permMulRightCoset_apply,
      mul_one, Equiv.symm_apply_apply]
  map_mul' g₁ g₂ := by
    apply Equiv.Perm.ext
    intro u
    simp only [Equiv.Perm.mul_apply, permMulRightCoset_apply, Equiv.apply_symm_apply, map_mul,
      Subgroup.coe_mul, mul_inv_rev, mul_assoc]

private lemma coset3_equivariant (x : ABCPresented) (q : Coset3) :
    coset3EquivPerm (x • q) =
      coset3EquivPerm q * (virtPermHom 3 (abcEquivFVPThree x : FlatVirtualBraidGroup 3))⁻¹ := by
  have hhom : abcToPermCoset = abcToPermViaNu := by
    apply PresentedGroup.ext
    intro g
    apply Equiv.Perm.ext
    intro u
    have hnu : virtPermHom 3 (abcEquivFVPThree (PresentedGroup.of g) : FlatVirtualBraidGroup 3) =
        match g with
        | .a => Equiv.swap 1 2 * Equiv.swap 0 2
        | .b => Equiv.swap 1 2
        | .c => Equiv.swap 1 2 * Equiv.swap 0 1 := by
      cases g
      · change virtPermHom 3 (coprodToFVPThree coprodA : FlatVirtualBraidGroup 3) = _
        simp [coprodToFVPThree, coprodA, fvpThreeA, fvpThreeLambda12, fvpThreeLambda02]
      · change virtPermHom 3 (coprodToFVPThree coprodB : FlatVirtualBraidGroup 3) = _
        simp [coprodToFVPThree, coprodB, fvpThreeB, fvpThreeLambda12]
      · change virtPermHom 3 (coprodToFVPThree coprodC : FlatVirtualBraidGroup 3) = _
        simp [coprodToFVPThree, coprodC, fvpThreeC, fvpThreeLambda12, fvpThreeLambda01]
    simp only [abcToPermCoset, PresentedGroup.toGroup.of, abcToPermViaNu, MonoidHom.coe_mk,
      OneHom.coe_mk, permMulRightCoset_apply, hnu]
    cases g <;> cases u <;> decide
  have h1 := DFunLike.congr_fun (DFunLike.congr_fun hhom x) q
  rw [coset_smul_def, h1]
  simp only [abcToPermViaNu, MonoidHom.coe_mk, OneHom.coe_mk, permMulRightCoset_apply,
    Equiv.apply_symm_apply]

private lemma mem_stabilizer_coset3_iff (x : ABCPresented) :
    x ∈ MulAction.stabilizer ABCPresented Coset3.t1 ↔
      (abcEquivFVPThree x : FlatVirtualBraidGroup 3) ∈ XSubgroup 3 := by
  rw [MulAction.mem_stabilizer_iff, ← coset3EquivPerm.apply_eq_iff_eq, coset3_equivariant]
  have he : coset3EquivPerm .t1 = 1 := rfl
  rw [he, one_mul, inv_eq_one, XSubgroup_def, Subgroup.mem_inf, ← mem_FVK]
  exact ⟨fun h ↦ ⟨(abcEquivFVPThree x).2, h⟩, fun h ↦ h.2⟩

/-- Representative transversal words $T = \{1, a, ab, c, cb, b\}$ for `Coset3`. -/
private def cosetRep : Coset3 → TauCeti.PresentationWord FVPThreeGen
  | .t1 => []
  | .tA => [(.a, true)]
  | .tAB => [(.a, true), (.b, true)]
  | .tC => [(.c, true)]
  | .tCB => [(.c, true), (.b, true)]
  | .tB => [(.b, true)]

private lemma cosetRep_spec (q : Coset3) :
    (PresentedGroup.mk (FreeGroup.mk '' abcWordRelSet) (FreeGroup.mk (cosetRep q)))⁻¹ •
      Coset3.t1 = q := by
  cases q <;>
    simp only [cosetRep, PresentedGroup.mk_mk, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, Bool.cond_true, mul_one, mul_inv_rev, coset_smul_def, map_mul, map_inv,
      map_one, abcToPermCoset, PresentedGroup.toGroup.of] <;>
    decide

private lemma cosetRep_base :
    PresentedGroup.mk (FreeGroup.mk '' abcWordRelSet) (FreeGroup.mk (cosetRep .t1)) = 1 := by
  simp [cosetRep, PresentedGroup.mk_mk]

private abbrev X3SchreierRelSet : Set (FreeGroup (Coset3 × FVPThreeGen)) :=
  TauCeti.Schreier.stabilizerRelators
    (TauCeti.Schreier.actionPerm (Q := Coset3)
      (PresentedGroup.of : FVPThreeGen → ABCPresented))
    abcWordRelSet .t1 cosetRep

private abbrev X3SchreierPresented : Type := PresentedGroup X3SchreierRelSet

private def x3T : XThreeTarget :=
  Monoid.Coprod.inl (Monoid.Coprod.inl (Multiplicative.ofAdd 1, Multiplicative.ofAdd 0))
private def x3G_z : XThreeTarget :=
  Monoid.Coprod.inl (Monoid.Coprod.inl (Multiplicative.ofAdd 0, Multiplicative.ofAdd 1))
private def x3F (i : Fin 3) : XThreeTarget :=
  Monoid.Coprod.inl (Monoid.Coprod.inr (FreeGroup.of i))
private def x3Gam (g : GammaGen) : XThreeTarget :=
  Monoid.Coprod.inr (PresentedGroup.of g)

private lemma x3T_comm_x3Gz : x3T * x3G_z = x3G_z * x3T := by
  simp only [x3T, x3G_z, ← map_mul, Prod.mk_mul_mk, ← ofAdd_add, add_zero, zero_add]

/-- Assignment of the $18$ Schreier edge generators `(q, g) : Coset3 × FVPThreeGen` into
`XThreeTarget = ((ℤ × ℤ) ∗ F₃) ∗ Γ` matching the paper's Reidemeister--Schreier dictionary. -/
private def edgeToTarget : Coset3 × FVPThreeGen → XThreeTarget
  | (.t1, .a) => 1
  | (.t1, .b) => 1
  | (.t1, .c) => 1
  | (.tA, .a) => x3T
  | (.tA, .b) => 1
  | (.tA, .c) => x3T * x3G_z
  | (.tAB, .a) => x3Gam .v
  | (.tAB, .b) => x3F 0
  | (.tAB, .c) => x3Gam .p
  | (.tC, .a) => x3G_z * x3T
  | (.tC, .b) => 1
  | (.tC, .c) => x3G_z
  | (.tCB, .a) => x3Gam .q
  | (.tCB, .b) => x3F 1
  | (.tCB, .c) => x3Gam .y
  | (.tB, .a) => x3Gam .x
  | (.tB, .b) => x3F 2
  | (.tB, .c) => x3Gam .u

private lemma actionPerm_abc (g : FVPThreeGen) (q : Coset3) :
    TauCeti.Schreier.actionPerm (Q := Coset3)
      (PresentedGroup.of : FVPThreeGen → ABCPresented) g q =
      match g with
      | .a => permA.symm q
      | .b => permB.symm q
      | .c => permC.symm q := by
  rw [TauCeti.Schreier.actionPerm_apply, coset_smul_def, map_inv, abcToPermCoset]
  cases g <;> simp [PresentedGroup.toGroup.of]

private lemma inv_of_smul_coset (g : FVPThreeGen) (q : Coset3) :
    (PresentedGroup.of g : ABCPresented)⁻¹ • q =
      match g with
      | .a => permA.symm q
      | .b => permB.symm q
      | .c => permC.symm q := by
  rw [coset_smul_def, map_inv, abcToPermCoset]
  cases g <;> simp [PresentedGroup.toGroup.of]

private lemma actionPerm_abc_symm (g : FVPThreeGen) (q : Coset3) :
    (TauCeti.Schreier.actionPerm (Q := Coset3)
      (PresentedGroup.of : FVPThreeGen → ABCPresented) g).symm q =
      match g with
      | .a => permA q
      | .b => permB q
      | .c => permC q := by
  rw [TauCeti.Schreier.actionPerm_symm_apply, coset_smul_def, abcToPermCoset]
  cases g <;> simp [PresentedGroup.toGroup.of]

private def schreierToTarget : X3SchreierPresented →* XThreeTarget :=
  PresentedGroup.toGroup (f := edgeToTarget) <| by
    intro v hv
    rw [TauCeti.Schreier.mem_stabilizerRelators] at hv
    rcases hv with ⟨q, w, hw, rfl⟩ | ⟨q, rfl⟩
    · simp only [abcWordRelSet, Set.mem_singleton_iff] at hw; subst hw
      cases q <;>
        simp only [TauCeti.Schreier.rewrite_cons_true, TauCeti.Schreier.rewrite_cons_false,
          TauCeti.Schreier.rewrite_nil, actionPerm_abc, actionPerm_abc_symm,
          permA, permC, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
          FreeGroup.lift_mk, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
          Bool.cond_true, Bool.cond_false, edgeToTarget, one_mul, mul_one, inv_one]
      · rw [x3T_comm_x3Gz]; exact mul_inv_cancel (G := XThreeTarget) _
      · rw [← mul_assoc (G := XThreeTarget)]; exact mul_inv_cancel (G := XThreeTarget) _
      · rw [← mul_inv_rev (G := XThreeTarget), ← mul_assoc (G := XThreeTarget)]
        simp only [x3Gam, ← map_mul, GammaGroup.mul_vu_eq_pq]
        exact mul_inv_cancel (G := XThreeTarget) _
      · rw [← mul_inv_rev (G := XThreeTarget)]; exact mul_inv_cancel (G := XThreeTarget) _
      · rw [← mul_inv_rev (G := XThreeTarget), ← mul_assoc (G := XThreeTarget)]
        simp only [x3Gam, ← map_mul, GammaGroup.mul_qp_eq_yx]
        exact mul_inv_cancel (G := XThreeTarget) _
      · rw [← mul_inv_rev (G := XThreeTarget), ← mul_assoc (G := XThreeTarget)]
        simp only [x3Gam, ← map_mul, GammaGroup.mul_xy_eq_uv]
        exact mul_inv_cancel (G := XThreeTarget) _
    · cases q <;>
        simp [cosetRep, TauCeti.Schreier.rewrite_cons_true, TauCeti.Schreier.rewrite_nil,
          inv_of_smul_coset, permA, permC, FreeGroup.lift_mk, edgeToTarget]

private lemma schreier_rel_at (q : Coset3) :
    PresentedGroup.mk X3SchreierRelSet
      (FreeGroup.mk (TauCeti.Schreier.rewrite
        (TauCeti.Schreier.actionPerm (Q := Coset3)
          (PresentedGroup.of : FVPThreeGen → ABCPresented))
        q [(.a, true), (.c, true), (.a, false), (.c, false)])) = 1 :=
  PresentedGroup.one_of_mem (by
    rw [TauCeti.Schreier.mem_stabilizerRelators]
    exact Or.inl ⟨q, _, rfl, rfl⟩)

private lemma schreier_rep_rel (q : Coset3) :
    PresentedGroup.mk X3SchreierRelSet
      (FreeGroup.mk (TauCeti.Schreier.rewrite
        (TauCeti.Schreier.actionPerm (Q := Coset3)
          (PresentedGroup.of : FVPThreeGen → ABCPresented))
        .t1 (cosetRep q))) = 1 :=
  PresentedGroup.one_of_mem (by
    rw [TauCeti.Schreier.mem_stabilizerRelators]
    exact Or.inr ⟨q, rfl⟩)

private lemma schreier_tree_edges :
    (PresentedGroup.of (.t1, .a) : X3SchreierPresented) = 1 ∧
    (PresentedGroup.of (.t1, .b) : X3SchreierPresented) = 1 ∧
    (PresentedGroup.of (.t1, .c) : X3SchreierPresented) = 1 ∧
    (PresentedGroup.of (.tA, .b) : X3SchreierPresented) = 1 ∧
    (PresentedGroup.of (.tC, .b) : X3SchreierPresented) = 1 := by
  have hA := schreier_rep_rel .tA
  have hB := schreier_rep_rel .tB
  have hC := schreier_rep_rel .tC
  have hAB := schreier_rep_rel .tAB
  have hCB := schreier_rep_rel .tCB
  simp only [cosetRep, TauCeti.Schreier.rewrite_cons_true, TauCeti.Schreier.rewrite_nil,
    actionPerm_abc, permA, permB, permC, Equiv.coe_fn_symm_mk,
    PresentedGroup.mk_mk, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Bool.cond_true, mul_one] at hA hB hC hAB hCB
  rw [hA, one_mul] at hAB
  rw [hC, one_mul] at hCB
  exact ⟨hA, hB, hC, hAB, hCB⟩

private lemma schreier_z2_and_gamma_rels :
    ((PresentedGroup.of (.tA, .c) : X3SchreierPresented) =
        PresentedGroup.of (.tC, .a)) ∧
    ((PresentedGroup.of (.tA, .c) : X3SchreierPresented) =
        PresentedGroup.of (.tA, .a) * PresentedGroup.of (.tC, .c)) ∧
    ((PresentedGroup.of (.tC, .a) : X3SchreierPresented) =
        PresentedGroup.of (.tC, .c) * PresentedGroup.of (.tA, .a)) ∧
    ((PresentedGroup.of (.tA, .a) : X3SchreierPresented) * PresentedGroup.of (.tC, .c) =
        PresentedGroup.of (.tC, .c) * PresentedGroup.of (.tA, .a)) ∧
    ((PresentedGroup.of (.tB, .a) : X3SchreierPresented) * PresentedGroup.of (.tCB, .c) =
        PresentedGroup.of (.tB, .c) * PresentedGroup.of (.tAB, .a)) ∧
    ((PresentedGroup.of (.tAB, .a) : X3SchreierPresented) * PresentedGroup.of (.tB, .c) =
        PresentedGroup.of (.tAB, .c) * PresentedGroup.of (.tCB, .a)) ∧
    ((PresentedGroup.of (.tCB, .a) : X3SchreierPresented) * PresentedGroup.of (.tAB, .c) =
        PresentedGroup.of (.tCB, .c) * PresentedGroup.of (.tB, .a)) := by
  obtain ⟨e1a, _, e1c, _, _⟩ := schreier_tree_edges
  have r1 := schreier_rel_at .t1
  have rA := schreier_rel_at .tA
  have rAB := schreier_rel_at .tAB
  have rC := schreier_rel_at .tC
  have rCB := schreier_rel_at .tCB
  have rB := schreier_rel_at .tB
  simp only [TauCeti.Schreier.rewrite_cons_true, TauCeti.Schreier.rewrite_cons_false,
    TauCeti.Schreier.rewrite_nil, actionPerm_abc, actionPerm_abc_symm,
    permA, permC, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, PresentedGroup.mk_mk,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Bool.cond_true, Bool.cond_false,
    mul_one] at r1 rA rAB rC rCB rB
  rw [e1a, e1c, one_mul, inv_one, mul_one] at r1
  have hm_eq_r : (PresentedGroup.of (.tA, .c) : X3SchreierPresented) =
      PresentedGroup.of (.tC, .a) := mul_inv_eq_one.mp r1
  rw [e1a, inv_one, one_mul, ← mul_assoc] at rA
  have hm_eq_tg : (PresentedGroup.of (.tA, .c) : X3SchreierPresented) =
      PresentedGroup.of (.tA, .a) * PresentedGroup.of (.tC, .c) :=
    (mul_inv_eq_one.mp rA).symm
  rw [e1c, one_mul] at rC
  have hr_eq_gt : (PresentedGroup.of (.tC, .a) : X3SchreierPresented) =
      PresentedGroup.of (.tC, .c) * PresentedGroup.of (.tA, .a) := by
    calc (PresentedGroup.of (.tC, .a) : X3SchreierPresented)
        = (PresentedGroup.of (.tC, .a) * ((PresentedGroup.of (.tA, .a))⁻¹ *
            (PresentedGroup.of (.tC, .c))⁻¹)) *
            (PresentedGroup.of (.tC, .c) * PresentedGroup.of (.tA, .a)) := by group
      _ = PresentedGroup.of (.tC, .c) * PresentedGroup.of (.tA, .a) := by rw [rC, one_mul]
  have htg_comm : (PresentedGroup.of (.tA, .a) : X3SchreierPresented) *
      PresentedGroup.of (.tC, .c) =
      PresentedGroup.of (.tC, .c) * PresentedGroup.of (.tA, .a) :=
    hm_eq_tg.symm.trans (hm_eq_r.trans hr_eq_gt)
  have hxy_uv : (PresentedGroup.of (.tB, .a) : X3SchreierPresented) *
      PresentedGroup.of (.tCB, .c) =
      PresentedGroup.of (.tB, .c) * PresentedGroup.of (.tAB, .a) := by
    calc (PresentedGroup.of (.tB, .a) : X3SchreierPresented) * PresentedGroup.of (.tCB, .c)
        = (PresentedGroup.of (.tB, .a) * (PresentedGroup.of (.tCB, .c) *
            ((PresentedGroup.of (.tAB, .a))⁻¹ * (PresentedGroup.of (.tB, .c))⁻¹))) *
            (PresentedGroup.of (.tB, .c) * PresentedGroup.of (.tAB, .a)) := by group
      _ = _ := by rw [rB, one_mul]
  have hvu_pq : (PresentedGroup.of (.tAB, .a) : X3SchreierPresented) *
      PresentedGroup.of (.tB, .c) =
      PresentedGroup.of (.tAB, .c) * PresentedGroup.of (.tCB, .a) := by
    calc (PresentedGroup.of (.tAB, .a) : X3SchreierPresented) * PresentedGroup.of (.tB, .c)
        = (PresentedGroup.of (.tAB, .a) * (PresentedGroup.of (.tB, .c) *
            ((PresentedGroup.of (.tCB, .a))⁻¹ * (PresentedGroup.of (.tAB, .c))⁻¹))) *
            (PresentedGroup.of (.tAB, .c) * PresentedGroup.of (.tCB, .a)) := by group
      _ = _ := by rw [rAB, one_mul]
  have hqp_yx : (PresentedGroup.of (.tCB, .a) : X3SchreierPresented) *
      PresentedGroup.of (.tAB, .c) =
      PresentedGroup.of (.tCB, .c) * PresentedGroup.of (.tB, .a) := by
    calc (PresentedGroup.of (.tCB, .a) : X3SchreierPresented) * PresentedGroup.of (.tAB, .c)
        = (PresentedGroup.of (.tCB, .a) * (PresentedGroup.of (.tAB, .c) *
            ((PresentedGroup.of (.tB, .a))⁻¹ * (PresentedGroup.of (.tCB, .c))⁻¹))) *
            (PresentedGroup.of (.tCB, .c) * PresentedGroup.of (.tB, .a)) := by group
      _ = _ := by rw [rCB, one_mul]
  exact ⟨hm_eq_r, hm_eq_tg, hr_eq_gt, htg_comm, hxy_uv, hvu_pq, hqp_yx⟩

private def targetToSchreier : XThreeTarget →* X3SchreierPresented :=
  let hrels := schreier_z2_and_gamma_rels
  Monoid.Coprod.lift
    (Monoid.Coprod.lift
      { toFun := fun p ↦
          (PresentedGroup.of (.tA, .a)) ^ Multiplicative.toAdd p.1 *
            (PresentedGroup.of (.tC, .c)) ^ Multiplicative.toAdd p.2
        map_one' := by simp
        map_mul' := fun p q ↦ by
          simp only [Prod.fst_mul, Prod.snd_mul, toAdd_mul, zpow_add]
          have hcomm : Commute
              ((PresentedGroup.of (.tA, .a) : X3SchreierPresented) ^ Multiplicative.toAdd q.1)
              ((PresentedGroup.of (.tC, .c)) ^ Multiplicative.toAdd p.2) :=
            (Commute.zpow_left hrels.2.2.2.1 _).zpow_right _
          calc _ = (PresentedGroup.of (.tA, .a) : X3SchreierPresented) ^ Multiplicative.toAdd p.1 *
              ((PresentedGroup.of (.tA, .a)) ^ Multiplicative.toAdd q.1 *
                (PresentedGroup.of (.tC, .c)) ^ Multiplicative.toAdd p.2) *
              (PresentedGroup.of (.tC, .c)) ^ Multiplicative.toAdd q.2 := by group
            _ = _ := by rw [hcomm.eq]; group }
      (FreeGroup.lift fun
        | 0 => PresentedGroup.of (.tAB, .b)
        | 1 => PresentedGroup.of (.tCB, .b)
        | 2 => PresentedGroup.of (.tB, .b)))
    (PresentedGroup.toGroup
      (f := fun
        | .x => PresentedGroup.of (.tB, .a)
        | .y => PresentedGroup.of (.tCB, .c)
        | .u => PresentedGroup.of (.tB, .c)
        | .v => PresentedGroup.of (.tAB, .a)
        | .p => PresentedGroup.of (.tAB, .c)
        | .q => PresentedGroup.of (.tCB, .a)) <| by
      rintro r hr
      rw [gammaRelSet_def] at hr
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
      rcases hr with rfl | rfl | rfl
      · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
        exact mul_inv_eq_one.mpr hrels.2.2.2.2.1
      · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
        exact mul_inv_eq_one.mpr hrels.2.2.2.2.2.1
      · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
        exact mul_inv_eq_one.mpr hrels.2.2.2.2.2.2)

private lemma targetToSchreier_comp_schreierToTarget :
    targetToSchreier.comp schreierToTarget = MonoidHom.id X3SchreierPresented := by
  obtain ⟨e1a, e1b, e1c, eAb, eCb⟩ := schreier_tree_edges
  obtain ⟨_, hm_tg, hr_gt, _, _, _, _⟩ := schreier_z2_and_gamma_rels
  apply PresentedGroup.ext
  rintro ⟨q, g⟩
  cases q <;> cases g <;>
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply, schreierToTarget,
      PresentedGroup.toGroup.of, edgeToTarget, map_one, map_mul]
  · exact e1a.symm
  · exact e1b.symm
  · exact e1c.symm
  · simp [targetToSchreier, x3T]
  · exact eAb.symm
  · simp only [targetToSchreier, x3T, x3G_z, Monoid.Coprod.lift_apply_inl, MonoidHom.coe_mk,
      OneHom.coe_mk, toAdd_ofAdd, zpow_one, zpow_zero, mul_one, one_mul]
    exact hm_tg.symm
  · simp [targetToSchreier, x3Gam]
  · simp [targetToSchreier, x3F]
  · simp [targetToSchreier, x3Gam]
  · simp only [targetToSchreier, x3T, x3G_z, Monoid.Coprod.lift_apply_inl, MonoidHom.coe_mk,
      OneHom.coe_mk, toAdd_ofAdd, zpow_one, zpow_zero, mul_one, one_mul]
    exact hr_gt.symm
  · exact eCb.symm
  · simp [targetToSchreier, x3G_z]
  · simp [targetToSchreier, x3Gam]
  · simp [targetToSchreier, x3F]
  · simp [targetToSchreier, x3Gam]
  · simp [targetToSchreier, x3Gam]
  · simp [targetToSchreier, x3F]
  · simp [targetToSchreier, x3Gam]

private lemma schreierToTarget_comp_targetToSchreier :
    schreierToTarget.comp targetToSchreier = MonoidHom.id XThreeTarget := by
  apply Monoid.Coprod.hom_ext
  · apply Monoid.Coprod.hom_ext
    · refine DFunLike.ext _ _ fun p ↦ ?_
      have hp : p = (Multiplicative.ofAdd 1, Multiplicative.ofAdd 0) ^ Multiplicative.toAdd p.1 *
          (Multiplicative.ofAdd 0, Multiplicative.ofAdd 1) ^ Multiplicative.toAdd p.2 := by
        ext <;> simp [← ofAdd_zsmul]
      rw [hp, map_mul, map_zpow, map_zpow, map_mul, map_zpow, map_zpow]
      rfl
    · exact @FreeGroup.ext_hom (Fin 3) XThreeTarget _ _ _ fun i ↦ by
        fin_cases i <;> rfl
  · exact @PresentedGroup.ext GammaGen XThreeTarget _ gammaRelSet _ _ fun g ↦ by
      cases g <;> rfl

private noncomputable def schreierEquivTarget : X3SchreierPresented ≃* XThreeTarget :=
  MonoidHom.toMulEquiv schreierToTarget targetToSchreier
    targetToSchreier_comp_schreierToTarget schreierToTarget_comp_targetToSchreier

private noncomputable def stabilizerCoset3EquivXThree :
    MulAction.stabilizer ABCPresented Coset3.t1 ≃* XSubgroup 3 where
  toFun := fun ⟨x, hx⟩ ↦ ⟨(abcEquivFVPThree x : FlatVirtualBraidGroup 3),
    (mem_stabilizer_coset3_iff x).mp hx⟩
  invFun := fun ⟨w, hw⟩ ↦
    have hw_fvp : w ∈ FVP 3 := by
      rw [XSubgroup_def, Subgroup.mem_inf] at hw; exact hw.1
    ⟨abcEquivFVPThree.symm ⟨w, hw_fvp⟩, by
      rw [mem_stabilizer_coset3_iff, MulEquiv.apply_symm_apply]; exact hw⟩
  left_inv := fun ⟨_, _⟩ ↦ by ext; simp
  right_inv := fun ⟨_, _⟩ ↦ by ext; simp
  map_mul' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ by ext; simp

private noncomputable def schreierEquivStabilizer :
    X3SchreierPresented ≃* MulAction.stabilizer ABCPresented Coset3.t1 :=
  @TauCeti.Schreier.stabilizerEquiv FVPThreeGen Coset3 abcWordRelSet
    instMulActionABCPresentedCoset3 .t1 cosetRep cosetRep_spec cosetRep_base

/-- Explicit group isomorphism
$$X_3 \simeq (\mathbb{Z}^2 * \mathbb{F}_3) * \Gamma$$
obtained via Reidemeister--Schreier rewriting of $X_3 = \ker(\nu_3|_{FVP_3})$ along the
transversal $T = \{1, a, ab, c, cb, b\}$ in $FVP_3 = \langle a, b, c \mid [a, c] = 1 \rangle$. -/
noncomputable def xThreeEquiv :
    XSubgroup 3 ≃* ((Multiplicative ℤ × Multiplicative ℤ) ∗ FreeGroup (Fin 3)) ∗ GammaGroup :=
  stabilizerCoset3EquivXThree.symm.trans (schreierEquivStabilizer.symm.trans schreierEquivTarget)

end RankThreeX

end Papers.arxiv_2306_11239
