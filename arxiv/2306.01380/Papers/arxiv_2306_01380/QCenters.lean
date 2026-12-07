module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emzar Khmaladze, Manuel Ladra, "$q$-crossed
   modules and $q$-capability of Lie algebras", arXiv:2306.01380v1,
   https://arxiv.org/abs/2306.01380v1, DOI: https://doi.org/10.1142/s0219498825501233. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_01380.QCapability
public import Papers.arxiv_2306_01380.QProductProperties

import Mathlib.Data.ZMod.QuotientRing

/-!
# The $q$-Tensor Center and Coincidence with the $q$-Exterior Center

This module formalizes Section `\ref{S:E}` of Emzar Khmaladze and Manuel Ladra, *$q$-crossed
modules and $q$-capability of Lie algebras* (`arXiv:2306.01380`,
`main.tex`, lines 683–802):

1. **The $q$-tensor center (`\label{Def q-tensor center}`)**: `qTensorCenter R q L : LieIdeal R L`,
   its membership equivalence `mem_qTensorCenter_iff`, the inclusion chain
   `qTensorCenter_le_qExteriorCenter`, `qTensorCenter_le_qCenter`, `qTensorCenter_le_center`, and
   Lie-isomorphism invariance `qTensorCenter_congr`.
2. **Intersection lemma (`\label{lemma3}`)**: when `QAbQuot R q L` is free over `QRing R q` (for
   all `q : ℕ`), the image of `qTensorDividedSquareMap R q L` (equivalently
   `qTensorDividedSquareModQMap R q L`) meets the kernel of the induced projection
   `mapQTensor q (f := qAbQuotMk R q L) le_top` trivially.
3. **Splitting of the $q$-tensor product (`\label{P:pr}`, `\label{E:eq2}`)**:
   - **Sharp repair (for all `q : ℕ`)**: under `[Module.Free (QRing R q) (QAbQuot R q L)]`,
     `QTensor R q L ⊤ ≃ₗ⁅R⁆ QExterior R q L ⊤ × AbelianLie (Γ^2_{QRing R q}(QAbQuot R q L))`
     (`qTensorEquivQExteriorProdDividedSquareModQ`).
   - **Literal `Γ_R` disproof**: over `R = ℤ`, `q = 2`, `L = LieAlgebra.AbelianLie (ZMod 2)`,
     `free_qAbQuot_int_zmod_two` holds, yet `QTensor ℤ 2 L ⊤` has cardinality `4` while
     `QExterior ℤ 2 L ⊤ × AbelianLie (Γ^2_ℤ(QAbQuot ℤ 2 L))` has cardinality `8`.
4. **Coincidence of $q$-tensor and $q$-exterior centers (`\label{T:t_e_centers}`)**:
   - **Sharp repair (`0 < q`)**: under `0 < q` and `[Module.Free (QRing R q) (QAbQuot R q L)]`,
     `qExteriorCenter R q L ⊓ qHash R q L ⊤ = qTensorCenter R q L`,
     `qExteriorCenter R q L ≤ qHash R q L ⊤` (in fact without freeness), and
     `qTensorCenter R q L = qExteriorCenter R q L` (`qTensorCenter_eq_qExteriorCenter`).
   - **Literal `q = 0` disproof**: over `R = ℚ`, `q = 0`, `L = LieAlgebra.AbelianLie ℚ`,
     `QAbQuot ℚ 0 L` is free of rank `1` over `QRing ℚ 0`, yet `qTensorCenter ℚ 0 L = ⊥` while
     `qExteriorCenter ℚ 0 L = ⊤`.

## Main declarations

* `Papers.«arxiv-2306.01380».qTensorCenter`, `Papers.«arxiv-2306.01380».mem_qTensorCenter_iff`,
  `Papers.«arxiv-2306.01380».qTensorCenter_le_qExteriorCenter`,
  `Papers.«arxiv-2306.01380».qTensorCenter_le_qCenter`,
  `Papers.«arxiv-2306.01380».qTensorCenter_le_center`,
  `Papers.«arxiv-2306.01380».qTensorCenter_congr`: Definition `\label{Def q-tensor center}` and
  inclusion chain.
* `Papers.«arxiv-2306.01380».inf_range_qTensorDividedSquareModQMap_ker_mapQTensor`,
  `Papers.«arxiv-2306.01380».inf_range_qTensorDividedSquareMap_ker_mapQTensor`,
  `Papers.«arxiv-2306.01380».disjoint_range_qTensorDividedSquareMap_ker_mapQTensor`: Lemma
  `\label{lemma3}`.
* `Papers.«arxiv-2306.01380».qTensorDividedSquareModQLieHom`,
  `Papers.«arxiv-2306.01380».qTensorEquivQExteriorProdDividedSquareModQ`: sharp repair of
  Proposition `\label{P:pr}` (`\label{E:eq2}`) for all `q : ℕ`.
* `Papers.«arxiv-2306.01380».natCard_qTensor_int_zmod_two`,
  `Papers.«arxiv-2306.01380».natCard_qExterior_int_zmod_two`,
  `Papers.«arxiv-2306.01380».natCard_dividedSquare_int_qAbQuot_zmod_two`,
  `Papers.«arxiv-2306.01380».not_nonempty_qTensor_equiv_prod_dividedSquare_int_zmod_two`,
  `Papers.«arxiv-2306.01380».not_nonempty_qTensor_lieEquiv_prod_dividedSquare_int_zmod_two`,
  `Papers.«arxiv-2306.01380».not_forall_qTensor_lieEquiv_prod_dividedSquare`:
  disproofs of literal `\label{P:pr}` (`Γ_R`) at `R = ℤ`, `q = 2`, `L = AbelianLie (ZMod 2)`.
* `Papers.«arxiv-2306.01380».qExteriorCenter_inf_qHash_le_qTensorCenter`,
  `Papers.«arxiv-2306.01380».qTensorCenter_le_qHash`,
  `Papers.«arxiv-2306.01380».qExteriorCenter_inf_qHash_eq_qTensorCenter`,
  `Papers.«arxiv-2306.01380».qExteriorCenter_le_qHash`,
  `Papers.«arxiv-2306.01380».qTensorCenter_eq_qExteriorCenter`: sharp repair of Theorem
  `\label{T:t_e_centers}` for `0 < q`.
* `Papers.«arxiv-2306.01380».free_qAbQuot_rat_zero`,
  `Papers.«arxiv-2306.01380».qTensorCenter_rat_zero_abelian_eq_bot`,
  `Papers.«arxiv-2306.01380».qExteriorCenter_rat_zero_abelian_eq_top`,
  `Papers.«arxiv-2306.01380».not_literal_t_e_centers_rat_zero`,
  `Papers.«arxiv-2306.01380».not_forall_qTensorCenter_eq_qExteriorCenter`: disproof of literal
  `\label{T:t_e_centers}` at `q = 0` (`R = ℚ`, `L = AbelianLie ℚ`).

## Source correspondence

In `main.tex` (`arXiv:2306.01380`, Section `\ref{S:E}`):
* Definition `\label{Def q-tensor center}` and inclusions (lines 689–699): `qTensorCenter`,
  `mem_qTensorCenter_iff`, `qTensorCenter_le_qExteriorCenter`, `qTensorCenter_le_qCenter`,
  `qTensorCenter_le_center`, `qTensorCenter_congr`.
* Lemma `\label{lemma3}` (lines 701–722):
  `inf_range_qTensorDividedSquareModQMap_ker_mapQTensor`,
  `inf_range_qTensorDividedSquareMap_ker_mapQTensor`,
  `disjoint_range_qTensorDividedSquareMap_ker_mapQTensor`.
* Proposition `\label{P:pr}` and equation `\label{E:eq2}` (lines 724–760):
  `qTensorEquivQExteriorProdDividedSquareModQ`.
* Theorem `\label{T:t_e_centers}` (lines 762–802):
  `qExteriorCenter_inf_qHash_eq_qTensorCenter`, `qExteriorCenter_le_qHash`,
  `qTensorCenter_eq_qExteriorCenter`.

## Formalization notes

In `main.tex`:
* Proposition `\label{P:pr}` (`\label{E:eq2}`, lines 724–729) writes `Γ(g / (g #_q g))` over
  the ground ring `R` rather than over `R_q = R / qR` (inherited from Theorem `\label{theorem1}`).
  At `R = ℤ`, `q = 2`, `L = AbelianLie (ZMod 2)`, `QAbQuot ℤ 2 L` is free over `QRing ℤ 2`, yet
  `QTensor ℤ 2 L ⊤` has cardinality `4` while `QExterior ℤ 2 L ⊤ × Γ^2_ℤ(QAbQuot ℤ 2 L)` has
  cardinality `8` (`not_nonempty_qTensor_equiv_prod_dividedSquare_int_zmod_two`).
* Theorem `\label{T:t_e_centers}` (lines 762–765) omits the hypothesis `0 < q` (inherited from
  Proposition `\label{abelian1}`). At `R = ℚ`, `q = 0`, `L = AbelianLie ℚ`, `QAbQuot ℚ 0 L` is
  free of rank `1` over `QRing ℚ 0`, yet `qTensorCenter ℚ 0 L = ⊥ ≠ ⊤ = qExteriorCenter ℚ 0 L`
  (`not_literal_t_e_centers_rat_zero`).
-/

public section

namespace Papers.arxiv_2306_01380

open LieAlgebra
open scoped Pointwise TensorProduct

universe uR uL uL'

/-! ### 1. The $q$-tensor center (`\label{Def q-tensor center}`) -/

section QTensorCenter

variable (R : Type uR) [CommRing R] (q : ℕ)
variable (L : Type uL) [LieRing L] [LieAlgebra R L]

/-- The `q`-tensor center `Z^⊗_q(L) = {g ∈ L | {g} = 0 ∧ ∀ x : L, g ⊗ x = 0}` of an
`R`-Lie algebra `L`, as a Lie ideal (`\label{Def q-tensor center}`). -/
def qTensorCenter : LieIdeal R L where
  carrier :=
    {g : L |
      qBrace q (⟨g, trivial⟩ : (⊤ : LieIdeal R L)) = (0 : QTensor R q L ⊤) ∧
        ∀ x : L, tm q (⟨g, trivial⟩ : (⊤ : LieIdeal R L)) x = (0 : QTensor R q L ⊤)}
  zero_mem' := ⟨qBrace_zero, tm_zero_left⟩
  add_mem' {a b} ha hb :=
    ⟨by
      change qBrace q ((⟨a, trivial⟩ : (⊤ : LieIdeal R L)) + ⟨b, trivial⟩) = 0
      rw [qBrace_add, ha.1, hb.1, add_zero],
    fun x ↦ by
      change tm q ((⟨a, trivial⟩ : (⊤ : LieIdeal R L)) + ⟨b, trivial⟩) x = 0
      rw [t2, ha.2 x, hb.2 x, add_zero]⟩
  smul_mem' r a ha :=
    ⟨by
      change qBrace q (r • (⟨a, trivial⟩ : (⊤ : LieIdeal R L))) = 0
      rw [qBrace_smul, ha.1, smul_zero],
    fun x ↦ by
      change tm q (r • (⟨a, trivial⟩ : (⊤ : LieIdeal R L))) x = 0
      rw [← t1a, ha.2 x, smul_zero]⟩
  lie_mem {y g} hg := by
    have h0 : ⁅y, g⁆ = 0 := by
      rw [← lie_skew, ← xiTensor_tm (R := R) (q := q) (L := L) (H := ⊤) ⟨g, trivial⟩ y,
        hg.2 y, map_zero, neg_zero]
    rw [Set.mem_ofPred_eq, h0]
    exact ⟨qBrace_zero, tm_zero_left⟩

variable {R q L}

@[simp, grind =]
theorem mem_qTensorCenter_iff {g : L} :
    g ∈ qTensorCenter R q L ↔
      qBrace q (⟨g, trivial⟩ : (⊤ : LieIdeal R L)) = (0 : QTensor R q L ⊤) ∧
        ∀ x : L, tm q (⟨g, trivial⟩ : (⊤ : LieIdeal R L)) x = (0 : QTensor R q L ⊤) :=
  Iff.rfl

variable (R q L)

/-- The `q`-tensor center is contained in the `q`-exterior center. -/
theorem qTensorCenter_le_qExteriorCenter : qTensorCenter R q L ≤ qExteriorCenter R q L := by
  intro g hg
  rw [mem_qTensorCenter_iff] at hg
  rw [mem_qExteriorCenter_iff]
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [← qExteriorMk_qBrace, hg.1, map_zero]
  · rw [← qExteriorMk_tm, hg.2 x, map_zero]

/-- The `q`-tensor center is contained in the `q`-center. -/
theorem qTensorCenter_le_qCenter : qTensorCenter R q L ≤ qCenter R q L :=
  (qTensorCenter_le_qExteriorCenter R q L).trans (qExteriorCenter_le_qCenter R q L)

/-- The `q`-tensor center is contained in the center. -/
theorem qTensorCenter_le_center : qTensorCenter R q L ≤ center R L :=
  (qTensorCenter_le_qCenter R q L).trans (qCenter_le_center R q L)

variable {R q L}

/-- A Lie algebra isomorphism preserves the `q`-tensor center. -/
theorem qTensorCenter_congr {L' : Type uL'} [LieRing L'] [LieAlgebra R L']
    (e : L ≃ₗ⁅R⁆ L') :
    (qTensorCenter R q L).map e.toLieHom = qTensorCenter R q L' := by
  have hmap : (⊤ : LieIdeal R L).map e.toLieHom = ⊤ :=
    eq_top_iff.mpr fun z _ ↦ let ⟨y, hy⟩ := e.surjective z; hy ▸ LieIdeal.mem_map trivial
  let E : QTensor R q L ⊤ ≃ₗ⁅R⁆ QTensor R q L' ⊤ := congrQTensor q e hmap
  have hequiv (g : L) : e g ∈ qTensorCenter R q L' ↔ g ∈ qTensorCenter R q L := by
    rw [mem_qTensorCenter_iff, mem_qTensorCenter_iff]
    refine and_congr ?_ ?_
    · have hbr : qBrace q (⟨e g, trivial⟩ : (⊤ : LieIdeal R L')) = E (qBrace q ⟨g, trivial⟩) :=
        (congrQTensor_qBrace q e hmap ⟨g, trivial⟩).symm
      rw [hbr]
      exact map_eq_zero_iff E E.injective
    · constructor
      · intro hx x
        have hx' := hx (e x)
        have htm : tm q (⟨e g, trivial⟩ : (⊤ : LieIdeal R L')) (e x) =
            E (tm q ⟨g, trivial⟩ x) :=
          (congrQTensor_tm q e hmap ⟨g, trivial⟩ x).symm
        rw [htm] at hx'
        exact (map_eq_zero_iff E E.injective).mp hx'
      · intro hx x'
        obtain ⟨x, rfl⟩ := e.surjective x'
        change tm q ⟨e g, LieSubmodule.mem_top _⟩ (e x) = 0
        rw [← congrQTensor_tm q e hmap ⟨g, trivial⟩ x, hx x, map_zero]
  ext z
  obtain ⟨g, rfl⟩ := e.surjective z
  change e g ∈ (qTensorCenter R q L).map e.toLieHom ↔ e g ∈ qTensorCenter R q L'
  rw [hequiv g]
  constructor
  · intro hg
    obtain ⟨⟨g₀, hg₀⟩, hgg₀⟩ := LieIdeal.mem_map_of_surjective e.surjective hg
    have hgg₀' : e g₀ = e g := hgg₀
    rw [← e.injective hgg₀']
    exact hg₀
  · exact fun hg ↦ LieIdeal.mem_map hg

end QTensorCenter

/-! ### 2. Intersection lemma (`\label{lemma3}`) -/

section Lemma3

private def abelianLieMap {R : Type uR} [CommRing R] {M N : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) : AbelianLie M →ₗ⁅R⁆ AbelianLie N where
  toLinearMap := (AbelianLie.linearEquiv R N).toLinearMap.comp
    (f.comp (AbelianLie.linearEquiv R M).symm.toLinearMap)
  map_lie' := by intro _ _; exact AbelianLie.ext (by simp)

private lemma abelianLieMap_apply {R : Type uR} [CommRing R] {M N : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (x : M) :
    abelianLieMap f ⟨x⟩ = ⟨f x⟩ :=
  rfl

private def prodSndLieHom (R : Type uR) [CommRing R] (L₁ L₂ : Type*)
    [LieRing L₁] [LieAlgebra R L₁] [LieRing L₂] [LieAlgebra R L₂] :
    L₁ × L₂ →ₗ⁅R⁆ L₂ where
  toLinearMap := LinearMap.snd R L₁ L₂
  map_lie' := rfl

private lemma prodSndLieHom_apply (R : Type uR) [CommRing R] (L₁ L₂ : Type*)
    [LieRing L₁] [LieAlgebra R L₁] [LieRing L₂] [LieAlgebra R L₂] (x : L₁ × L₂) :
    prodSndLieHom R L₁ L₂ x = x.2 :=
  rfl

private noncomputable def qTensorAbQuotToTensorSquareHom
    (R : Type uR) [CommRing R] (q : ℕ) (L : Type uL) [LieRing L] [LieAlgebra R L] :
    QTensor R q (QAbQuot R q L) ⊤ →ₗ⁅R⁆
      AbelianLie (QAbQuot R q L ⊗[QRing R q] QAbQuot R q L) :=
  match q with
  | 0 =>
    let M := QAbQuot R 0 L
    (abelianLieMap (DividedPowerAlgebra.restrictTensorSquare R (QRing R 0) M)).comp
      (qTensorZeroAbelianEquiv R M).toLieHom
  | n + 1 =>
    let M := QAbQuot R (n + 1) L
    let S : Submodule R M := ((n + 1 : ℕ) : R) • (⊤ : Submodule R M)
    have hS : S = ⊥ := eq_bot_iff.mpr fun x hx ↦ by
      rcases (Submodule.mem_smul_pointwise_iff_exists x ((n + 1 : ℕ) : R) ⊤).mp hx with
        ⟨a, -, rfl⟩
      exact QAbQuot.isTorsionBy R (n + 1) L (x := a)
    let eR : (M ⧸ S) ≃ₗ[R] M := S.quotEquivOfEqBot hS
    let eQ : (M ⧸ S) ≃ₗ[QRing R (n + 1)] M :=
      { toAddEquiv := eR.toAddEquiv
        map_smul' := fun c y ↦ by
          obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
          rw [RingHom.id_apply, ← Ideal.Quotient.algebraMap_eq, algebraMap_smul, algebraMap_smul]
          exact eR.map_smul r y }
    (abelianLieMap ((TensorProduct.congr eQ eQ).toLinearMap.restrictScalars R)).comp
      ((prodSndLieHom R M _).comp
        (qTensorAbelianEquiv (R := R) (L := M) (Nat.succ_pos n)).toLieHom)

variable {R : Type uR} [CommRing R] {q : ℕ} {L : Type uL} [LieRing L] [LieAlgebra R L]

private lemma qTensorAbQuotToTensorSquareHom_tm (x y : QAbQuot R q L) :
    qTensorAbQuotToTensorSquareHom R q L (tm q ⟨x, trivial⟩ y) = ⟨x ⊗ₜ[QRing R q] y⟩ := by
  cases q with
  | zero =>
    dsimp [qTensorAbQuotToTensorSquareHom]
    rw [qTensorZeroAbelianEquiv_tm, abelianLieMap_apply,
      DividedPowerAlgebra.restrictTensorSquare_tmul]
  | succ n =>
    dsimp [qTensorAbQuotToTensorSquareHom]
    rw [qTensorAbelianEquiv_tm (R := R) (q := n + 1) (L := QAbQuot R (n + 1) L)
        (Nat.succ_pos n) ⟨x, trivial⟩ y,
      prodSndLieHom_apply, abelianLieMap_apply, LinearMap.coe_restrictScalars,
      TensorProduct.map_tmul]
    apply AbelianLie.ext
    simp

private lemma qTensorAbQuotToTensorSquareHom_comp_dividedSquare
    (w : DividedPowerAlgebra.homogeneousSubmodule (R := QRing R q) (M := QAbQuot R q L) 2) :
    qTensorAbQuotToTensorSquareHom R q L
        (mapQTensor q (f := qAbQuotMk R q L) (H := ⊤) (H' := ⊤) le_top
          (qTensorDividedSquareModQMap R q L w)) =
      ⟨DividedPowerAlgebra.toTensorSquare (QRing R q) (QAbQuot R q L) w⟩ := by
  let M := QAbQuot R q L
  let p := mapQTensor (R := R) (L := L) (L' := M) q (f := qAbQuotMk R q L) (H := ⊤) (H' := ⊤)
    le_top
  let fR : DividedPowerAlgebra.homogeneousSubmodule (R := QRing R q) (M := M) 2 →ₗ[R]
      (M ⊗[QRing R q] M) :=
    (AbelianLie.linearEquiv R _).symm.toLinearMap.comp
      ((qTensorAbQuotToTensorSquareHom R q L).toLinearMap.comp
        (p.toLinearMap.comp (qTensorDividedSquareModQMap R q L)))
  let fQ : DividedPowerAlgebra.homogeneousSubmodule (R := QRing R q) (M := M) 2 →ₗ[QRing R q]
      (M ⊗[QRing R q] M) :=
    { toFun := fR
      map_add' := fR.map_add
      map_smul' := fun c z ↦ by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
        rw [RingHom.id_apply, ← Ideal.Quotient.algebraMap_eq, algebraMap_smul, algebraMap_smul,
          fR.map_smul] }
  have hEq : fQ = DividedPowerAlgebra.toTensorSquare (QRing R q) M :=
    DividedPowerAlgebra.homogeneousSubmodule_two_ext fun x ↦ by
      obtain ⟨g, rfl⟩ := qAbQuotMk_surjective R q L x
      change ((qTensorAbQuotToTensorSquareHom R q L (p (qTensorDividedSquareModQMap R q L
        (QuadraticMap.universalDividedSquare (QRing R q) M (qAbQuotMk R q L g))))).val) =
        DividedPowerAlgebra.toTensorSquare (QRing R q) M
          (QuadraticMap.universalDividedSquare (QRing R q) M (qAbQuotMk R q L g))
      rw [QuadraticMap.universalDividedSquare_apply, qTensorDividedSquareModQMap_dp,
        show p (tm q ⟨g, trivial⟩ g) =
          tm q ⟨qAbQuotMk R q L g, trivial⟩ (qAbQuotMk R q L g) from
        mapQTensor_tm q (f := qAbQuotMk R q L) (H := ⊤) (H' := ⊤) le_top ⟨g, trivial⟩ g,
        qTensorAbQuotToTensorSquareHom_tm, DividedPowerAlgebra.toTensorSquare_dp]
  exact AbelianLie.ext (DFunLike.congr_fun hEq w)

variable (R q L)

/-- **Lemma (`\label{lemma3}`), sharp `Γ^2_{QRing R q}` form**: when `QAbQuot R q L` is free over
`QRing R q` (for any `q : ℕ`), the image of `qTensorDividedSquareModQMap R q L` intersects the
kernel of `mapQTensor q (f := qAbQuotMk R q L) le_top` trivially. -/
theorem inf_range_qTensorDividedSquareModQMap_ker_mapQTensor
    [Module.Free (QRing R q) (QAbQuot R q L)] :
    LinearMap.range (qTensorDividedSquareModQMap R q L) ⊓
      LinearMap.ker (mapQTensor q (f := qAbQuotMk R q L) (H := ⊤) (H' := ⊤) le_top).toLinearMap =
      ⊥ := by
  rw [eq_bot_iff]
  rintro x ⟨⟨w, rfl⟩, hx⟩
  change mapQTensor q (f := qAbQuotMk R q L) (H := ⊤) (H' := ⊤) le_top
    (qTensorDividedSquareModQMap R q L w) = 0 at hx
  have hw0 :
      (⟨DividedPowerAlgebra.toTensorSquare (QRing R q) (QAbQuot R q L) w⟩ :
        AbelianLie (QAbQuot R q L ⊗[QRing R q] QAbQuot R q L)) = 0 := by
    rw [← qTensorAbQuotToTensorSquareHom_comp_dividedSquare, hx, map_zero]
  have hw : w = 0 := DividedPowerAlgebra.toTensorSquare_injective_of_free
    ((congrArg AbelianLie.val hw0).trans (map_zero _).symm)
  rw [hw, map_zero, Submodule.mem_bot]

/-- **Lemma (`\label{lemma3}`)**: when `QAbQuot R q L` is free over `QRing R q` (for any
`q : ℕ`), the image of `qTensorDividedSquareMap R q L` intersects the kernel of
`mapQTensor q (f := qAbQuotMk R q L) le_top` trivially. -/
theorem inf_range_qTensorDividedSquareMap_ker_mapQTensor
    [Module.Free (QRing R q) (QAbQuot R q L)] :
    LinearMap.range (qTensorDividedSquareMap R q L) ⊓
      LinearMap.ker (mapQTensor q (f := qAbQuotMk R q L) (H := ⊤) (H' := ⊤) le_top).toLinearMap =
      ⊥ := by
  rw [← range_qTensorDividedSquareModQMap_eq_range]
  exact inf_range_qTensorDividedSquareModQMap_ker_mapQTensor R q L

/-- Disjointness form of Lemma `\label{lemma3}`. -/
theorem disjoint_range_qTensorDividedSquareMap_ker_mapQTensor
    [Module.Free (QRing R q) (QAbQuot R q L)] :
    Disjoint (LinearMap.range (qTensorDividedSquareMap R q L))
      (LinearMap.ker
        (mapQTensor q (f := qAbQuotMk R q L) (H := ⊤) (H' := ⊤) le_top).toLinearMap) :=
  disjoint_iff.mpr (inf_range_qTensorDividedSquareMap_ker_mapQTensor R q L)

end Lemma3

/-! ### 3. Splitting of `QTensor` (`\label{P:pr}`, `\label{E:eq2}`) and `Γ_R` disproof -/

section PropPr

variable (R : Type uR) [CommRing R] (q : ℕ) (L : Type uL) [LieRing L] [LieAlgebra R L]

/-- Viewing `Γ^2_{QRing R q}(QAbQuot R q L)` as an abelian Lie algebra,
`qTensorDividedSquareModQMap R q L` is a Lie algebra homomorphism into `QTensor R q L ⊤`. -/
noncomputable def qTensorDividedSquareModQLieHom :
    AbelianLie (DividedPowerAlgebra.homogeneousSubmodule (R := QRing R q) (M := QAbQuot R q L) 2)
      →ₗ⁅R⁆ QTensor R q L ⊤ where
  toLinearMap :=
    (qTensorDividedSquareModQMap R q L).comp (AbelianLie.linearEquiv R _).symm.toLinearMap
  map_lie' {x y} := by
    change qTensorDividedSquareModQMap R q L ((AbelianLie.linearEquiv R _).symm ⁅x, y⁆) =
      ⁅qTensorDividedSquareModQMap R q L x.val, qTensorDividedSquareModQMap R q L y.val⁆
    rw [AbelianLie.lie_eq_zero, map_zero, map_zero]
    have hy : qTensorDividedSquareModQMap R q L y.val ∈
        LinearMap.range (qTensorDividedSquareModQMap R q L) := LinearMap.mem_range_self _ y.val
    rw [range_qTensorDividedSquareModQMap_eq_ker_qExteriorMk, ← LieHom.ker_toSubmodule,
      qExteriorMk_ker, qExteriorRelIdeal_toSubmodule] at hy
    have hz : qTensorDividedSquareModQMap R q L y.val ∈ center R (QTensor R q L ⊤) :=
      (Submodule.span_le.mpr (by rintro _ ⟨g, rfl⟩; exact tm_diag_mem_center g)) hy
    rw [LieModule.mem_maxTrivSubmodule] at hz
    exact (hz _).symm

@[simp, grind =]
theorem qTensorDividedSquareModQLieHom_apply
    (z : DividedPowerAlgebra.homogeneousSubmodule (R := QRing R q) (M := QAbQuot R q L) 2) :
    qTensorDividedSquareModQLieHom R q L ⟨z⟩ = qTensorDividedSquareModQMap R q L z := by
  dsimp [qTensorDividedSquareModQLieHom]
  rfl

@[simp, grind =]
theorem qExteriorMk_qTensorDividedSquareModQMap
    (w : DividedPowerAlgebra.homogeneousSubmodule (R := QRing R q) (M := QAbQuot R q L) 2) :
    qExteriorMk R q L ⊤ (qTensorDividedSquareModQMap R q L w) = 0 := by
  have hw : qTensorDividedSquareModQMap R q L w ∈
      LinearMap.ker (qExteriorMk R q L ⊤).toLinearMap := by
    rw [← range_qTensorDividedSquareModQMap_eq_ker_qExteriorMk]
    exact LinearMap.mem_range_self _ w
  exact hw

private noncomputable def qTensorDividedSquareModQRetract
    [Module.Free (QRing R q) (QAbQuot R q L)] :
    QTensor R q L ⊤ →ₗ⁅R⁆
      AbelianLie
        (DividedPowerAlgebra.homogeneousSubmodule (R := QRing R q) (M := QAbQuot R q L) 2) :=
  let M := QAbQuot R q L
  let r0Q : (M ⊗[QRing R q] M) →ₗ[QRing R q]
      DividedPowerAlgebra.homogeneousSubmodule (R := QRing R q) (M := M) 2 :=
    (LinearMap.snd (QRing R q) (⋀[QRing R q]^2 M) _).comp
      (DividedPowerAlgebra.tensorSquareEquivProdOfFree (QRing R q) M).toLinearMap
  let r0Lie : AbelianLie (M ⊗[QRing R q] M) →ₗ⁅R⁆
      AbelianLie (DividedPowerAlgebra.homogeneousSubmodule (R := QRing R q) (M := M) 2) :=
    { toLinearMap := (AbelianLie.linearEquiv R _).toLinearMap.comp
        ((r0Q.restrictScalars R).comp (AbelianLie.linearEquiv R _).symm.toLinearMap)
      map_lie' := by intro _ _; exact AbelianLie.ext (by simp) }
  let p := mapQTensor (R := R) (L := L) (L' := M) q (f := qAbQuotMk R q L) (H := ⊤) (H' := ⊤)
    le_top
  r0Lie.comp ((qTensorAbQuotToTensorSquareHom R q L).comp p)

private lemma qTensorDividedSquareModQRetract_apply_dividedSquare
    [Module.Free (QRing R q) (QAbQuot R q L)]
    (w : DividedPowerAlgebra.homogeneousSubmodule (R := QRing R q) (M := QAbQuot R q L) 2) :
    qTensorDividedSquareModQRetract R q L (qTensorDividedSquareModQMap R q L w) = ⟨w⟩ := by
  dsimp [qTensorDividedSquareModQRetract]
  rw [qTensorAbQuotToTensorSquareHom_comp_dividedSquare]
  apply AbelianLie.ext
  change (DividedPowerAlgebra.tensorSquareEquivProdOfFree (QRing R q) (QAbQuot R q L)
    (DividedPowerAlgebra.toTensorSquare (QRing R q) (QAbQuot R q L) w)).2 = w
  rw [DividedPowerAlgebra.tensorSquareEquivProdOfFree_toTensorSquare]

/-- **Sharp repair of Proposition `\label{P:pr}` (`\label{E:eq2}`) for all `q : ℕ`**:
when `QAbQuot R q L` is a free `QRing R q`-module, the exact sequence
`0 → Γ^2_{QRing R q}(QAbQuot R q L) → QTensor R q L ⊤ → QExterior R q L ⊤ → 0` splits, yielding
a Lie algebra isomorphism
`QTensor R q L ⊤ ≃ₗ⁅R⁆ QExterior R q L ⊤ × AbelianLie (Γ^2_{QRing R q}(QAbQuot R q L))`. -/
noncomputable def qTensorEquivQExteriorProdDividedSquareModQ
    [Module.Free (QRing R q) (QAbQuot R q L)] :
    QTensor R q L ⊤ ≃ₗ⁅R⁆
      QExterior R q L ⊤ ×
        AbelianLie
          (DividedPowerAlgebra.homogeneousSubmodule (R := QRing R q) (M := QAbQuot R q L) 2) :=
  let ρ := qTensorDividedSquareModQRetract R q L
  let fwd : QTensor R q L ⊤ →ₗ⁅R⁆
      QExterior R q L ⊤ ×
        AbelianLie
          (DividedPowerAlgebra.homogeneousSubmodule (R := QRing R q) (M := QAbQuot R q L) 2) :=
    { toLinearMap := (qExteriorMk R q L ⊤).toLinearMap.prod ρ.toLinearMap
      map_lie' := fun {x y} ↦ Prod.ext (LieHom.map_lie _ x y) (LieHom.map_lie _ x y) }
  LieEquiv.ofBijective fwd
    ⟨(injective_iff_map_eq_zero fwd.toLinearMap).mpr fun x hx ↦ by
      have hx1 : qExteriorMk R q L ⊤ x = 0 := congrArg Prod.fst hx
      have hx2 : ρ x = 0 := congrArg Prod.snd hx
      have hker : x ∈ LinearMap.ker (qExteriorMk R q L ⊤).toLinearMap := hx1
      rw [← range_qTensorDividedSquareModQMap_eq_ker_qExteriorMk] at hker
      obtain ⟨w, rfl⟩ := hker
      have hw : (⟨w⟩ : AbelianLie _) = 0 :=
        (qTensorDividedSquareModQRetract_apply_dividedSquare R q L w).symm.trans hx2
      have hw0 : w = 0 := congrArg AbelianLie.val hw
      rw [hw0, map_zero],
    fun ⟨y, ⟨w⟩⟩ ↦ by
      obtain ⟨x₀, hx₀⟩ := qExteriorMk_surjective R q L ⊤ y
      let w₀ := (ρ x₀).val
      refine ⟨x₀ + qTensorDividedSquareModQMap R q L (w - w₀), Prod.ext ?_ ?_⟩
      · change qExteriorMk R q L ⊤ (x₀ + qTensorDividedSquareModQMap R q L (w - w₀)) = y
        rw [map_add, qExteriorMk_qTensorDividedSquareModQMap, add_zero, hx₀]
      · change ρ (x₀ + qTensorDividedSquareModQMap R q L (w - w₀)) = ⟨w⟩
        rw [map_add, qTensorDividedSquareModQRetract_apply_dividedSquare]
        exact AbelianLie.ext (by change w₀ + (w - w₀) = w; abel)⟩

@[simp, grind =]
theorem fst_qTensorEquivQExteriorProdDividedSquareModQ
    [Module.Free (QRing R q) (QAbQuot R q L)] (x : QTensor R q L ⊤) :
    (qTensorEquivQExteriorProdDividedSquareModQ R q L x).1 = qExteriorMk R q L ⊤ x := by
  dsimp [qTensorEquivQExteriorProdDividedSquareModQ]
  rfl

@[simp, grind =]
theorem qTensorEquivQExteriorProdDividedSquareModQ_dividedSquare
    [Module.Free (QRing R q) (QAbQuot R q L)]
    (w : DividedPowerAlgebra.homogeneousSubmodule (R := QRing R q) (M := QAbQuot R q L) 2) :
    qTensorEquivQExteriorProdDividedSquareModQ R q L (qTensorDividedSquareModQMap R q L w) =
      (0, ⟨w⟩) :=
  Prod.ext (qExteriorMk_qTensorDividedSquareModQMap R q L w)
    (qTensorDividedSquareModQRetract_apply_dividedSquare R q L w)

@[simp, grind =]
theorem qTensorEquivQExteriorProdDividedSquareModQ_symm_zero_prod
    [Module.Free (QRing R q) (QAbQuot R q L)]
    (w : DividedPowerAlgebra.homogeneousSubmodule (R := QRing R q) (M := QAbQuot R q L) 2) :
    (qTensorEquivQExteriorProdDividedSquareModQ R q L).symm (0, ⟨w⟩) =
      qTensorDividedSquareModQMap R q L w := by
  apply (qTensorEquivQExteriorProdDividedSquareModQ R q L).injective
  simp

@[simp, grind =]
theorem qExteriorMk_qTensorEquivQExteriorProdDividedSquareModQ_symm
    [Module.Free (QRing R q) (QAbQuot R q L)]
    (y : QExterior R q L ⊤)
    (w : AbelianLie
      (DividedPowerAlgebra.homogeneousSubmodule (R := QRing R q) (M := QAbQuot R q L) 2)) :
    qExteriorMk R q L ⊤ ((qTensorEquivQExteriorProdDividedSquareModQ R q L).symm (y, w)) = y := by
  rw [← fst_qTensorEquivQExteriorProdDividedSquareModQ R q L]
  simp

end PropPr

section PropPrDisproof

private noncomputable def zmodTwoAbQuotModTwoEquivQRing :
    let L := AbelianLie (ZMod 2)
    (L ⧸ ((2 : ℤ) • (⊤ : Submodule ℤ L))) ≃ₗ[QRing ℤ 2] QRing ℤ 2 :=
  let L := AbelianLie (ZMod 2)
  let e1 : (L ⧸ ((2 : ℤ) • (⊤ : Submodule ℤ L))) ≃ₗ[QRing ℤ 2] QAbQuot ℤ 2 L :=
    (qAbQuotEquivOfIsLieAbelian ℤ 2 L).symm
  let rEq : QRing ℤ 2 ≃+* ZMod 2 := Int.quotientSpanNatEquivZMod 2
  let e2 : QAbQuot ℤ 2 L ≃ₗ[QRing ℤ 2] QRing ℤ 2 :=
    { toFun := fun x ↦ rEq.symm (qAbQuotIntZModTwoEquiv x)
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun c x ↦ by
        obtain ⟨n, rfl⟩ := Ideal.Quotient.mk_surjective c
        rw [QAbQuot.quotientMk_smul, map_smul, map_zsmul, ← Ideal.Quotient.algebraMap_eq,
          Algebra.smul_def, RingHom.id_apply]
        simp
      invFun := fun c ↦ c • qAbQuotMk ℤ 2 L ⟨1⟩
      left_inv := fun x ↦ by
        obtain ⟨⟨a⟩, rfl⟩ := qAbQuotMk_surjective ℤ 2 L x
        rcases eq_or_ne a 0 with rfl | ha
        · dsimp only
          rw [qAbQuotIntZModTwoEquiv_mk, map_zero, zero_smul,
            show (⟨(0 : ZMod 2)⟩ : L) = 0 from rfl, map_zero]
        · obtain rfl : a = 1 := by revert a ha; decide
          dsimp only
          rw [qAbQuotIntZModTwoEquiv_mk, map_one, one_smul]
      right_inv := fun c ↦ by
        obtain ⟨n, rfl⟩ := Ideal.Quotient.mk_surjective c
        dsimp only
        rw [QAbQuot.quotientMk_smul, ← map_smul,
          show n • (⟨1⟩ : L) = ⟨(n : ZMod 2)⟩ from AbelianLie.ext (by simp [zsmul_eq_mul]),
          qAbQuotIntZModTwoEquiv_mk]
        exact RingHom.congr_fun (Int.quotientSpanNatEquivZMod_comp_castRingHom 2) n }
  e1.trans e2

/-- Cardinality of `QTensor ℤ 2 (AbelianLie (ZMod 2)) ⊤` is `4`. -/
theorem natCard_qTensor_int_zmod_two :
    Nat.card (QTensor ℤ 2 (AbelianLie (ZMod 2)) ⊤) = 4 := by
  let L := AbelianLie (ZMod 2)
  let M := L ⧸ ((2 : ℤ) • (⊤ : Submodule ℤ L))
  let eQ : M ≃ₗ[QRing ℤ 2] QRing ℤ 2 := zmodTwoAbQuotModTwoEquivQRing
  let eTensor : (M ⊗[QRing ℤ 2] M) ≃ₗ[QRing ℤ 2] QRing ℤ 2 :=
    (TensorProduct.congr eQ eQ).trans (TensorProduct.lid (QRing ℤ 2) (QRing ℤ 2))
  let eAll : QTensor ℤ 2 L ⊤ ≃ ZMod 2 × ZMod 2 :=
    (qTensorAbelianEquiv (R := ℤ) (q := 2) (L := L)
      (by norm_num)).toLinearEquiv.toEquiv.trans
      ((AbelianLie.equiv (ZMod 2)).symm.prodCongr
        ((AbelianLie.equiv _).symm.trans
          (eTensor.toEquiv.trans (Int.quotientSpanNatEquivZMod 2).toEquiv)))
  rw [Nat.card_congr eAll, Nat.card_prod, Nat.card_zmod]

/-- Cardinality of `QExterior ℤ 2 (AbelianLie (ZMod 2)) ⊤` is `2`. -/
theorem natCard_qExterior_int_zmod_two :
    Nat.card (QExterior ℤ 2 (AbelianLie (ZMod 2)) ⊤) = 2 := by
  let L := AbelianLie (ZMod 2)
  let M := L ⧸ ((2 : ℤ) • (⊤ : Submodule ℤ L))
  let eQ : M ≃ₗ[QRing ℤ 2] QRing ℤ 2 := zmodTwoAbQuotModTwoEquivQRing
  have hspan : Submodule.span (QRing ℤ 2) (Set.range fun _ : Unit ↦ eQ.symm 1) = ⊤ := by
    rw [eq_top_iff]
    intro m _
    rw [show m = eQ m • eQ.symm 1 by
      rw [← eQ.symm.map_smul, smul_eq_mul, mul_one, eQ.symm_apply_apply]]
    exact Submodule.smul_mem _ (eQ m) (Submodule.subset_span ⟨(), rfl⟩)
  have hsub : Subsingleton (⋀[QRing ℤ 2]^2 M) :=
    exteriorPower.subsingleton_of_span_eq_top_of_card_lt (R := QRing ℤ 2) (M := M)
      (fun _ ↦ eQ.symm 1) hspan 2 (by simp)
  have hsubA : Subsingleton (AbelianLie (⋀[QRing ℤ 2]^2 M)) :=
    (AbelianLie.equiv (⋀[QRing ℤ 2]^2 M)).subsingleton_congr.mp hsub
  let _ : Unique (AbelianLie (⋀[QRing ℤ 2]^2 M)) :=
    { default := 0, uniq := fun a ↦ @Subsingleton.elim _ hsubA a 0 }
  let eAll : QExterior ℤ 2 L ⊤ ≃ ZMod 2 :=
    (qExteriorAbelianEquiv (R := ℤ) (q := 2) (L := L)
      (by norm_num)).toLinearEquiv.toEquiv.trans
      ((Equiv.prodUnique L (AbelianLie (⋀[QRing ℤ 2]^2 M))).trans
        (AbelianLie.equiv (ZMod 2)).symm)
  rw [Nat.card_congr eAll, Nat.card_zmod]

/-- Cardinality of `Γ^2_ℤ(QAbQuot ℤ 2 (AbelianLie (ZMod 2)))` is `4`. -/
theorem natCard_dividedSquare_int_qAbQuot_zmod_two :
    Nat.card (DividedPowerAlgebra.homogeneousSubmodule
      (R := ℤ) (M := QAbQuot ℤ 2 (AbelianLie (ZMod 2))) 2) = 4 := by
  let eHom : DividedPowerAlgebra.homogeneousSubmodule
        (R := ℤ) (M := QAbQuot ℤ 2 (AbelianLie (ZMod 2))) 2 ≃ₗ[ℤ]
      DividedPowerAlgebra.homogeneousSubmodule (R := ℤ) (M := ZMod 2) 2 :=
    { toLinearMap :=
        DividedPowerAlgebra.mapHomogeneousSubmodule qAbQuotIntZModTwoEquiv.toLinearMap 2
      invFun := DividedPowerAlgebra.mapHomogeneousSubmodule
        qAbQuotIntZModTwoEquiv.symm.toLinearMap 2
      left_inv := fun z ↦ by
        have hcomp :
            (DividedPowerAlgebra.mapHomogeneousSubmodule
                qAbQuotIntZModTwoEquiv.symm.toLinearMap 2).comp
              (DividedPowerAlgebra.mapHomogeneousSubmodule
                qAbQuotIntZModTwoEquiv.toLinearMap 2) =
              LinearMap.id := by
          refine DividedPowerAlgebra.homogeneousSubmodule_two_ext fun x ↦ ?_
          simp
        exact DFunLike.congr_fun hcomp z
      right_inv := fun z ↦ by
        have hcomp :
            (DividedPowerAlgebra.mapHomogeneousSubmodule
                qAbQuotIntZModTwoEquiv.toLinearMap 2).comp
              (DividedPowerAlgebra.mapHomogeneousSubmodule
                qAbQuotIntZModTwoEquiv.symm.toLinearMap 2) =
              LinearMap.id := by
          refine DividedPowerAlgebra.homogeneousSubmodule_two_ext fun x ↦ ?_
          simp
        exact DFunLike.congr_fun hcomp z }
  let eAll := eHom.toEquiv.trans DividedPowerAlgebra.homogeneousSubmoduleTwoIntZModTwoEquiv.toEquiv
  rw [Nat.card_congr eAll, Nat.card_zmod]

/-- Disproof of literal Proposition `\label{P:pr}` (`\label{E:eq2}`) with `Γ_R`:
for `R = ℤ`, `q = 2`, `L = AbelianLie (ZMod 2)`, `free_qAbQuot_int_zmod_two` holds, yet there is
no `ℤ`-linear equivalence between `QTensor ℤ 2 L ⊤` (cardinality `4`) and
`QExterior ℤ 2 L ⊤ × AbelianLie (Γ^2_ℤ(QAbQuot ℤ 2 L))` (cardinality `8`). -/
theorem not_nonempty_qTensor_equiv_prod_dividedSquare_int_zmod_two :
    ¬ Nonempty (QTensor ℤ 2 (AbelianLie (ZMod 2)) ⊤ ≃ₗ[ℤ]
      QExterior ℤ 2 (AbelianLie (ZMod 2)) ⊤ ×
        AbelianLie (DividedPowerAlgebra.homogeneousSubmodule
          (R := ℤ) (M := QAbQuot ℤ 2 (AbelianLie (ZMod 2))) 2)) := by
  rintro ⟨e⟩
  have hcard := Nat.card_congr e.toEquiv
  rw [natCard_qTensor_int_zmod_two, Nat.card_prod, natCard_qExterior_int_zmod_two,
    Nat.card_congr (AbelianLie.equiv _).symm, natCard_dividedSquare_int_qAbQuot_zmod_two] at hcard
  norm_num at hcard

/-- Lie-algebra-isomorphism disproof of literal Proposition `\label{P:pr}` (`\label{E:eq2}`) with
`Γ_R` at `R = ℤ`, `q = 2`, `L = AbelianLie (ZMod 2)`. -/
theorem not_nonempty_qTensor_lieEquiv_prod_dividedSquare_int_zmod_two :
    ¬ Nonempty (QTensor ℤ 2 (AbelianLie (ZMod 2)) ⊤ ≃ₗ⁅ℤ⁆
      QExterior ℤ 2 (AbelianLie (ZMod 2)) ⊤ ×
        AbelianLie (DividedPowerAlgebra.homogeneousSubmodule
          (R := ℤ) (M := QAbQuot ℤ 2 (AbelianLie (ZMod 2))) 2)) := by
  rintro ⟨e⟩
  exact not_nonempty_qTensor_equiv_prod_dividedSquare_int_zmod_two ⟨e.toLinearEquiv⟩

/-- Quantified disproof of literal Proposition `\label{P:pr}` (`\label{E:eq2}`) with `Γ_R`. -/
theorem not_forall_qTensor_lieEquiv_prod_dividedSquare :
    ¬ (∀ (R : Type) [CommRing R] (q : ℕ) (L : Type) [LieRing L] [LieAlgebra R L],
        Module.Free (QRing R q) (QAbQuot R q L) →
          Nonempty (QTensor R q L ⊤ ≃ₗ⁅R⁆
            QExterior R q L ⊤ × AbelianLie
              (DividedPowerAlgebra.homogeneousSubmodule (R := R) (M := QAbQuot R q L) 2))) := by
  intro h
  exact not_nonempty_qTensor_lieEquiv_prod_dividedSquare_int_zmod_two
    (h ℤ 2 (AbelianLie (ZMod 2)) free_qAbQuot_int_zmod_two)

end PropPrDisproof

/-! ### 4. Coincidence of `q`-tensor and `q`-exterior centers (`\label{T:t_e_centers}`) -/

section TheoremTECenters

variable (R : Type uR) [CommRing R] (q : ℕ) (L : Type uL) [LieRing L] [LieAlgebra R L]

/-- First inclusion in the proof of `\label{T:t_e_centers}`: when `QAbQuot R q L` is free over
`QRing R q`, `qExteriorCenter R q L ⊓ qHash R q L ⊤ ≤ qTensorCenter R q L` (for all `q : ℕ`). -/
theorem qExteriorCenter_inf_qHash_le_qTensorCenter
    [Module.Free (QRing R q) (QAbQuot R q L)] :
    qExteriorCenter R q L ⊓ qHash R q L ⊤ ≤ qTensorCenter R q L := by
  intro g ⟨hgE, hgH⟩
  have hgE' : g ∈ qExteriorCenter R q L := hgE
  rw [mem_qExteriorCenter_iff] at hgE'
  have hgMk : qAbQuotMk R q L g = 0 := qAbQuotMk_eq_zero_iff.mpr hgH
  let p := mapQTensor (R := R) (L := L) (L' := QAbQuot R q L) q
    (f := qAbQuotMk R q L) (H := ⊤) (H' := ⊤) le_top
  have hinf := inf_range_qTensorDividedSquareMap_ker_mapQTensor R q L
  rw [mem_qTensorCenter_iff]
  refine ⟨?_, fun x ↦ ?_⟩
  · have h1 : qBrace q (⟨g, trivial⟩ : (⊤ : LieIdeal R L)) ∈
        LinearMap.range (qTensorDividedSquareMap R q L) := by
      rw [range_qTensorDividedSquareMap_eq_ker_qExteriorMk, LinearMap.mem_ker,
        LieHom.coe_toLinearMap, qExteriorMk_qBrace, hgE'.1]
    have h2 : qBrace q (⟨g, trivial⟩ : (⊤ : LieIdeal R L)) ∈ LinearMap.ker p.toLinearMap := by
      rw [LinearMap.mem_ker, LieHom.coe_toLinearMap]
      dsimp [p]
      rw [mapQTensor_qBrace]
      have h0 : (⟨qAbQuotMk R q L g, LieSubmodule.mem_top _⟩ :
          (⊤ : LieIdeal R (QAbQuot R q L))) = 0 := Subtype.ext hgMk
      rw [h0, qBrace_zero]
    have hbot : qBrace q (⟨g, trivial⟩ : (⊤ : LieIdeal R L)) ∈ (⊥ : Submodule R _) :=
      hinf ▸ Submodule.mem_inf.mpr ⟨h1, h2⟩
    rwa [Submodule.mem_bot] at hbot
  · have h1 : tm q (⟨g, trivial⟩ : (⊤ : LieIdeal R L)) x ∈
        LinearMap.range (qTensorDividedSquareMap R q L) := by
      rw [range_qTensorDividedSquareMap_eq_ker_qExteriorMk, LinearMap.mem_ker,
        LieHom.coe_toLinearMap, qExteriorMk_tm, hgE'.2 x]
    have h2 : tm q (⟨g, trivial⟩ : (⊤ : LieIdeal R L)) x ∈ LinearMap.ker p.toLinearMap := by
      rw [LinearMap.mem_ker, LieHom.coe_toLinearMap]
      dsimp [p]
      rw [mapQTensor_tm]
      have h0 : (⟨qAbQuotMk R q L g, LieSubmodule.mem_top _⟩ :
          (⊤ : LieIdeal R (QAbQuot R q L))) = 0 := Subtype.ext hgMk
      rw [h0, tm_zero_left]
    have hbot : tm q (⟨g, trivial⟩ : (⊤ : LieIdeal R L)) x ∈ (⊥ : Submodule R _) :=
      hinf ▸ Submodule.mem_inf.mpr ⟨h1, h2⟩
    rwa [Submodule.mem_bot] at hbot

/-- For `0 < q`, the `q`-tensor center is contained in `qHash R q L ⊤`. -/
theorem qTensorCenter_le_qHash (hq : 0 < q) :
    qTensorCenter R q L ≤ qHash R q L ⊤ := by
  intro g hg
  rw [mem_qTensorCenter_iff] at hg
  let p := mapQTensor (R := R) (L := L) (L' := QAbQuot R q L) q
    (f := qAbQuotMk R q L) (H := ⊤) (H' := ⊤) le_top
  have hp : p (qBrace q ⟨g, trivial⟩) = 0 := by rw [hg.1, map_zero]
  dsimp [p] at hp
  rw [mapQTensor_qBrace] at hp
  have he := congrArg (qTensorAbelianEquiv (R := R) (q := q) (L := QAbQuot R q L) hq) hp
  rw [qTensorAbelianEquiv_qBrace hq, map_zero] at he
  exact qAbQuotMk_eq_zero_iff.mp (congrArg Prod.fst he)

/-- Exact intersection identity in `\label{T:t_e_centers}` for `0 < q` under
`[Module.Free (QRing R q) (QAbQuot R q L)]`. -/
theorem qExteriorCenter_inf_qHash_eq_qTensorCenter (hq : 0 < q)
    [Module.Free (QRing R q) (QAbQuot R q L)] :
    qExteriorCenter R q L ⊓ qHash R q L ⊤ = qTensorCenter R q L :=
  le_antisymm (qExteriorCenter_inf_qHash_le_qTensorCenter R q L)
    (le_inf (qTensorCenter_le_qExteriorCenter R q L) (qTensorCenter_le_qHash R q L hq))

/-- For `0 < q`, the `q`-exterior center is contained in `qHash R q L ⊤`. -/
theorem qExteriorCenter_le_qHash (hq : 0 < q) :
    qExteriorCenter R q L ≤ qHash R q L ⊤ := by
  intro g hg
  rw [mem_qExteriorCenter_iff] at hg
  let p := mapQExterior (R := R) (L := L) (L' := QAbQuot R q L) q
    (f := qAbQuotMk R q L) (H := ⊤) (H' := ⊤) le_top
  have hp : p (qBraceExt q ⟨g, trivial⟩) = 0 := by rw [hg.1, map_zero]
  dsimp [p] at hp
  rw [mapQExterior_qBraceExt] at hp
  have he := congrArg (qExteriorAbelianEquiv (R := R) (q := q) (L := QAbQuot R q L) hq) hp
  rw [qExteriorAbelianEquiv_qBraceExt hq, map_zero] at he
  exact qAbQuotMk_eq_zero_iff.mp (congrArg Prod.fst he)

/-- **Sharp repair of Theorem `\label{T:t_e_centers}`**: for `0 < q`, when `QAbQuot R q L` is a
free `QRing R q`-module, the `q`-tensor center and `q`-exterior center coincide. -/
theorem qTensorCenter_eq_qExteriorCenter (hq : 0 < q)
    [Module.Free (QRing R q) (QAbQuot R q L)] :
    qTensorCenter R q L = qExteriorCenter R q L := by
  rw [← qExteriorCenter_inf_qHash_eq_qTensorCenter R q L hq,
    inf_eq_left.mpr (qExteriorCenter_le_qHash R q L hq)]

end TheoremTECenters

section TheoremTECentersDisproof

/-- For `R = ℚ`, `q = 0`, `L = AbelianLie ℚ`, `QAbQuot ℚ 0 L` is a free `QRing ℚ 0`-module of
rank `1`. -/
theorem free_qAbQuot_rat_zero :
    Module.Free (QRing ℚ 0) (QAbQuot ℚ 0 (AbelianLie ℚ)) := by
  let L := AbelianLie ℚ
  have hhash : qHash ℚ 0 L ⊤ = ⊥ := by
    rw [eq_bot_iff, qHash_le_iff]
    exact ⟨fun _ _ ↦ by simp [trivial_lie_zero], fun _ ↦ by simp⟩
  let eR : QAbQuot ℚ 0 L ≃ₗ[ℚ] ℚ :=
    (qAbQuotLinearEquiv ℚ 0 L).trans ((quotientIdealEquivOfEq hhash).toLinearEquiv.trans
      (((⊥ : LieIdeal ℚ L).toSubmodule.quotEquivOfEqBot rfl).trans
        (AbelianLie.linearEquiv ℚ ℚ).symm))
  have heR_mk (a : ℚ) : eR (qAbQuotMk ℚ 0 L ⟨a⟩) = a := by
    dsimp [eR]
    rw [qAbQuotLinearEquiv_apply, qAbQuotMk_val]
    change (AbelianLie.linearEquiv ℚ ℚ).symm
      (((⊥ : LieIdeal ℚ L).toSubmodule.quotEquivOfEqBot rfl)
        ((quotientIdealEquivOfEq hhash).toLinearEquiv ((qHash ℚ 0 L ⊤).mkQ ⟨a⟩))) = a
    rw [LieIdeal.mkQ_apply, LieEquiv.coe_toLinearEquiv, quotientIdealEquivOfEq_mk]
    change (AbelianLie.linearEquiv ℚ ℚ).symm
      (((⊥ : LieIdeal ℚ L).toSubmodule.quotEquivOfEqBot rfl) (Submodule.Quotient.mk ⟨a⟩)) = a
    rw [Submodule.quotEquivOfEqBot_apply_mk]
    rfl
  let eQ : QAbQuot ℚ 0 L ≃ₗ[QRing ℚ 0] QRing ℚ 0 :=
    { toFun := fun x ↦ (qRingZeroEquiv ℚ).symm (eR x)
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun c x ↦ by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
        rw [QAbQuot.quotientMk_smul, map_smul, smul_eq_mul, map_mul, RingHom.id_apply,
          smul_eq_mul, qRingZeroEquiv_symm_apply, Ideal.Quotient.algebraMap_eq]
      invFun := fun c ↦ qAbQuotMk ℚ 0 L ⟨qRingZeroEquiv ℚ c⟩
      left_inv := fun x ↦ by
        obtain ⟨⟨a⟩, rfl⟩ := qAbQuotMk_surjective ℚ 0 L x
        dsimp only
        rw [heR_mk, RingEquiv.apply_symm_apply]
      right_inv := fun c ↦ by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
        dsimp only
        rw [qRingZeroEquiv_mk, heR_mk, qRingZeroEquiv_symm_apply, Ideal.Quotient.algebraMap_eq] }
  exact Module.Free.of_basis ((Module.Basis.singleton Unit (QRing ℚ 0)).map eQ.symm)

/-- At `R = ℚ`, `q = 0`, `L = AbelianLie ℚ`, the `0`-tensor center is trivial. -/
theorem qTensorCenter_rat_zero_abelian_eq_bot :
    qTensorCenter ℚ 0 (AbelianLie ℚ) = ⊥ := by
  rw [LieSubmodule.eq_bot_iff]
  rintro ⟨a⟩ hg
  have htm : tm (R := ℚ) 0 ⟨⟨a⟩, trivial⟩ (⟨1⟩ : AbelianLie ℚ) = 0 :=
    (mem_qTensorCenter_iff.mp hg).2 ⟨1⟩
  have he := congrArg (qTensorZeroAbelianEquiv ℚ (AbelianLie ℚ)) htm
  rw [qTensorZeroAbelianEquiv_tm, map_zero] at he
  have htmul : (⟨a⟩ : AbelianLie ℚ) ⊗ₜ[ℚ] (⟨1⟩ : AbelianLie ℚ) = 0 :=
    congrArg AbelianLie.val he
  let φ := (AbelianLie.linearEquiv ℚ ℚ).symm.toLinearMap
  have ha0 := congrArg (TensorProduct.lift ((LinearMap.mul ℚ ℚ).compl₁₂ φ φ)) htmul
  rw [TensorProduct.lift.tmul, map_zero] at ha0
  change a * 1 = 0 at ha0
  rw [mul_one] at ha0
  exact AbelianLie.ext ha0

/-- At `R = ℚ`, `q = 0`, `L = AbelianLie ℚ`, the `0`-exterior center is all of `L`. -/
theorem qExteriorCenter_rat_zero_abelian_eq_top :
    qExteriorCenter ℚ 0 (AbelianLie ℚ) = ⊤ := by
  have hspan : Submodule.span ℚ (Set.range (fun _ : Unit ↦ (⟨1⟩ : AbelianLie ℚ))) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨a⟩ _
    rw [show (⟨a⟩ : AbelianLie ℚ) = a • (⟨1⟩ : AbelianLie ℚ) from AbelianLie.ext (by simp)]
    exact Submodule.smul_mem _ a (Submodule.subset_span ⟨(), rfl⟩)
  have hsubExt : Subsingleton (⋀[ℚ]^2 (AbelianLie ℚ)) :=
    exteriorPower.subsingleton_of_span_eq_top_of_card_lt (R := ℚ) (M := AbelianLie ℚ)
      (fun _ ↦ ⟨1⟩) hspan 2 (by simp)
  have hsubQ : Subsingleton (QExterior ℚ 0 (AbelianLie ℚ) ⊤) :=
    (qExteriorZeroAbelianEquiv ℚ (AbelianLie ℚ)).toLinearEquiv.toEquiv.subsingleton_congr.mpr
      ((AbelianLie.equiv (⋀[ℚ]^2 (AbelianLie ℚ))).subsingleton_congr.mp hsubExt)
  rw [eq_top_iff]
  intro g _
  rw [mem_qExteriorCenter_iff]
  exact ⟨Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩

/-- Disproof of literal Theorem `\label{T:t_e_centers}` at `q = 0`:
for `R = ℚ`, `q = 0`, `L = AbelianLie ℚ`, `QAbQuot ℚ 0 L` is free over `QRing ℚ 0`, yet
`qTensorCenter ℚ 0 L ≠ qExteriorCenter ℚ 0 L`. -/
theorem not_literal_t_e_centers_rat_zero :
    qTensorCenter ℚ 0 (AbelianLie ℚ) ≠ qExteriorCenter ℚ 0 (AbelianLie ℚ) := by
  rw [qTensorCenter_rat_zero_abelian_eq_bot, qExteriorCenter_rat_zero_abelian_eq_top]
  intro h
  have hmem : (⟨1⟩ : AbelianLie ℚ) ∈ (⊥ : LieIdeal ℚ (AbelianLie ℚ)) := by
    rw [h]
    trivial
  rw [LieSubmodule.mem_bot] at hmem
  exact one_ne_zero (congrArg AbelianLie.val hmem)

/-- Quantified disproof of literal Theorem `\label{T:t_e_centers}` without `0 < q`. -/
theorem not_forall_qTensorCenter_eq_qExteriorCenter :
    ¬ (∀ (R : Type) [CommRing R] (q : ℕ) (L : Type) [LieRing L] [LieAlgebra R L],
        Module.Free (QRing R q) (QAbQuot R q L) → qTensorCenter R q L = qExteriorCenter R q L) := by
  intro h
  exact not_literal_t_e_centers_rat_zero (h ℚ 0 (AbelianLie ℚ) free_qAbQuot_rat_zero)

end TheoremTECentersDisproof

end Papers.arxiv_2306_01380
