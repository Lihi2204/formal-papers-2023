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

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2306_01380.FreeLieQExterior
public import Papers.arxiv_2306_01380.QProductProperties

/-!
# The $q$-Exterior Center and $q$-Capability of Lie Algebras

This module formalizes the $q$-exterior center and the main characterization of $q$-capability from
Section `\ref{S:CapL}` of Emzar Khmaladze and Manuel Ladra, *$q$-crossed modules and $q$-capability
of Lie algebras* (`arXiv:2306.01380`, `main.tex`, lines 607–680):

1. **The $q$-exterior center (`\label{Def q-exterior}`)**: `qExteriorCenter R q L : LieIdeal R L`,
   its membership equivalence `mem_qExteriorCenter_iff`, the inclusions
   `qExteriorCenter_le_qCenter` and `qExteriorCenter_le_center`, and invariance under Lie algebra
   equivalences `qExteriorCenter_congr`.
2. **Induced $q$-central extensions (`\label{cor1}`)**: under `q = 0 ∨ IsQTorsionFree R q`, for any
   free presentation `π : F →ₗ⁅R⁆ L`, `c ∈ qCenter R q (inducedQCentralQuot q π)` if and only if
   `inducedQCentralProj q π c ∈ qExteriorCenter R q L` (`mem_qCenter_inducedQCentralQuot_iff`),
   so `qCenter R q (inducedQCentralQuot q π) = (inducedQCentralProj q π).ker` if and only if
   `qExteriorCenter R q L = ⊥` (`qCenter_inducedQCentralQuot_eq_ker_iff`).
3. **Characterization of $q$-capability (`\label{theorem2}`)**: under `q = 0 ∨ IsQTorsionFree R q`,
   `IsQCapable R q L ↔ qExteriorCenter R q L = ⊥` (`isQCapable_iff_qExteriorCenter_eq_bot`).
4. **Non-torsion-free counterexamples**: at `R = ZMod 2`, `q = 2`, and
   `L = LieAlgebra.AbelianLie (ZMod 2)`, `qExteriorCenter (ZMod 2) 2 L = ⊥`
   (`qExteriorCenter_zmod_two_abelian_eq_bot`), yet `L` is not `2`-capable
   (`not_isQCapable_zmod_two_abelian`), refuting the literal torsion-unrestricted statements of
   `\label{theorem2}` (`not_literal_theorem2_zmod_two`) and `\label{cor1}`
   (`not_literal_cor1_zmod_two`).

## Main declarations

* `Papers.«arxiv-2306.01380».qExteriorCenter`, `Papers.«arxiv-2306.01380».mem_qExteriorCenter_iff`,
  `Papers.«arxiv-2306.01380».qExteriorCenter_le_qCenter`,
  `Papers.«arxiv-2306.01380».qExteriorCenter_le_center`,
  `Papers.«arxiv-2306.01380».qExteriorCenter_congr`: Definition `\label{Def q-exterior}` and basic
  properties.
* `Papers.«arxiv-2306.01380».mem_qCenter_inducedQCentralQuot_iff`,
  `Papers.«arxiv-2306.01380».qCenter_inducedQCentralQuot_eq_ker_iff`: Lemma `\label{cor1}` under
  `q = 0 ∨ IsQTorsionFree R q`.
* `Papers.«arxiv-2306.01380».isQCapable_iff_qExteriorCenter_eq_bot`: Theorem `\label{theorem2}`
  under `q = 0 ∨ IsQTorsionFree R q`.
* `Papers.«arxiv-2306.01380».isLieAbelian_freeLieAlgebra_unit`,
  `Papers.«arxiv-2306.01380».qExteriorCenter_zmod_two_abelian_eq_bot`,
  `Papers.«arxiv-2306.01380».not_isQCapable_zmod_two_abelian`,
  `Papers.«arxiv-2306.01380».not_literal_theorem2_zmod_two`,
  `Papers.«arxiv-2306.01380».not_literal_cor1_zmod_two`: disproofs showing necessity of
  `q = 0 ∨ IsQTorsionFree R q` in `\label{cor1}` and `\label{theorem2}`.

## Source correspondence

In `main.tex` (`arXiv:2306.01380`, Section `\ref{S:CapL}`):
* Definition `\label{Def q-exterior}` (lines 607–612): `qExteriorCenter`,
  `mem_qExteriorCenter_iff`, `qExteriorCenter_le_qCenter`, `qExteriorCenter_le_center`,
  `qExteriorCenter_congr`.
* Lemma `\label{cor1}` (lines 614–625): `mem_qCenter_inducedQCentralQuot_iff`,
  `qCenter_inducedQCentralQuot_eq_ker_iff`.
* Theorem `\label{theorem2}` (lines 627–680): `isQCapable_iff_qExteriorCenter_eq_bot`.

## Formalization notes

In `main.tex`, Lemma `\label{cor1}` (lines 614–616) and Theorem
`\label{theorem2}` (lines 627–629) omit the ground-ring hypothesis `q = 0 ∨ IsQTorsionFree R q`
inherited from Lemma `\label{lemma2}` (lines 515–526). Over `R = ZMod 2`, `q = 2`,
`L = LieAlgebra.AbelianLie (ZMod 2)`, `qExteriorCenter (ZMod 2) 2 L = ⊥` holds while `L` is not
`2`-capable (`not_literal_theorem2_zmod_two`), and `cor1` likewise fails on the canonical free
presentation `FreeLieAlgebra (ZMod 2) Unit →ₗ⁅ZMod 2⁆ L` (`not_literal_cor1_zmod_two`).
-/

public section

namespace Papers.arxiv_2306_01380

open LieAlgebra

universe uR uL uL' uF

/-! ### 1. The $q$-exterior center (`\label{Def q-exterior}`) -/

section QExteriorCenter

variable (R : Type uR) [CommRing R] (q : ℕ)
variable (L : Type uL) [LieRing L] [LieAlgebra R L]

/-- The `q`-exterior center `Z^∧_q(L) = {g ∈ L | {g} = 0 ∧ ∀ x : L, g ∧ x = 0}` of an
`R`-Lie algebra `L`, as a Lie ideal (`\label{Def q-exterior}`). -/
def qExteriorCenter : LieIdeal R L where
  carrier :=
    {g : L |
      qBraceExt q (⟨g, trivial⟩ : (⊤ : LieIdeal R L)) = (0 : QExterior R q L ⊤) ∧
        ∀ x : L, wedge q (⟨g, trivial⟩ : (⊤ : LieIdeal R L)) x = (0 : QExterior R q L ⊤)}
  zero_mem' := ⟨qBraceExt_zero, wedge_zero_left⟩
  add_mem' {a b} ha hb :=
    ⟨by
      change qBraceExt q ((⟨a, trivial⟩ : (⊤ : LieIdeal R L)) + ⟨b, trivial⟩) = 0
      rw [qBraceExt_add, ha.1, hb.1, add_zero],
    fun x ↦ by
      change wedge q ((⟨a, trivial⟩ : (⊤ : LieIdeal R L)) + ⟨b, trivial⟩) x = 0
      rw [wedge_add_left, ha.2 x, hb.2 x, add_zero]⟩
  smul_mem' r a ha :=
    ⟨by
      change qBraceExt q (r • (⟨a, trivial⟩ : (⊤ : LieIdeal R L))) = 0
      rw [qBraceExt_smul, ha.1, smul_zero],
    fun x ↦ by
      change wedge q (r • (⟨a, trivial⟩ : (⊤ : LieIdeal R L))) x = 0
      rw [wedge_smul_left, ha.2 x, smul_zero]⟩
  lie_mem {y g} hg := by
    have h0 : ⁅y, g⁆ = 0 := by
      rw [← lie_skew, ← xiExterior_wedge (R := R) (q := q) (L := L) (H := ⊤) ⟨g, trivial⟩ y,
        hg.2 y, map_zero, neg_zero]
    rw [Set.mem_ofPred_eq, h0]
    exact ⟨qBraceExt_zero, wedge_zero_left⟩

variable {R q L}

@[simp, grind =]
theorem mem_qExteriorCenter_iff {g : L} :
    g ∈ qExteriorCenter R q L ↔
      qBraceExt q (⟨g, trivial⟩ : (⊤ : LieIdeal R L)) = (0 : QExterior R q L ⊤) ∧
        ∀ x : L, wedge q (⟨g, trivial⟩ : (⊤ : LieIdeal R L)) x = (0 : QExterior R q L ⊤) :=
  Iff.rfl

variable (R q L)

/-- The `q`-exterior center is contained in the `q`-center. -/
theorem qExteriorCenter_le_qCenter : qExteriorCenter R q L ≤ qCenter R q L := by
  intro g hg
  rw [mem_qExteriorCenter_iff] at hg
  rw [mem_qCenter_iff]
  refine ⟨fun y ↦ ?_, ?_⟩
  · rw [← lie_skew, ← xiExterior_wedge (R := R) (q := q) (L := L) (H := ⊤) ⟨g, trivial⟩ y,
      hg.2 y, map_zero, neg_zero]
  · rw [← xiExterior_qBraceExt (R := R) (q := q) (L := L) (H := ⊤) ⟨g, trivial⟩, hg.1, map_zero]

/-- The `q`-exterior center is contained in the center. -/
theorem qExteriorCenter_le_center : qExteriorCenter R q L ≤ center R L :=
  (qExteriorCenter_le_qCenter R q L).trans (qCenter_le_center R q L)

variable {R q L}

/-- A Lie algebra isomorphism preserves the `q`-exterior center. -/
theorem qExteriorCenter_congr {L' : Type uL'} [LieRing L'] [LieAlgebra R L']
    (e : L ≃ₗ⁅R⁆ L') :
    (qExteriorCenter R q L).map e.toLieHom = qExteriorCenter R q L' := by
  have hmap : (⊤ : LieIdeal R L).map e.toLieHom = ⊤ :=
    eq_top_iff.mpr fun z _ ↦ let ⟨y, hy⟩ := e.surjective z; hy ▸ LieIdeal.mem_map trivial
  let E : QExterior R q L ⊤ ≃ₗ⁅R⁆ QExterior R q L' ⊤ := congrQExterior q e hmap
  have hequiv (g : L) : e g ∈ qExteriorCenter R q L' ↔ g ∈ qExteriorCenter R q L := by
    rw [mem_qExteriorCenter_iff, mem_qExteriorCenter_iff]
    refine and_congr ?_ ?_
    · have hbr : qBraceExt q (⟨e g, trivial⟩ : (⊤ : LieIdeal R L')) =
          E (qBraceExt q ⟨g, trivial⟩) :=
        (congrQExterior_qBraceExt q e hmap ⟨g, trivial⟩).symm
      rw [hbr]
      exact map_eq_zero_iff E E.injective
    · constructor
      · intro hx x
        have hx' := hx (e x)
        have hw : wedge q (⟨e g, trivial⟩ : (⊤ : LieIdeal R L')) (e x) =
            E (wedge q ⟨g, trivial⟩ x) :=
          (congrQExterior_wedge q e hmap ⟨g, trivial⟩ x).symm
        rw [hw] at hx'
        exact (map_eq_zero_iff E E.injective).mp hx'
      · intro hx x'
        obtain ⟨x, rfl⟩ := e.surjective x'
        change wedge q ⟨e g, LieSubmodule.mem_top _⟩ (e x) = 0
        rw [← congrQExterior_wedge q e hmap ⟨g, trivial⟩ x, hx x, map_zero]
  ext z
  obtain ⟨g, rfl⟩ := e.surjective z
  change e g ∈ (qExteriorCenter R q L).map e.toLieHom ↔ e g ∈ qExteriorCenter R q L'
  rw [hequiv g]
  constructor
  · intro hg
    obtain ⟨⟨g₀, hg₀⟩, hgg₀⟩ := LieIdeal.mem_map_of_surjective e.surjective hg
    have hgg₀' : e g₀ = e g := hgg₀
    rw [← e.injective hgg₀']
    exact hg₀
  · exact fun hg ↦ LieIdeal.mem_map hg

end QExteriorCenter

/-! ### 2. $q$-center of an induced $q$-central extension (`\label{cor1}`) -/

section Cor1

variable {R : Type uR} [CommRing R] {q : ℕ}
variable {L : Type uL} [LieRing L] [LieAlgebra R L]
variable {F : Type uF} [LieRing F] [LieAlgebra R F] [IsFreeLieAlgebra R F]

/-- **Lemma (`\label{cor1}`)**: when `q = 0` or `R` is `q`-torsion-free, for any free
presentation `π : F →ₗ⁅R⁆ L`, an element `c` of the induced `q`-central quotient
`inducedQCentralQuot q π` lies in `qCenter R q (inducedQCentralQuot q π)` if and only if
`inducedQCentralProj q π c` lies in `qExteriorCenter R q L`. -/
theorem mem_qCenter_inducedQCentralQuot_iff (hq : q = 0 ∨ IsQTorsionFree R q)
    (π : F →ₗ⁅R⁆ L) (hπ : Function.Surjective π) (c : inducedQCentralQuot q π) :
    c ∈ qCenter R q (inducedQCentralQuot q π) ↔
      inducedQCentralProj q π c ∈ qExteriorCenter R q L := by
  let C := inducedQCentralQuot q π
  let Φ : qHash R q C ⊤ ≃ₗ⁅R⁆ QExterior R q L ⊤ := qHashInducedEquivQExterior hq π hπ
  have hproj : Function.Surjective (inducedQCentralProj q π) :=
    inducedQCentralProj_surjective q π hπ
  rw [mem_qCenter_iff, mem_qExteriorCenter_iff, and_comm]
  refine and_congr ?_ ?_
  · have hqmem : q • c ∈ qHash R q C ⊤ := nsmul_mem_qHash ⟨c, LieSubmodule.mem_top _⟩
    have h0 : q • c = 0 ↔
        (⟨q • c, hqmem⟩ : qHash R q C ⊤) = 0 := by
      rw [Subtype.ext_iff, ZeroMemClass.coe_zero]
    rw [h0, ← map_eq_zero_iff Φ Φ.injective,
      qHashInducedEquivQExterior_nsmul hq π hπ c]
  · constructor
    · intro hc x
      obtain ⟨y, rfl⟩ := hproj x
      have hyc : ⁅c, y⁆ = 0 := by
        rw [← lie_skew, hc y, neg_zero]
      have hmem : ⁅c, y⁆ ∈ qHash R q C ⊤ := lie_mem_qHash ⟨c, LieSubmodule.mem_top _⟩ y
      have h0 : (⟨⁅c, y⁆, hmem⟩ : qHash R q C ⊤) = 0 := Subtype.ext hyc
      rw [← qHashInducedEquivQExterior_bracket hq π hπ c y, h0, map_zero]
    · intro hw y
      have hw' := hw (inducedQCentralProj q π y)
      rw [← qHashInducedEquivQExterior_bracket hq π hπ c y, map_eq_zero_iff Φ Φ.injective,
        Subtype.ext_iff, ZeroMemClass.coe_zero] at hw'
      change ⁅c, y⁆ = 0 at hw'
      rw [← lie_skew, hw', neg_zero]

/-- **Lemma (`\label{cor1}`) ideal form**: when `q = 0` or `R` is `q`-torsion-free, for any
free presentation `π : F →ₗ⁅R⁆ L`, the `q`-center of `inducedQCentralQuot q π` equals the kernel
of `inducedQCentralProj q π` if and only if `qExteriorCenter R q L = ⊥`. -/
theorem qCenter_inducedQCentralQuot_eq_ker_iff (hq : q = 0 ∨ IsQTorsionFree R q)
    (π : F →ₗ⁅R⁆ L) (hπ : Function.Surjective π) :
    qCenter R q (inducedQCentralQuot q π) = (inducedQCentralProj q π).ker ↔
      qExteriorCenter R q L = ⊥ := by
  have hker : (inducedQCentralProj q π).ker ≤ qCenter R q (inducedQCentralQuot q π) :=
    (isQCentralExtension_inducedQCentralProj q π hπ).ker_le_qCenter
  have hproj : Function.Surjective (inducedQCentralProj q π) :=
    inducedQCentralProj_surjective q π hπ
  constructor
  · intro heq
    rw [LieSubmodule.eq_bot_iff]
    intro g hg
    obtain ⟨c, rfl⟩ := hproj g
    have hc : c ∈ qCenter R q (inducedQCentralQuot q π) :=
      (mem_qCenter_inducedQCentralQuot_iff hq π hπ c).mpr hg
    rw [heq, LieHom.mem_ker] at hc
    exact hc
  · intro hbot
    refine le_antisymm ?_ hker
    intro c hc
    have hmem := (mem_qCenter_inducedQCentralQuot_iff hq π hπ c).mp hc
    rw [hbot, LieSubmodule.mem_bot] at hmem
    exact hmem

end Cor1

/-! ### 3. Characterization of $q$-capability (`\label{theorem2}`) -/

section Theorem2

/-- **Theorem (`\label{theorem2}`)**: when `q = 0` or `R` is `q`-torsion-free, an `R`-Lie algebra
`L` is `q`-capable if and only if its `q`-exterior center `qExteriorCenter R q L` is trivial. -/
theorem isQCapable_iff_qExteriorCenter_eq_bot {R : Type uR} [CommRing R] {q : ℕ}
    (hq : q = 0 ∨ IsQTorsionFree R q) {L : Type uL} [LieRing L] [LieAlgebra R L] :
    IsQCapable R q L ↔ qExteriorCenter R q L = ⊥ := by
  constructor
  · intro hcap
    obtain ⟨M, _, _, ⟨e⟩⟩ := (isQCapable_iff R q L).mp hcap
    let p : M →ₗ⁅R⁆ L := e.symm.toLieHom.comp (qCenter R q M).mkQ
    have hp_surj : Function.Surjective p :=
      e.symm.surjective.comp (qCenter R q M).surjective_mkQ
    have hp_ker : p.ker = qCenter R q M := by
      ext m
      rw [LieHom.mem_ker]
      change e.symm ((qCenter R q M).mkQ m) = 0 ↔ m ∈ qCenter R q M
      rw [map_eq_zero_iff e.symm e.symm.injective, LieIdeal.mkQ_eq_zero]
    let τ : FreeLieAlgebra R M →ₗ⁅R⁆ M := freePresentation R M
    have hτ_surj : Function.Surjective τ := surjective_freePresentation R M
    let π : FreeLieAlgebra R M →ₗ⁅R⁆ L := p.comp τ
    have hπ_surj : Function.Surjective π := hp_surj.comp hτ_surj
    have hhash_le : qHash R q (FreeLieAlgebra R M) π.ker ≤ τ.ker := by
      rw [qHash_le_iff]
      refine ⟨fun r f ↦ ?_, fun r ↦ ?_⟩
      · have hr : τ (r : FreeLieAlgebra R M) ∈ qCenter R q M := by
          rw [← hp_ker, LieHom.mem_ker]
          exact r.2
        rw [LieHom.mem_ker, LieHom.map_lie, ← lie_skew,
          ((mem_qCenter_iff R q M).mp hr).1 (τ f), neg_zero]
      · have hr : τ (r : FreeLieAlgebra R M) ∈ qCenter R q M := by
          rw [← hp_ker, LieHom.mem_ker]
          exact r.2
        rw [LieHom.mem_ker, map_nsmul, ((mem_qCenter_iff R q M).mp hr).2]
    let C := inducedQCentralQuot q π
    let τBar : C →ₗ⁅R⁆ M := (qHash R q (FreeLieAlgebra R M) π.ker).liftQ τ hhash_le
    have hτBar_surj : Function.Surjective τBar := fun m ↦
      let ⟨f, hf⟩ := hτ_surj m
      ⟨(qHash R q (FreeLieAlgebra R M) π.ker).mkQ f, by
        rw [LieIdeal.mkQ_apply, LieIdeal.liftQ_apply, hf]⟩
    have hcomp : p.comp τBar = inducedQCentralProj q π := by
      refine LieHom.ext fun c ↦ ?_
      obtain ⟨f, rfl⟩ := (qHash R q (FreeLieAlgebra R M) π.ker).surjective_mkQ c
      change p (τBar ((qHash R q (FreeLieAlgebra R M) π.ker).mkQ f)) =
        inducedQCentralProj q π ((qHash R q (FreeLieAlgebra R M) π.ker).mkQ f)
      rw [LieIdeal.mkQ_apply, LieIdeal.liftQ_apply, inducedQCentralProj_mk]
      rfl
    have hker_eq : qCenter R q C = (inducedQCentralProj q π).ker := by
      refine le_antisymm ?_ (isQCentralExtension_inducedQCentralProj q π hπ_surj).ker_le_qCenter
      intro c hc
      have hτc : τBar c ∈ qCenter R q M :=
        map_qCenter_le_of_surjective hτBar_surj (LieIdeal.mem_map hc)
      rw [← hp_ker, LieHom.mem_ker] at hτc
      rw [LieHom.mem_ker, ← hcomp, LieHom.comp_apply]
      exact hτc
    exact (qCenter_inducedQCentralQuot_eq_ker_iff hq π hπ_surj).mp hker_eq
  · intro hbot
    let π : FreeLieAlgebra R L →ₗ⁅R⁆ L := freePresentation R L
    have hπ : Function.Surjective π := surjective_freePresentation R L
    have hker : qCenter R q (inducedQCentralQuot q π) = (inducedQCentralProj q π).ker :=
      (qCenter_inducedQCentralQuot_eq_ker_iff hq π hπ).mpr hbot
    exact isQCapable_of_surjective_ker_eq_qCenter (inducedQCentralProj q π)
      (inducedQCentralProj_surjective q π hπ) hker.symm

end Theorem2

/-! ### 4. Counterexamples without torsion-freeness over `ZMod 2` -/

section NonTorsionFreeCounterexamples

/-- The free Lie algebra on a single generator `Unit` over any commutative ring `R` is abelian. -/
theorem isLieAbelian_freeLieAlgebra_unit (R : Type uR) [CommRing R] :
    IsLieAbelian (FreeLieAlgebra R Unit) := by
  let M₀ : Submodule R (FreeLieAlgebra R Unit) := Submodule.span R {FreeLieAlgebra.of R ()}
  have hzero : ∀ x ∈ M₀, ∀ y ∈ M₀, ⁅x, y⁆ = 0 := by
    intro x hx y hy
    induction hx using Submodule.span_induction with
    | mem x hx' =>
      rw [Set.mem_singleton_iff] at hx'
      subst hx'
      induction hy using Submodule.span_induction with
      | mem y hy' =>
        rw [Set.mem_singleton_iff] at hy'
        subst hy'
        exact lie_self _
      | zero => exact lie_zero _
      | add u v _ _ ihu ihv => rw [lie_add, ihu, ihv, add_zero]
      | smul r u _ ihu => rw [lie_smul, ihu, smul_zero]
    | zero => exact zero_lie y
    | add u v _ _ ihu ihv => rw [add_lie, ihu, ihv, add_zero]
    | smul r u _ ihu => rw [smul_lie, ihu, smul_zero]
  let S : LieSubalgebra R (FreeLieAlgebra R Unit) :=
    { M₀ with
      lie_mem' := fun {x y} hx hy ↦ by
        rw [hzero x hx y hy]
        exact M₀.zero_mem }
  let φ : FreeLieAlgebra R Unit →ₗ⁅R⁆ S :=
    FreeLieAlgebra.lift R fun _ ↦ ⟨FreeLieAlgebra.of R (), Submodule.subset_span rfl⟩
  have hcomp : S.incl.comp φ = LieHom.id :=
    FreeLieAlgebra.hom_ext fun _ ↦ by simp [φ]
  have hmem : ∀ x : FreeLieAlgebra R Unit, x ∈ M₀ := fun x ↦ by
    have hx : S.incl (φ x) = x := DFunLike.congr_fun hcomp x
    rw [← hx]
    exact (φ x).2
  exact ⟨fun x y ↦ hzero x (hmem x) y (hmem y)⟩

/-- Over `R = ZMod 2` and `q = 2`, the `2`-exterior center of `LieAlgebra.AbelianLie (ZMod 2)`
vanishes. -/
theorem qExteriorCenter_zmod_two_abelian_eq_bot :
    qExteriorCenter (ZMod 2) 2 (LieAlgebra.AbelianLie (ZMod 2)) = ⊥ := by
  rw [LieSubmodule.eq_bot_iff]
  intro g hg
  have hq : qBraceExt (R := ZMod 2) 2 (⟨g, trivial⟩ :
      (⊤ : LieIdeal (ZMod 2) (LieAlgebra.AbelianLie (ZMod 2)))) = 0 :=
    (mem_qExteriorCenter_iff.mp hg).1
  have he : qExteriorAbelianEquiv (R := ZMod 2) (q := 2)
      (L := LieAlgebra.AbelianLie (ZMod 2)) (by norm_num : 0 < 2)
      (qBraceExt 2 ⟨g, trivial⟩) = 0 := by
    rw [hq, map_zero]
  rw [qExteriorAbelianEquiv_qBraceExt (by norm_num) ⟨g, trivial⟩] at he
  exact congrArg Prod.fst he

/-- Over `R = ZMod 2`, `LieAlgebra.AbelianLie (ZMod 2)` is not `2`-capable. -/
theorem not_isQCapable_zmod_two_abelian :
    ¬ IsQCapable (ZMod 2) 2 (LieAlgebra.AbelianLie (ZMod 2)) := by
  intro hcap
  obtain ⟨M, _, _, ⟨e⟩⟩ := (isQCapable_iff _ _ _).mp hcap
  have htwo : ∀ m : M, (2 : ℕ) • m = 0 := fun m ↦ by
    rw [← Nat.cast_smul_eq_nsmul (ZMod 2) 2 m]
    have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
    rw [h2, zero_smul]
  have hqZ : qCenter (ZMod 2) 2 M = center (ZMod 2) M := by
    ext x
    rw [mem_qCenter_iff_mem_center]
    exact and_iff_left (htwo x)
  obtain ⟨m₁, hm₁⟩ := (qCenter (ZMod 2) 2 M).surjective_mkQ (e ⟨1⟩)
  have hdiff_mem (x : M) :
      x - (e.symm ((qCenter (ZMod 2) 2 M).mkQ x)).val • m₁ ∈ center (ZMod 2) M := by
    let a : ZMod 2 := (e.symm ((qCenter (ZMod 2) 2 M).mkQ x)).val
    have heq : e.symm ((qCenter (ZMod 2) 2 M).mkQ x) = a • ⟨(1 : ZMod 2)⟩ := by
      apply AbelianLie.ext
      change a = a • (1 : ZMod 2)
      simp [smul_eq_mul]
    have hmk : (qCenter (ZMod 2) 2 M).mkQ x = (qCenter (ZMod 2) 2 M).mkQ (a • m₁) := by
      calc (qCenter (ZMod 2) 2 M).mkQ x
          = e (e.symm ((qCenter (ZMod 2) 2 M).mkQ x)) := (e.apply_symm_apply _).symm
        _ = e (a • ⟨(1 : ZMod 2)⟩) := by rw [heq]
        _ = a • e ⟨1⟩ := map_smul e a ⟨1⟩
        _ = a • (qCenter (ZMod 2) 2 M).mkQ m₁ := by rw [hm₁]
        _ = (qCenter (ZMod 2) 2 M).mkQ (a • m₁) := (map_smul _ a m₁).symm
    rw [← hqZ, ← LieIdeal.mkQ_eq_zero, map_sub, sub_eq_zero]
    exact hmk
  have hlie_zero (x y : M) : ⁅x, y⁆ = 0 := by
    let a : ZMod 2 := (e.symm ((qCenter (ZMod 2) 2 M).mkQ x)).val
    let b : ZMod 2 := (e.symm ((qCenter (ZMod 2) 2 M).mkQ y)).val
    have hx : x - a • m₁ ∈ center (ZMod 2) M := hdiff_mem x
    have hy : y - b • m₁ ∈ center (ZMod 2) M := hdiff_mem y
    have hx0 : ⁅x - a • m₁, y⁆ = 0 := by
      rw [← lie_skew, hx y, neg_zero]
    have hy0 : ⁅m₁, y - b • m₁⁆ = 0 := hy m₁
    have hx_eq : ⁅x, y⁆ = a • ⁅m₁, y⁆ := by
      rw [sub_lie, sub_eq_zero] at hx0
      rw [hx0, smul_lie]
    have hy_eq : ⁅m₁, y⁆ = 0 := by
      rw [lie_sub, sub_eq_zero] at hy0
      rw [hy0, lie_smul, lie_self, smul_zero]
    rw [hx_eq, hy_eq, smul_zero]
  have htop : qCenter (ZMod 2) 2 M = ⊤ := by
    rw [hqZ, eq_top_iff]
    intro x _ y
    exact hlie_zero y x
  have hm₁0 : (qCenter (ZMod 2) 2 M).mkQ m₁ = 0 := by
    rw [LieIdeal.mkQ_eq_zero, htop]
    trivial
  rw [hm₁] at hm₁0
  have h10 : (⟨1⟩ : LieAlgebra.AbelianLie (ZMod 2)) = 0 :=
    (map_eq_zero_iff e e.injective).mp hm₁0
  exact one_ne_zero (congrArg AbelianLie.val h10)

/-- Disproof of the literal `q`-torsion-unrestricted statement of Theorem `\label{theorem2}` at
`R = ZMod 2`, `q = 2`, `L = LieAlgebra.AbelianLie (ZMod 2)`. -/
theorem not_literal_theorem2_zmod_two :
    ¬ (IsQCapable (ZMod 2) 2 (LieAlgebra.AbelianLie (ZMod 2)) ↔
        qExteriorCenter (ZMod 2) 2 (LieAlgebra.AbelianLie (ZMod 2)) = ⊥) := by
  intro h
  exact not_isQCapable_zmod_two_abelian (h.mpr qExteriorCenter_zmod_two_abelian_eq_bot)

/-- Disproof of the literal `q`-torsion-unrestricted statement of Lemma `\label{cor1}` at
`R = ZMod 2`, `q = 2`, `L = LieAlgebra.AbelianLie (ZMod 2)` on the free presentation
`FreeLieAlgebra.lift (ZMod 2) (fun _ ↦ ⟨1⟩)`. -/
theorem not_literal_cor1_zmod_two :
    ¬ (∀ (F : Type) [LieRing F] [LieAlgebra (ZMod 2) F] [IsFreeLieAlgebra (ZMod 2) F]
        (π : F →ₗ⁅ZMod 2⁆ LieAlgebra.AbelianLie (ZMod 2)), Function.Surjective π →
          ∀ c : inducedQCentralQuot 2 π,
            c ∈ qCenter (ZMod 2) 2 (inducedQCentralQuot 2 π) ↔
              inducedQCentralProj 2 π c ∈
                qExteriorCenter (ZMod 2) 2 (LieAlgebra.AbelianLie (ZMod 2))) := by
  intro h
  let F := FreeLieAlgebra (ZMod 2) Unit
  let L := LieAlgebra.AbelianLie (ZMod 2)
  let π : F →ₗ⁅ZMod 2⁆ L := FreeLieAlgebra.lift (ZMod 2) (fun _ ↦ ⟨(1 : ZMod 2)⟩)
  have hπ : Function.Surjective π := by
    rintro ⟨a⟩
    refine ⟨a • FreeLieAlgebra.of (ZMod 2) (), ?_⟩
    rw [map_smul]
    change a • FreeLieAlgebra.lift (ZMod 2) (fun _ ↦ (⟨1⟩ : L)) (FreeLieAlgebra.of (ZMod 2) ()) =
      ⟨a⟩
    rw [FreeLieAlgebra.lift_of_apply]
    apply AbelianLie.ext
    change a • (1 : ZMod 2) = a
    simp [smul_eq_mul]
  let c : inducedQCentralQuot 2 π := LieSubmodule.Quotient.mk (FreeLieAlgebra.of (ZMod 2) ())
  have hc_mem : c ∈ qCenter (ZMod 2) 2 (inducedQCentralQuot 2 π) := by
    have instAb : IsLieAbelian F := isLieAbelian_freeLieAlgebra_unit (ZMod 2)
    rw [mem_qCenter_iff]
    refine ⟨fun y ↦ ?_, ?_⟩
    · obtain ⟨f, rfl⟩ := (qHash (ZMod 2) 2 F π.ker).surjective_mkQ y
      change (qHash (ZMod 2) 2 F π.ker).mkQ ⁅f, FreeLieAlgebra.of (ZMod 2) ()⁆ = 0
      rw [trivial_lie_zero, map_zero]
    · rw [← Nat.cast_smul_eq_nsmul (ZMod 2) 2 c]
      have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
      rw [h2, zero_smul]
  have hc_proj : inducedQCentralProj 2 π c = (⟨1⟩ : L) := by
    dsimp [c]
    rw [inducedQCentralProj_mk]
    exact FreeLieAlgebra.lift_of_apply _ ()
  have hmem_ext : (⟨1⟩ : L) ∈ qExteriorCenter (ZMod 2) 2 L := by
    rw [← hc_proj]
    exact (h F π hπ c).mp hc_mem
  rw [qExteriorCenter_zmod_two_abelian_eq_bot, LieSubmodule.mem_bot] at hmem_ext
  exact one_ne_zero (congrArg AbelianLie.val hmem_ext)

end NonTorsionFreeCounterexamples

end Papers.arxiv_2306_01380
