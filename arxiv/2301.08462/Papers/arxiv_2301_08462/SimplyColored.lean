module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Mo, "The structure of simply colored
   coalgebras", arXiv:2301.08462, https://arxiv.org/abs/2301.08462. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Coalgebra.Basic
public import PaperLib.Algebra.Coalgebra.Limits
public import PaperLib.Combinatorics.Quiver.Coalgebra.Grading
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Mathlib.RingTheory.HopfAlgebra.GroupLike
public import Papers.arxiv_2301_08462.Retraction

import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.RingTheory.Flat.Domain
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.RingTheory.Idempotents.Connected.Spectrum

/-!
# Simply Colored Coalgebras, Modified Takeuchi's Lemma, and Corollary `\label{14}`

Section 2.2 of Yang Mo, *The structure of simply colored coalgebras* (`arXiv:2301.08462`),
formalized over an arbitrary commutative ring `R` using canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers together with the retraction infrastructure from
`Papers.arxiv_2301_08462.Retraction`.

## Main declarations

- `SimplyColoredCoalgebra`, `SimplyColoredCoalgebra.ofGroupLikeSet`,
  `SimplyColoredCoalgebra.ofSetLike`: definition of a simply colored coalgebra `(C, G, δ)` and
  set-like coalgebras as simply colored coalgebras (`main.tex` L460–L481).
- `SimplyColoredCoalgebra.reducedComul_mem_coideal_tensor`,
  `SimplyColoredCoalgebra.isBicomodule_coideal`, `setLikeTensorCoalgEquiv`,
  `SimplyColoredCoalgebra.tensor`: Proposition (L486–L503) parts (1)–(3) and Remark (L504–L506).
- `SimplyColoredCoalgebra.ofCoaugmented`: Example (L507–L511) — coaugmented conilpotent coalgebras
  are simply colored.
- `SpaceLikeGradedCoalgebra`, `SpaceLikeGradedCoalgebra.toSimplyColored`,
  `connectedGradedSimplyColored`, `pathCoalgebraSimplyColored`,
  `directSumConnectedGradedSimplyColored`: Proposition `\label{10}` (L514–L519) and Examples
  (L521–L532).
- `torsionIntCoalg`, `torsionIntSimplyColored`: Example (L534–L536) — a simply colored coalgebra
  over `ℤ` with `4`-torsion (`ℤ × ℤ × ZMod 4`).
- `modifiedTakeuchi_isUnit_iff`: Theorem `\label{2}` (L545–L556) — Modified Takeuchi's Lemma over
  an arbitrary commutative ring `R`.
- `cor14_part1_counterexample_zmod6`, `cor14_part1_counterexample_torsionInt`,
  `cor14_part1_field`, `cor14_part1_domain_flat`, `cor14_part2_isUnit_iff`,
  `SimplyColoredBialgebra`, `cor14_part3_exists_hopfAlgebra_iff`,
  `cor14_part3_isGroup_groupLike_iff`: Corollary `\label{14}` (L567–L576), including counterexamples
  to the unqualified integral/non-connected ring version of part (1) and the sharp field and
  flat-coideal integral-domain repairs.

## Source correspondence

- `main.tex` (Section 2.2, `arXiv:2301.08462`):
  - Def (L460–L471), Example (L478–L480): `SimplyColoredCoalgebra`, `ofGroupLikeSet`, `ofSetLike`.
  - Prop (L486–L503), Remark (L504–L506): `reducedComul_mem_coideal_tensor`,
    `isBicomodule_coideal`, `setLikeTensorCoalgEquiv`, `SimplyColoredCoalgebra.tensor`.
  - Example (L507–L511): `SimplyColoredCoalgebra.ofCoaugmented`.
  - Prop `\label{10}` (L514–L519): `SpaceLikeGradedCoalgebra`,
    `SpaceLikeGradedCoalgebra.toSimplyColored`.
  - Example (L521–L532): `connectedGradedSimplyColored`, `pathCoalgebraSimplyColored`,
    `directSumConnectedGradedSimplyColored`.
  - Example (L534–L536): `torsionIntCoalg`, `torsionIntSimplyColored`.
  - Theorem `\label{2}` (L545–L556): `modifiedTakeuchi_isUnit_iff`.
  - Corollary `\label{14}` (L567–L576): `cor14_part1_counterexample_zmod6`,
    `cor14_part1_counterexample_torsionInt`, `cor14_part1_field`, `cor14_part1_domain_flat`,
    `cor14_part2_isUnit_iff`, `SimplyColoredBialgebra`, `cor14_part3_exists_hopfAlgebra_iff`.

## Formalization Notes

- Corollary `\label{14}`(1) (`main.tex` L569) asserts over a general commutative ring `R` that
  `G` contains all set-like elements of any simply colored coalgebra `(C, G, δ)`. This fails in
  two distinct ways over arbitrary commutative rings: (a) if `R` has nontrivial idempotents
  (e.g. `R = ZMod 6`, `cor14_part1_counterexample_zmod6`), `3 • single 0 1 + 4 • single 1 1` is
  group-like in `Fin 2 →₀ ZMod 6`; (b) even over the integral domain `ℤ`, the torsion coalgebra
  `torsionIntCoalg` (`main.tex` L534–L536) has extra group-like element `(1, 0, 2)` because
  `(2x) ⊗ (2x) = 0` in `ZMod 4 ⊗_ℤ ZMod 4` (`cor14_part1_counterexample_torsionInt`). Sharp repairs
  hold over any field (`cor14_part1_field`) and over any integral domain when `I = ker δ` is flat
  (`cor14_part1_domain_flat`).
-/

public section

namespace Papers.arxiv_2301_08462

open scoped TensorProduct DirectSum
open WithConv

universe u v w z w₁ w₂

/-! ### 1. Simply colored coalgebras and basic properties (Def L460–L480, Prop L486–L506) -/

/-- A **simply colored coalgebra** `(C, G, δ)` over a commutative ring `R` (`main.tex` L469–L471):
a family `color : G → GroupLike R C` of set-like elements in `C`, a coalgebra retraction
`δ : C →ₗc[R] (G →₀ R)` onto the set-like coalgebra `C[G] = G →₀ R` satisfying
`δ (color g) = Finsupp.single g 1`, such that the retraction coideal `I = ker δ` is conilpotent
for the induced reduced comultiplication. -/
structure SimplyColoredCoalgebra (R : Type u) (C : Type v) (G : Type w) [CommRing R]
    [AddCommGroup C] [Module R C] [Coalgebra R C] where
  /-- The indexed family of set-like (group-like) elements generating `C[G]` in `C`. -/
  color : G → GroupLike R C
  /-- The coalgebra retraction `δ : C →ₗc[R] (G →₀ R)`. -/
  δ : C →ₗc[R] (G →₀ R)
  /-- `δ` sends each color `color g` to the basis vector `Finsupp.single g 1`. -/
  δ_color : ∀ g : G, δ (color g : C) = Finsupp.single g 1
  /-- Conilpotency: every `x ∈ ker δ` is killed by some `iterReducedComul n`. -/
  conilpotent :
    ({ ι := Finsupp.liftGroupLikeCoalgHom color
       δ := δ
       retract := by
         apply Finsupp.coalgHom_ext_single
         intro g
         simp [CoalgHom.comp_apply, Finsupp.liftGroupLikeCoalgHom_single, δ_color] } :
      CoalgebraRetraction R C (G →₀ R)).IsConilpotent

namespace SimplyColoredCoalgebra

section Basic

variable {R : Type u} {C : Type v} {G : Type w} [CommRing R]
variable [AddCommGroup C] [Module R C] [Coalgebra R C]
variable (sc : SimplyColoredCoalgebra R C G)

/-- The canonical split coalgebra inclusion `ι : (G →₀ R) →ₗc[R] C` sending `single g 1 ↦ color g`.
-/
noncomputable def ι : (G →₀ R) →ₗc[R] C := Finsupp.liftGroupLikeCoalgHom sc.color

@[simp] theorem ι_single (g : G) (r : R) : sc.ι (Finsupp.single g r) = r • (sc.color g : C) :=
  Finsupp.liftGroupLikeCoalgHom_single sc.color g r
theorem ι_single_one (g : G) : sc.ι (Finsupp.single g 1) = (sc.color g : C) := by
  simp [ι_single]

/-- The underlying `CoalgebraRetraction R C (G →₀ R)` of a simply colored coalgebra. -/
noncomputable def toRetraction : CoalgebraRetraction R C (G →₀ R) where
  ι := sc.ι
  δ := sc.δ
  retract := by
    apply Finsupp.coalgHom_ext_single; intro g; simp [CoalgHom.comp_apply, sc.δ_color]

@[simp] theorem toRetraction_ι : sc.toRetraction.ι = sc.ι := (rfl)
@[simp] theorem toRetraction_δ : sc.toRetraction.δ = sc.δ := (rfl)
theorem toRetraction_isConilpotent : sc.toRetraction.IsConilpotent := sc.conilpotent

/-- The coideal `I = ker δ` of a simply colored coalgebra. -/
noncomputable def coideal : Submodule R C := sc.toRetraction.coideal

theorem coideal_def : sc.coideal = LinearMap.ker (sc.δ : C →ₗ[R] (G →₀ R)) :=
  sc.toRetraction.coideal_def
@[simp] theorem mem_coideal_iff {c : C} : c ∈ sc.coideal ↔ sc.δ c = 0 :=
  sc.toRetraction.mem_coideal_iff
instance isCoideal_coideal : sc.coideal.IsCoideal := sc.toRetraction.isCoideal_coideal

/-- Reduced comultiplication `Δ̄` of a simply colored coalgebra. -/
noncomputable def reducedComul : C →ₗ[R] C ⊗[R] C := sc.toRetraction.reducedComul

/-- Iterated reduced comultiplication `Δ̄^{(n)}` of a simply colored coalgebra. -/
noncomputable def iterReducedComul (n : ℕ) : C →ₗ[R] IterTensor R C n :=
  sc.toRetraction.iterReducedComul n

/-- **Proposition (L486) part (1a)**: `Δ̄` maps `I = ker δ` into `I ⊗ I ⊆ C ⊗ C`. -/
theorem reducedComul_mem_coideal_tensor {x : C} (hx : x ∈ sc.coideal) :
    sc.reducedComul x ∈
      LinearMap.range (TensorProduct.map sc.coideal.subtype sc.coideal.subtype) :=
  sc.toRetraction.reducedComul_mem_coideal_tensor hx

/-- **Proposition (L486) part (1b)**: `I = ker δ` is a `C[G]`-subbicomodule of `C`. -/
theorem isBicomodule_coideal :
    let _ := sc.toRetraction.coidealLeftComodule
    let _ := sc.toRetraction.coidealRightComodule
    Coalgebra.Bicomodule R (G →₀ R) (G →₀ R) sc.toRetraction.coideal :=
  sc.toRetraction.isBicomodule_coideal

/-- Construct a `SimplyColoredCoalgebra` from a subset `S : Set (GroupLike R C)` of set-like
elements (matching the subset phrasing of `main.tex` L470). -/
def ofGroupLikeSet (S : Set (GroupLike R C)) (δ : C →ₗc[R] (S →₀ R))
    (hδ : ∀ g : S, δ (g.1 : C) = Finsupp.single g 1)
    (hconil :
      ({ ι := Finsupp.liftGroupLikeCoalgHom Subtype.val
         δ := δ
         retract := by
           apply Finsupp.coalgHom_ext_single; intro g
           simp [CoalgHom.comp_apply, Finsupp.liftGroupLikeCoalgHom_single, hδ] } :
        CoalgebraRetraction R C (S →₀ R)).IsConilpotent) :
    SimplyColoredCoalgebra R C S where
  color := Subtype.val
  δ := δ
  δ_color := hδ
  conilpotent := hconil

end Basic

/-- **Example (L478–L480)**: every set-like coalgebra `G →₀ R` is simply colored with zero
coideal. -/
noncomputable def ofSetLike (R : Type u) (G : Type w) [CommRing R] :
    SimplyColoredCoalgebra R (G →₀ R) G where
  color := Finsupp.singleGroupLike R
  δ := CoalgHom.id R (G →₀ R)
  δ_color g := by simp [Finsupp.val_singleGroupLike]
  conilpotent := by
    rw [CoalgebraRetraction.isConilpotent_iff_forall_iterComul]; intro f; refine ⟨0, ?_⟩
    rw [iterTensorMap_zero, iterComul_zero, LinearMap.id_apply]
    apply Subtype.ext; rw [CoalgebraRetraction.coe_coidealProj_apply, ZeroMemClass.coe_zero]
    have hid : Finsupp.liftGroupLikeCoalgHom (Finsupp.singleGroupLike R) =
        CoalgHom.id R (G →₀ R) := by
      apply Finsupp.coalgHom_ext_single; intro g
      simp [Finsupp.liftGroupLikeCoalgHom_single, Finsupp.val_singleGroupLike]
    simp [hid]

@[simp] theorem ofSetLike_coideal (R : Type u) (G : Type w) [CommRing R] :
    (ofSetLike R G).coideal = ⊥ := by ext x; simp [ofSetLike, coideal_def]

end SimplyColoredCoalgebra

/-- **Proposition (L486) part (2)**: the canonical coalgebra equivalence
`(G →₀ R) ⊗[R] (S →₀ R) ≃ₗc[R] (G × S →₀ R)` showing that the tensor product of two set-like
coalgebras is set-like (hence simply colored). -/
noncomputable def setLikeTensorCoalgEquiv (R : Type u) (G : Type w₁) (S : Type w₂) [CommRing R] :
    (G →₀ R) ⊗[R] (S →₀ R) ≃ₗc[R] (G × S →₀ R) :=
  { toLinearEquiv := finsuppTensorFinsupp' R G S
    counit_comp := by
      apply TensorProduct.ext'; intro a b
      induction a using Finsupp.induction_linear with
      | zero => simp
      | add a₁ a₂ ha₁ ha₂ =>
          simp only [TensorProduct.add_tmul, map_add] at ha₁ ha₂ ⊢; rw [ha₁, ha₂]
      | single g r =>
          induction b using Finsupp.induction_linear with
          | zero => simp
          | add b₁ b₂ hb₁ hb₂ =>
              simp only [TensorProduct.tmul_add, map_add] at hb₁ hb₂ ⊢; rw [hb₁, hb₂]
          | single s t =>
              simp [finsuppTensorFinsupp'_single_tmul_single, Finsupp.counit_single,
                TensorProduct.counit_tmul, mul_comm]
    map_comp_comul := by
      apply TensorProduct.ext'; intro a b
      induction a using Finsupp.induction_linear with
      | zero => simp
      | add a₁ a₂ ha₁ ha₂ =>
          simp only [TensorProduct.add_tmul, map_add] at ha₁ ha₂ ⊢; rw [ha₁, ha₂]
      | single g r =>
          induction b using Finsupp.induction_linear with
          | zero => simp
          | add b₁ b₂ hb₁ hb₂ =>
              simp only [TensorProduct.tmul_add, map_add] at hb₁ hb₂ ⊢; rw [hb₁, hb₂]
          | single s t =>
              have h1 : TensorProduct.map (finsuppTensorFinsupp' R G S).toLinearMap
                  (finsuppTensorFinsupp' R G S).toLinearMap
                  (Coalgebra.comul (R := R) (Finsupp.single g r ⊗ₜ[R] Finsupp.single s t)) =
                  Finsupp.single (g, s) (1 : R) ⊗ₜ[R] Finsupp.single (g, s) (r * t) := by
                rw [TensorProduct.comul_tmul, Finsupp.comul_single, Finsupp.comul_single]
                simp [CommSemiring.comul_apply, finsuppTensorFinsupp'_single_tmul_single]
              change TensorProduct.map (finsuppTensorFinsupp' R G S).toLinearMap
                  (finsuppTensorFinsupp' R G S).toLinearMap
                  (Coalgebra.comul (Finsupp.single g r ⊗ₜ[R] Finsupp.single s t)) =
                Coalgebra.comul (finsuppTensorFinsupp' R G S
                  (Finsupp.single g r ⊗ₜ[R] Finsupp.single s t))
              rw [h1, finsuppTensorFinsupp'_single_tmul_single, Finsupp.comul_single]
              simp [CommSemiring.comul_apply] }

@[simp] theorem setLikeTensorCoalgEquiv_single_tmul_single {R : Type u} {G : Type w₁} {S : Type w₂}
    [CommRing R] (g : G) (r : R) (s : S) (t : R) :
    setLikeTensorCoalgEquiv R G S (Finsupp.single g r ⊗ₜ[R] Finsupp.single s t) =
      Finsupp.single (g, s) (r * t) :=
  finsuppTensorFinsupp'_single_tmul_single R G S g s r t

private noncomputable def tensorGroupLike {R : Type u} {C : Type v} {D : Type w} [CommRing R]
    [AddCommGroup C] [Module R C] [Coalgebra R C] [AddCommGroup D] [Module R D] [Coalgebra R D]
    (g : GroupLike R C) (h : GroupLike R D) : GroupLike R (C ⊗[R] D) :=
  ⟨(g : C) ⊗ₜ[R] (h : D),
    { counit_eq_one := by
        rw [TensorProduct.counit_tmul, g.2.counit_eq_one, h.2.counit_eq_one, smul_eq_mul, mul_one]
      comul_eq_tmul_self := by
        rw [TensorProduct.comul_tmul, g.2.comul_eq_tmul_self, h.2.comul_eq_tmul_self,
          TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul] }⟩

/-- **Proposition (L486) part (3)**: the tensor product of two simply colored coalgebras is simply
colored (proved unconditionally over any commutative ring `R` via
`CoalgebraRetraction.tensor_conilpotent` and `setLikeTensorCoalgEquiv`). -/
noncomputable def SimplyColoredCoalgebra.tensor {R : Type u} {C : Type v} {D : Type w}
    {G : Type w₁} {S : Type w₂} [CommRing R]
    [AddCommGroup C] [Module R C] [Coalgebra R C]
    [AddCommGroup D] [Module R D] [Coalgebra R D]
    (sc₁ : SimplyColoredCoalgebra R C G) (sc₂ : SimplyColoredCoalgebra R D S) :
    SimplyColoredCoalgebra R (C ⊗[R] D) (G × S) where
  color p := tensorGroupLike (sc₁.color p.1) (sc₂.color p.2)
  δ := (setLikeTensorCoalgEquiv R G S).toCoalgHom.comp (Coalgebra.TensorProduct.map sc₁.δ sc₂.δ)
  δ_color p := by
    change setLikeTensorCoalgEquiv R G S (sc₁.δ (sc₁.color p.1 : C) ⊗ₜ[R]
      sc₂.δ (sc₂.color p.2 : D)) = Finsupp.single p 1
    rw [sc₁.δ_color, sc₂.δ_color, setLikeTensorCoalgEquiv_single_tmul_single, mul_one]
  conilpotent := by
    let rT := (sc₁.toRetraction.tensor sc₂.toRetraction).mapTarget (setLikeTensorCoalgEquiv R G S)
    have hconil : rT.IsConilpotent :=
      ((sc₁.toRetraction.tensor sc₂.toRetraction).mapTarget_isConilpotent_iff
        (setLikeTensorCoalgEquiv R G S)).mpr
        (CoalgebraRetraction.tensor_conilpotent sc₁.toRetraction sc₂.toRetraction
          sc₁.conilpotent sc₂.conilpotent)
    have hEq :
        ({ ι := Finsupp.liftGroupLikeCoalgHom fun p : G × S ↦
            tensorGroupLike (sc₁.color p.1) (sc₂.color p.2)
           δ := (setLikeTensorCoalgEquiv R G S).toCoalgHom.comp
             (Coalgebra.TensorProduct.map sc₁.δ sc₂.δ)
           retract := by
             apply Finsupp.coalgHom_ext_single; intro p
             simp only [CoalgHom.comp_apply, Finsupp.liftGroupLikeCoalgHom_single, one_smul,
               CoalgHom.id_apply]
             change setLikeTensorCoalgEquiv R G S
               (sc₁.δ (sc₁.color p.1 : C) ⊗ₜ[R] sc₂.δ (sc₂.color p.2 : D)) = Finsupp.single p 1
             rw [sc₁.δ_color, sc₂.δ_color, setLikeTensorCoalgEquiv_single_tmul_single, mul_one] } :
          CoalgebraRetraction R (C ⊗[R] D) (G × S →₀ R)) = rT := by
      apply CoalgebraRetraction.ext
      · apply Finsupp.coalgHom_ext_single; intro ⟨g, s⟩
        have hsymm : (setLikeTensorCoalgEquiv R G S).symm (Finsupp.single (g, s) (1 : R)) =
            Finsupp.single g (1 : R) ⊗ₜ[R] Finsupp.single s (1 : R) :=
          (setLikeTensorCoalgEquiv R G S).injective (by simp)
        rw [CoalgebraRetraction.mapTarget_ι, CoalgHom.comp_apply, CoalgebraRetraction.tensor_ι]
        change Finsupp.liftGroupLikeCoalgHom _ (Finsupp.single (g, s) 1) =
          Coalgebra.TensorProduct.map sc₁.ι sc₂.ι
            ((setLikeTensorCoalgEquiv R G S).symm (Finsupp.single (g, s) 1))
        rw [Finsupp.liftGroupLikeCoalgHom_single, one_smul, hsymm, Coalgebra.TensorProduct.map_tmul,
          sc₁.ι_single_one, sc₂.ι_single_one]; rfl
      · rw [CoalgebraRetraction.mapTarget_δ, CoalgebraRetraction.tensor_δ]; rfl
    rw [hEq]; exact hconil

/-! ### 2. Coaugmented conilpotent coalgebras (Example L507–L511) -/

/-- Canonical coalgebra equivalence `R ≃ₗc[R] (Unit →₀ R)` sending `r ↦ single () r`. -/
noncomputable def ringCoalgEquivUnitFinsupp (R : Type u) [CommRing R] :
    R ≃ₗc[R] (Unit →₀ R) :=
  { toLinearEquiv := (Finsupp.uniqueLinearEquiv R R ()).symm
    counit_comp := by
      ext
      have h1 : (Finsupp.uniqueLinearEquiv R R ()).symm (1 : R) = Finsupp.single () (1 : R) := by
        ext; simp [Finsupp.uniqueLinearEquiv_symm_apply_apply]
      change Coalgebra.counit (R := R) ((Finsupp.uniqueLinearEquiv R R ()).symm 1) = 1
      rw [h1, Finsupp.counit_single, CommSemiring.counit_apply]
    map_comp_comul := by
      ext
      have h1 : (Finsupp.uniqueLinearEquiv R R ()).symm (1 : R) = Finsupp.single () (1 : R) := by
        ext; simp [Finsupp.uniqueLinearEquiv_symm_apply_apply]
      change TensorProduct.map (Finsupp.uniqueLinearEquiv R R ()).symm.toLinearMap
          (Finsupp.uniqueLinearEquiv R R ()).symm.toLinearMap (Coalgebra.comul (R := R) (1 : R)) =
        Coalgebra.comul (R := R) ((Finsupp.uniqueLinearEquiv R R ()).symm 1)
      rw [h1, CommSemiring.comul_apply, Finsupp.comul_single]
      simp [CommSemiring.comul_apply, h1] }

@[simp] theorem ringCoalgEquivUnitFinsupp_apply (R : Type u) [CommRing R] (r : R) :
    ringCoalgEquivUnitFinsupp R r = Finsupp.single () r := by
  ext
  change (Finsupp.uniqueLinearEquiv R R ()).symm r () = Finsupp.single () r ()
  simp [Finsupp.uniqueLinearEquiv_symm_apply_apply]

/-- **Example (L507–L511)**: every coaugmented conilpotent coalgebra `(C, u : R →ₗc[R] C)` is
simply colored with `G = Unit`, color `e = u 1`, and retraction `δ c = single () (ε c)`. The
reduced comultiplication agrees with `Coalgebra.reducedComul R C`. -/
noncomputable def SimplyColoredCoalgebra.ofCoaugmented {R : Type u} {C : Type v} [CommRing R]
    [AddCommGroup C] [Module R C] [Coalgebra R C] [Coalgebra.Coaugmented R C]
    (hconil : ∀ x ∈ LinearMap.ker (Coalgebra.counit (R := R) (A := C)),
      ∃ n : ℕ, iterMap (Coalgebra.reducedComul R C) n x = 0) :
    SimplyColoredCoalgebra R C Unit where
  color _ := Coalgebra.coaugGroupLike R C
  δ := (ringCoalgEquivUnitFinsupp R).toCoalgHom.comp (Coalgebra.counitCoalgHom R C)
  δ_color u := by
    cases u
    simp [CoalgHom.comp_apply, Coalgebra.counitCoalgHom_apply, Coalgebra.val_coaugGroupLike,
      Coalgebra.counit_coaugUnit]
  conilpotent := by
    let r : CoalgebraRetraction R C (Unit →₀ R) :=
      { ι := Finsupp.liftGroupLikeCoalgHom fun _ : Unit ↦ Coalgebra.coaugGroupLike R C
        δ := (ringCoalgEquivUnitFinsupp R).toCoalgHom.comp (Coalgebra.counitCoalgHom R C)
        retract := by
          apply Finsupp.coalgHom_ext_single; intro u; cases u
          simp [CoalgHom.comp_apply, Finsupp.liftGroupLikeCoalgHom_single,
            Coalgebra.counitCoalgHom_apply, Coalgebra.val_coaugGroupLike,
            Coalgebra.counit_coaugUnit] }
    have hidem : r.idem.toLinearMap =
        LinearMap.toSpanSingleton R C (Coalgebra.coaugUnit R C) ∘ₗ
          Coalgebra.counit (R := R) (A := C) := by
      ext y
      simp [r, CoalgHom.comp_apply, Coalgebra.counitCoalgHom_apply,
        Finsupp.liftGroupLikeCoalgHom_single, Coalgebra.val_coaugGroupLike]
    have hred : r.reducedComul = Coalgebra.reducedComul R C := by
      ext c
      rw [CoalgebraRetraction.reducedComul_apply, Coalgebra.reducedComul_apply, hidem,
        LinearMap.lTensor_comp, LinearMap.rTensor_comp, LinearMap.comp_apply, LinearMap.comp_apply,
        Coalgebra.lTensor_counit_comul, Coalgebra.rTensor_counit_comul]
      simp [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul]; abel
    change r.IsConilpotent
    rw [CoalgebraRetraction.isConilpotent_def]
    intro x hx
    have hε : Coalgebra.counit (R := R) x = 0 := by
      have h0 : Finsupp.single () (Coalgebra.counit (R := R) x) = 0 := by
        simpa [r, CoalgebraRetraction.mem_coideal_iff, CoalgHom.comp_apply,
          Coalgebra.counitCoalgHom_apply] using hx
      simpa using congrArg (fun f : Unit →₀ R ↦ f ()) h0
    obtain ⟨n, hn⟩ := hconil x hε
    exact ⟨n, by rw [CoalgebraRetraction.iterReducedComul_def, hred]; exact hn⟩

/-! ### 3. Space-like graded coalgebras and examples (Prop `\label{10}`, Examples L521–L532) -/

/-- A nonnegatively `ℕ`-graded coalgebra `C = ⨁_{i ≥ 0} C(i)` whose degree-`0` piece `C(0)` is
isomorphic as a coalgebra to the set-like coalgebra `X →₀ R` (`main.tex` L514–L516). -/
structure SpaceLikeGradedCoalgebra (R : Type u) (C : Type v) (X : Type w) [CommRing R]
    [AddCommGroup C] [Module R C] [Coalgebra R C] where
  /-- Homogeneous components `C(n) : Submodule R C` for `n : ℕ`. -/
  grade : ℕ → Submodule R C
  /-- `C` is the internal direct sum of `grade n`. -/
  isInternal : DirectSum.IsInternal grade
  /-- Comultiplication is graded: `Δ(C(n)) ⊆ ∑_{i+j=n} C(i) ⊗ C(j)`. -/
  comul_mem : ∀ {n : ℕ} {z : C}, z ∈ grade n →
    Coalgebra.comul (R := R) z ∈
      ⨆ ij ∈ Finset.antidiagonal n,
        LinearMap.range (TensorProduct.map (grade ij.1).subtype (grade ij.2).subtype)
  /-- Counit vanishes on positive degrees `n > 0`. -/
  counit_eq_zero_of_pos : ∀ {n : ℕ}, 0 < n → ∀ {z : C}, z ∈ grade n →
    Coalgebra.counit (R := R) z = 0
  /-- Set-like basis elements in degree `0`. -/
  color : X → GroupLike R C
  /-- Every color lies in `grade 0`. -/
  color_mem_zero : ∀ x : X, (color x : C) ∈ grade 0
  /-- Linear isomorphism `grade 0 ≃ₗ[R] (X →₀ R)` sending `color x ↦ single x 1`. -/
  degZeroEquiv : grade 0 ≃ₗ[R] (X →₀ R)
  /-- `degZeroEquiv` sends each `color x` to `Finsupp.single x 1`. -/
  degZeroEquiv_color : ∀ x : X,
    degZeroEquiv ⟨(color x : C), color_mem_zero x⟩ = Finsupp.single x 1

namespace SpaceLikeGradedCoalgebra

variable {R : Type u} {C : Type v} {X : Type w} [CommRing R]
variable [AddCommGroup C] [Module R C] [Coalgebra R C]
variable (sg : SpaceLikeGradedCoalgebra R C X)

/-- Internal decomposition equivalence `C ≃ₗ[R] ⨁ n, sg.grade n`. -/
noncomputable def decomposeEquiv : C ≃ₗ[R] ⨁ n, sg.grade n :=
  (LinearEquiv.ofBijective (DirectSum.coeLinearMap sg.grade) sg.isInternal).symm

/-- Linear projection `C →ₗ[R] sg.grade 0` killing all positive homogeneous components. -/
noncomputable def projZero : C →ₗ[R] sg.grade 0 :=
  DirectSum.component R ℕ (fun n ↦ sg.grade n) 0 ∘ₗ sg.decomposeEquiv.toLinearMap

theorem projZero_of_mem_zero {z : C} (hz : z ∈ sg.grade 0) : sg.projZero z = ⟨z, hz⟩ :=
  DirectSum.IsInternal.ofBijective_coeLinearMap_of_mem sg.isInternal hz

theorem projZero_of_mem_pos {n : ℕ} (hn : 0 < n) {z : C} (hz : z ∈ sg.grade n) :
    sg.projZero z = 0 :=
  DirectSum.IsInternal.ofBijective_coeLinearMap_of_mem_ne sg.isInternal (Nat.ne_of_gt hn) hz

private lemma subtype_comp_degZeroEquiv_symm :
    (sg.grade 0).subtype ∘ₗ sg.degZeroEquiv.symm.toLinearMap =
      (Finsupp.liftGroupLikeCoalgHom sg.color).toLinearMap := by
  apply Finsupp.lhom_ext'; intro x; ext
  have h1 := congrArg sg.degZeroEquiv.symm (sg.degZeroEquiv_color x)
  rw [LinearEquiv.symm_apply_apply] at h1
  change (sg.degZeroEquiv.symm (Finsupp.single x 1) : C) =
    Finsupp.liftGroupLikeCoalgHom sg.color (Finsupp.single x 1)
  rw [Finsupp.liftGroupLikeCoalgHom_single, one_smul]
  exact congrArg Subtype.val h1.symm

/-- Coalgebra retraction `δ : C →ₗc[R] (X →₀ R)` projecting `C` onto `C(0) ≃ C[X]`. -/
noncomputable def δ : C →ₗc[R] (X →₀ R) where
  toLinearMap := sg.degZeroEquiv.toLinearMap ∘ₗ sg.projZero
  counit_comp := by
    have hcomp : ∀ n : ℕ, ∀ z ∈ sg.grade n,
        Coalgebra.counit (R := R) (sg.degZeroEquiv (sg.projZero z)) =
          Coalgebra.counit (R := R) z := by
      intro n z hz
      cases n with
      | zero =>
          rw [sg.projZero_of_mem_zero hz]
          set f := sg.degZeroEquiv ⟨z, hz⟩
          have hval : z = Finsupp.liftGroupLikeCoalgHom sg.color f := by
            have := LinearMap.congr_fun sg.subtype_comp_degZeroEquiv_symm f
            simpa [f] using this
          rw [hval]
          exact (CoalgHomClass.counit_comp_apply (Finsupp.liftGroupLikeCoalgHom sg.color) f).symm
      | succ k =>
          rw [sg.projZero_of_mem_pos (Nat.succ_pos k) hz, map_zero, map_zero,
            sg.counit_eq_zero_of_pos (Nat.succ_pos k) hz]
    ext c
    have hmem : c ∈ ⨆ n, sg.grade n := by
      rw [DirectSum.IsInternal.submodule_iSup_eq_top sg.isInternal]; trivial
    exact Submodule.iSup_induction (motive := fun y ↦
      Coalgebra.counit (R := R) (sg.degZeroEquiv (sg.projZero y)) = Coalgebra.counit (R := R) y)
      sg.grade hmem (fun n z hz ↦ hcomp n z hz) (by simp) (fun x y hx hy ↦ by simp [hx, hy])
  map_comp_comul := by
    have hcomp : ∀ n : ℕ, ∀ z ∈ sg.grade n,
        TensorProduct.map (sg.degZeroEquiv.toLinearMap ∘ₗ sg.projZero)
            (sg.degZeroEquiv.toLinearMap ∘ₗ sg.projZero) (Coalgebra.comul z) =
          Coalgebra.comul (sg.degZeroEquiv (sg.projZero z)) := by
      intro n z hz
      cases n with
      | zero =>
          rw [sg.projZero_of_mem_zero hz]
          set f := sg.degZeroEquiv ⟨z, hz⟩
          have hval : z = Finsupp.liftGroupLikeCoalgHom sg.color f := by
            have := LinearMap.congr_fun sg.subtype_comp_degZeroEquiv_symm f
            simpa [f] using this
          rw [hval]
          have hlift : Coalgebra.comul (R := R) (Finsupp.liftGroupLikeCoalgHom sg.color f) =
              TensorProduct.map (Finsupp.liftGroupLikeCoalgHom sg.color).toLinearMap
                (Finsupp.liftGroupLikeCoalgHom sg.color).toLinearMap (Coalgebra.comul f) :=
            (LinearMap.congr_fun (Finsupp.liftGroupLikeCoalgHom sg.color).map_comp_comul f).symm
          rw [hlift, ← LinearMap.comp_apply, ← TensorProduct.map_comp]
          have hleft : (sg.degZeroEquiv.toLinearMap ∘ₗ sg.projZero) ∘ₗ
              (Finsupp.liftGroupLikeCoalgHom sg.color).toLinearMap = LinearMap.id := by
            apply Finsupp.lhom_ext'; intro x; apply LinearMap.ext_ring
            change sg.degZeroEquiv (sg.projZero
                (Finsupp.liftGroupLikeCoalgHom sg.color (Finsupp.single x 1))) = Finsupp.single x 1
            rw [Finsupp.liftGroupLikeCoalgHom_single, one_smul,
              sg.projZero_of_mem_zero (sg.color_mem_zero x), sg.degZeroEquiv_color x]
          rw [hleft, TensorProduct.map_id, LinearMap.id_apply]
      | succ k =>
          rw [sg.projZero_of_mem_pos (Nat.succ_pos k) hz, map_zero, map_zero]
          have hmem := sg.comul_mem hz
          refine Submodule.iSup_induction (motive := fun t ↦
              TensorProduct.map (sg.degZeroEquiv.toLinearMap ∘ₗ sg.projZero)
                (sg.degZeroEquiv.toLinearMap ∘ₗ sg.projZero) t = 0)
            _ hmem ?_ (by simp) (fun a b ha hb ↦ by simp [ha, hb])
          intro ij t ht
          refine Submodule.iSup_induction (motive := fun t ↦
              TensorProduct.map (sg.degZeroEquiv.toLinearMap ∘ₗ sg.projZero)
                (sg.degZeroEquiv.toLinearMap ∘ₗ sg.projZero) t = 0)
            _ ht ?_ (by simp) (fun a b ha hb ↦ by simp [ha, hb])
          intro hijMem t' ht'
          obtain ⟨u, rfl⟩ := ht'
          have hsum : ij.1 + ij.2 = k + 1 := Finset.mem_antidiagonal.mp hijMem
          induction u using TensorProduct.inductionOn with
          | add u₁ u₂ hu₁ hu₂ => simp [map_add, hu₁, hu₂]
          | tmul a b =>
              simp only [TensorProduct.map_tmul, LinearMap.comp_apply, Submodule.coe_subtype,
                LinearEquiv.coe_toLinearMap]
              by_cases h1 : 0 < ij.1
              · rw [sg.projZero_of_mem_pos h1 a.2, map_zero, TensorProduct.zero_tmul]
              · have h2 : 0 < ij.2 := by omega
                rw [sg.projZero_of_mem_pos h2 b.2, map_zero, TensorProduct.tmul_zero]
    ext c
    have hmem : c ∈ ⨆ n, sg.grade n := by
      rw [DirectSum.IsInternal.submodule_iSup_eq_top sg.isInternal]; trivial
    exact Submodule.iSup_induction (motive := fun y ↦
        TensorProduct.map (sg.degZeroEquiv.toLinearMap ∘ₗ sg.projZero)
          (sg.degZeroEquiv.toLinearMap ∘ₗ sg.projZero) (Coalgebra.comul y) =
        Coalgebra.comul (sg.degZeroEquiv (sg.projZero y)))
      sg.grade hmem (fun n z hz ↦ hcomp n z hz) (by simp) (fun x y hx hy ↦ by simp [hx, hy])

/-- **Proposition `\label{10}`** (`main.tex` L514–L519): every space-like graded coalgebra is
simply colored, with `iterReducedComul n x = 0` for `x ∈ grade i` whenever `n ≥ i` (`i > 0`). -/
noncomputable def toSimplyColored : SimplyColoredCoalgebra R C X where
  color := sg.color
  δ := sg.δ
  δ_color x := by
    change sg.degZeroEquiv (sg.projZero (sg.color x : C)) = Finsupp.single x 1
    rw [sg.projZero_of_mem_zero (sg.color_mem_zero x), sg.degZeroEquiv_color x]
  conilpotent := by
    let r : CoalgebraRetraction R C (X →₀ R) :=
      { ι := Finsupp.liftGroupLikeCoalgHom sg.color
        δ := sg.δ
        retract := by
          apply Finsupp.coalgHom_ext_single; intro x
          simp only [CoalgHom.comp_apply, Finsupp.liftGroupLikeCoalgHom_single, one_smul]
          change sg.degZeroEquiv (sg.projZero (sg.color x : C)) = Finsupp.single x 1
          rw [sg.projZero_of_mem_zero (sg.color_mem_zero x), sg.degZeroEquiv_color x] }
    have hkill : ∀ (k : ℕ) {z : C}, z ∈ sg.grade k →
        iterTensorMap r.coidealProj k (iterComul R k z) = 0 := by
      intro k
      induction k using Nat.strongRecOn with
      | ind k ih =>
          intro z hz
          cases k with
          | zero =>
              have hval : z = r.ι (sg.degZeroEquiv ⟨z, hz⟩) := by
                have := LinearMap.congr_fun sg.subtype_comp_degZeroEquiv_symm
                  (sg.degZeroEquiv ⟨z, hz⟩)
                simpa [r] using this
              rw [hval, iterTensorMap_zero, iterComul_zero, LinearMap.id_apply, r.coidealProj_ι]
          | succ m =>
              rw [iterComul_succ, LinearMap.comp_apply]
              have hmem := sg.comul_mem hz
              refine Submodule.iSup_induction (motive := fun u ↦
                  iterTensorMap r.coidealProj (m + 1)
                    ((iterComul R (C := C) m).lTensor C u) = 0)
                _ hmem ?_ (by simp)
                (fun a b ha hb ↦ by rw [map_add, map_add, ha, hb, add_zero])
              intro ij u hu
              refine Submodule.iSup_induction (motive := fun u ↦
                  iterTensorMap r.coidealProj (m + 1)
                    ((iterComul R (C := C) m).lTensor C u) = 0)
                _ hu ?_ (by simp)
                (fun a b ha hb ↦ by rw [map_add, map_add, ha, hb, add_zero])
              intro hijMem u' hu'
              obtain ⟨v, rfl⟩ := hu'
              have hsum : ij.1 + ij.2 = m + 1 := Finset.mem_antidiagonal.mp hijMem
              induction v using TensorProduct.inductionOn with
              | add v₁ v₂ hv₁ hv₂ => rw [map_add, map_add, map_add, hv₁, hv₂, add_zero]
              | tmul a b =>
                  rw [TensorProduct.map_tmul, LinearMap.lTensor_tmul, iterTensorMap_succ,
                    TensorProduct.map_tmul, Submodule.coe_subtype, Submodule.coe_subtype]
                  by_cases h1 : ij.1 = 0
                  · have ha0 : (a : C) ∈ sg.grade 0 := h1 ▸ a.2
                    have haKill := ih 0 (Nat.succ_pos m) ha0
                    rw [iterTensorMap_zero, iterComul_zero, LinearMap.id_apply] at haKill
                    rw [haKill, TensorProduct.zero_tmul]
                  · have hbLt : ij.2 < m + 1 := by omega
                    have hbLe : ij.2 ≤ m := by omega
                    have hbKill := ih ij.2 hbLt b.2
                    rw [r.iterTensorMap_coidealProj_iterComul_eq_zero_of_le hbLe hbKill,
                      TensorProduct.tmul_zero]
    change r.IsConilpotent
    rw [r.isConilpotent_iff_forall_iterComul]
    intro c
    have hmem : c ∈ ⨆ n, sg.grade n := by
      rw [DirectSum.IsInternal.submodule_iSup_eq_top sg.isInternal]; trivial
    refine Submodule.iSup_induction
      (motive := fun y ↦ ∃ n : ℕ, iterTensorMap r.coidealProj n (iterComul R n y) = 0)
      sg.grade hmem (fun k z hz ↦ ⟨k, hkill k hz⟩) ⟨0, by simp⟩ ?_
    rintro x y ⟨n₁, hn₁⟩ ⟨n₂, hn₂⟩
    refine ⟨max n₁ n₂, ?_⟩
    rw [map_add, map_add,
      r.iterTensorMap_coidealProj_iterComul_eq_zero_of_le (le_max_left n₁ n₂) hn₁,
      r.iterTensorMap_coidealProj_iterComul_eq_zero_of_le (le_max_right n₁ n₂) hn₂, add_zero]

end SpaceLikeGradedCoalgebra

/-- **Example (L523)**: every connected nonnegatively graded coalgebra (`grade 0 ≃ R` spanned by
a single set-like element `g`) is simply colored (`G = Unit`). -/
noncomputable def connectedGradedSimplyColored {R : Type u} {C : Type v} [CommRing R]
    [AddCommGroup C] [Module R C] [Coalgebra R C]
    (grade : ℕ → Submodule R C) (hInt : DirectSum.IsInternal grade)
    (hComul : ∀ {n : ℕ} {z : C}, z ∈ grade n →
      Coalgebra.comul (R := R) z ∈
        ⨆ ij ∈ Finset.antidiagonal n,
          LinearMap.range (TensorProduct.map (grade ij.1).subtype (grade ij.2).subtype))
    (hCounit : ∀ {n : ℕ}, 0 < n → ∀ {z : C}, z ∈ grade n → Coalgebra.counit (R := R) z = 0)
    (g : GroupLike R C) (hg : (g : C) ∈ grade 0)
    (e₀ : grade 0 ≃ₗ[R] R) (he₀ : e₀ ⟨(g : C), hg⟩ = 1) :
    SimplyColoredCoalgebra R C Unit :=
  ({ grade := grade
     isInternal := hInt
     comul_mem := hComul
     counit_eq_zero_of_pos := hCounit
     color := fun _ ↦ g
     color_mem_zero := fun _ ↦ hg
     degZeroEquiv := e₀.trans (Finsupp.uniqueLinearEquiv R R ()).symm
     degZeroEquiv_color := fun u ↦ by
       cases u
       change (Finsupp.uniqueLinearEquiv R R ()).symm (e₀ ⟨(g : C), hg⟩) = Finsupp.single () 1
       rw [he₀]; ext; simp [Finsupp.uniqueLinearEquiv_symm_apply_apply] } :
    SpaceLikeGradedCoalgebra R C Unit).toSimplyColored

/-- **Example (L525)**: the path coalgebra `Quiver.PathCoalgebra R V` of any quiver `V` is simply
colored with color set `V` (reusing `PaperLib.Combinatorics.Quiver.Coalgebra.Grading`). -/
noncomputable def pathCoalgebraSimplyColored (R : Type u) (V : Type v) [CommRing R] [Quiver.{w} V] :
    SimplyColoredCoalgebra R (Quiver.PathCoalgebra R V) V :=
  let hreprSum : ∀ z : Quiver.PathCoalgebra R V,
      z = ((Quiver.PathCoalgebra.basis R V).repr z).sum
        fun p r ↦ Quiver.PathCoalgebra.single p r := fun z ↦ by
    have h1 := ((Quiver.PathCoalgebra.basis R V).linearCombination_repr z).symm
    rw [Finsupp.linearCombination_apply] at h1
    simpa [Finsupp.sum, Quiver.PathCoalgebra.basis_apply,
      Quiver.PathCoalgebra.single_eq_smul_ofPath] using h1
  let degZero : Quiver.PathCoalgebra.grade R V 0 ≃ₗ[R] (V →₀ R) :=
    { toFun := fun z ↦
        ((Quiver.PathCoalgebra.basis R V).repr z.1).mapDomain fun p ↦ p.1
      map_add' := fun x y ↦ by simp [Finsupp.mapDomain_add]
      map_smul' := fun r x ↦ by simp [Finsupp.mapDomain_smul]
      invFun := fun f ↦
        ⟨f.sum fun v r ↦ Quiver.PathCoalgebra.single ⟨v, v, Quiver.Path.nil⟩ r,
          Submodule.sum_mem _ fun v _ ↦ by
            dsimp only; rw [Quiver.PathCoalgebra.single_eq_smul_ofPath]
            exact Submodule.smul_mem _ _ (Quiver.PathCoalgebra.ofVertex_mem_grade_zero (R := R) v)⟩
      left_inv := fun ⟨z, hz⟩ ↦ by
        apply Subtype.ext
        set f := (Quiver.PathCoalgebra.basis R V).repr z
        have hlen : ∀ p ∈ f.support, p.2.2.length = 0 :=
          (Quiver.PathCoalgebra.mem_grade_iff (R := R) (V := V)).mp hz
        change (f.mapDomain fun p ↦ p.1).sum
            (fun v r ↦ Quiver.PathCoalgebra.single ⟨v, v, Quiver.Path.nil⟩ r) = z
        rw [Finsupp.sum_mapDomain_index (fun _ ↦ Quiver.PathCoalgebra.single_zero _)
          (fun _ _ _ ↦ Quiver.PathCoalgebra.single_add _ _ _), hreprSum z]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        rcases p with ⟨a, b, q⟩
        have hq0 : q.length = 0 := hlen ⟨a, b, q⟩ hp
        cases q with
        | nil => rfl
        | cons _ _ => simp at hq0
      right_inv := fun f ↦ by
        induction f using Finsupp.induction_linear with
        | zero => simp
        | add f₁ f₂ hf₁ hf₂ =>
            have hadd : (f₁ + f₂).sum (fun v r ↦ Quiver.PathCoalgebra.single
                  ⟨v, v, Quiver.Path.nil⟩ r) =
                f₁.sum (fun v r ↦ Quiver.PathCoalgebra.single ⟨v, v, Quiver.Path.nil⟩ r) +
                f₂.sum (fun v r ↦ Quiver.PathCoalgebra.single ⟨v, v, Quiver.Path.nil⟩ r) :=
              Finsupp.sum_add_index' (fun _ ↦ Quiver.PathCoalgebra.single_zero _)
                (fun _ _ _ ↦ Quiver.PathCoalgebra.single_add _ _ _)
            simp only [hadd, map_add, Finsupp.mapDomain_add, hf₁, hf₂]
        | single v r =>
            simp [Quiver.PathCoalgebra.basis_repr_single] }
  ({ grade := Quiver.PathCoalgebra.grade R V
     isInternal := Quiver.PathCoalgebra.isInternal_grade R V
     comul_mem := fun {n} {z} hz ↦ by
       have hmem := Quiver.PathCoalgebra.comul_mem_grade (R := R) (V := V) hz
       have hle : ∀ s : Finset (ℕ × ℕ),
           (∑ ij ∈ s, LinearMap.range (TensorProduct.mapIncl
             (Quiver.PathCoalgebra.grade R V ij.1) (Quiver.PathCoalgebra.grade R V ij.2))) ≤
           ⨆ ij ∈ s, LinearMap.range (TensorProduct.map
             (Quiver.PathCoalgebra.grade R V ij.1).subtype
             (Quiver.PathCoalgebra.grade R V ij.2).subtype) := fun s ↦ by
         induction s using Finset.cons_induction with
         | empty => simp
         | cons a s _ ih =>
             rw [Finset.sum_cons, Submodule.add_eq_sup]
             refine sup_le ?_ (ih.trans (biSup_mono fun _ hx ↦ Finset.mem_cons_of_mem hx))
             exact le_biSup (fun ij : ℕ × ℕ ↦ LinearMap.range (TensorProduct.map
               (Quiver.PathCoalgebra.grade R V ij.1).subtype
               (Quiver.PathCoalgebra.grade R V ij.2).subtype)) (Finset.mem_cons_self a s)
       exact hle (Finset.antidiagonal n) hmem
     counit_eq_zero_of_pos := fun {n} hn {z} hz ↦ by
       have hlen := (Quiver.PathCoalgebra.mem_grade_iff (R := R) (V := V)).mp hz
       rw [hreprSum z, map_finsuppSum]
       refine Finset.sum_eq_zero fun p hp ↦ ?_
       dsimp only; rw [Quiver.PathCoalgebra.counit_single]
       split_ifs with h0
       · have := hlen p hp; omega
       · rfl
     color := fun v ↦ ⟨Quiver.PathCoalgebra.ofVertex R v,
       Quiver.PathCoalgebra.isGroupLikeElem_ofVertex (R := R) v⟩
     color_mem_zero := fun v ↦ Quiver.PathCoalgebra.ofVertex_mem_grade_zero (R := R) v
     degZeroEquiv := degZero
     degZeroEquiv_color := fun v ↦ by
       change ((Quiver.PathCoalgebra.basis R V).repr (Quiver.PathCoalgebra.ofVertex R v)).mapDomain
           (fun p ↦ p.1) = Finsupp.single v 1
       rw [Quiver.PathCoalgebra.basis_repr_ofVertex, Finsupp.mapDomain_single] } :
    SpaceLikeGradedCoalgebra R (Quiver.PathCoalgebra R V) V).toSimplyColored

/-- **Example (L529)**: the direct sum (component coalgebra) `⨁ i : ι, C i` of a family of
simply colored coalgebras `(C i, G i, δ i)` is simply colored with color type `Σ i : ι, G i`.
In particular, a component coalgebra of connected coalgebras (`G i = Unit`) is simply colored. -/
noncomputable def directSumSimplyColored {R : Type u} {ι : Type w} [CommRing R] [DecidableEq ι]
    {C : ι → Type v} [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)] [∀ i, Coalgebra R (C i)]
    {G : ι → Type z} (sc : ∀ i, SimplyColoredCoalgebra R (C i) (G i)) :
    let _ := Coalgebra.instCoalgebraDirectSum (R := R) (ι := ι) (C := C)
    SimplyColoredCoalgebra R (⨁ i, C i) (Σ i : ι, G i) := by
  let _ := Coalgebra.instCoalgebraDirectSum (R := R) (ι := ι) (C := C)
  let δSum : (⨁ i, C i) →ₗc[R] ((Σ i : ι, G i) →₀ R) :=
    Coalgebra.coproductDesc fun i ↦
      (Finsupp.mapDomainCoalgHom R (Sigma.mk i : G i → Σ j, G j)).comp (sc i).δ
  refine
    { color := fun p ↦
        ⟨Coalgebra.coproductIncl (R := R) p.1 ((sc p.1).color p.2 : C p.1),
          ((sc p.1).color p.2).2.map (Coalgebra.coproductIncl (R := R) p.1)⟩
      δ := δSum
      δ_color := fun ⟨i, g⟩ ↦ by
        simp only [δSum, Coalgebra.coproductDesc_coproductIncl_apply, CoalgHom.comp_apply,
          (sc i).δ_color, Finsupp.mapDomainCoalgHom_single]
      conilpotent := ?_ }
  let r : CoalgebraRetraction R (⨁ i, C i) ((Σ i : ι, G i) →₀ R) :=
    { ι := Finsupp.liftGroupLikeCoalgHom fun p : Σ i, G i ↦
        ⟨Coalgebra.coproductIncl (R := R) p.1 ((sc p.1).color p.2 : C p.1),
          ((sc p.1).color p.2).2.map (Coalgebra.coproductIncl (R := R) p.1)⟩
      δ := δSum
      retract := by
        apply Finsupp.coalgHom_ext_single; intro ⟨i, g⟩
        simp [δSum, CoalgHom.comp_apply, Finsupp.liftGroupLikeCoalgHom_single, (sc i).δ_color] }
  change r.IsConilpotent; rw [r.isConilpotent_iff_forall_iterComul]; intro z
  induction z using DirectSum.induction_on with
  | zero => exact ⟨0, by simp⟩
  | add x y hx hy =>
      obtain ⟨n₁, hn₁⟩ := hx; obtain ⟨n₂, hn₂⟩ := hy; refine ⟨max n₁ n₂, ?_⟩
      rw [map_add, map_add,
        r.iterTensorMap_coidealProj_iterComul_eq_zero_of_le (le_max_left n₁ n₂) hn₁,
        r.iterTensorMap_coidealProj_iterComul_eq_zero_of_le (le_max_right n₁ n₂) hn₂, add_zero]
  | of i c =>
      obtain ⟨n, hn⟩ :=
        (sc i).toRetraction.isConilpotent_iff_forall_iterComul.mp (sc i).conilpotent c
      refine ⟨n, ?_⟩
      have hIncl : DirectSum.of C i c = Coalgebra.coproductIncl (R := R) i c := by
        rw [Coalgebra.coproductIncl_apply]; rfl
      rw [hIncl, iterComul_map_coalgHom (Coalgebra.coproductIncl (R := R) i) n c,
        ← LinearMap.comp_apply, ← iterTensorMap_comp]
      have hι : ∀ y : C i, r.ι (r.δ (Coalgebra.coproductIncl (R := R) i y)) =
          Coalgebra.coproductIncl (R := R) i ((sc i).toRetraction.idem y) := by
        intro y
        have hδy : r.δ (Coalgebra.coproductIncl (R := R) i y) =
            Finsupp.mapDomain (Sigma.mk i) ((sc i).δ y) := by
          simp [r, δSum, Finsupp.mapDomainCoalgHom_apply]
        rw [hδy, CoalgebraRetraction.idem_apply]
        change Finsupp.liftGroupLikeCoalgHom _ (Finsupp.mapDomain (Sigma.mk i) ((sc i).δ y)) =
          Coalgebra.coproductIncl (R := R) i
            (Finsupp.liftGroupLikeCoalgHom (sc i).color ((sc i).δ y))
        induction (sc i).δ y using Finsupp.induction_linear with
        | zero => simp
        | add a b ha hb => rw [Finsupp.mapDomain_add, map_add, map_add, map_add, ha, hb]
        | single g a =>
            simp [Finsupp.mapDomain_single, Finsupp.liftGroupLikeCoalgHom_single, map_smul]
      have hproj : r.coidealProj ∘ₗ (Coalgebra.coproductIncl (R := R) i).toLinearMap =
          (r.coidealProj ∘ₗ (Coalgebra.coproductIncl (R := R) i).toLinearMap ∘ₗ
            (sc i).toRetraction.coideal.subtype) ∘ₗ (sc i).toRetraction.coidealProj := by
        apply LinearMap.ext; intro x; apply Subtype.ext
        simp only [LinearMap.comp_apply, CoalgebraRetraction.coe_coidealProj_apply,
          Submodule.coe_subtype, CoalgHom.toLinearMap_eq_ofClass, CoalgHom.coe_linearMapOfClass,
          map_sub, Submodule.coe_sub]
        have hι2 : r.ι (r.δ (Coalgebra.coproductIncl (R := R) i
            ((sc i).toRetraction.ι ((sc i).toRetraction.δ x)))) =
            Coalgebra.coproductIncl (R := R) i ((sc i).toRetraction.idem x) := by
          have h := hι ((sc i).toRetraction.idem x)
          rw [CoalgebraRetraction.idem_idem] at h
          rwa [← CoalgebraRetraction.idem_apply (r := (sc i).toRetraction)]
        rw [hι x, hι2, CoalgebraRetraction.idem_apply, sub_self, sub_zero]
      rw [hproj, iterTensorMap_comp, LinearMap.comp_apply, hn, map_zero]

/-- **Example (L529)**: a component coalgebra (direct sum of connected nonnegatively graded
coalgebras) is simply colored. -/
noncomputable def directSumConnectedGradedSimplyColored {R : Type u} {ι : Type w}
    [CommRing R] [DecidableEq ι]
    {C : ι → Type v} [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)] [∀ i, Coalgebra R (C i)]
    (grade : ∀ i, ℕ → Submodule R (C i)) (hInt : ∀ i, DirectSum.IsInternal (grade i))
    (hComul : ∀ i {n : ℕ} {z : C i}, z ∈ grade i n →
      Coalgebra.comul (R := R) z ∈
        ⨆ ij ∈ Finset.antidiagonal n,
          LinearMap.range (TensorProduct.map (grade i ij.1).subtype (grade i ij.2).subtype))
    (hCounit : ∀ i {n : ℕ}, 0 < n → ∀ {z : C i}, z ∈ grade i n → Coalgebra.counit (R := R) z = 0)
    (g : ∀ i, GroupLike R (C i)) (hg : ∀ i, (g i : C i) ∈ grade i 0)
    (e₀ : ∀ i, grade i 0 ≃ₗ[R] R) (he₀ : ∀ i, e₀ i ⟨(g i : C i), hg i⟩ = 1) :
    let _ := Coalgebra.instCoalgebraDirectSum (R := R) (ι := ι) (C := C)
    SimplyColoredCoalgebra R (⨁ i, C i) (Σ _ : ι, Unit) :=
  directSumSimplyColored fun i ↦
    connectedGradedSimplyColored (grade i) (hInt i) (hComul i) (hCounit i)
      (g i) (hg i) (e₀ i) (he₀ i)

/-! ### 4. Torsion simply colored coalgebra over `ℤ` (Example L534–L536) -/

/-- Carrier `ℤ × ℤ × ZMod 4` for the torsion example (`main.tex` L534–L536). -/
abbrev TorsionIntCarrier : Type := ℤ × ℤ × ZMod 4

/-- Comultiplication on `ℤ × ℤ × ZMod 4` making `g = (1, 0, 0)` and `h = (0, 1, 0)` set-like
and `x = (0, 0, 1)` a `g`-primitive element:
`Δ(a, b, c) = (a, 0, 0) ⊗ g + (0, b, 0) ⊗ h + g ⊗ (0, 0, c) + (0, 0, c) ⊗ g`. -/
noncomputable def torsionIntComul :
    TorsionIntCarrier →ₗ[ℤ] TorsionIntCarrier ⊗[ℤ] TorsionIntCarrier where
  toFun v :=
    ((v.1, 0, (0 : ZMod 4)) : TorsionIntCarrier) ⊗ₜ[ℤ] (1, 0, 0) +
      ((0, v.2.1, (0 : ZMod 4)) : TorsionIntCarrier) ⊗ₜ[ℤ] (0, 1, 0) +
      (((1, 0, 0) : TorsionIntCarrier) ⊗ₜ[ℤ] (0, 0, v.2.2) +
        ((0, 0, v.2.2) : TorsionIntCarrier) ⊗ₜ[ℤ] (1, 0, 0))
  map_add' u v := by
    have h1 : ((u.1 + v.1, 0, (0 : ZMod 4)) : TorsionIntCarrier) = (u.1, 0, 0) + (v.1, 0, 0) := by
      ext <;> simp
    have h2 : ((0, u.2.1 + v.2.1, (0 : ZMod 4)) : TorsionIntCarrier) =
        (0, u.2.1, 0) + (0, v.2.1, 0) := by ext <;> simp
    have h3 : ((0, 0, u.2.2 + v.2.2) : TorsionIntCarrier) = (0, 0, u.2.2) + (0, 0, v.2.2) := by
      ext <;> simp
    simp only [Prod.fst_add, Prod.snd_add, h1, h2, h3, TensorProduct.add_tmul,
      TensorProduct.tmul_add]; abel
  map_smul' r v := by
    have h1 : ((r * v.1, 0, (0 : ZMod 4)) : TorsionIntCarrier) =
        r • ((v.1, 0, 0) : TorsionIntCarrier) := by ext <;> simp
    have h2 : ((0, r * v.2.1, (0 : ZMod 4)) : TorsionIntCarrier) =
        r • ((0, v.2.1, 0) : TorsionIntCarrier) := by ext <;> simp
    have h3 : ((0, 0, r • v.2.2) : TorsionIntCarrier) =
        r • ((0, 0, v.2.2) : TorsionIntCarrier) := by ext <;> simp
    simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_eq_mul, h1, h2, h3,
      TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_add]

/-- Counit on `ℤ × ℤ × ZMod 4`: `ε(a, b, c) = a + b`. -/
def torsionIntCounit : TorsionIntCarrier →ₗ[ℤ] ℤ where
  toFun v := v.1 + v.2.1
  map_add' _ _ := by simp; ring
  map_smul' _ _ := by simp; ring

/-- **Example (L534–L536)**: `ℤ`-coalgebra structure on `ℤ × ℤ × ZMod 4`. -/
@[instance_reducible] noncomputable def torsionIntCoalg : Coalgebra ℤ TorsionIntCarrier where
  comul := torsionIntComul
  counit := torsionIntCounit
  coassoc := by
    apply LinearMap.ext; intro ⟨a, b, c⟩
    have hcom : ∀ x y z, torsionIntComul (x, y, z) =
        ((x, 0, (0 : ZMod 4)) : TorsionIntCarrier) ⊗ₜ[ℤ] (1, 0, 0) +
          ((0, y, (0 : ZMod 4)) : TorsionIntCarrier) ⊗ₜ[ℤ] (0, 1, 0) +
          (((1, 0, 0) : TorsionIntCarrier) ⊗ₜ[ℤ] (0, 0, z) +
            ((0, 0, z) : TorsionIntCarrier) ⊗ₜ[ℤ] (1, 0, 0)) := fun _ _ _ ↦ rfl
    have h00 : ((0, 0, (0 : ZMod 4)) : TorsionIntCarrier) = 0 := rfl
    change TensorProduct.assoc ℤ TorsionIntCarrier TorsionIntCarrier TorsionIntCarrier
        (torsionIntComul.rTensor TorsionIntCarrier (torsionIntComul (a, b, c))) =
      torsionIntComul.lTensor TorsionIntCarrier (torsionIntComul (a, b, c))
    rw [hcom a b c]
    simp only [map_add, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, hcom, h00,
      TensorProduct.tmul_zero, TensorProduct.zero_tmul, add_zero, zero_add,
      TensorProduct.add_tmul, TensorProduct.tmul_add]; abel
  rTensor_counit_comp_comul := by
    apply LinearMap.ext; intro ⟨a, b, c⟩
    have hcom : torsionIntComul (a, b, c) =
        ((a, 0, (0 : ZMod 4)) : TorsionIntCarrier) ⊗ₜ[ℤ] (1, 0, 0) +
          ((0, b, (0 : ZMod 4)) : TorsionIntCarrier) ⊗ₜ[ℤ] (0, 1, 0) +
          (((1, 0, 0) : TorsionIntCarrier) ⊗ₜ[ℤ] (0, 0, c) +
            ((0, 0, c) : TorsionIntCarrier) ⊗ₜ[ℤ] (1, 0, 0)) := rfl
    have hv : ((a, b, c) : TorsionIntCarrier) =
        a • ((1, 0, 0) : TorsionIntCarrier) + b • (0, 1, 0) + (0, 0, c) := by ext <;> simp
    have h1a : (a : ℤ) ⊗ₜ[ℤ] ((1, 0, 0) : TorsionIntCarrier) =
        (1 : ℤ) ⊗ₜ[ℤ] (a • ((1, 0, 0) : TorsionIntCarrier)) := by
      simpa using (TensorProduct.smul_tmul a (1 : ℤ) ((1, 0, 0) : TorsionIntCarrier))
    have h1b : (b : ℤ) ⊗ₜ[ℤ] ((0, 1, 0) : TorsionIntCarrier) =
        (1 : ℤ) ⊗ₜ[ℤ] (b • ((0, 1, 0) : TorsionIntCarrier)) := by
      simpa using (TensorProduct.smul_tmul b (1 : ℤ) ((0, 1, 0) : TorsionIntCarrier))
    change torsionIntCounit.rTensor TorsionIntCarrier (torsionIntComul (a, b, c)) =
      (1 : ℤ) ⊗ₜ[ℤ] ((a, b, c) : TorsionIntCarrier)
    rw [hcom]
    simp only [map_add, LinearMap.rTensor_tmul, torsionIntCounit, LinearMap.coe_mk,
      AddHom.coe_mk, add_zero, zero_add, TensorProduct.zero_tmul]
    rw [h1a, h1b, hv, TensorProduct.tmul_add, TensorProduct.tmul_add]
  lTensor_counit_comp_comul := by
    apply LinearMap.ext; intro ⟨a, b, c⟩
    have hcom : torsionIntComul (a, b, c) =
        ((a, 0, (0 : ZMod 4)) : TorsionIntCarrier) ⊗ₜ[ℤ] (1, 0, 0) +
          ((0, b, (0 : ZMod 4)) : TorsionIntCarrier) ⊗ₜ[ℤ] (0, 1, 0) +
          (((1, 0, 0) : TorsionIntCarrier) ⊗ₜ[ℤ] (0, 0, c) +
            ((0, 0, c) : TorsionIntCarrier) ⊗ₜ[ℤ] (1, 0, 0)) := rfl
    have hv : ((a, b, c) : TorsionIntCarrier) =
        ((a, 0, 0) : TorsionIntCarrier) + (0, b, 0) + (0, 0, c) := by ext <;> simp
    change torsionIntCounit.lTensor TorsionIntCarrier (torsionIntComul (a, b, c)) =
      ((a, b, c) : TorsionIntCarrier) ⊗ₜ[ℤ] (1 : ℤ)
    rw [hcom]
    simp only [map_add, LinearMap.lTensor_tmul, torsionIntCounit, LinearMap.coe_mk,
      AddHom.coe_mk, add_zero, zero_add, TensorProduct.tmul_zero]
    rw [hv, TensorProduct.add_tmul, TensorProduct.add_tmul]

/-- **Example (L534–L536)**: `torsionIntCoalg` is a simply colored coalgebra over `ℤ` with
colors `g = (1, 0, 0)`, `h = (0, 1, 0)` and coideal `{0} × {0} × ZMod 4`. -/
noncomputable def torsionIntSimplyColored :
    let _ := torsionIntCoalg
    SimplyColoredCoalgebra ℤ TorsionIntCarrier (Fin 2) := by
  let _ := torsionIntCoalg
  have h00 : ((0, 0, (0 : ZMod 4)) : TorsionIntCarrier) = 0 := rfl
  have hg : IsGroupLikeElem ℤ ((1, 0, 0) : TorsionIntCarrier) :=
    { counit_eq_one := by change (1 : ℤ) + 0 = 1; ring
      comul_eq_tmul_self := by
        change torsionIntComul (1, 0, 0) = ((1, 0, 0) : TorsionIntCarrier) ⊗ₜ[ℤ] (1, 0, 0)
        simp [torsionIntComul, h00] }
  have hh : IsGroupLikeElem ℤ ((0, 1, 0) : TorsionIntCarrier) :=
    { counit_eq_one := by change (0 : ℤ) + 1 = 1; ring
      comul_eq_tmul_self := by
        change torsionIntComul (0, 1, 0) = ((0, 1, 0) : TorsionIntCarrier) ⊗ₜ[ℤ] (0, 1, 0)
        simp [torsionIntComul, h00] }
  let δLin : TorsionIntCarrier →ₗ[ℤ] (Fin 2 →₀ ℤ) :=
    { toFun := fun v ↦ Finsupp.single 0 v.1 + Finsupp.single 1 v.2.1
      map_add' := fun u v ↦ by simp [Finsupp.single_add]; abel
      map_smul' := fun r v ↦ by simp [Finsupp.smul_single] }
  let δMap : TorsionIntCarrier →ₗc[ℤ] (Fin 2 →₀ ℤ) :=
    { toLinearMap := δLin
      counit_comp := by
        apply LinearMap.ext; intro v
        change Coalgebra.counit (R := ℤ) (Finsupp.single (0 : Fin 2) v.1 + Finsupp.single 1 v.2.1) =
          v.1 + v.2.1
        simp [Finsupp.counit_single]
      map_comp_comul := by
        apply LinearMap.ext; intro v
        change TensorProduct.map δLin δLin (torsionIntComul v) = Coalgebra.comul (R := ℤ) (δLin v)
        have h1 : ∀ (i : Fin 2) (a : ℤ),
            Finsupp.single i a ⊗ₜ[ℤ] Finsupp.single i (1 : ℤ) =
              Finsupp.single i (1 : ℤ) ⊗ₜ[ℤ] Finsupp.single i a := fun i a ↦ by
          have ha : Finsupp.single i a = a • Finsupp.single i (1 : ℤ) := by
            simp [Finsupp.smul_single]
          rw [ha, TensorProduct.smul_tmul]
        simp [δLin, torsionIntComul, Finsupp.comul_single, CommSemiring.comul_apply, h1] }
  refine
    { color := fun i ↦ if i = 0 then ⟨(1, 0, 0), hg⟩ else ⟨(0, 1, 0), hh⟩
      δ := δMap
      δ_color := fun i ↦ by fin_cases i <;> simp [δMap, δLin]
      conilpotent := ?_ }
  let r : CoalgebraRetraction ℤ TorsionIntCarrier (Fin 2 →₀ ℤ) :=
    { ι := Finsupp.liftGroupLikeCoalgHom fun i : Fin 2 ↦
        if i = 0 then ⟨(1, 0, 0), hg⟩ else ⟨(0, 1, 0), hh⟩
      δ := δMap
      retract := by
        apply Finsupp.coalgHom_ext_single; intro i
        fin_cases i <;>
          simp [CoalgHom.comp_apply, Finsupp.liftGroupLikeCoalgHom_single, δMap, δLin] }
  change r.IsConilpotent; rw [CoalgebraRetraction.isConilpotent_def]; intro v hv
  have hv0 : v.1 = 0 ∧ v.2.1 = 0 := by
    have hv' : δMap v = 0 := r.mem_coideal_iff.mp hv
    exact ⟨by simpa [δMap, δLin] using congrArg (fun f : Fin 2 →₀ ℤ ↦ f 0) hv',
      by simpa [δMap, δLin] using congrArg (fun f : Fin 2 →₀ ℤ ↦ f 1) hv'⟩
  refine ⟨1, ?_⟩
  rw [CoalgebraRetraction.iterReducedComul_one, CoalgebraRetraction.reducedComul_apply]
  have hvEq : v = (0, 0, v.2.2) := by ext <;> simp [hv0.1, hv0.2]
  rw [hvEq]
  have hIdemG : r.idem (1, 0, 0) = (1, 0, 0) := by
    simp [r, δMap, δLin, Finsupp.liftGroupLikeCoalgHom_single]
  have hIdemX : r.idem (0, 0, v.2.2) = 0 := by
    simp [r, δMap, δLin]
  have hcomX : Coalgebra.comul (R := ℤ) ((0, 0, v.2.2) : TorsionIntCarrier) =
      ((1, 0, 0) : TorsionIntCarrier) ⊗ₜ[ℤ] (0, 0, v.2.2) +
        ((0, 0, v.2.2) : TorsionIntCarrier) ⊗ₜ[ℤ] (1, 0, 0) := by
    change torsionIntComul (0, 0, v.2.2) = _; simp [torsionIntComul, h00]
  rw [hcomX, map_add, map_add, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
    LinearMap.rTensor_tmul, LinearMap.rTensor_tmul]
  change _ - (_ ⊗ₜ[ℤ] r.idem (0, 0, v.2.2) + _ ⊗ₜ[ℤ] r.idem (1, 0, 0)) -
    (r.idem (1, 0, 0) ⊗ₜ[ℤ] _ + r.idem (0, 0, v.2.2) ⊗ₜ[ℤ] _) = 0
  rw [hIdemG, hIdemX, TensorProduct.tmul_zero, TensorProduct.zero_tmul]; abel

/-! ### 5. Theorem `\label{2}` (Modified Takeuchi's Lemma, `main.tex` L545–L556) -/

/-- **Theorem `\label{2}` (Modified Takeuchi's Lemma)** (`main.tex` L545–L556):
Let `F₀` and `C` be `R`-coalgebras with a split coalgebra inclusion `ι : F₀ →ₗc[R] C` and linear
splitting `p : C →ₗ[R] F₀` (`p ∘ ι = id`, so `C = F₀ ⊕ M` with projection `π = id - ι ∘ p` onto
`M = ker p`). Suppose that for every `c : C`, there exists `N : ℕ` such that
`(π^{\otimes (N+1)})(Δ^{(N)} c) = 0`. Then for any `R`-algebra `A` and any
`f : WithConv (C →ₗ[R] A)`, `f` is a unit in `WithConv (C →ₗ[R] A)` if and only if
`ι.convPrecomp f` (i.e. `f|_{F₀}`) is a unit in `WithConv (F₀ →ₗ[R] A)`. -/
theorem modifiedTakeuchi_isUnit_iff {R : Type u} {C : Type v} {F₀ : Type w} {A : Type z}
    [CommRing R] [AddCommGroup C] [Module R C] [Coalgebra R C]
    [AddCommGroup F₀] [Module R F₀] [Coalgebra R F₀]
    [Ring A] [Algebra R A]
    (ι : F₀ →ₗc[R] C) (p : C →ₗ[R] F₀) (hp : p ∘ₗ ι.toLinearMap = LinearMap.id)
    (hconil : ∀ c : C, ∃ N : ℕ,
      iterTensorMap (LinearMap.id - ι.toLinearMap ∘ₗ p) N (iterComul R N c) = 0)
    (f : WithConv (C →ₗ[R] A)) :
    IsUnit f ↔ IsUnit (ι.convPrecomp (A := A) f) := by
  constructor
  · intro hf; exact hf.map (ι.convPrecomp (A := A))
  · intro hf₀
    obtain ⟨u₀, hu₀⟩ := hf₀
    let π : C →ₗ[R] C := LinearMap.id - ι.toLinearMap ∘ₗ p
    have hpι : ∀ x : F₀, p (ι x) = x := LinearMap.congr_fun hp
    have hkill_pow : ∀ (u : WithConv (C →ₗ[R] A)),
        (∀ x : F₀, u.ofConv (ι x) = 0) →
        ∀ (c : C) (N : ℕ), iterTensorMap π N (iterComul R N c) = 0 →
          (u ^ (N + 1)).ofConv c = 0 := by
      intro u hu c N hN
      have huπ : u.ofConv ∘ₗ π = u.ofConv := by ext y; simp [π, hu (p y)]
      have hpow := convPow_succ_eq_iterMul u.ofConv N
      rw [toConv_ofConv] at hpow
      rw [hpow, ← huπ, iterTensorMap_comp, LinearMap.comp_apply, LinearMap.comp_apply,
        LinearMap.comp_apply, hN, map_zero, map_zero]
    let g₀ : WithConv (C →ₗ[R] A) := toConv ((u₀⁻¹ : (WithConv (F₀ →ₗ[R] A))ˣ).val.ofConv ∘ₗ p)
    have hg₀ι : ι.convPrecomp (A := A) g₀ = u₀.inv := by
      apply ofConv_injective; ext x; simp [g₀, CoalgHom.convPrecomp, hpι x]
    let vL : WithConv (C →ₗ[R] A) := 1 - g₀ * f
    let vR : WithConv (C →ₗ[R] A) := 1 - f * g₀
    have hvL_ι : ∀ x : F₀, vL.ofConv (ι x) = 0 := by
      intro x
      have h1 : ι.convPrecomp (A := A) vL = 0 := by
        rw [map_sub, map_one, map_mul, hg₀ι, ← hu₀, Units.inv_val, sub_self]
      simpa [CoalgHom.convPrecomp] using congrArg (fun k : WithConv (F₀ →ₗ[R] A) ↦ k.ofConv x) h1
    have hvR_ι : ∀ x : F₀, vR.ofConv (ι x) = 0 := by
      intro x
      have h1 : ι.convPrecomp (A := A) vR = 0 := by
        rw [map_sub, map_one, map_mul, hg₀ι, ← hu₀, Units.val_inv, sub_self]
      simpa [CoalgHom.convPrecomp] using congrArg (fun k : WithConv (F₀ →ₗ[R] A) ↦ k.ofConv x) h1
    have hNeumann : ∀ (v : WithConv (C →ₗ[R] A)), (∀ x : F₀, v.ofConv (ι x) = 0) →
        ∃ s : WithConv (C →ₗ[R] A), s * (1 - v) = 1 ∧ (1 - v) * s = 1 := by
      intro v hv
      have hv_zero : ∀ (c : C) {N m : ℕ},
          iterTensorMap π N (iterComul R N c) = 0 → N + 1 ≤ m → (v ^ m).ofConv c = 0 := by
        intro c N m hN hNm
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hNm
        have hN' := iterTensorMap_iterComul_eq_zero_of_le ι p hp (Nat.le_add_left N k) hN
        have hidx : k + (N + 1) = (k + N) + 1 := by omega
        rw [hidx]; exact hkill_pow v hv c (k + N) hN'
      let sFun : C → A := fun c ↦
        ∑ k ∈ Finset.range (Classical.choose (hconil c) + 1), (v ^ k).ofConv c
      have hsFun_eq : ∀ (c : C) (M : ℕ),
          iterTensorMap π M (iterComul R M c) = 0 →
          sFun c = ∑ k ∈ Finset.range (M + 1), (v ^ k).ofConv c := by
        intro c M hM
        let N := Classical.choose (hconil c)
        have hN : iterTensorMap π N (iterComul R N c) = 0 := Classical.choose_spec (hconil c)
        have hsum_eq : ∀ {a b : ℕ}, a ≤ b →
            iterTensorMap π a (iterComul R a c) = 0 →
            ∑ k ∈ Finset.range (a + 1), (v ^ k).ofConv c =
              ∑ k ∈ Finset.range (b + 1), (v ^ k).ofConv c := by
          intro a b hab ha
          refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hab)) fun k _ hk ↦ ?_
          rw [Finset.mem_range] at hk; exact hv_zero c ha (by omega)
        exact (hsum_eq (le_max_left N M) hN).trans (hsum_eq (le_max_right N M) hM).symm
      let sLin : C →ₗ[R] A :=
        { toFun := sFun
          map_add' := fun x y ↦ by
            obtain ⟨Nx, hNx⟩ := hconil x; obtain ⟨Ny, hNy⟩ := hconil y
            set M := max Nx Ny
            have hMx := iterTensorMap_iterComul_eq_zero_of_le ι p hp (le_max_left Nx Ny) hNx
            have hMy := iterTensorMap_iterComul_eq_zero_of_le ι p hp (le_max_right Nx Ny) hNy
            have hMxy : iterTensorMap π M (iterComul R M (x + y)) = 0 := by
              rw [map_add, map_add, hMx, hMy, add_zero]
            rw [hsFun_eq (x + y) M hMxy, hsFun_eq x M hMx, hsFun_eq y M hMy,
              ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun k _ ↦ map_add _ x y
          map_smul' := fun r x ↦ by
            obtain ⟨Nx, hNx⟩ := hconil x
            have hrx : iterTensorMap π Nx (iterComul R Nx (r • x)) = 0 := by
              rw [map_smul, map_smul, hNx, smul_zero]
            rw [hsFun_eq (r • x) Nx hrx, hsFun_eq x Nx hNx, RingHom.id_apply, Finset.smul_sum]
            exact Finset.sum_congr rfl fun k _ ↦ map_smul _ r x }
      have hsum_apply : ∀ (s : Finset ℕ) (x : C),
          (∑ k ∈ s, v ^ k).ofConv x = ∑ k ∈ s, (v ^ k).ofConv x := by
        intro s x; induction s using Finset.cons_induction with
        | empty => simp
        | cons a s _ ih =>
            rw [Finset.sum_cons, Finset.sum_cons, ofConv_add, LinearMap.add_apply, ih]
      refine ⟨toConv sLin, ?_, ?_⟩
      · apply ofConv_injective; ext c
        let rc := Coalgebra.Repr.arbitrary R c
        obtain ⟨Nc, hNc⟩ := hconil c
        classical
        let M := max Nc (rc.index.sup fun i ↦ Classical.choose (hconil (rc.left i)))
        have hMc : iterTensorMap π M (iterComul R M c) = 0 :=
          iterTensorMap_iterComul_eq_zero_of_le ι p hp (le_max_left _ _) hNc
        have hML : ∀ i ∈ rc.index, iterTensorMap π M (iterComul R M (rc.left i)) = 0 :=
          fun i hi ↦ iterTensorMap_iterComul_eq_zero_of_le ι p hp
            ((Finset.le_sup (f := fun j ↦ Classical.choose (hconil (rc.left j))) hi).trans
              (le_max_right _ _))
            (Classical.choose_spec (hconil (rc.left i)))
        have hLHS : (toConv sLin * (1 - v)).ofConv c =
            ((∑ k ∈ Finset.range (M + 1), v ^ k) * (1 - v)).ofConv c := by
          change (toConv sLin * (1 - v)) c = ((∑ k ∈ Finset.range (M + 1), v ^ k) * (1 - v)) c
          rw [rc.convMul_apply, rc.convMul_apply]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          congr 1; change sFun (rc.left i) = (∑ k ∈ Finset.range (M + 1), v ^ k).ofConv (rc.left i)
          rw [hsFun_eq (rc.left i) M (hML i hi), hsum_apply]
        have hgeom : (∑ k ∈ Finset.range (M + 1), v ^ k) * (1 - v) = 1 - v ^ (M + 1) := by
          have h1 : (∑ k ∈ Finset.range (M + 1), v ^ k) * (1 - v) =
              ∑ k ∈ Finset.range (M + 1), (v ^ k - v ^ (k + 1)) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_sub, mul_one, pow_succ]
          rw [h1, Finset.sum_range_sub' (fun k ↦ v ^ k) (M + 1), pow_zero]
        rw [hLHS, hgeom]
        change (1 : WithConv (C →ₗ[R] A)).ofConv c - (v ^ (M + 1)).ofConv c = _
        rw [hkill_pow v hv c M hMc, sub_zero]
      · apply ofConv_injective; ext c
        let rc := Coalgebra.Repr.arbitrary R c
        obtain ⟨Nc, hNc⟩ := hconil c
        classical
        let M := max Nc (rc.index.sup fun i ↦ Classical.choose (hconil (rc.right i)))
        have hMc : iterTensorMap π M (iterComul R M c) = 0 :=
          iterTensorMap_iterComul_eq_zero_of_le ι p hp (le_max_left _ _) hNc
        have hMR : ∀ i ∈ rc.index, iterTensorMap π M (iterComul R M (rc.right i)) = 0 :=
          fun i hi ↦ iterTensorMap_iterComul_eq_zero_of_le ι p hp
            ((Finset.le_sup (f := fun j ↦ Classical.choose (hconil (rc.right j))) hi).trans
              (le_max_right _ _))
            (Classical.choose_spec (hconil (rc.right i)))
        have hRHS : ((1 - v) * toConv sLin).ofConv c =
            ((1 - v) * (∑ k ∈ Finset.range (M + 1), v ^ k)).ofConv c := by
          change ((1 - v) * toConv sLin) c = ((1 - v) * (∑ k ∈ Finset.range (M + 1), v ^ k)) c
          rw [rc.convMul_apply, rc.convMul_apply]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          congr 1
          change sFun (rc.right i) = (∑ k ∈ Finset.range (M + 1), v ^ k).ofConv (rc.right i)
          rw [hsFun_eq (rc.right i) M (hMR i hi), hsum_apply]
        have hgeom : (1 - v) * (∑ k ∈ Finset.range (M + 1), v ^ k) = 1 - v ^ (M + 1) := by
          have h1 : (1 - v) * (∑ k ∈ Finset.range (M + 1), v ^ k) =
              ∑ k ∈ Finset.range (M + 1), (v ^ k - v ^ (k + 1)) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ ↦ by rw [sub_mul, one_mul, pow_succ']
          rw [h1, Finset.sum_range_sub' (fun k ↦ v ^ k) (M + 1), pow_zero]
        rw [hRHS, hgeom]
        change (1 : WithConv (C →ₗ[R] A)).ofConv c - (v ^ (M + 1)).ofConv c = _
        rw [hkill_pow v hv c M hMc, sub_zero]
    obtain ⟨sL, hsL, _⟩ := hNeumann vL hvL_ι
    obtain ⟨sR, _, hsR⟩ := hNeumann vR hvR_ι
    have hleft : (sL * g₀) * f = 1 := by rw [mul_assoc]; simpa [vL] using hsL
    have hright : f * (g₀ * sR) = 1 := by rw [← mul_assoc]; simpa [vR] using hsR
    have heqInv : sL * g₀ = g₀ * sR := by
      calc sL * g₀ = (sL * g₀) * 1 := (mul_one _).symm
        _ = (sL * g₀) * (f * (g₀ * sR)) := by rw [hright]
        _ = ((sL * g₀) * f) * (g₀ * sR) := (mul_assoc (sL * g₀) f (g₀ * sR)).symm
        _ = 1 * (g₀ * sR) := by rw [hleft]
        _ = g₀ * sR := one_mul _
    exact ⟨⟨f, g₀ * sR, hright, heqInv ▸ hleft⟩, rfl⟩

/-! ### 6. Corollary `\label{14}`: Counterexamples, Sharp Repairs, Units, and Antipodes -/

/-- **Counterexample to Corollary `\label{14}`(1) over a disconnected ring (`ZMod 6`)**:
`Fin 2 →₀ ZMod 6` is a set-like (hence simply colored, `I = 0`) coalgebra over `ZMod 6`, yet
`t = 3 • single 0 1 + 4 • single 1 1` is group-like and distinct from both basis colors. -/
theorem cor14_part1_counterexample_zmod6 :
    ∃ t : Fin 2 →₀ ZMod 6,
      IsGroupLikeElem (ZMod 6) t ∧
      ∀ g : Fin 2,
        t ≠ ((SimplyColoredCoalgebra.ofSetLike (ZMod 6) (Fin 2)).color g : Fin 2 →₀ ZMod 6) := by
  let t : Fin 2 →₀ ZMod 6 := Finsupp.single 0 (3 : ZMod 6) + Finsupp.single 1 (4 : ZMod 6)
  refine ⟨t, ⟨?_, ?_⟩, ?_⟩
  · change Coalgebra.counit (R := ZMod 6) t = 1
    simp only [t, map_add, Finsupp.counit_single, CommSemiring.counit_apply]; decide
  · have h33 : (3 : ZMod 6) * 3 = 3 := by decide
    have h44 : (4 : ZMod 6) * 4 = 4 := by decide
    have h34 : (3 : ZMod 6) * 4 = 0 := by decide
    have h43 : (4 : ZMod 6) * 3 = 0 := by decide
    have hs : ∀ (i j : Fin 2) (a b : ZMod 6),
        Finsupp.single i a ⊗ₜ[ZMod 6] Finsupp.single j b =
          (a * b) • (Finsupp.single i (1 : ZMod 6) ⊗ₜ[ZMod 6] Finsupp.single j 1) := by
      intro i j a b
      have ha : Finsupp.single i a = a • Finsupp.single i (1 : ZMod 6) := by
        simp [Finsupp.smul_single]
      have hb : Finsupp.single j b = b • Finsupp.single j (1 : ZMod 6) := by
        simp [Finsupp.smul_single]
      rw [ha, hb, TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_smul, mul_comm b a,
        TensorProduct.smul_tmul']
    change Coalgebra.comul (R := ZMod 6) t = t ⊗ₜ[ZMod 6] t
    simp only [t, map_add, Finsupp.comul_single, CommSemiring.comul_apply, TensorProduct.map_tmul,
      Finsupp.lsingle_apply, TensorProduct.add_tmul, TensorProduct.tmul_add]
    rw [hs 0 0 1 3, hs 1 1 1 4, hs 0 0 3 3, hs 0 1 3 4, hs 1 0 4 3, hs 1 1 4 4,
      one_mul, one_mul, h33, h34, h43, h44, zero_smul, zero_smul, add_zero, zero_add]
  · intro g hg
    fin_cases g
    · have h1 := congrArg (fun f : Fin 2 →₀ ZMod 6 ↦ f 1) hg
      have h1' : (4 : ZMod 6) = 0 := by
        simpa [t, SimplyColoredCoalgebra.ofSetLike, Finsupp.val_singleGroupLike] using h1
      exact absurd h1' (by decide)
    · have h0 := congrArg (fun f : Fin 2 →₀ ZMod 6 ↦ f 0) hg
      have h0' : (3 : ZMod 6) = 0 := by
        simpa [t, SimplyColoredCoalgebra.ofSetLike, Finsupp.val_singleGroupLike] using h0
      exact absurd h0' (by decide)

/-- **Counterexample to Corollary `\label{14}`(1) even over the integral domain `ℤ`**:
In `torsionIntSimplyColored` (`ℤ × ℤ × ZMod 4`, Example L534–L536), the element
`t = (1, 0, 2) = g + 2x` is group-like (since `(2x) ⊗ (2x) = 0` in `ZMod 4 ⊗_ℤ ZMod 4`) and is not
in the color set `{g, h}`. -/
theorem cor14_part1_counterexample_torsionInt :
    let _ := torsionIntCoalg
    ∃ t : TorsionIntCarrier,
      IsGroupLikeElem ℤ t ∧
      ∀ i : Fin 2, t ≠ (torsionIntSimplyColored.color i : TorsionIntCarrier) := by
  let _ := torsionIntCoalg
  let x1 : TorsionIntCarrier := (0, 0, (1 : ZMod 4))
  let x2 : TorsionIntCarrier := (0, 0, (2 : ZMod 4))
  let g0 : TorsionIntCarrier := (1, 0, (0 : ZMod 4))
  let t0 : TorsionIntCarrier := (1, 0, (2 : ZMod 4))
  refine ⟨t0, ⟨?_, ?_⟩, ?_⟩
  · change torsionIntCounit t0 = 1; simp [torsionIntCounit, t0]
  · change torsionIntComul t0 = t0 ⊗ₜ[ℤ] t0
    have hsplit : t0 = g0 + x2 := by ext <;> simp [t0, g0, x2]
    have h2 : x2 = (2 : ℤ) • x1 := by ext <;> simp [x2, x1]
    have h4 : (2 : ℤ) • x2 = 0 := by refine Prod.ext rfl (Prod.ext rfl (by decide))
    have h00 : ((0, 0, (0 : ZMod 4)) : TorsionIntCarrier) = 0 := rfl
    have hkill : x2 ⊗ₜ[ℤ] x2 = 0 := by
      calc x2 ⊗ₜ[ℤ] x2 = ((2 : ℤ) • x1) ⊗ₜ[ℤ] x2 := by rw [h2]
        _ = x1 ⊗ₜ[ℤ] ((2 : ℤ) • x2) := TensorProduct.smul_tmul (2 : ℤ) x1 x2
        _ = 0 := by rw [h4, TensorProduct.tmul_zero]
    rw [hsplit, TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.tmul_add, hkill,
      add_zero]
    simp only [torsionIntComul, LinearMap.coe_mk, AddHom.coe_mk, g0, x2, Prod.fst_add, Prod.snd_add,
      add_zero, zero_add, h00, TensorProduct.zero_tmul]; abel
  · intro i hi
    have h22 := congrArg (fun v : TorsionIntCarrier ↦ v.2.2) hi
    have hzero : ∀ j : Fin 2, ((torsionIntSimplyColored.color j : TorsionIntCarrier)).2.2 = 0 := by
      intro j; fin_cases j <;> rfl
    have h20 : (2 : ZMod 4) = 0 := h22.trans (hzero i)
    exact absurd h20 (by decide)

/-- **Sharp repair of Corollary `\label{14}`(1) over an integral domain with flat coideal**:
If `R` is an integral domain and `sc.coideal` is a flat `R`-module, then every group-like element
of `C` equals `sc.color g` for a unique `g : G`. -/
theorem cor14_part1_domain_flat {R : Type u} {C : Type v} {G : Type w}
    [CommRing R] [IsDomain R] [AddCommGroup C] [Module R C] [Coalgebra R C]
    (sc : SimplyColoredCoalgebra R C G) [hFlat : Module.Flat R sc.coideal]
    {t : C} (ht : IsGroupLikeElem R t) :
    ∃! g : G, t = (sc.color g : C) := by
  have hIterZero : ∃ n : ℕ, iterPure (R := R) (sc.toRetraction.coidealProj t) n = 0 := by
    obtain ⟨n, hn⟩ := sc.toRetraction.isConilpotent_iff_forall_iterComul.mp sc.conilpotent t
    refine ⟨n, ?_⟩
    rw [iterComul_of_isGroupLikeElem ht n, iterTensorMap_iterPure] at hn; exact hn
  have hFlatIter : ∀ (M : Type v) [AddCommGroup M] [Module R M] [Module.Flat R M] (n : ℕ),
      Module.Flat R (IterTensor R M n) := by
    intro M _ _ _ n
    induction n with
    | zero => exact (inferInstance : Module.Flat R M)
    | succ n ih =>
        let _ := ih; change Module.Flat R (M ⊗[R] IterTensor R M n); infer_instance
  have hPureEqZero : ∀ (M : Type v) [AddCommGroup M] [Module R M] [Module.Flat R M]
      (x : M) (n : ℕ), iterPure (R := R) x n = 0 → x = 0 := by
    intro M _ _ _ x n
    induction n with
    | zero => intro hx; simpa [iterPure_zero] using hx
    | succ n _ =>
        intro hx; by_contra hxne
        have _ : Module.IsTorsionFree R M := Module.Flat.isTorsionFree
        have hInjX : Function.Injective (LinearMap.toSpanSingleton R M x) := by
          intro a b hab
          have h0 : (a - b) • x = 0 := by simpa [sub_smul, sub_eq_zero] using hab
          rcases smul_eq_zero.mp h0 with h | h
          · exact sub_eq_zero.mp h
          · exact absurd h hxne
        have hInjPure : ∀ m : ℕ,
            Function.Injective
              (LinearMap.toSpanSingleton R (IterTensor R M m) (iterPure (R := R) x m)) := by
          intro m
          induction m with
          | zero =>
              intro a b hab
              rw [iterPure_zero] at hab
              exact hInjX hab
          | succ m ihm =>
              let _ := hFlatIter M m
              have hmap := TensorProduct.map_injective_of_flat_flat_of_isDomain
                (LinearMap.toSpanSingleton R M x)
                (LinearMap.toSpanSingleton R (IterTensor R M m) (iterPure (R := R) x m))
                hInjX ihm
              have hcomp : LinearMap.toSpanSingleton R (IterTensor R M (m + 1))
                    (iterPure (R := R) x (m + 1)) =
                  TensorProduct.map (LinearMap.toSpanSingleton R M x)
                    (LinearMap.toSpanSingleton R (IterTensor R M m) (iterPure (R := R) x m)) ∘ₗ
                    (TensorProduct.lid R R).symm.toLinearMap := by ext; simp [iterPure_succ]
              rw [hcomp]; exact hmap.comp (TensorProduct.lid R R).symm.injective
        exact one_ne_zero (hInjPure (n + 1) (by simpa using hx))
  obtain ⟨n, hn⟩ := hIterZero
  have _ : Module.Flat R sc.toRetraction.coideal := hFlat
  have hproj0 : sc.toRetraction.coidealProj t = 0 :=
    hPureEqZero sc.toRetraction.coideal (sc.toRetraction.coidealProj t) n hn
  have htEq : t = sc.ι (sc.δ t) := by
    have h := sc.toRetraction.eq_ι_δ_add_coidealProj t
    rw [hproj0] at h; simpa using h
  have _ : ConnectedSpace (PrimeSpectrum R) :=
    (TauCeti.connectedSpace_primeSpectrum_iff_idempotent_eq_zero_or_one (R := R)).mpr
      fun e he ↦ by
        have hmul : e * (e - 1) = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
        rcases mul_eq_zero.mp hmul with h | h
        · exact Or.inl h
        · exact Or.inr (sub_eq_zero.mp h)
  have hδt : IsGroupLikeElem R (sc.δ t) := ht.map sc.δ
  obtain ⟨g, hg, huniq⟩ := Finsupp.isGroupLikeElem_iff_existsUnique_single_one.mp hδt
  refine ⟨g, ?_, ?_⟩
  · rw [htEq, hg, sc.ι_single_one]
  · intro g' hg'; exact huniq g' (by rw [hg', sc.δ_color])

/-- **Sharp repair of Corollary `\label{14}`(1) over any field**:
Over a field `K`, every group-like element of a simply colored coalgebra `(C, G, δ)` equals
`sc.color g` for a unique `g : G`. -/
theorem cor14_part1_field {K : Type u} {C : Type v} {G : Type w}
    [Field K] [AddCommGroup C] [Module K C] [Coalgebra K C]
    (sc : SimplyColoredCoalgebra K C G) {t : C} (ht : IsGroupLikeElem K t) :
    ∃! g : G, t = (sc.color g : C) :=
  cor14_part1_domain_flat sc ht

/-- **Corollary `\label{14}`(2)** (`main.tex` L570): over an arbitrary commutative ring `R`,
for any simply colored coalgebra `(C, G, δ)` and any `R`-algebra `A`, an element
`f : WithConv (C →ₗ[R] A)` is convolution-invertible iff `f|_{C[G]}` is convolution-invertible,
iff `f (color g)` is a unit in `A` for every `g : G`. -/
theorem cor14_part2_isUnit_iff {R : Type u} {C : Type v} {G : Type w} {A : Type z}
    [CommRing R] [AddCommGroup C] [Module R C] [Coalgebra R C]
    [Ring A] [Algebra R A]
    (sc : SimplyColoredCoalgebra R C G) (f : WithConv (C →ₗ[R] A)) :
    IsUnit f ↔ IsUnit (sc.ι.convPrecomp (A := A) f) := by
  have hp : sc.δ.toLinearMap ∘ₗ sc.ι.toLinearMap = LinearMap.id := by
    apply LinearMap.ext; intro x; exact sc.toRetraction.δ_ι x
  have hconil : ∀ c : C, ∃ N : ℕ,
      iterTensorMap (LinearMap.id - sc.ι.toLinearMap ∘ₗ sc.δ.toLinearMap) N (iterComul R N c) =
        0 := by
    intro c
    obtain ⟨N, hN⟩ := sc.toRetraction.isConilpotent_iff_forall_iterComul.mp sc.conilpotent c
    refine ⟨N, ?_⟩
    have heq : LinearMap.id - sc.ι.toLinearMap ∘ₗ sc.δ.toLinearMap =
        sc.toRetraction.coideal.subtype ∘ₗ sc.toRetraction.coidealProj := by
      ext x; simp
    rw [heq, iterTensorMap_comp, LinearMap.comp_apply, hN, map_zero]
  exact modifiedTakeuchi_isUnit_iff sc.ι sc.δ.toLinearMap hp hconil f

/-- Pointwise characterization of units in `WithConv ((G →₀ R) →ₗ[R] A)`: a map `h` on the
set-like coalgebra `G →₀ R` is convolution-invertible iff `h (single g 1)` is a unit in `A` for
every `g : G`. -/
theorem isUnit_conv_finsupp_iff {R : Type u} {G : Type w} {A : Type z}
    [CommRing R] [Ring A] [Algebra R A] (h : WithConv ((G →₀ R) →ₗ[R] A)) :
    IsUnit h ↔ ∀ g : G, IsUnit (h.ofConv (Finsupp.single g 1)) := by
  constructor
  · rintro ⟨u, rfl⟩ g
    refine ⟨⟨u.val.ofConv (Finsupp.single g 1), u.inv.ofConv (Finsupp.single g 1), ?_, ?_⟩, rfl⟩
    · have hm := congrArg (fun k : WithConv ((G →₀ R) →ₗ[R] A) ↦ k.ofConv (Finsupp.single g 1))
        u.val_inv
      have hmul : (u.val * u.inv).ofConv (Finsupp.single g 1) =
          u.val.ofConv (Finsupp.single g 1) * u.inv.ofConv (Finsupp.single g 1) := by
        rw [LinearMap.convMul_def, ofConv_toConv, LinearMap.comp_apply, LinearMap.comp_apply,
          Finsupp.comul_single]; simp [CommSemiring.comul_apply]
      rw [hmul, LinearMap.convOne_def, ofConv_toConv, LinearMap.comp_apply,
        Finsupp.counit_single, CommSemiring.counit_apply, Algebra.linearMap_apply, map_one] at hm
      exact hm
    · have hm := congrArg (fun k : WithConv ((G →₀ R) →ₗ[R] A) ↦ k.ofConv (Finsupp.single g 1))
        u.inv_val
      have hmul : (u.inv * u.val).ofConv (Finsupp.single g 1) =
          u.inv.ofConv (Finsupp.single g 1) * u.val.ofConv (Finsupp.single g 1) := by
        rw [LinearMap.convMul_def, ofConv_toConv, LinearMap.comp_apply, LinearMap.comp_apply,
          Finsupp.comul_single]; simp [CommSemiring.comul_apply]
      rw [hmul, LinearMap.convOne_def, ofConv_toConv, LinearMap.comp_apply,
        Finsupp.counit_single, CommSemiring.counit_apply, Algebra.linearMap_apply, map_one] at hm
      exact hm
  · intro hg
    choose u hu using hg
    let invLin : (G →₀ R) →ₗ[R] A := Finsupp.linearCombination R fun g ↦ (u g)⁻¹.val
    refine ⟨⟨h, toConv invLin, ?_, ?_⟩, rfl⟩
    · apply ofConv_injective; apply Finsupp.lhom_ext'; intro g; ext
      change (h * toConv invLin).ofConv (Finsupp.single g 1) =
        (1 : WithConv ((G →₀ R) →ₗ[R] A)).ofConv (Finsupp.single g 1)
      rw [LinearMap.convMul_def, LinearMap.convOne_def, ofConv_toConv, ofConv_toConv,
        LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, Finsupp.comul_single,
        Finsupp.counit_single]
      simp [CommSemiring.comul_apply, CommSemiring.counit_apply, invLin, ← hu g]
    · apply ofConv_injective; apply Finsupp.lhom_ext'; intro g; ext
      change (toConv invLin * h).ofConv (Finsupp.single g 1) =
        (1 : WithConv ((G →₀ R) →ₗ[R] A)).ofConv (Finsupp.single g 1)
      rw [LinearMap.convMul_def, LinearMap.convOne_def, ofConv_toConv, ofConv_toConv,
        LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, Finsupp.comul_single,
        Finsupp.counit_single]
      simp [CommSemiring.comul_apply, CommSemiring.counit_apply, invLin, ← hu g]

/-- Combined form of **Corollary `\label{14}`(2)**: `f : WithConv (C →ₗ[R] A)` is a unit iff
`f (color g)` is a unit in `A` for every `g : G`. -/
theorem cor14_part2_isUnit_iff_forall_color {R : Type u} {C : Type v} {G : Type w} {A : Type z}
    [CommRing R] [AddCommGroup C] [Module R C] [Coalgebra R C] [Ring A] [Algebra R A]
    (sc : SimplyColoredCoalgebra R C G) (f : WithConv (C →ₗ[R] A)) :
    IsUnit f ↔ ∀ g : G, IsUnit (f.ofConv (sc.color g : C)) := by
  rw [cor14_part2_isUnit_iff sc f, isUnit_conv_finsupp_iff]
  simp [CoalgHom.convPrecomp, sc.ι_single_one]

/-- A **simply colored bialgebra** (`main.tex` L571): an `R`-bialgebra `B` equipped with a simply
colored coalgebra structure on its underlying coalgebra. -/
abbrev SimplyColoredBialgebra (R : Type u) (B : Type v) (G : Type w) [CommRing R]
    [Ring B] [Bialgebra R B] : Type (max u v w) :=
  SimplyColoredCoalgebra R B G

/-- **Corollary `\label{14}`(3)** (`main.tex` L571): over an arbitrary commutative ring `R`,
a simply colored bialgebra `(B, G, δ)` admits an antipode (making it a `HopfAlgebra R B` extending
the given `Bialgebra R B`) if and only if every color `sc.color g` is a unit in `B`. -/
theorem cor14_part3_exists_antipode_iff {R : Type u} {B : Type v} {G : Type w}
    [CommRing R] [Ring B] [Bialgebra R B] (sc : SimplyColoredBialgebra R B G) :
    IsUnit (toConv (LinearMap.id : B →ₗ[R] B)) ↔ ∀ g : G, IsUnit (sc.color g : B) := by
  simpa using cor14_part2_isUnit_iff_forall_color sc (toConv (LinearMap.id : B →ₗ[R] B))

/-- **Corollary `\label{14}`(3) (Hopf algebra characterization)**: a simply colored bialgebra
`(B, G, δ)` extends to a `HopfAlgebra R B` (with the same `Bialgebra R B` structure) iff every
color `sc.color g` is a unit in `B`. -/
theorem cor14_part3_exists_hopfAlgebra_iff {R : Type u} {B : Type v} {G : Type w}
    [CommRing R] [Ring B] [hB : Bialgebra R B] (sc : SimplyColoredBialgebra R B G) :
    (∃ H : HopfAlgebra R B, H.toBialgebra = hB) ↔ ∀ g : G, IsUnit (sc.color g : B) := by
  rw [← cor14_part3_exists_antipode_iff sc]
  constructor
  · rintro ⟨H, rfl⟩; let _ := H
    refine ⟨⟨toConv (LinearMap.id : B →ₗ[R] B), toConv (HopfAlgebra.antipode R (A := B)),
      ?_, ?_⟩, rfl⟩
    · apply ofConv_injective; ext b
      exact HopfAlgebra.mul_antipode_lTensor_comul_apply b
    · apply ofConv_injective; ext b
      exact HopfAlgebra.mul_antipode_rTensor_comul_apply b
  · rintro ⟨u, hu⟩
    have hL : toConv u.inv.ofConv * toConv (LinearMap.id : B →ₗ[R] B) = 1 := by
      rw [toConv_ofConv, ← hu]; exact u.inv_val
    have hR : toConv (LinearMap.id : B →ₗ[R] B) * toConv u.inv.ofConv = 1 := by
      rw [toConv_ofConv, ← hu]; exact u.val_inv
    exact ⟨HopfAlgebra.ofConvInverse u.inv.ofConv hL hR, rfl⟩

/-- **Corollary `\label{14}`(3) (group-of-group-likes form)**: over an arbitrary commutative ring
`R`, a simply colored bialgebra `(B, G, δ)` extends to a `HopfAlgebra R B` iff the monoid
`GroupLike R B` is a group (every group-like element has a two-sided inverse in
`GroupLike R B`). -/
theorem cor14_part3_isGroup_groupLike_iff {R : Type u} {B : Type v} {G : Type w}
    [CommRing R] [Ring B] [hB : Bialgebra R B] (sc : SimplyColoredBialgebra R B G) :
    (∃ H : HopfAlgebra R B, H.toBialgebra = hB) ↔ ∀ x : GroupLike R B, IsUnit x := by
  constructor
  · rintro ⟨H, rfl⟩ x; let _ := H
    have hR : (x : B) * HopfAlgebra.antipode R (x : B) = 1 := by
      have h := HopfAlgebra.mul_antipode_lTensor_comul_apply (R := R) (x : B)
      rwa [x.2.comul_eq_tmul_self, x.2.counit_eq_one, LinearMap.lTensor_tmul, LinearMap.mul'_apply,
        map_one] at h
    have hL : HopfAlgebra.antipode R (x : B) * (x : B) = 1 := by
      have h := HopfAlgebra.mul_antipode_rTensor_comul_apply (R := R) (x : B)
      rwa [x.2.comul_eq_tmul_self, x.2.counit_eq_one, LinearMap.rTensor_tmul, LinearMap.mul'_apply,
        map_one] at h
    let u : Bˣ := ⟨(x : B), HopfAlgebra.antipode R (x : B), hR, hL⟩
    refine ⟨⟨x, ⟨(u⁻¹ : Bˣ).val, isGroupLikeElem_unitsInv.mpr x.2⟩,
      GroupLike.val_injective hR, GroupLike.val_injective hL⟩, rfl⟩
  · intro hG; rw [cor14_part3_exists_hopfAlgebra_iff sc]
    exact fun g ↦ (hG (sc.color g)).map (GroupLike.valMonoidHom (R := R) (A := B))

end Papers.arxiv_2301_08462
