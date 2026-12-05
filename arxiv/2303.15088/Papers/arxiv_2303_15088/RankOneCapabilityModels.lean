module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibrahem Yakzan Hasan, Rudra Narayan Padhan,
   "Finite-dimensional nilpotent Lie superalgebras of class two and skew-supersymmetric bilinear
   maps", arXiv:2303.15088, https://arxiv.org/abs/2303.15088. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2303.15088/README.md.
-/

public import PaperLib.Algebra.LieSuperalgebra.Heisenberg
public import PaperLib.Algebra.LieSuperalgebra.HomQuotient

/-!
# Capability of `H(1, 0) × A(a | b)` and `H_1 × A(a | b)`

Explicit central extensions proving capability of the two rank-one capable Heisenberg-times-abelian
normal forms in Theorem `\label{th4.4,th5a}` (Section 1, lines 200–202) of Ibrahem Yakzan Hasan and
Rudra Narayan Padhan, "Finite-dimensional nilpotent Lie superalgebras of class two and
skew-supersymmetric bilinear maps" (`arXiv:2303.15088`):

1. `isCapable_evenHeisenbergModel_one_zero_prod_abelianModel`: `H(1, 0) × A(a | b)` is capable.
2. `isCapable_oddHeisenbergModel_one_prod_abelianModel`: `H_1 × A(a | b)` is capable.

## Main declarations

- `Papers.«arxiv-2303.15088».isCapable_evenHeisenbergModel_one_zero_prod_abelianModel`
- `Papers.«arxiv-2303.15088».isCapable_oddHeisenbergModel_one_prod_abelianModel`
-/

public section

namespace Papers.arxiv_2303_15088

open Superalgebra
open LieSuperalgebra hiding Module Subalgebra Equiv

universe u

private lemma isCapable_of_surjective_ker_eq_center {F : Type*} {E : Type u} {L : Type*}
    [Field F] [AddCommGroup E] [Module F E] [AddCommGroup L] [Module F L]
    {ℰ : ZMod 2 → Submodule F E} {ℒ : ZMod 2 → Submodule F L}
    [DirectSum.Decomposition ℰ] [DirectSum.Decomposition ℒ]
    [LieSuperalgebra F ℰ] [LieSuperalgebra F ℒ]
    (p : Hom _ ℰ ℒ) (hsurj : Function.Surjective p) (hker : p.kerSubmodule = centerSubmodule ℰ) :
    IsCapable.{u} ℒ := by
  refine IsCapable.of_isCentralExtension_center_eq_bot
    ⟨hsurj, le_of_eq hker⟩ (eq_bot_iff.mpr ?_)
  rintro _ ⟨z, hz, rfl⟩
  rw [SetLike.mem_coe, ← hker, Hom.mem_kerSubmodule_iff] at hz
  simpa using hz


/-! ### Capability of `H(1, 0) × A(a | b)` and `H_1 × A(a | b)` (Sufficiency) -/

section CapabilitySufficiency

private abbrev EvenHeisProdAbelianExtCarrier (F : Type*) (a b : ℕ) :=
  (F × F × (Fin a → F) × F × F × (Fin a → F)) × ((Fin b → F) × (Fin b → F))

private def evenHeisProdAbelianExtGrading (F : Type*) [CommRing F] (a b : ℕ) :
    ZMod 2 → Submodule F (EvenHeisProdAbelianExtCarrier F a b) :=
  Superalgebra.prodGrading F
    (F × F × (Fin a → F) × F × F × (Fin a → F)) ((Fin b → F) × (Fin b → F))

private instance instDecompositionEvenHeisProdAbelianExtGrading
    (F : Type*) [CommRing F] (a b : ℕ) :
    DirectSum.Decomposition (evenHeisProdAbelianExtGrading F a b) :=
  Superalgebra.instDecompositionProdGrading F
    (F × F × (Fin a → F) × F × F × (Fin a → F)) ((Fin b → F) × (Fin b → F))

private def evenHeisProdAbelianExtBracket (F : Type*) [CommRing F] (a b : ℕ) :
    EvenHeisProdAbelianExtCarrier F a b →ₗ[F]
    EvenHeisProdAbelianExtCarrier F a b →ₗ[F]
    EvenHeisProdAbelianExtCarrier F a b :=
  LinearMap.mk₂ F
    (fun p q ↦
      ((0, 0, 0,
        p.1.1 * q.1.2.1 - p.1.2.1 * q.1.1,
        p.1.1 * q.1.2.2.2.1 - p.1.2.2.2.1 * q.1.1,
        fun i ↦ (p.1.1 + p.1.2.1) * q.1.2.2.1 i - p.1.2.2.1 i * (q.1.1 + q.1.2.1)),
       (0, fun j ↦ (p.1.1 + p.1.2.1) * q.2.1 j - p.2.1 j * (q.1.1 + q.1.2.1))))
    (fun _ _ _ ↦ Prod.ext
      (Prod.ext (by simp) (Prod.ext (by simp) (Prod.ext (by simp)
        (Prod.ext (by simp; ring) (Prod.ext (by simp; ring)
          (funext fun _ ↦ by simp; ring))))))
      (Prod.ext (by simp) (funext fun _ ↦ by simp; ring)))
    (fun _ _ _ ↦ Prod.ext
      (Prod.ext (by simp) (Prod.ext (by simp) (Prod.ext (by simp)
        (Prod.ext (by simp; ring) (Prod.ext (by simp; ring)
          (funext fun _ ↦ by simp; ring))))))
      (Prod.ext (by simp) (funext fun _ ↦ by simp; ring)))
    (fun _ _ _ ↦ Prod.ext
      (Prod.ext (by simp) (Prod.ext (by simp) (Prod.ext (by simp)
        (Prod.ext (by simp; ring) (Prod.ext (by simp; ring)
          (funext fun _ ↦ by simp; ring))))))
      (Prod.ext (by simp) (funext fun _ ↦ by simp; ring)))
    (fun _ _ _ ↦ Prod.ext
      (Prod.ext (by simp) (Prod.ext (by simp) (Prod.ext (by simp)
        (Prod.ext (by simp; ring) (Prod.ext (by simp; ring)
          (funext fun _ ↦ by simp; ring))))))
      (Prod.ext (by simp) (funext fun _ ↦ by simp; ring)))

@[instance_reducible] private def evenHeisProdAbelianExt
    (F : Type*) [CommRing F] (a b : ℕ) :
    LieSuperalgebra F (evenHeisProdAbelianExtGrading F a b) where
  bracket := evenHeisProdAbelianExtBracket F a b
  bracket_mem_grading {i j p q} hp hq := by
    rw [evenHeisProdAbelianExtGrading] at hp hq ⊢
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · have hp2 : p.2 = 0 := (mem_prodGrading_zero_iff F _ _).mp hp
      have hq2 : q.2 = 0 := (mem_prodGrading_zero_iff F _ _).mp hq
      rw [zero_add, mem_prodGrading_zero_iff]
      ext k <;> simp [evenHeisProdAbelianExtBracket, hp2, hq2]
    · have hq1 : q.1 = 0 := (mem_prodGrading_one_iff F _ _).mp hq
      rw [zero_add, mem_prodGrading_one_iff]
      ext k <;> simp [evenHeisProdAbelianExtBracket, hq1]
    · have hp1 : p.1 = 0 := (mem_prodGrading_one_iff F _ _).mp hp
      rw [add_zero, mem_prodGrading_one_iff]
      ext k <;> simp [evenHeisProdAbelianExtBracket, hp1]
    · have hp1 : p.1 = 0 := (mem_prodGrading_one_iff F _ _).mp hp
      have hq1 : q.1 = 0 := (mem_prodGrading_one_iff F _ _).mp hq
      rw [show (1 : ZMod 2) + 1 = 0 by decide, mem_prodGrading_zero_iff]
      ext k <;> simp [evenHeisProdAbelianExtBracket, hp1, hq1]
  bracket_skew {i j p q} hp hq := by
    rw [evenHeisProdAbelianExtGrading] at hp hq
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · have hp2 : p.2 = 0 := (mem_prodGrading_zero_iff F _ _).mp hp
      have hq2 : q.2 = 0 := (mem_prodGrading_zero_iff F _ _).mp hq
      rw [koszulSign_zero_left, one_smul]
      refine Prod.ext
        (Prod.ext (by simp [evenHeisProdAbelianExtBracket])
          (Prod.ext (by simp [evenHeisProdAbelianExtBracket])
            (Prod.ext (by simp [evenHeisProdAbelianExtBracket])
              (Prod.ext (by simp only [evenHeisProdAbelianExtBracket, LinearMap.mk₂_apply,
                Prod.neg_mk]; ring)
                (Prod.ext (by simp only [evenHeisProdAbelianExtBracket, LinearMap.mk₂_apply,
                  Prod.neg_mk]; ring)
                  (funext fun _ ↦ by simp only [evenHeisProdAbelianExtBracket, LinearMap.mk₂_apply,
                    Prod.neg_mk, Pi.neg_apply]; ring))))))
        (Prod.ext (by simp [evenHeisProdAbelianExtBracket])
          (funext fun _ ↦ by simp [evenHeisProdAbelianExtBracket, hp2, hq2]))
    · have hp2 : p.2 = 0 := (mem_prodGrading_zero_iff F _ _).mp hp
      have hq1 : q.1 = 0 := (mem_prodGrading_one_iff F _ _).mp hq
      rw [koszulSign_zero_left, one_smul]
      refine Prod.ext (by ext <;> simp [evenHeisProdAbelianExtBracket, hq1])
        (Prod.ext (by simp [evenHeisProdAbelianExtBracket])
          (funext fun _ ↦ by
            simp only [evenHeisProdAbelianExtBracket, LinearMap.mk₂_apply, Prod.neg_mk,
              Pi.neg_apply, hp2, hq1]
            ring))
    · have hp1 : p.1 = 0 := (mem_prodGrading_one_iff F _ _).mp hp
      have hq2 : q.2 = 0 := (mem_prodGrading_zero_iff F _ _).mp hq
      rw [koszulSign_zero_right, one_smul]
      refine Prod.ext (by ext <;> simp [evenHeisProdAbelianExtBracket, hp1])
        (Prod.ext (by simp [evenHeisProdAbelianExtBracket])
          (funext fun _ ↦ by
            simp only [evenHeisProdAbelianExtBracket, LinearMap.mk₂_apply, Prod.neg_mk,
              Pi.neg_apply, hp1, hq2]
            ring))
    · have hp1 : p.1 = 0 := (mem_prodGrading_one_iff F _ _).mp hp
      have hq1 : q.1 = 0 := (mem_prodGrading_one_iff F _ _).mp hq
      ext k <;> simp [evenHeisProdAbelianExtBracket, hp1, hq1]
  bracket_jacobi {i j p q} r hp hq := by
    rw [evenHeisProdAbelianExtGrading] at hp hq
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · rw [koszulSign_zero_left, one_smul]
      refine Prod.ext
        (Prod.ext (by simp [evenHeisProdAbelianExtBracket])
          (Prod.ext (by simp [evenHeisProdAbelianExtBracket])
            (Prod.ext (by simp [evenHeisProdAbelianExtBracket])
              (Prod.ext (by simp [evenHeisProdAbelianExtBracket])
                (Prod.ext (by
                  simp only [evenHeisProdAbelianExtBracket, LinearMap.mk₂_apply,
                    Prod.fst_add, Prod.snd_add]
                  ring)
                  (funext fun _ ↦ by simp [evenHeisProdAbelianExtBracket]))))))
        (Prod.ext (by simp [evenHeisProdAbelianExtBracket])
          (funext fun _ ↦ by simp [evenHeisProdAbelianExtBracket]))
    · have hq1 : q.1 = 0 := (mem_prodGrading_one_iff F _ _).mp hq
      ext k <;> simp [evenHeisProdAbelianExtBracket, hq1]
    · have hp1 : p.1 = 0 := (mem_prodGrading_one_iff F _ _).mp hp
      ext k <;> simp [evenHeisProdAbelianExtBracket, hp1]
    · have hp1 : p.1 = 0 := (mem_prodGrading_one_iff F _ _).mp hp
      have hq1 : q.1 = 0 := (mem_prodGrading_one_iff F _ _).mp hq
      ext k <;> simp [evenHeisProdAbelianExtBracket, hp1, hq1]

/-- The direct product `H(1, 0) × A(a | b)` is capable over any field `F`. -/
theorem isCapable_evenHeisenbergModel_one_zero_prod_abelianModel
    (F : Type u) [Field F] (a b : ℕ) :
    let _ := evenHeisenbergModel F 1 0
    let _ := abelianModel F a b
    let _ := decompositionDirectProdGrading
      (evenHeisenbergGrading F 1 0) (abelianGrading F a b)
    let _ := prod (evenHeisenbergGrading F 1 0) (abelianGrading F a b)
    IsCapable.{u} (directProdGrading (evenHeisenbergGrading F 1 0) (abelianGrading F a b)) := by
  let _ := evenHeisenbergModel F 1 0
  let _ := abelianModel F a b
  let _ := decompositionDirectProdGrading
    (evenHeisenbergGrading F 1 0) (abelianGrading F a b)
  let _ := prod (evenHeisenbergGrading F 1 0) (abelianGrading F a b)
  let _ := evenHeisProdAbelianExt F a b
  let p : Hom _ (evenHeisProdAbelianExtGrading F a b)
      (directProdGrading (evenHeisenbergGrading F 1 0) (abelianGrading F a b)) :=
    { toLinearMap :=
        { toFun := fun w ↦
            ((((fun _ ↦ w.1.1, fun _ ↦ w.1.2.1, w.1.2.2.2.1)), 0), (w.1.2.2.1, w.2.1))
          map_add' := fun _ _ ↦ Prod.ext
            (Prod.ext (Prod.ext (funext fun _ ↦ rfl) (Prod.ext (funext fun _ ↦ rfl) rfl))
              (funext fun k ↦ Fin.elim0 k))
            (Prod.ext rfl rfl)
          map_smul' := fun _ _ ↦ Prod.ext
            (Prod.ext (Prod.ext (funext fun _ ↦ rfl) (Prod.ext (funext fun _ ↦ rfl) rfl))
              (funext fun k ↦ Fin.elim0 k))
            (Prod.ext rfl rfl) }
      map_mem' := LieSuperalgebra.map_mem_of_add_zero fun i w hw ↦ by
        rw [add_zero, mem_directProdGrading_iff, evenHeisenbergGrading_def, abelianGrading_def]
        rw [evenHeisProdAbelianExtGrading] at hw
        rcases eq_zero_or_eq_one i with rfl | rfl
        · rw [mem_prodGrading_zero_iff] at hw
          refine ⟨?_, ?_⟩
          · rw [mem_prodGrading_zero_iff]
          · rw [mem_prodGrading_zero_iff]; exact congrArg Prod.fst hw
        · rw [mem_prodGrading_one_iff] at hw
          refine ⟨?_, ?_⟩
          · rw [mem_prodGrading_one_iff]; ext k <;> simp [hw]
          · rw [mem_prodGrading_one_iff]
            exact congrArg (fun q ↦ q.2.2.1) hw
      map_bracket' := fun w₁ w₂ ↦ by
        rw [prod_bracket_apply, evenHeisenbergModel_bracket_apply, abelianModel_bracket_apply]
        change ((((fun _ ↦ (0 : F), fun _ ↦ (0 : F),
            w₁.1.1 * w₂.1.2.1 - w₁.1.2.1 * w₂.1.1)), (0 : Fin 0 → F)), (0, 0)) =
          ((((0, 0, (∑ i : Fin 1, (w₁.1.1 * w₂.1.2.1 - w₁.1.2.1 * w₂.1.1)) +
            ∑ j : Fin 0, 0)), 0), 0)
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
          Finset.univ_eq_empty, Finset.sum_empty, add_zero]
        rfl }
  refine isCapable_of_surjective_ker_eq_center p
    (fun y ↦ ⟨((y.1.1.1 0, y.1.1.2.1 0, y.2.1, y.1.1.2.2, 0, 0), (y.2.2, 0)),
      Prod.ext
        (Prod.ext
          (Prod.ext (funext fun k ↦ by fin_cases k; rfl)
            (Prod.ext (funext fun k ↦ by fin_cases k; rfl) rfl))
          (funext fun k ↦ Fin.elim0 k))
        (Prod.ext rfl rfl)⟩) ?_
  ext w
  rw [Hom.mem_kerSubmodule_iff, mem_centerSubmodule_iff]
  refine ⟨fun hp v ↦ ?_, fun hz ↦ ?_⟩
  · have hx1 : w.1.1 = 0 := congrFun (congrArg (fun q ↦ q.1.1.1) hp) 0
    have hx2 : w.1.2.1 = 0 := congrFun (congrArg (fun q ↦ q.1.1.2.1) hp) 0
    have hz0 : w.1.2.2.2.1 = 0 := congrArg (fun q ↦ q.1.1.2.2) hp
    have hu0 : w.1.2.2.1 = 0 := congrArg (fun q ↦ q.2.1) hp
    have hv0 : w.2.1 = 0 := congrArg (fun q ↦ q.2.2) hp
    change ((0, 0, 0,
        w.1.1 * v.1.2.1 - w.1.2.1 * v.1.1,
        w.1.1 * v.1.2.2.2.1 - w.1.2.2.2.1 * v.1.1,
        fun i ↦ (w.1.1 + w.1.2.1) * v.1.2.2.1 i - w.1.2.2.1 i * (v.1.1 + v.1.2.1)),
       (0, fun j ↦ (w.1.1 + w.1.2.1) * v.2.1 j - w.2.1 j * (v.1.1 + v.1.2.1))) = 0
    refine Prod.ext
      (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext (by simp [hx1, hx2])
        (Prod.ext (by simp [hx1, hz0]) (funext fun _ ↦ by simp [hx1, hx2, hu0]))))))
      (Prod.ext rfl (funext fun _ ↦ by simp [hx1, hx2, hv0]))
  · let e₂ : EvenHeisProdAbelianExtCarrier F a b := ((0, 1, 0, 0, 0, 0), 0)
    let e₁ : EvenHeisProdAbelianExtCarrier F a b := ((1, 0, 0, 0, 0, 0), 0)
    have hx1 : w.1.1 = 0 := by
      have h := congrArg (fun q : EvenHeisProdAbelianExtCarrier F a b ↦ q.1.2.2.2.1) (hz e₂)
      change w.1.1 * 1 - w.1.2.1 * 0 = 0 at h
      simpa using h
    have hx2 : w.1.2.1 = 0 := by
      have h := congrArg (fun q : EvenHeisProdAbelianExtCarrier F a b ↦ q.1.2.2.2.1) (hz e₁)
      change w.1.1 * 0 - w.1.2.1 * 1 = 0 at h
      simpa using h
    have hz0 : w.1.2.2.2.1 = 0 := by
      have h := congrArg (fun q : EvenHeisProdAbelianExtCarrier F a b ↦ q.1.2.2.2.2.1) (hz e₁)
      change w.1.1 * 0 - w.1.2.2.2.1 * 1 = 0 at h
      simpa using h
    have hu0 : w.1.2.2.1 = 0 := by
      ext i
      have h := congrFun
        (congrArg (fun q : EvenHeisProdAbelianExtCarrier F a b ↦ q.1.2.2.2.2.2) (hz e₂)) i
      change (w.1.1 + w.1.2.1) * 0 - w.1.2.2.1 i * (0 + 1) = 0 at h
      simpa using h
    have hv0 : w.2.1 = 0 := by
      ext j
      have h := congrFun
        (congrArg (fun q : EvenHeisProdAbelianExtCarrier F a b ↦ q.2.2) (hz e₂)) j
      change (w.1.1 + w.1.2.1) * 0 - w.2.1 j * (0 + 1) = 0 at h
      simpa using h
    refine Prod.ext
      (Prod.ext
        (Prod.ext (funext fun k ↦ by fin_cases k; exact hx1)
          (Prod.ext (funext fun k ↦ by fin_cases k; exact hx2) hz0))
        (funext fun k ↦ Fin.elim0 k))
      (Prod.ext hu0 hv0)

private abbrev OddHeisProdAbelianExtCarrier (F : Type*) (a b : ℕ) :=
  (F × (Fin a → F) × (Fin a → F)) × (F × F × (Fin b → F) × F × (Fin b → F))

private def oddHeisProdAbelianExtGrading (F : Type*) [CommRing F] (a b : ℕ) :
    ZMod 2 → Submodule F (OddHeisProdAbelianExtCarrier F a b) :=
  Superalgebra.prodGrading F
    (F × (Fin a → F) × (Fin a → F)) (F × F × (Fin b → F) × F × (Fin b → F))

private instance instDecompositionOddHeisProdAbelianExtGrading
    (F : Type*) [CommRing F] (a b : ℕ) :
    DirectSum.Decomposition (oddHeisProdAbelianExtGrading F a b) :=
  Superalgebra.instDecompositionProdGrading F
    (F × (Fin a → F) × (Fin a → F)) (F × F × (Fin b → F) × F × (Fin b → F))

private def oddHeisProdAbelianExtBracket (F : Type*) [CommRing F] (a b : ℕ) :
    OddHeisProdAbelianExtCarrier F a b →ₗ[F]
    OddHeisProdAbelianExtCarrier F a b →ₗ[F]
    OddHeisProdAbelianExtCarrier F a b :=
  LinearMap.mk₂ F
    (fun p q ↦
      ((0, 0, fun i ↦ p.1.1 * q.1.2.1 i - p.1.2.1 i * q.1.1),
       (0,
        p.1.1 * q.2.1 - p.2.1 * q.1.1,
        0,
        p.1.1 * q.2.2.1 - p.2.2.1 * q.1.1,
        fun j ↦ p.1.1 * q.2.2.2.1 j - p.2.2.2.1 j * q.1.1)))
    (fun _ _ _ ↦ Prod.ext
      (Prod.ext (by simp) (Prod.ext (by simp) (funext fun _ ↦ by simp; ring)))
      (Prod.ext (by simp) (Prod.ext (by simp; ring)
        (Prod.ext (by simp) (Prod.ext (by simp; ring) (funext fun _ ↦ by simp; ring))))))
    (fun _ _ _ ↦ Prod.ext
      (Prod.ext (by simp) (Prod.ext (by simp) (funext fun _ ↦ by simp; ring)))
      (Prod.ext (by simp) (Prod.ext (by simp; ring)
        (Prod.ext (by simp) (Prod.ext (by simp; ring) (funext fun _ ↦ by simp; ring))))))
    (fun _ _ _ ↦ Prod.ext
      (Prod.ext (by simp) (Prod.ext (by simp) (funext fun _ ↦ by simp; ring)))
      (Prod.ext (by simp) (Prod.ext (by simp; ring)
        (Prod.ext (by simp) (Prod.ext (by simp; ring) (funext fun _ ↦ by simp; ring))))))
    (fun _ _ _ ↦ Prod.ext
      (Prod.ext (by simp) (Prod.ext (by simp) (funext fun _ ↦ by simp; ring)))
      (Prod.ext (by simp) (Prod.ext (by simp; ring)
        (Prod.ext (by simp) (Prod.ext (by simp; ring) (funext fun _ ↦ by simp; ring))))))

@[instance_reducible] private def oddHeisProdAbelianExt
    (F : Type*) [CommRing F] (a b : ℕ) :
    LieSuperalgebra F (oddHeisProdAbelianExtGrading F a b) where
  bracket := oddHeisProdAbelianExtBracket F a b
  bracket_mem_grading {i j p q} hp hq := by
    rw [oddHeisProdAbelianExtGrading] at hp hq ⊢
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · have hp2 : p.2 = 0 := (mem_prodGrading_zero_iff F _ _).mp hp
      have hq2 : q.2 = 0 := (mem_prodGrading_zero_iff F _ _).mp hq
      rw [zero_add, mem_prodGrading_zero_iff]
      refine Prod.ext (by simp [oddHeisProdAbelianExtBracket])
        (Prod.ext (by simp [oddHeisProdAbelianExtBracket, hp2, hq2])
          (Prod.ext (by simp [oddHeisProdAbelianExtBracket])
            (Prod.ext (by simp [oddHeisProdAbelianExtBracket, hp2, hq2])
              (funext fun _ ↦ by simp [oddHeisProdAbelianExtBracket, hp2, hq2]))))
    · have hq1 : q.1 = 0 := (mem_prodGrading_one_iff F _ _).mp hq
      rw [zero_add, mem_prodGrading_one_iff]
      refine Prod.ext (by simp [oddHeisProdAbelianExtBracket])
        (Prod.ext (by simp [oddHeisProdAbelianExtBracket])
          (funext fun _ ↦ by simp [oddHeisProdAbelianExtBracket, hq1]))
    · have hp1 : p.1 = 0 := (mem_prodGrading_one_iff F _ _).mp hp
      rw [add_zero, mem_prodGrading_one_iff]
      refine Prod.ext (by simp [oddHeisProdAbelianExtBracket])
        (Prod.ext (by simp [oddHeisProdAbelianExtBracket])
          (funext fun _ ↦ by simp [oddHeisProdAbelianExtBracket, hp1]))
    · have hp1 : p.1 = 0 := (mem_prodGrading_one_iff F _ _).mp hp
      have hq1 : q.1 = 0 := (mem_prodGrading_one_iff F _ _).mp hq
      rw [show (1 : ZMod 2) + 1 = 0 by decide, mem_prodGrading_zero_iff]
      refine Prod.ext (by simp [oddHeisProdAbelianExtBracket])
        (Prod.ext (by simp [oddHeisProdAbelianExtBracket, hp1, hq1])
          (Prod.ext (by simp [oddHeisProdAbelianExtBracket])
            (Prod.ext (by simp [oddHeisProdAbelianExtBracket, hp1, hq1])
              (funext fun _ ↦ by simp [oddHeisProdAbelianExtBracket, hp1, hq1]))))
  bracket_skew {i j p q} hp hq := by
    rw [oddHeisProdAbelianExtGrading] at hp hq
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · have hp2 : p.2 = 0 := (mem_prodGrading_zero_iff F _ _).mp hp
      have hq2 : q.2 = 0 := (mem_prodGrading_zero_iff F _ _).mp hq
      rw [koszulSign_zero_left, one_smul]
      refine Prod.ext
        (Prod.ext (by simp [oddHeisProdAbelianExtBracket])
          (Prod.ext (by simp [oddHeisProdAbelianExtBracket])
            (funext fun _ ↦ by
              simp only [oddHeisProdAbelianExtBracket, LinearMap.mk₂_apply, Prod.neg_mk,
                Pi.neg_apply]
              ring)))
        (Prod.ext (by simp [oddHeisProdAbelianExtBracket])
          (Prod.ext (by simp [oddHeisProdAbelianExtBracket, hp2, hq2])
            (Prod.ext (by simp [oddHeisProdAbelianExtBracket])
              (Prod.ext (by simp [oddHeisProdAbelianExtBracket, hp2, hq2])
                (funext fun _ ↦ by simp [oddHeisProdAbelianExtBracket, hp2, hq2])))))
    · have hp2 : p.2 = 0 := (mem_prodGrading_zero_iff F _ _).mp hp
      have hq1 : q.1 = 0 := (mem_prodGrading_one_iff F _ _).mp hq
      rw [koszulSign_zero_left, one_smul]
      refine Prod.ext
        (Prod.ext (by simp [oddHeisProdAbelianExtBracket])
          (Prod.ext (by simp [oddHeisProdAbelianExtBracket])
            (funext fun _ ↦ by simp [oddHeisProdAbelianExtBracket, hq1])))
        (Prod.ext (by simp [oddHeisProdAbelianExtBracket])
          (Prod.ext (by
            simp only [oddHeisProdAbelianExtBracket, LinearMap.mk₂_apply, Prod.neg_mk, hp2, hq1]
            ring)
            (Prod.ext (by simp [oddHeisProdAbelianExtBracket])
              (Prod.ext (by
                simp only [oddHeisProdAbelianExtBracket, LinearMap.mk₂_apply, Prod.neg_mk, hp2, hq1]
                ring)
                (funext fun _ ↦ by
                  simp only [oddHeisProdAbelianExtBracket, LinearMap.mk₂_apply, Prod.neg_mk,
                    Pi.neg_apply, hp2, hq1]
                  ring)))))
    · have hp1 : p.1 = 0 := (mem_prodGrading_one_iff F _ _).mp hp
      have hq2 : q.2 = 0 := (mem_prodGrading_zero_iff F _ _).mp hq
      rw [koszulSign_zero_right, one_smul]
      refine Prod.ext
        (Prod.ext (by simp [oddHeisProdAbelianExtBracket])
          (Prod.ext (by simp [oddHeisProdAbelianExtBracket])
            (funext fun _ ↦ by simp [oddHeisProdAbelianExtBracket, hp1])))
        (Prod.ext (by simp [oddHeisProdAbelianExtBracket])
          (Prod.ext (by
            simp only [oddHeisProdAbelianExtBracket, LinearMap.mk₂_apply, Prod.neg_mk, hp1, hq2]
            ring)
            (Prod.ext (by simp [oddHeisProdAbelianExtBracket])
              (Prod.ext (by
                simp only [oddHeisProdAbelianExtBracket, LinearMap.mk₂_apply, Prod.neg_mk, hp1, hq2]
                ring)
                (funext fun _ ↦ by
                  simp only [oddHeisProdAbelianExtBracket, LinearMap.mk₂_apply, Prod.neg_mk,
                    Pi.neg_apply, hp1, hq2]
                  ring)))))
    · have hp1 : p.1 = 0 := (mem_prodGrading_one_iff F _ _).mp hp
      have hq1 : q.1 = 0 := (mem_prodGrading_one_iff F _ _).mp hq
      ext k <;> simp [oddHeisProdAbelianExtBracket, hp1, hq1]
  bracket_jacobi {i j p q} r hp hq := by
    rw [oddHeisProdAbelianExtGrading] at hp hq
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · have hp2 : p.2 = 0 := (mem_prodGrading_zero_iff F _ _).mp hp
      have hq2 : q.2 = 0 := (mem_prodGrading_zero_iff F _ _).mp hq
      rw [koszulSign_zero_left, one_smul]
      refine Prod.ext
        (Prod.ext (by simp [oddHeisProdAbelianExtBracket])
          (Prod.ext (by simp [oddHeisProdAbelianExtBracket])
            (funext fun _ ↦ by simp [oddHeisProdAbelianExtBracket])))
        (Prod.ext (by simp [oddHeisProdAbelianExtBracket])
          (Prod.ext (by simp [oddHeisProdAbelianExtBracket, hp2, hq2])
            (Prod.ext (by simp [oddHeisProdAbelianExtBracket])
              (Prod.ext (by
                simp only [oddHeisProdAbelianExtBracket, LinearMap.mk₂_apply,
                  Prod.fst_add, Prod.snd_add, hp2, hq2]
                ring)
                (funext fun _ ↦ by simp [oddHeisProdAbelianExtBracket, hp2, hq2])))))
    · have hq1 : q.1 = 0 := (mem_prodGrading_one_iff F _ _).mp hq
      have hp2 : p.2 = 0 := (mem_prodGrading_zero_iff F _ _).mp hp
      rw [koszulSign_zero_left, one_smul]
      refine Prod.ext
        (Prod.ext (by simp [oddHeisProdAbelianExtBracket])
          (Prod.ext (by simp [oddHeisProdAbelianExtBracket])
            (funext fun _ ↦ by simp [oddHeisProdAbelianExtBracket, hq1])))
        (Prod.ext (by simp [oddHeisProdAbelianExtBracket])
          (Prod.ext (by simp [oddHeisProdAbelianExtBracket, hq1, hp2])
            (Prod.ext (by simp [oddHeisProdAbelianExtBracket])
              (Prod.ext (by
                simp only [oddHeisProdAbelianExtBracket, LinearMap.mk₂_apply,
                  Prod.fst_add, Prod.snd_add, hq1, hp2]
                ring)
                (funext fun _ ↦ by simp [oddHeisProdAbelianExtBracket, hq1, hp2])))))
    · have hp1 : p.1 = 0 := (mem_prodGrading_one_iff F _ _).mp hp
      have hq2 : q.2 = 0 := (mem_prodGrading_zero_iff F _ _).mp hq
      rw [koszulSign_zero_right, one_smul]
      refine Prod.ext
        (Prod.ext (by simp [oddHeisProdAbelianExtBracket])
          (Prod.ext (by simp [oddHeisProdAbelianExtBracket])
            (funext fun _ ↦ by simp [oddHeisProdAbelianExtBracket, hp1])))
        (Prod.ext (by simp [oddHeisProdAbelianExtBracket])
          (Prod.ext (by simp [oddHeisProdAbelianExtBracket, hp1, hq2])
            (Prod.ext (by simp [oddHeisProdAbelianExtBracket])
              (Prod.ext (by
                simp only [oddHeisProdAbelianExtBracket, LinearMap.mk₂_apply,
                  Prod.fst_add, Prod.snd_add, hp1, hq2]
                ring)
                (funext fun _ ↦ by simp [oddHeisProdAbelianExtBracket, hp1, hq2])))))
    · have hp1 : p.1 = 0 := (mem_prodGrading_one_iff F _ _).mp hp
      have hq1 : q.1 = 0 := (mem_prodGrading_one_iff F _ _).mp hq
      ext k <;> simp [oddHeisProdAbelianExtBracket, hp1, hq1]

/-- The direct product `H_1 × A(a | b)` is capable over any field `F`. -/
theorem isCapable_oddHeisenbergModel_one_prod_abelianModel
    (F : Type u) [Field F] (a b : ℕ) :
    let _ := oddHeisenbergModel F 1
    let _ := abelianModel F a b
    let _ := decompositionDirectProdGrading
      (oddHeisenbergGrading F 1) (abelianGrading F a b)
    let _ := prod (oddHeisenbergGrading F 1) (abelianGrading F a b)
    IsCapable.{u} (directProdGrading (oddHeisenbergGrading F 1) (abelianGrading F a b)) := by
  let _ := oddHeisenbergModel F 1
  let _ := abelianModel F a b
  let _ := decompositionDirectProdGrading
    (oddHeisenbergGrading F 1) (abelianGrading F a b)
  let _ := prod (oddHeisenbergGrading F 1) (abelianGrading F a b)
  let _ := oddHeisProdAbelianExt F a b
  let p : Hom _ (oddHeisProdAbelianExtGrading F a b)
      (directProdGrading (oddHeisenbergGrading F 1) (abelianGrading F a b)) :=
    { toLinearMap :=
        { toFun := fun w ↦
            ((fun _ ↦ w.1.1, (fun _ ↦ w.2.1, w.2.2.1)), (w.1.2.1, w.2.2.2.1))
          map_add' := fun _ _ ↦ Prod.ext
            (Prod.ext (funext fun _ ↦ rfl) (Prod.ext (funext fun _ ↦ rfl) rfl))
            (Prod.ext rfl rfl)
          map_smul' := fun _ _ ↦ Prod.ext
            (Prod.ext (funext fun _ ↦ rfl) (Prod.ext (funext fun _ ↦ rfl) rfl))
            (Prod.ext rfl rfl) }
      map_mem' := LieSuperalgebra.map_mem_of_add_zero fun i w hw ↦ by
        rw [add_zero, mem_directProdGrading_iff, oddHeisenbergGrading_def, abelianGrading_def]
        rw [oddHeisProdAbelianExtGrading] at hw
        rcases eq_zero_or_eq_one i with rfl | rfl
        · rw [mem_prodGrading_zero_iff] at hw
          refine ⟨?_, ?_⟩
          · rw [mem_prodGrading_zero_iff]
            exact Prod.ext (funext fun _ ↦ congrArg Prod.fst hw) (congrArg (fun q ↦ q.2.1) hw)
          · rw [mem_prodGrading_zero_iff]
            exact congrArg (fun q ↦ q.2.2.1) hw
        · rw [mem_prodGrading_one_iff] at hw
          refine ⟨?_, ?_⟩
          · rw [mem_prodGrading_one_iff]
            exact funext fun _ ↦ congrArg Prod.fst hw
          · rw [mem_prodGrading_one_iff]
            exact congrArg (fun q ↦ q.2.1) hw
      map_bracket' := fun w₁ w₂ ↦ by
        rw [prod_bracket_apply, oddHeisenbergModel_bracket_apply, abelianModel_bracket_apply]
        change ((fun _ ↦ (0 : F), (fun _ ↦ (0 : F), w₁.1.1 * w₂.2.1 - w₁.2.1 * w₂.1.1)), (0, 0)) =
          ((0, (0, ∑ j : Fin 1, (w₁.1.1 * w₂.2.1 - w₂.1.1 * w₁.2.1))), 0)
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
        refine Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) rfl
        ring }
  refine isCapable_of_surjective_ker_eq_center p
    (fun y ↦ ⟨((y.1.1 0, y.2.1, 0), (y.1.2.1 0, y.1.2.2, y.2.2, 0, 0)),
      Prod.ext
        (Prod.ext (funext fun k ↦ by fin_cases k; rfl)
          (Prod.ext (funext fun k ↦ by fin_cases k; rfl) rfl))
        (Prod.ext rfl rfl)⟩) ?_
  ext w
  rw [Hom.mem_kerSubmodule_iff, mem_centerSubmodule_iff]
  refine ⟨fun hp v ↦ ?_, fun hz ↦ ?_⟩
  · have hx : w.1.1 = 0 := congrFun (congrArg (fun q ↦ q.1.1) hp) 0
    have hy : w.2.1 = 0 := congrFun (congrArg (fun q ↦ q.1.2.1) hp) 0
    have hz0 : w.2.2.1 = 0 := congrArg (fun q ↦ q.1.2.2) hp
    have hu0 : w.1.2.1 = 0 := congrArg (fun q ↦ q.2.1) hp
    have hv0 : w.2.2.2.1 = 0 := congrArg (fun q ↦ q.2.2) hp
    change ((0, 0, fun i ↦ w.1.1 * v.1.2.1 i - w.1.2.1 i * v.1.1),
       (0, w.1.1 * v.2.1 - w.2.1 * v.1.1, 0, w.1.1 * v.2.2.1 - w.2.2.1 * v.1.1,
        fun j ↦ w.1.1 * v.2.2.2.1 j - w.2.2.2.1 j * v.1.1)) = 0
    refine Prod.ext
      (Prod.ext rfl (Prod.ext rfl (funext fun _ ↦ by simp [hx, hu0])))
      (Prod.ext rfl (Prod.ext (by simp [hx, hy])
        (Prod.ext rfl (Prod.ext (by simp [hx, hz0]) (funext fun _ ↦ by simp [hx, hv0])))))
  · let gx : OddHeisProdAbelianExtCarrier F a b := ((1, 0, 0), 0)
    let gy : OddHeisProdAbelianExtCarrier F a b := (0, (1, 0, 0, 0, 0))
    have hx : w.1.1 = 0 := by
      have h := congrArg (fun q : OddHeisProdAbelianExtCarrier F a b ↦ q.2.2.1) (hz gy)
      change w.1.1 * 1 - w.2.1 * 0 = 0 at h
      simpa using h
    have hy : w.2.1 = 0 := by
      have h := congrArg (fun q : OddHeisProdAbelianExtCarrier F a b ↦ q.2.2.1) (hz gx)
      change w.1.1 * 0 - w.2.1 * 1 = 0 at h
      simpa using h
    have hz0 : w.2.2.1 = 0 := by
      have h := congrArg (fun q : OddHeisProdAbelianExtCarrier F a b ↦ q.2.2.2.2.1) (hz gx)
      change w.1.1 * 0 - w.2.2.1 * 1 = 0 at h
      simpa using h
    have hu0 : w.1.2.1 = 0 := by
      ext i
      have h := congrFun
        (congrArg (fun q : OddHeisProdAbelianExtCarrier F a b ↦ q.1.2.2) (hz gx)) i
      change w.1.1 * 0 - w.1.2.1 i * 1 = 0 at h
      simpa using h
    have hv0 : w.2.2.2.1 = 0 := by
      ext j
      have h := congrFun
        (congrArg (fun q : OddHeisProdAbelianExtCarrier F a b ↦ q.2.2.2.2.2) (hz gx)) j
      change w.1.1 * 0 - w.2.2.2.1 j * 1 = 0 at h
      simpa using h
    refine Prod.ext
      (Prod.ext (funext fun k ↦ by fin_cases k; exact hx)
        (Prod.ext (funext fun k ↦ by fin_cases k; exact hy) hz0))
      (Prod.ext hu0 hv0)

end CapabilitySufficiency

end Papers.arxiv_2303_15088
