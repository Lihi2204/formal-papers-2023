module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Z. Araghi Rostami, P. Niroomand, "On the
   Schur multipliers of Lie superalgebras of maximal class", arXiv:2309.05415v2,
   https://arxiv.org/abs/2309.05415v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2309_05415/README.md.
-/

public import Papers.arxiv_2309_05415.TableAlgebrasBase

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Table 1–2 Lie Superalgebras (`L_{1,2}^{(3)}`, `L_{1,2}^{(1)}`, `L_{1,2}^{(2)}`, `L_{1,3}^{(5)}`)

This module constructs concrete `ℝ`-Lie superalgebras and computes their derived submodules,
nilpotency classes, graded `LieSuperalgebra.Equiv` Schur multiplier isomorphisms `M(L) ≃ A(p | q)`,
`schurSuperDim`, `schurDim`, `sInvariant`, and `tInvariant` for all Table 1 (`(1 | 2)`) and
Table 2 (`(1 | 3)`) Lie superalgebras.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source correspondence
- `main.tex` (`arXiv:2309.05415v2`): Table 1 (`L194-207`), Table 2
  (`L209-220`), Theorem `t` / Table 7 (`L290-330`), and Table 8 (`L336-366`).

## Formalization notes
- `main.tex:202`: Table 1 prints `[\alpha, \beta] = \alpha` for `L_{1,2}^{(3)}`, which is not
  `ZMod 2`-graded (`|\alpha| + |\beta| = 0 ≠ |\alpha|`). In Backhouse's classification and the
  paper's proof of Theorem `t` (`main.tex:322`), the intended relation is `[a, \beta] = \alpha`.
-/

public section

namespace Papers.arxiv_2309_05415

open Superalgebra LieSuperalgebra

private lemma zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

/-! ### Table 1: `(1 | 2)` Lie superalgebras `L_{1,2}^{(3)}`, `L_{1,2}^{(1)}`, `L_{1,2}^{(2)}` -/

section Table1

private def l12_3_b01 : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
  mkPiBilinear (fun x u k ↦ if k = 0 then x 0 * u 1 else 0)
    (fun _ _ _ _ ↦ by simp only [Pi.add_apply]; split_ifs <;> ring)
    (fun _ _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring)
    (fun _ _ _ _ ↦ by simp only [Pi.add_apply]; split_ifs <;> ring)
    (fun _ _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring)

private lemma l12_3_b01_apply (x : Fin 1 → ℝ) (u : Fin 2 → ℝ) (k : Fin 2) :
    l12_3_b01 x u k = if k = 0 then x 0 * u 1 else 0 := by
  simp [l12_3_b01]

/-- Table 1 (`L202`, corrected from ungraded typo `[α, β] = α` per `main.tex:322`):
`L_{1,2}^{(3)}` of superdimension `(1 | 2)` with `[a, β] = α`. -/
@[instance_reducible]
def l12_3Lie : LieSuperalgebra ℝ (abelianGrading ℝ 1 2) :=
  mkZeroEvenLieSuperalgebra l12_3_b01 0
    (fun _ _ ↦ by simp)
    (fun _ _ _ ↦ funext fun k ↦ by rcases fin2_cases k with rfl | rfl <;> simp [l12_3_b01_apply])
    (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp)

@[simp]
theorem l12_3Lie_bracket (x y : (Fin 1 → ℝ) × (Fin 2 → ℝ)) :
    l12_3Lie.bracket x y =
      (0, fun k ↦ if k = 0 then x.1 0 * y.2 1 - y.1 0 * x.2 1 else 0) := by
  rw [l12_3Lie, mkZeroEvenLieSuperalgebra_bracket, mkTableBracket_apply]
  refine Prod.ext (funext fun i ↦ by simp) (funext fun k ↦ ?_)
  rcases fin2_cases k with rfl | rfl <;> simp [l12_3_b01_apply]

private lemma l12_3_br_a_beta :
    l12_3Lie.bracket (ev ℝ 0) (od ℝ 1) = (od ℝ 0 : (Fin 1 → ℝ) × (Fin 2 → ℝ)) := by
  rw [l12_3Lie_bracket]
  refine Prod.ext (funext fun _ ↦ by simp) (funext fun k ↦ ?_)
  rcases fin2_cases k with rfl | rfl <;> simp

private lemma l12_3_br_a_alpha :
    l12_3Lie.bracket (ev ℝ 0) (od ℝ 0) = (0 : (Fin 1 → ℝ) × (Fin 2 → ℝ)) := by
  rw [l12_3Lie_bracket]
  refine Prod.ext (funext fun _ ↦ by simp) (funext fun k ↦ ?_)
  rcases fin2_cases k with rfl | rfl <;> simp

private noncomputable def l12_3_u :
    let _ := l12_3Lie
    Fin 1 → SuperExteriorSquare ℝ (abelianGrading ℝ 1 2) :=
  let _ := l12_3Lie
  ![superWedge (abelianGrading ℝ 1 2) (od ℝ 1) (od ℝ 1)]

private noncomputable def l12_3_v :
    let _ := l12_3Lie
    Fin 1 → SuperExteriorSquare ℝ (abelianGrading ℝ 1 2) :=
  let _ := l12_3Lie
  ![superWedge (abelianGrading ℝ 1 2) (ev ℝ 0) (od ℝ 0)]

private noncomputable def l12_3_s :
    let _ := l12_3Lie
    Fin 1 → SuperExteriorSquare ℝ (abelianGrading ℝ 1 2) :=
  let _ := l12_3Lie
  ![superWedge (abelianGrading ℝ 1 2) (ev ℝ 0) (od ℝ 1)]

private lemma l12_3_u_0 :
    let _ := l12_3Lie
    l12_3_u 0 = superWedge (abelianGrading ℝ 1 2) (od ℝ 1) (od ℝ 1) :=
  let _ := l12_3Lie; rfl

private lemma l12_3_v_0 :
    let _ := l12_3Lie
    l12_3_v 0 = superWedge (abelianGrading ℝ 1 2) (ev ℝ 0) (od ℝ 0) :=
  let _ := l12_3Lie; rfl

private lemma l12_3_s_0 :
    let _ := l12_3Lie
    l12_3_s 0 = superWedge (abelianGrading ℝ 1 2) (ev ℝ 0) (od ℝ 1) :=
  let _ := l12_3Lie; rfl

private lemma l12_3_kappa_s0 :
    let _ := l12_3Lie
    exteriorKappa (abelianGrading ℝ 1 2) (l12_3_s 0) = od ℝ 0 := by
  let _ := l12_3Lie; dsimp only; rw [l12_3_s_0, exteriorKappa_superWedge]; exact l12_3_br_a_beta

private def l12_3_alpha : Fin 1 → (Fin 1 → ℝ) × (Fin 2 → ℝ) →ₗ[ℝ] ℝ := ![sndCoord ℝ 0]
private lemma l12_3_alpha_0 : l12_3_alpha 0 = sndCoord ℝ 0 := by rfl

private lemma l12_3_u_ker (i : Fin 1) :
    let _ := l12_3Lie
    exteriorKappa (abelianGrading ℝ 1 2) (l12_3_u i) = 0 := by
  let _ := l12_3Lie; dsimp only
  obtain rfl := Fin.eq_zero i
  rw [l12_3_u_0, exteriorKappa_superWedge, l12_3Lie_bracket]
  exact Prod.ext rfl (funext fun _ ↦ by simp)

private lemma l12_3_v_ker (j : Fin 1) :
    let _ := l12_3Lie
    exteriorKappa (abelianGrading ℝ 1 2) (l12_3_v j) = 0 := by
  let _ := l12_3Lie; dsimp only
  obtain rfl := Fin.eq_zero j; rw [l12_3_v_0, exteriorKappa_superWedge]; exact l12_3_br_a_alpha

private noncomputable def l12_3_Phi :
    let _ := l12_3Lie
    Fin 1 → SuperExteriorSquare ℝ (abelianGrading ℝ 1 2) →ₗ[ℝ] ℝ :=
  let _ := l12_3Lie
  ![evenCocycleLift 0 l12_3_b01 0 l12_3Lie
    (fun x y ↦ by rw [l12_3Lie, mkZeroEvenLieSuperalgebra_bracket]) 0
    (mkFormBilinear (fun u v ↦ u 1 * v 1)
      (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
      (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
      (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
      (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring))
    (fun _ _ ↦ by simp) (fun _ ↦ by simp) (fun _ _ ↦ by simp only [mkFormBilinear_apply]; ring)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp [mkFormBilinear_apply, l12_3_b01_apply])]

private noncomputable def l12_3_Psi :
    let _ := l12_3Lie
    Fin 1 → SuperExteriorSquare ℝ (abelianGrading ℝ 1 2) →ₗ[ℝ] ℝ :=
  let _ := l12_3Lie
  ![oddCocycleLift 0 l12_3_b01 0 l12_3Lie
    (fun x y ↦ by rw [l12_3Lie, mkZeroEvenLieSuperalgebra_bracket]) (fun _ _ ↦ by simp)
    (mkFormBilinear (fun x u ↦ x 0 * u 0)
      (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
      (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
      (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
      (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring))
    (fun _ _ _ ↦ by simp [mkFormBilinear_apply, l12_3_b01_apply]; ring) (fun _ _ _ ↦ by simp)]

private lemma l12_3_hspan (x y : (Fin 1 → ℝ) × (Fin 2 → ℝ)) :
    let _ := l12_3Lie
    superWedge (abelianGrading ℝ 1 2) x y ∈
      Submodule.span ℝ (Set.range l12_3_u ∪ Set.range l12_3_v ∪ Set.range l12_3_s) := by
  let _ := l12_3Lie; dsimp only
  refine span_superWedge_of_ev_od (K := ℝ) (m := 1) (n := 2) _ ?_ ?_ ?_ x y
  · intro i j hij; omega
  · intro i b
    obtain rfl := Fin.eq_zero i
    rcases fin2_cases b with rfl | rfl
    · rw [← l12_3_v_0]; exact Submodule.subset_span (Or.inl (Or.inr ⟨0, rfl⟩))
    · rw [← l12_3_s_0]; exact Submodule.subset_span (Or.inr ⟨0, rfl⟩)
  · intro a b hab
    rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl
    · have h0 : superWedge (abelianGrading ℝ 1 2) (od ℝ 0) (od ℝ 0) = 0 := by
        have hjac := superWedge_jacobi (abelianGrading ℝ 1 2) (od ℝ 0)
          (ev_mem_zero ℝ 0) (od_mem_one ℝ 1)
        have hbr1 : l12_3Lie.bracket (od ℝ 1) (od ℝ 0) = 0 := by
          rw [l12_3Lie_bracket]; exact Prod.ext rfl (funext fun _ ↦ by simp)
        rw [l12_3_br_a_beta, hbr1, l12_3_br_a_alpha, map_zero, map_zero, smul_zero, sub_self]
          at hjac
        exact hjac
      rw [h0]; exact zero_mem _
    · have hjac := superWedge_jacobi (abelianGrading ℝ 1 2) (od ℝ 1)
        (ev_mem_zero ℝ 0) (od_mem_one ℝ 1)
      have hbr1 : l12_3Lie.bracket (od ℝ 1) (od ℝ 1) = 0 := by
        rw [l12_3Lie_bracket]; exact Prod.ext rfl (funext fun _ ↦ by simp)
      rw [l12_3_br_a_beta, hbr1, map_zero, koszulSign_zero_left, one_smul, zero_sub,
        superWedge_skew_oo _ (od_mem_one ℝ 1) (od_mem_one ℝ 0)] at hjac
      rw [superWedge_eq_zero_of_eq_neg _ hjac]; exact zero_mem _
    · omega
    · rw [← l12_3_u_0]; exact Submodule.subset_span (Or.inl (Or.inl ⟨0, rfl⟩))

private lemma l12_3_hα_s (l₁ l₂ : Fin 1) :
    let _ := l12_3Lie
    l12_3_alpha l₁ (exteriorKappa (abelianGrading ℝ 1 2) (l12_3_s l₂)) =
      if l₁ = l₂ then 1 else 0 := by
  let _ := l12_3Lie; dsimp only
  obtain rfl := Fin.eq_zero l₁; obtain rfl := Fin.eq_zero l₂
  rw [l12_3_alpha_0, l12_3_kappa_s0]; simp

/-- Schur multiplier isomorphism `M(L_{1,2}^{(3)}) ≃ A(1 | 1)`. -/
noncomputable def l12_3_schurEquiv :
    let _ := l12_3Lie
    let _ := decompositionSchurMultiplier (abelianGrading ℝ 1 2)
    let _ := schurMultiplierLieSuperalgebra (abelianGrading ℝ 1 2)
    let _ := abelianModel ℝ 1 1
    LieSuperalgebra.Equiv ℝ (schurMultiplierGrading ℝ (abelianGrading ℝ 1 2))
      (abelianGrading ℝ 1 1) :=
  let _ := l12_3Lie
  schurBasisEquivAbelian (abelianGrading ℝ 1 2) l12_3_u l12_3_v l12_3_s
    l12_3_Phi l12_3_Psi l12_3_alpha
    (fun i ↦ by
      obtain rfl := Fin.eq_zero i; rw [l12_3_u_0]
      simpa [zmod2_one_add_one] using superWedge_mem_grading (abelianGrading ℝ 1 2)
        (od_mem_one ℝ 1) (od_mem_one ℝ 1))
    (fun j ↦ by
      obtain rfl := Fin.eq_zero j; rw [l12_3_v_0]
      simpa using superWedge_mem_grading (abelianGrading ℝ 1 2)
        (ev_mem_zero ℝ 0) (od_mem_one ℝ 0))
    l12_3_u_ker l12_3_v_ker l12_3_hspan
    (fun i₁ i₂ ↦ by
      obtain rfl := Fin.eq_zero i₁; obtain rfl := Fin.eq_zero i₂
      change l12_3_Phi 0 (l12_3_u 0) = 1; rw [l12_3_u_0]
      change evenCocycleLift _ _ _ _ _ _ _ _ _ _ _ _ (superWedge _ _ _) = 1
      rw [evenCocycleLift_superWedge]; simp)
    (fun i j ↦ by
      obtain rfl := Fin.eq_zero i; obtain rfl := Fin.eq_zero j
      change l12_3_Phi 0 (l12_3_v 0) = 0; rw [l12_3_v_0]
      change evenCocycleLift _ _ _ _ _ _ _ _ _ _ _ _ (superWedge _ _ _) = 0
      rw [evenCocycleLift_superWedge]; simp)
    (fun j i ↦ by
      obtain rfl := Fin.eq_zero j; obtain rfl := Fin.eq_zero i
      change l12_3_Psi 0 (l12_3_u 0) = 0; rw [l12_3_u_0]
      change oddCocycleLift _ _ _ _ _ _ _ _ _ (superWedge _ _ _) = 0
      rw [oddCocycleLift_superWedge]; simp)
    (fun j₁ j₂ ↦ by
      obtain rfl := Fin.eq_zero j₁; obtain rfl := Fin.eq_zero j₂
      change l12_3_Psi 0 (l12_3_v 0) = 1; rw [l12_3_v_0]
      change oddCocycleLift _ _ _ _ _ _ _ _ _ (superWedge _ _ _) = 1
      rw [oddCocycleLift_superWedge]; simp)
    l12_3_hα_s

theorem l12_3_schurSuperDim :
    let _ := l12_3Lie
    schurSuperDim (abelianGrading ℝ 1 2) = (1, 1) :=
  let _ := l12_3Lie
  schurSuperDim_eq_of_equiv _ l12_3_schurEquiv

theorem l12_3_schurDim :
    let _ := l12_3Lie
    schurDim (abelianGrading ℝ 1 2) = 2 :=
  let _ := l12_3Lie
  schurDim_eq_of_equiv _ l12_3_schurEquiv

theorem l12_3_derivedSubmodule :
    let _ := l12_3Lie
    derivedSubmodule (abelianGrading ℝ 1 2) = Submodule.span ℝ {od ℝ 0} := by
  let _ := l12_3Lie; dsimp only
  rw [derivedSubmodule_eq_span_of_schurBasis (abelianGrading ℝ 1 2)
    l12_3_u l12_3_v l12_3_s l12_3_u_ker l12_3_v_ker
    (fun l ↦ by
      obtain rfl := Fin.eq_zero l; rw [l12_3_s_0, exteriorKappa_superWedge]
      exact bracket_mem_derivedSubmodule _ _ _)
    l12_3_hspan]
  congr 1; ext z
  simp only [Set.mem_range, Set.mem_singleton_iff]
  constructor
  · rintro ⟨l, rfl⟩; obtain rfl := Fin.eq_zero l; exact l12_3_kappa_s0
  · rintro rfl; exact ⟨0, l12_3_kappa_s0⟩

theorem l12_3_finrank_derived :
    let _ := l12_3Lie
    Module.finrank ℝ ↥(derivedSubmodule (abelianGrading ℝ 1 2)) = 1 :=
  let _ := l12_3Lie
  finrank_derivedSubmodule_eq_of_schurBasis (abelianGrading ℝ 1 2)
    l12_3_u l12_3_v l12_3_s l12_3_alpha l12_3_u_ker l12_3_v_ker
    (fun l ↦ by
      obtain rfl := Fin.eq_zero l; rw [l12_3_s_0, exteriorKappa_superWedge]
      exact bracket_mem_derivedSubmodule _ _ _)
    l12_3_hspan l12_3_hα_s

theorem l12_3_hasNilpotencyClass :
    let _ := l12_3Lie
    HasNilpotencyClass (abelianGrading ℝ 1 2) 2 := by
  let _ := l12_3Lie; dsimp only
  refine hasNilpotencyClass_two_of_span (abelianGrading ℝ 1 2) l12_3_derivedSubmodule
    (fun a ha y ↦ ?_) (Set.mem_singleton (od ℝ 0)) (od_ne_zero ℝ 0)
  rw [Set.mem_singleton_iff] at ha; subst ha
  rw [l12_3Lie_bracket]
  exact Prod.ext rfl (funext fun k ↦ by rcases fin2_cases k with rfl | rfl <;> simp)

theorem l12_3_isNilpotent :
    let _ := l12_3Lie
    IsNilpotent (abelianGrading ℝ 1 2) :=
  let _ := l12_3Lie
  l12_3_hasNilpotencyClass.isNilpotent

theorem l12_3_isMaximalClass :
    let _ := l12_3Lie
    IsMaximalClass (abelianGrading ℝ 1 2) :=
  let _ := l12_3Lie
  isMaximalClass_of_finrank (abelianGrading ℝ 1 2)
    (finrank_abelianGrading_zero ℝ 1 2) (finrank_abelianGrading_one ℝ 1 2) l12_3_finrank_derived rfl

theorem l12_3_isStrictMaximalClass :
    let _ := l12_3Lie
    IsStrictMaximalClass (abelianGrading ℝ 1 2) :=
  let _ := l12_3Lie
  isStrictMaximalClass_of_class (abelianGrading ℝ 1 2)
    (finrank_abelianGrading_zero ℝ 1 2) (finrank_abelianGrading_one ℝ 1 2)
    l12_3_hasNilpotencyClass rfl

theorem l12_3_sInvariant :
    let _ := l12_3Lie
    sInvariant (abelianGrading ℝ 1 2) = 2 := by
  let _ := l12_3Lie; dsimp only
  rw [sInvariant_eq_of_dim (abelianGrading ℝ 1 2)
    (finrank_abelianGrading_zero ℝ 1 2) (finrank_abelianGrading_one ℝ 1 2) l12_3_schurDim]
  norm_num

/-! #### Table 1 (`L_{1,2}^{(1)}`, `(1 | 2)`, `[α, α] = a, [β, β] = a`) -/

private def l12_1_b11 : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ) :=
  mkPiBilinear (fun u v _ ↦ u 0 * v 0 + u 1 * v 1)
    (fun _ _ _ _ ↦ by simp only [Pi.add_apply]; ring)
    (fun _ _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ _ ↦ by simp only [Pi.add_apply]; ring)
    (fun _ _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)

private lemma l12_1_b11_apply (u v : Fin 2 → ℝ) (i : Fin 1) :
    l12_1_b11 u v i = u 0 * v 0 + u 1 * v 1 := by
  simp [l12_1_b11]

/-- Table 1 (`L204`): `L_{1,2}^{(1)}` of superdimension `(1 | 2)` with `[α, α] = a`,
`[β, β] = a`. -/
@[instance_reducible]
def l12_1Lie : LieSuperalgebra ℝ (abelianGrading ℝ 1 2) :=
  mkZeroEvenLieSuperalgebra 0 l12_1_b11
    (fun _ _ ↦ funext fun _ ↦ by simp only [l12_1_b11_apply]; ring)
    (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ funext fun _ ↦ by simp)
    (fun _ _ _ ↦ by simp)

@[simp]
theorem l12_1Lie_bracket (x y : (Fin 1 → ℝ) × (Fin 2 → ℝ)) :
    l12_1Lie.bracket x y = (fun _ ↦ x.2 0 * y.2 0 + x.2 1 * y.2 1, 0) := by
  rw [l12_1Lie, mkZeroEvenLieSuperalgebra_bracket, mkTableBracket_apply]
  refine Prod.ext (funext fun _ ↦ by simp [l12_1_b11_apply]) (funext fun _ ↦ by simp)

private lemma l12_1_br_od0_od0 :
    l12_1Lie.bracket (od ℝ 0) (od ℝ 0) = (ev ℝ 0 : (Fin 1 → ℝ) × (Fin 2 → ℝ)) := by
  rw [l12_1Lie_bracket]
  refine Prod.ext (funext fun i ↦ ?_) (funext fun _ ↦ by simp)
  obtain rfl := Fin.eq_zero i; simp

private lemma l12_1_br_od1_od1 :
    l12_1Lie.bracket (od ℝ 1) (od ℝ 1) = (ev ℝ 0 : (Fin 1 → ℝ) × (Fin 2 → ℝ)) := by
  rw [l12_1Lie_bracket]
  refine Prod.ext (funext fun i ↦ ?_) (funext fun _ ↦ by simp)
  obtain rfl := Fin.eq_zero i; simp

private noncomputable def l12_1_u :
    let _ := l12_1Lie
    Fin 2 → SuperExteriorSquare ℝ (abelianGrading ℝ 1 2) :=
  let _ := l12_1Lie
  ![superWedge (abelianGrading ℝ 1 2) (od ℝ 0) (od ℝ 1),
    superWedge (abelianGrading ℝ 1 2) (od ℝ 1) (od ℝ 1) -
      superWedge (abelianGrading ℝ 1 2) (od ℝ 0) (od ℝ 0)]

private noncomputable def l12_1_s :
    let _ := l12_1Lie
    Fin 1 → SuperExteriorSquare ℝ (abelianGrading ℝ 1 2) :=
  let _ := l12_1Lie
  ![superWedge (abelianGrading ℝ 1 2) (od ℝ 0) (od ℝ 0)]

private lemma l12_1_u_0 :
    let _ := l12_1Lie
    l12_1_u 0 = superWedge (abelianGrading ℝ 1 2) (od ℝ 0) (od ℝ 1) :=
  let _ := l12_1Lie; rfl

private lemma l12_1_u_1 :
    let _ := l12_1Lie
    l12_1_u 1 = superWedge (abelianGrading ℝ 1 2) (od ℝ 1) (od ℝ 1) -
      superWedge (abelianGrading ℝ 1 2) (od ℝ 0) (od ℝ 0) :=
  let _ := l12_1Lie; rfl

private lemma l12_1_s_0 :
    let _ := l12_1Lie
    l12_1_s 0 = superWedge (abelianGrading ℝ 1 2) (od ℝ 0) (od ℝ 0) :=
  let _ := l12_1Lie; rfl

private lemma l12_1_kappa_s0 :
    let _ := l12_1Lie
    exteriorKappa (abelianGrading ℝ 1 2) (l12_1_s 0) = ev ℝ 0 := by
  let _ := l12_1Lie; dsimp only; rw [l12_1_s_0, exteriorKappa_superWedge]; exact l12_1_br_od0_od0

private def l12_1_alpha : Fin 1 → (Fin 1 → ℝ) × (Fin 2 → ℝ) →ₗ[ℝ] ℝ := ![fstCoord ℝ 0]
private lemma l12_1_alpha_0 : l12_1_alpha 0 = fstCoord ℝ 0 := by rfl

private lemma l12_1_u_ker (i : Fin 2) :
    let _ := l12_1Lie
    exteriorKappa (abelianGrading ℝ 1 2) (l12_1_u i) = 0 := by
  let _ := l12_1Lie; dsimp only
  rcases fin2_cases i with rfl | rfl
  · rw [l12_1_u_0, exteriorKappa_superWedge, l12_1Lie_bracket]
    exact Prod.ext (funext fun _ ↦ by simp) rfl
  · rw [l12_1_u_1, map_sub, exteriorKappa_superWedge, exteriorKappa_superWedge,
      l12_1_br_od1_od1, l12_1_br_od0_od0, sub_self]

private noncomputable def l12_1_Phi :
    let _ := l12_1Lie
    Fin 2 → SuperExteriorSquare ℝ (abelianGrading ℝ 1 2) →ₗ[ℝ] ℝ :=
  let _ := l12_1Lie
  ![evenCocycleLift 0 0 l12_1_b11 l12_1Lie
      (fun x y ↦ by rw [l12_1Lie, mkZeroEvenLieSuperalgebra_bracket]) 0
      (mkFormBilinear (fun u v ↦ u 0 * v 1 + u 1 * v 0)
        (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
        (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
        (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
        (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring))
      (fun _ _ ↦ by simp) (fun _ ↦ by simp) (fun _ _ ↦ by simp only [mkFormBilinear_apply]; ring)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp),
    evenCocycleLift 0 0 l12_1_b11 l12_1Lie
      (fun x y ↦ by rw [l12_1Lie, mkZeroEvenLieSuperalgebra_bracket]) 0
      (mkFormBilinear (fun u v ↦ u 1 * v 1)
        (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
        (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
        (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
        (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring))
      (fun _ _ ↦ by simp) (fun _ ↦ by simp) (fun _ _ ↦ by simp only [mkFormBilinear_apply]; ring)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)]

private lemma l12_1_hspan (x y : (Fin 1 → ℝ) × (Fin 2 → ℝ)) :
    let _ := l12_1Lie
    superWedge (abelianGrading ℝ 1 2) x y ∈
      Submodule.span ℝ (Set.range l12_1_u ∪ Set.range (Fin.elim0 : Fin 0 → _) ∪
        Set.range l12_1_s) := by
  let _ := l12_1Lie; dsimp only
  refine span_superWedge_of_ev_od (K := ℝ) (m := 1) (n := 2) _ ?_ ?_ ?_ x y
  · intro i j hij; omega
  · intro i b
    obtain rfl := Fin.eq_zero i
    rcases fin2_cases b with rfl | rfl
    · have h0 : superWedge (abelianGrading ℝ 1 2) (ev ℝ 0) (od ℝ 0) = 0 := by
        rw [← l12_1_br_od0_od0]
        exact superWedge_bracket_self_self_eq_zero _ (od_mem_one ℝ 0)
      rw [h0]; exact zero_mem _
    · have h0 : superWedge (abelianGrading ℝ 1 2) (ev ℝ 0) (od ℝ 1) = 0 := by
        rw [← l12_1_br_od1_od1]
        exact superWedge_bracket_self_self_eq_zero _ (od_mem_one ℝ 1)
      rw [h0]; exact zero_mem _
  · intro a b hab
    rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl
    · rw [← l12_1_s_0]; exact Submodule.subset_span (Or.inr ⟨0, rfl⟩)
    · rw [← l12_1_u_0]; exact Submodule.subset_span (Or.inl (Or.inl ⟨0, rfl⟩))
    · omega
    · have heq : superWedge (abelianGrading ℝ 1 2) (od ℝ 1) (od ℝ 1) =
          l12_1_u 1 + l12_1_s 0 := by
        rw [l12_1_u_1, l12_1_s_0, sub_add_cancel]
      rw [heq]
      exact add_mem (Submodule.subset_span (Or.inl (Or.inl ⟨1, rfl⟩)))
        (Submodule.subset_span (Or.inr ⟨0, rfl⟩))

private lemma l12_1_hα_s (l₁ l₂ : Fin 1) :
    let _ := l12_1Lie
    l12_1_alpha l₁ (exteriorKappa (abelianGrading ℝ 1 2) (l12_1_s l₂)) =
      if l₁ = l₂ then 1 else 0 := by
  let _ := l12_1Lie; dsimp only
  obtain rfl := Fin.eq_zero l₁; obtain rfl := Fin.eq_zero l₂
  rw [l12_1_alpha_0, l12_1_kappa_s0]; simp

/-- Schur multiplier isomorphism `M(L_{1,2}^{(1)}) ≃ A(2 | 0)`. -/
noncomputable def l12_1_schurEquiv :
    let _ := l12_1Lie
    let _ := decompositionSchurMultiplier (abelianGrading ℝ 1 2)
    let _ := schurMultiplierLieSuperalgebra (abelianGrading ℝ 1 2)
    let _ := abelianModel ℝ 2 0
    LieSuperalgebra.Equiv ℝ (schurMultiplierGrading ℝ (abelianGrading ℝ 1 2))
      (abelianGrading ℝ 2 0) :=
  let _ := l12_1Lie
  schurBasisEquivAbelian (abelianGrading ℝ 1 2) l12_1_u Fin.elim0 l12_1_s
    l12_1_Phi Fin.elim0 l12_1_alpha
    (fun i ↦ by
      rcases fin2_cases i with rfl | rfl
      · rw [l12_1_u_0]
        simpa [zmod2_one_add_one] using superWedge_mem_grading (abelianGrading ℝ 1 2)
          (od_mem_one ℝ 0) (od_mem_one ℝ 1)
      · rw [l12_1_u_1]
        exact sub_mem
          (by
            simpa [zmod2_one_add_one] using superWedge_mem_grading (abelianGrading ℝ 1 2)
              (od_mem_one ℝ 1) (od_mem_one ℝ 1))
          (by
            simpa [zmod2_one_add_one] using superWedge_mem_grading (abelianGrading ℝ 1 2)
              (od_mem_one ℝ 0) (od_mem_one ℝ 0)))
    (fun j ↦ Fin.elim0 j) l12_1_u_ker (fun j ↦ Fin.elim0 j) l12_1_hspan
    (fun i₁ i₂ ↦ by
      rcases fin2_cases i₁ with rfl | rfl <;> rcases fin2_cases i₂ with rfl | rfl
      · change l12_1_Phi 0 (l12_1_u 0) = 1; rw [l12_1_u_0]
        change evenCocycleLift _ _ _ _ _ _ _ _ _ _ _ _ (superWedge _ _ _) = 1
        rw [evenCocycleLift_superWedge]; simp
      · change l12_1_Phi 0 (l12_1_u 1) = 0; rw [l12_1_u_1, map_sub]
        change evenCocycleLift _ _ _ _ _ _ _ _ _ _ _ _ (superWedge _ _ _) -
          evenCocycleLift _ _ _ _ _ _ _ _ _ _ _ _ (superWedge _ _ _) = 0
        rw [evenCocycleLift_superWedge, evenCocycleLift_superWedge]; simp
      · change l12_1_Phi 1 (l12_1_u 0) = 0; rw [l12_1_u_0]
        change evenCocycleLift _ _ _ _ _ _ _ _ _ _ _ _ (superWedge _ _ _) = 0
        rw [evenCocycleLift_superWedge]; simp
      · change l12_1_Phi 1 (l12_1_u 1) = 1; rw [l12_1_u_1, map_sub]
        change evenCocycleLift _ _ _ _ _ _ _ _ _ _ _ _ (superWedge _ _ _) -
          evenCocycleLift _ _ _ _ _ _ _ _ _ _ _ _ (superWedge _ _ _) = 1
        rw [evenCocycleLift_superWedge, evenCocycleLift_superWedge]; simp)
    (fun _ j ↦ Fin.elim0 j) (fun j ↦ Fin.elim0 j) (fun j ↦ Fin.elim0 j) l12_1_hα_s

theorem l12_1_schurSuperDim :
    let _ := l12_1Lie
    schurSuperDim (abelianGrading ℝ 1 2) = (2, 0) :=
  let _ := l12_1Lie
  schurSuperDim_eq_of_equiv _ l12_1_schurEquiv

theorem l12_1_schurDim :
    let _ := l12_1Lie
    schurDim (abelianGrading ℝ 1 2) = 2 :=
  let _ := l12_1Lie
  schurDim_eq_of_equiv _ l12_1_schurEquiv

theorem l12_1_derivedSubmodule :
    let _ := l12_1Lie
    derivedSubmodule (abelianGrading ℝ 1 2) = Submodule.span ℝ {ev ℝ 0} := by
  let _ := l12_1Lie; dsimp only
  rw [derivedSubmodule_eq_span_of_schurBasis (abelianGrading ℝ 1 2)
    l12_1_u Fin.elim0 l12_1_s l12_1_u_ker (fun j ↦ Fin.elim0 j)
    (fun l ↦ by
      obtain rfl := Fin.eq_zero l; rw [l12_1_s_0, exteriorKappa_superWedge]
      exact bracket_mem_derivedSubmodule _ _ _)
    l12_1_hspan]
  congr 1; ext z
  simp only [Set.mem_range, Set.mem_singleton_iff]
  constructor
  · rintro ⟨l, rfl⟩; obtain rfl := Fin.eq_zero l; exact l12_1_kappa_s0
  · rintro rfl; exact ⟨0, l12_1_kappa_s0⟩

theorem l12_1_finrank_derived :
    let _ := l12_1Lie
    Module.finrank ℝ ↥(derivedSubmodule (abelianGrading ℝ 1 2)) = 1 :=
  let _ := l12_1Lie
  finrank_derivedSubmodule_eq_of_schurBasis (abelianGrading ℝ 1 2)
    l12_1_u Fin.elim0 l12_1_s l12_1_alpha l12_1_u_ker (fun j ↦ Fin.elim0 j)
    (fun l ↦ by
      obtain rfl := Fin.eq_zero l; rw [l12_1_s_0, exteriorKappa_superWedge]
      exact bracket_mem_derivedSubmodule _ _ _)
    l12_1_hspan l12_1_hα_s

theorem l12_1_hasNilpotencyClass :
    let _ := l12_1Lie
    HasNilpotencyClass (abelianGrading ℝ 1 2) 2 := by
  let _ := l12_1Lie; dsimp only
  refine hasNilpotencyClass_two_of_span (abelianGrading ℝ 1 2) l12_1_derivedSubmodule
    (fun a ha y ↦ ?_) (Set.mem_singleton (ev ℝ 0)) (ev_ne_zero ℝ 0)
  rw [Set.mem_singleton_iff] at ha; subst ha
  rw [l12_1Lie_bracket]; exact Prod.ext (funext fun _ ↦ by simp) rfl

theorem l12_1_isNilpotent :
    let _ := l12_1Lie
    IsNilpotent (abelianGrading ℝ 1 2) :=
  let _ := l12_1Lie
  l12_1_hasNilpotencyClass.isNilpotent

theorem l12_1_isMaximalClass :
    let _ := l12_1Lie
    IsMaximalClass (abelianGrading ℝ 1 2) :=
  let _ := l12_1Lie
  isMaximalClass_of_finrank (abelianGrading ℝ 1 2)
    (finrank_abelianGrading_zero ℝ 1 2) (finrank_abelianGrading_one ℝ 1 2) l12_1_finrank_derived rfl

theorem l12_1_isStrictMaximalClass :
    let _ := l12_1Lie
    IsStrictMaximalClass (abelianGrading ℝ 1 2) :=
  let _ := l12_1Lie
  isStrictMaximalClass_of_class (abelianGrading ℝ 1 2)
    (finrank_abelianGrading_zero ℝ 1 2) (finrank_abelianGrading_one ℝ 1 2)
    l12_1_hasNilpotencyClass rfl

theorem l12_1_sInvariant :
    let _ := l12_1Lie
    sInvariant (abelianGrading ℝ 1 2) = 2 := by
  let _ := l12_1Lie; dsimp only
  rw [sInvariant_eq_of_dim (abelianGrading ℝ 1 2)
    (finrank_abelianGrading_zero ℝ 1 2) (finrank_abelianGrading_one ℝ 1 2) l12_1_schurDim]
  norm_num

/-! #### Table 1 (`L_{1,2}^{(2)}`, `(1 | 2)`, `[α, α] = a, [β, β] = -a`) -/

private def l12_2_b11 : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ) :=
  mkPiBilinear (fun u v _ ↦ u 0 * v 0 - u 1 * v 1)
    (fun _ _ _ _ ↦ by simp only [Pi.add_apply]; ring)
    (fun _ _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ _ ↦ by simp only [Pi.add_apply]; ring)
    (fun _ _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)

private lemma l12_2_b11_apply (u v : Fin 2 → ℝ) (i : Fin 1) :
    l12_2_b11 u v i = u 0 * v 0 - u 1 * v 1 := by
  simp [l12_2_b11]

/-- Table 1 (`L205`): `L_{1,2}^{(2)}` of superdimension `(1 | 2)` with `[α, α] = a`,
`[β, β] = -a`. -/
@[instance_reducible]
def l12_2Lie : LieSuperalgebra ℝ (abelianGrading ℝ 1 2) :=
  mkZeroEvenLieSuperalgebra 0 l12_2_b11
    (fun _ _ ↦ funext fun _ ↦ by simp only [l12_2_b11_apply]; ring)
    (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ funext fun _ ↦ by simp)
    (fun _ _ _ ↦ by simp)

@[simp]
theorem l12_2Lie_bracket (x y : (Fin 1 → ℝ) × (Fin 2 → ℝ)) :
    l12_2Lie.bracket x y = (fun _ ↦ x.2 0 * y.2 0 - x.2 1 * y.2 1, 0) := by
  rw [l12_2Lie, mkZeroEvenLieSuperalgebra_bracket, mkTableBracket_apply]
  refine Prod.ext (funext fun _ ↦ by simp [l12_2_b11_apply]) (funext fun _ ↦ by simp)

private lemma l12_2_br_od0_od0 :
    l12_2Lie.bracket (od ℝ 0) (od ℝ 0) = (ev ℝ 0 : (Fin 1 → ℝ) × (Fin 2 → ℝ)) := by
  rw [l12_2Lie_bracket]
  refine Prod.ext (funext fun i ↦ ?_) (funext fun _ ↦ by simp)
  obtain rfl := Fin.eq_zero i; simp

private lemma l12_2_br_od1_od1 :
    l12_2Lie.bracket (od ℝ 1) (od ℝ 1) = (-ev ℝ 0 : (Fin 1 → ℝ) × (Fin 2 → ℝ)) := by
  rw [l12_2Lie_bracket]
  refine Prod.ext (funext fun i ↦ ?_) (funext fun _ ↦ by simp)
  obtain rfl := Fin.eq_zero i; simp

private noncomputable def l12_2_u :
    let _ := l12_2Lie
    Fin 2 → SuperExteriorSquare ℝ (abelianGrading ℝ 1 2) :=
  let _ := l12_2Lie
  ![superWedge (abelianGrading ℝ 1 2) (od ℝ 0) (od ℝ 1),
    superWedge (abelianGrading ℝ 1 2) (od ℝ 0) (od ℝ 0) +
      superWedge (abelianGrading ℝ 1 2) (od ℝ 1) (od ℝ 1)]

private noncomputable def l12_2_s :
    let _ := l12_2Lie
    Fin 1 → SuperExteriorSquare ℝ (abelianGrading ℝ 1 2) :=
  let _ := l12_2Lie
  ![superWedge (abelianGrading ℝ 1 2) (od ℝ 0) (od ℝ 0)]

private lemma l12_2_u_0 :
    let _ := l12_2Lie
    l12_2_u 0 = superWedge (abelianGrading ℝ 1 2) (od ℝ 0) (od ℝ 1) :=
  let _ := l12_2Lie; rfl

private lemma l12_2_u_1 :
    let _ := l12_2Lie
    l12_2_u 1 = superWedge (abelianGrading ℝ 1 2) (od ℝ 0) (od ℝ 0) +
      superWedge (abelianGrading ℝ 1 2) (od ℝ 1) (od ℝ 1) :=
  let _ := l12_2Lie; rfl

private lemma l12_2_s_0 :
    let _ := l12_2Lie
    l12_2_s 0 = superWedge (abelianGrading ℝ 1 2) (od ℝ 0) (od ℝ 0) :=
  let _ := l12_2Lie; rfl

private lemma l12_2_kappa_s0 :
    let _ := l12_2Lie
    exteriorKappa (abelianGrading ℝ 1 2) (l12_2_s 0) = ev ℝ 0 := by
  let _ := l12_2Lie; dsimp only; rw [l12_2_s_0, exteriorKappa_superWedge]; exact l12_2_br_od0_od0

private def l12_2_alpha : Fin 1 → (Fin 1 → ℝ) × (Fin 2 → ℝ) →ₗ[ℝ] ℝ := ![fstCoord ℝ 0]
private lemma l12_2_alpha_0 : l12_2_alpha 0 = fstCoord ℝ 0 := by rfl

private lemma l12_2_u_ker (i : Fin 2) :
    let _ := l12_2Lie
    exteriorKappa (abelianGrading ℝ 1 2) (l12_2_u i) = 0 := by
  let _ := l12_2Lie; dsimp only
  rcases fin2_cases i with rfl | rfl
  · rw [l12_2_u_0, exteriorKappa_superWedge, l12_2Lie_bracket]
    exact Prod.ext (funext fun _ ↦ by simp) rfl
  · rw [l12_2_u_1, map_add, exteriorKappa_superWedge, exteriorKappa_superWedge,
      l12_2_br_od0_od0, l12_2_br_od1_od1, add_neg_cancel]

private noncomputable def l12_2_Phi :
    let _ := l12_2Lie
    Fin 2 → SuperExteriorSquare ℝ (abelianGrading ℝ 1 2) →ₗ[ℝ] ℝ :=
  let _ := l12_2Lie
  ![evenCocycleLift 0 0 l12_2_b11 l12_2Lie
      (fun x y ↦ by rw [l12_2Lie, mkZeroEvenLieSuperalgebra_bracket]) 0
      (mkFormBilinear (fun u v ↦ u 0 * v 1 + u 1 * v 0)
        (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
        (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
        (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
        (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring))
      (fun _ _ ↦ by simp) (fun _ ↦ by simp) (fun _ _ ↦ by simp only [mkFormBilinear_apply]; ring)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp),
    evenCocycleLift 0 0 l12_2_b11 l12_2Lie
      (fun x y ↦ by rw [l12_2Lie, mkZeroEvenLieSuperalgebra_bracket]) 0
      (mkFormBilinear (fun u v ↦ u 1 * v 1)
        (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
        (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
        (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
        (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring))
      (fun _ _ ↦ by simp) (fun _ ↦ by simp) (fun _ _ ↦ by simp only [mkFormBilinear_apply]; ring)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)]

private lemma l12_2_hspan (x y : (Fin 1 → ℝ) × (Fin 2 → ℝ)) :
    let _ := l12_2Lie
    superWedge (abelianGrading ℝ 1 2) x y ∈
      Submodule.span ℝ (Set.range l12_2_u ∪ Set.range (Fin.elim0 : Fin 0 → _) ∪
        Set.range l12_2_s) := by
  let _ := l12_2Lie; dsimp only
  refine span_superWedge_of_ev_od (K := ℝ) (m := 1) (n := 2) _ ?_ ?_ ?_ x y
  · intro i j hij; omega
  · intro i b
    obtain rfl := Fin.eq_zero i
    rcases fin2_cases b with rfl | rfl
    · have h0 : superWedge (abelianGrading ℝ 1 2) (ev ℝ 0) (od ℝ 0) = 0 := by
        rw [← l12_2_br_od0_od0]
        exact superWedge_bracket_self_self_eq_zero _ (od_mem_one ℝ 0)
      rw [h0]; exact zero_mem _
    · have h0 : superWedge (abelianGrading ℝ 1 2) (ev ℝ 0) (od ℝ 1) = 0 := by
        have h1 := superWedge_bracket_self_self_eq_zero (abelianGrading ℝ 1 2) (od_mem_one ℝ 1)
        rw [l12_2_br_od1_od1, map_neg, LinearMap.neg_apply, neg_eq_zero] at h1
        exact h1
      rw [h0]; exact zero_mem _
  · intro a b hab
    rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl
    · rw [← l12_2_s_0]; exact Submodule.subset_span (Or.inr ⟨0, rfl⟩)
    · rw [← l12_2_u_0]; exact Submodule.subset_span (Or.inl (Or.inl ⟨0, rfl⟩))
    · omega
    · have heq : superWedge (abelianGrading ℝ 1 2) (od ℝ 1) (od ℝ 1) =
          l12_2_u 1 - l12_2_s 0 := by
        rw [l12_2_u_1, l12_2_s_0, add_sub_cancel_left]
      rw [heq]
      exact sub_mem (Submodule.subset_span (Or.inl (Or.inl ⟨1, rfl⟩)))
        (Submodule.subset_span (Or.inr ⟨0, rfl⟩))

private lemma l12_2_hα_s (l₁ l₂ : Fin 1) :
    let _ := l12_2Lie
    l12_2_alpha l₁ (exteriorKappa (abelianGrading ℝ 1 2) (l12_2_s l₂)) =
      if l₁ = l₂ then 1 else 0 := by
  let _ := l12_2Lie; dsimp only
  obtain rfl := Fin.eq_zero l₁; obtain rfl := Fin.eq_zero l₂
  rw [l12_2_alpha_0, l12_2_kappa_s0]; simp

/-- Schur multiplier isomorphism `M(L_{1,2}^{(2)}) ≃ A(2 | 0)`. -/
noncomputable def l12_2_schurEquiv :
    let _ := l12_2Lie
    let _ := decompositionSchurMultiplier (abelianGrading ℝ 1 2)
    let _ := schurMultiplierLieSuperalgebra (abelianGrading ℝ 1 2)
    let _ := abelianModel ℝ 2 0
    LieSuperalgebra.Equiv ℝ (schurMultiplierGrading ℝ (abelianGrading ℝ 1 2))
      (abelianGrading ℝ 2 0) :=
  let _ := l12_2Lie
  schurBasisEquivAbelian (abelianGrading ℝ 1 2) l12_2_u Fin.elim0 l12_2_s
    l12_2_Phi Fin.elim0 l12_2_alpha
    (fun i ↦ by
      rcases fin2_cases i with rfl | rfl
      · rw [l12_2_u_0]
        simpa [zmod2_one_add_one] using superWedge_mem_grading (abelianGrading ℝ 1 2)
          (od_mem_one ℝ 0) (od_mem_one ℝ 1)
      · rw [l12_2_u_1]
        exact add_mem
          (by
            simpa [zmod2_one_add_one] using superWedge_mem_grading (abelianGrading ℝ 1 2)
              (od_mem_one ℝ 0) (od_mem_one ℝ 0))
          (by
            simpa [zmod2_one_add_one] using superWedge_mem_grading (abelianGrading ℝ 1 2)
              (od_mem_one ℝ 1) (od_mem_one ℝ 1)))
    (fun j ↦ Fin.elim0 j) l12_2_u_ker (fun j ↦ Fin.elim0 j) l12_2_hspan
    (fun i₁ i₂ ↦ by
      rcases fin2_cases i₁ with rfl | rfl <;> rcases fin2_cases i₂ with rfl | rfl
      · change l12_2_Phi 0 (l12_2_u 0) = 1; rw [l12_2_u_0]
        change evenCocycleLift _ _ _ _ _ _ _ _ _ _ _ _ (superWedge _ _ _) = 1
        rw [evenCocycleLift_superWedge]; simp
      · change l12_2_Phi 0 (l12_2_u 1) = 0; rw [l12_2_u_1, map_add]
        change evenCocycleLift _ _ _ _ _ _ _ _ _ _ _ _ (superWedge _ _ _) +
          evenCocycleLift _ _ _ _ _ _ _ _ _ _ _ _ (superWedge _ _ _) = 0
        rw [evenCocycleLift_superWedge, evenCocycleLift_superWedge]; simp
      · change l12_2_Phi 1 (l12_2_u 0) = 0; rw [l12_2_u_0]
        change evenCocycleLift _ _ _ _ _ _ _ _ _ _ _ _ (superWedge _ _ _) = 0
        rw [evenCocycleLift_superWedge]; simp
      · change l12_2_Phi 1 (l12_2_u 1) = 1; rw [l12_2_u_1, map_add]
        change evenCocycleLift _ _ _ _ _ _ _ _ _ _ _ _ (superWedge _ _ _) +
          evenCocycleLift _ _ _ _ _ _ _ _ _ _ _ _ (superWedge _ _ _) = 1
        rw [evenCocycleLift_superWedge, evenCocycleLift_superWedge]; simp)
    (fun _ j ↦ Fin.elim0 j) (fun j ↦ Fin.elim0 j) (fun j ↦ Fin.elim0 j) l12_2_hα_s

theorem l12_2_schurSuperDim :
    let _ := l12_2Lie
    schurSuperDim (abelianGrading ℝ 1 2) = (2, 0) :=
  let _ := l12_2Lie
  schurSuperDim_eq_of_equiv _ l12_2_schurEquiv

theorem l12_2_schurDim :
    let _ := l12_2Lie
    schurDim (abelianGrading ℝ 1 2) = 2 :=
  let _ := l12_2Lie
  schurDim_eq_of_equiv _ l12_2_schurEquiv

theorem l12_2_derivedSubmodule :
    let _ := l12_2Lie
    derivedSubmodule (abelianGrading ℝ 1 2) = Submodule.span ℝ {ev ℝ 0} := by
  let _ := l12_2Lie; dsimp only
  rw [derivedSubmodule_eq_span_of_schurBasis (abelianGrading ℝ 1 2)
    l12_2_u Fin.elim0 l12_2_s l12_2_u_ker (fun j ↦ Fin.elim0 j)
    (fun l ↦ by
      obtain rfl := Fin.eq_zero l; rw [l12_2_s_0, exteriorKappa_superWedge]
      exact bracket_mem_derivedSubmodule _ _ _)
    l12_2_hspan]
  congr 1; ext z
  simp only [Set.mem_range, Set.mem_singleton_iff]
  constructor
  · rintro ⟨l, rfl⟩; obtain rfl := Fin.eq_zero l; exact l12_2_kappa_s0
  · rintro rfl; exact ⟨0, l12_2_kappa_s0⟩

theorem l12_2_finrank_derived :
    let _ := l12_2Lie
    Module.finrank ℝ ↥(derivedSubmodule (abelianGrading ℝ 1 2)) = 1 :=
  let _ := l12_2Lie
  finrank_derivedSubmodule_eq_of_schurBasis (abelianGrading ℝ 1 2)
    l12_2_u Fin.elim0 l12_2_s l12_2_alpha l12_2_u_ker (fun j ↦ Fin.elim0 j)
    (fun l ↦ by
      obtain rfl := Fin.eq_zero l; rw [l12_2_s_0, exteriorKappa_superWedge]
      exact bracket_mem_derivedSubmodule _ _ _)
    l12_2_hspan l12_2_hα_s

theorem l12_2_hasNilpotencyClass :
    let _ := l12_2Lie
    HasNilpotencyClass (abelianGrading ℝ 1 2) 2 := by
  let _ := l12_2Lie; dsimp only
  refine hasNilpotencyClass_two_of_span (abelianGrading ℝ 1 2) l12_2_derivedSubmodule
    (fun a ha y ↦ ?_) (Set.mem_singleton (ev ℝ 0)) (ev_ne_zero ℝ 0)
  rw [Set.mem_singleton_iff] at ha; subst ha
  rw [l12_2Lie_bracket]; exact Prod.ext (funext fun _ ↦ by simp) rfl

theorem l12_2_isNilpotent :
    let _ := l12_2Lie
    IsNilpotent (abelianGrading ℝ 1 2) :=
  let _ := l12_2Lie
  l12_2_hasNilpotencyClass.isNilpotent

theorem l12_2_isMaximalClass :
    let _ := l12_2Lie
    IsMaximalClass (abelianGrading ℝ 1 2) :=
  let _ := l12_2Lie
  isMaximalClass_of_finrank (abelianGrading ℝ 1 2)
    (finrank_abelianGrading_zero ℝ 1 2) (finrank_abelianGrading_one ℝ 1 2) l12_2_finrank_derived rfl

theorem l12_2_isStrictMaximalClass :
    let _ := l12_2Lie
    IsStrictMaximalClass (abelianGrading ℝ 1 2) :=
  let _ := l12_2Lie
  isStrictMaximalClass_of_class (abelianGrading ℝ 1 2)
    (finrank_abelianGrading_zero ℝ 1 2) (finrank_abelianGrading_one ℝ 1 2)
    l12_2_hasNilpotencyClass rfl

theorem l12_2_sInvariant :
    let _ := l12_2Lie
    sInvariant (abelianGrading ℝ 1 2) = 2 := by
  let _ := l12_2Lie; dsimp only
  rw [sInvariant_eq_of_dim (abelianGrading ℝ 1 2)
    (finrank_abelianGrading_zero ℝ 1 2) (finrank_abelianGrading_one ℝ 1 2) l12_2_schurDim]
  norm_num

end Table1

/-! ### Table 2: `(1 | 3)` Lie superalgebra `L_{1,3}^{(5)}` (`[a, β] = α, [a, γ] = β`) -/

section Table2

private def l13_5_b01 : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
  mkPiBilinear (fun x u k ↦ if k = 0 then x 0 * u 1 else if k = 1 then x 0 * u 2 else 0)
    (fun _ _ _ _ ↦ by simp only [Pi.add_apply]; split_ifs <;> ring)
    (fun _ _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring)
    (fun _ _ _ _ ↦ by simp only [Pi.add_apply]; split_ifs <;> ring)
    (fun _ _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring)

private lemma l13_5_b01_apply (x : Fin 1 → ℝ) (u : Fin 3 → ℝ) (k : Fin 3) :
    l13_5_b01 x u k = if k = 0 then x 0 * u 1 else if k = 1 then x 0 * u 2 else 0 := by
  simp [l13_5_b01]

/-- Table 2 (`L218`): `L_{1,3}^{(5)}` of superdimension `(1 | 3)` with `[a, β] = α`,
`[a, γ] = β`. -/
@[instance_reducible]
def l13_5Lie : LieSuperalgebra ℝ (abelianGrading ℝ 1 3) :=
  mkZeroEvenLieSuperalgebra l13_5_b01 0
    (fun _ _ ↦ by simp)
    (fun _ _ _ ↦ funext fun k ↦ by
      rcases fin3_cases k with rfl | rfl | rfl <;> simp [l13_5_b01_apply]
      ring)
    (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp)

@[simp]
theorem l13_5Lie_bracket (x y : (Fin 1 → ℝ) × (Fin 3 → ℝ)) :
    l13_5Lie.bracket x y =
      (0, fun k ↦
        if k = 0 then x.1 0 * y.2 1 - y.1 0 * x.2 1
        else if k = 1 then x.1 0 * y.2 2 - y.1 0 * x.2 2 else 0) := by
  rw [l13_5Lie, mkZeroEvenLieSuperalgebra_bracket, mkTableBracket_apply]
  refine Prod.ext (funext fun _ ↦ by simp) (funext fun k ↦ ?_)
  rcases fin3_cases k with rfl | rfl | rfl <;> simp [l13_5_b01_apply]

private lemma l13_5_br_a_alpha :
    l13_5Lie.bracket (ev ℝ 0) (od ℝ 0) = (0 : (Fin 1 → ℝ) × (Fin 3 → ℝ)) := by
  rw [l13_5Lie_bracket]
  refine Prod.ext (funext fun _ ↦ by simp) (funext fun k ↦ ?_)
  rcases fin3_cases k with rfl | rfl | rfl <;> simp

private lemma l13_5_br_a_beta :
    l13_5Lie.bracket (ev ℝ 0) (od ℝ 1) = (od ℝ 0 : (Fin 1 → ℝ) × (Fin 3 → ℝ)) := by
  rw [l13_5Lie_bracket]
  refine Prod.ext (funext fun _ ↦ by simp) (funext fun k ↦ ?_)
  rcases fin3_cases k with rfl | rfl | rfl <;> simp

private lemma l13_5_br_a_gamma :
    l13_5Lie.bracket (ev ℝ 0) (od ℝ 2) = (od ℝ 1 : (Fin 1 → ℝ) × (Fin 3 → ℝ)) := by
  rw [l13_5Lie_bracket]
  refine Prod.ext (funext fun _ ↦ by simp) (funext fun k ↦ ?_)
  rcases fin3_cases k with rfl | rfl | rfl <;> simp

private noncomputable def l13_5_u :
    let _ := l13_5Lie
    Fin 2 → SuperExteriorSquare ℝ (abelianGrading ℝ 1 3) :=
  let _ := l13_5Lie
  ![superWedge (abelianGrading ℝ 1 3) (od ℝ 0) (od ℝ 2),
    superWedge (abelianGrading ℝ 1 3) (od ℝ 2) (od ℝ 2)]

private noncomputable def l13_5_v :
    let _ := l13_5Lie
    Fin 1 → SuperExteriorSquare ℝ (abelianGrading ℝ 1 3) :=
  let _ := l13_5Lie
  ![superWedge (abelianGrading ℝ 1 3) (ev ℝ 0) (od ℝ 0)]

private noncomputable def l13_5_s :
    let _ := l13_5Lie
    Fin 2 → SuperExteriorSquare ℝ (abelianGrading ℝ 1 3) :=
  let _ := l13_5Lie
  ![superWedge (abelianGrading ℝ 1 3) (ev ℝ 0) (od ℝ 1),
    superWedge (abelianGrading ℝ 1 3) (ev ℝ 0) (od ℝ 2)]

private lemma l13_5_u_0 :
    let _ := l13_5Lie
    l13_5_u 0 = superWedge (abelianGrading ℝ 1 3) (od ℝ 0) (od ℝ 2) :=
  let _ := l13_5Lie; rfl

private lemma l13_5_u_1 :
    let _ := l13_5Lie
    l13_5_u 1 = superWedge (abelianGrading ℝ 1 3) (od ℝ 2) (od ℝ 2) :=
  let _ := l13_5Lie; rfl

private lemma l13_5_v_0 :
    let _ := l13_5Lie
    l13_5_v 0 = superWedge (abelianGrading ℝ 1 3) (ev ℝ 0) (od ℝ 0) :=
  let _ := l13_5Lie; rfl

private lemma l13_5_s_0 :
    let _ := l13_5Lie
    l13_5_s 0 = superWedge (abelianGrading ℝ 1 3) (ev ℝ 0) (od ℝ 1) :=
  let _ := l13_5Lie; rfl

private lemma l13_5_s_1 :
    let _ := l13_5Lie
    l13_5_s 1 = superWedge (abelianGrading ℝ 1 3) (ev ℝ 0) (od ℝ 2) :=
  let _ := l13_5Lie; rfl

private lemma l13_5_kappa_s0 :
    let _ := l13_5Lie
    exteriorKappa (abelianGrading ℝ 1 3) (l13_5_s 0) = od ℝ 0 := by
  let _ := l13_5Lie; dsimp only; rw [l13_5_s_0, exteriorKappa_superWedge]; exact l13_5_br_a_beta

private lemma l13_5_kappa_s1 :
    let _ := l13_5Lie
    exteriorKappa (abelianGrading ℝ 1 3) (l13_5_s 1) = od ℝ 1 := by
  let _ := l13_5Lie; dsimp only; rw [l13_5_s_1, exteriorKappa_superWedge]; exact l13_5_br_a_gamma

private def l13_5_alpha : Fin 2 → (Fin 1 → ℝ) × (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
  ![sndCoord ℝ 0, sndCoord ℝ 1]

private lemma l13_5_alpha_0 : l13_5_alpha 0 = sndCoord ℝ 0 := by rfl
private lemma l13_5_alpha_1 : l13_5_alpha 1 = sndCoord ℝ 1 := by rfl

private lemma l13_5_u_ker (i : Fin 2) :
    let _ := l13_5Lie
    exteriorKappa (abelianGrading ℝ 1 3) (l13_5_u i) = 0 := by
  let _ := l13_5Lie; dsimp only
  rcases fin2_cases i with rfl | rfl
  · rw [l13_5_u_0, exteriorKappa_superWedge, l13_5Lie_bracket]
    exact Prod.ext rfl (funext fun k ↦ by rcases fin3_cases k with rfl | rfl | rfl <;> simp)
  · rw [l13_5_u_1, exteriorKappa_superWedge, l13_5Lie_bracket]
    exact Prod.ext rfl (funext fun k ↦ by rcases fin3_cases k with rfl | rfl | rfl <;> simp)

private lemma l13_5_v_ker (j : Fin 1) :
    let _ := l13_5Lie
    exteriorKappa (abelianGrading ℝ 1 3) (l13_5_v j) = 0 := by
  let _ := l13_5Lie; dsimp only
  obtain rfl := Fin.eq_zero j; rw [l13_5_v_0, exteriorKappa_superWedge]; exact l13_5_br_a_alpha

private noncomputable def l13_5_Phi :
    let _ := l13_5Lie
    Fin 2 → SuperExteriorSquare ℝ (abelianGrading ℝ 1 3) →ₗ[ℝ] ℝ :=
  let _ := l13_5Lie
  ![evenCocycleLift 0 l13_5_b01 0 l13_5Lie
      (fun x y ↦ by rw [l13_5Lie, mkZeroEvenLieSuperalgebra_bracket]) 0
      (mkFormBilinear (fun u v ↦ u 0 * v 2 - u 1 * v 1 + u 2 * v 0)
        (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
        (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
        (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
        (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring))
      (fun _ _ ↦ by simp) (fun _ ↦ by simp) (fun _ _ ↦ by simp only [mkFormBilinear_apply]; ring)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp [mkFormBilinear_apply, l13_5_b01_apply]; ring),
    evenCocycleLift 0 l13_5_b01 0 l13_5Lie
      (fun x y ↦ by rw [l13_5Lie, mkZeroEvenLieSuperalgebra_bracket]) 0
      (mkFormBilinear (fun u v ↦ u 2 * v 2)
        (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
        (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
        (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
        (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring))
      (fun _ _ ↦ by simp) (fun _ ↦ by simp) (fun _ _ ↦ by simp only [mkFormBilinear_apply]; ring)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp [mkFormBilinear_apply, l13_5_b01_apply])]

private noncomputable def l13_5_Psi :
    let _ := l13_5Lie
    Fin 1 → SuperExteriorSquare ℝ (abelianGrading ℝ 1 3) →ₗ[ℝ] ℝ :=
  let _ := l13_5Lie
  ![oddCocycleLift 0 l13_5_b01 0 l13_5Lie
    (fun x y ↦ by rw [l13_5Lie, mkZeroEvenLieSuperalgebra_bracket]) (fun _ _ ↦ by simp)
    (mkFormBilinear (fun x u ↦ x 0 * u 0)
      (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
      (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
      (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
      (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring))
    (fun _ _ _ ↦ by simp [mkFormBilinear_apply, l13_5_b01_apply]; ring) (fun _ _ _ ↦ by simp)]

private lemma l13_5_hspan (x y : (Fin 1 → ℝ) × (Fin 3 → ℝ)) :
    let _ := l13_5Lie
    superWedge (abelianGrading ℝ 1 3) x y ∈
      Submodule.span ℝ (Set.range l13_5_u ∪ Set.range l13_5_v ∪ Set.range l13_5_s) := by
  let _ := l13_5Lie; dsimp only
  refine span_superWedge_of_ev_od (K := ℝ) (m := 1) (n := 3) _ ?_ ?_ ?_ x y
  · intro i j hij; omega
  · intro i b
    obtain rfl := Fin.eq_zero i
    rcases fin3_cases b with rfl | rfl | rfl
    · rw [← l13_5_v_0]; exact Submodule.subset_span (Or.inl (Or.inr ⟨0, rfl⟩))
    · rw [← l13_5_s_0]; exact Submodule.subset_span (Or.inr ⟨0, rfl⟩)
    · rw [← l13_5_s_1]; exact Submodule.subset_span (Or.inr ⟨1, rfl⟩)
  · intro a b hab
    have hbr_oo : ∀ p q : Fin 3, l13_5Lie.bracket (od ℝ p) (od ℝ q) = 0 := fun p q ↦ by
      rw [l13_5Lie_bracket]; exact Prod.ext rfl (funext fun k ↦ by
        rcases fin3_cases k with rfl | rfl | rfl <;> simp)
    rcases fin3_cases a with rfl | rfl | rfl <;>
      rcases fin3_cases b with rfl | rfl | rfl
    all_goals try omega
    · have h0 : superWedge (abelianGrading ℝ 1 3) (od ℝ 0) (od ℝ 0) = 0 := by
        have hjac := superWedge_jacobi (abelianGrading ℝ 1 3) (od ℝ 0)
          (ev_mem_zero ℝ 0) (od_mem_one ℝ 1)
        rw [l13_5_br_a_beta, hbr_oo 1 0, l13_5_br_a_alpha, map_zero, map_zero, smul_zero,
          sub_self] at hjac
        exact hjac
      rw [h0]; exact zero_mem _
    · have h0 : superWedge (abelianGrading ℝ 1 3) (od ℝ 0) (od ℝ 1) = 0 := by
        have hjac := superWedge_jacobi (abelianGrading ℝ 1 3) (od ℝ 1)
          (ev_mem_zero ℝ 0) (od_mem_one ℝ 1)
        rw [l13_5_br_a_beta, hbr_oo 1 1, map_zero, koszulSign_zero_left,
          one_smul, zero_sub, superWedge_skew_oo _ (od_mem_one ℝ 1) (od_mem_one ℝ 0)] at hjac
        exact superWedge_eq_zero_of_eq_neg _ hjac
      rw [h0]; exact zero_mem _
    · rw [← l13_5_u_0]; exact Submodule.subset_span (Or.inl (Or.inl ⟨0, rfl⟩))
    · have heq : superWedge (abelianGrading ℝ 1 3) (od ℝ 1) (od ℝ 1) = -l13_5_u 0 := by
        have hjac := superWedge_jacobi (abelianGrading ℝ 1 3) (od ℝ 2)
          (ev_mem_zero ℝ 0) (od_mem_one ℝ 1)
        rw [l13_5_br_a_beta, hbr_oo 1 2, l13_5_br_a_gamma, map_zero, koszulSign_zero_left,
          one_smul, zero_sub, ← l13_5_u_0] at hjac
        exact (neg_eq_iff_eq_neg.mpr hjac).symm
      rw [heq]; exact neg_mem (Submodule.subset_span (Or.inl (Or.inl ⟨0, rfl⟩)))
    · have h0 : superWedge (abelianGrading ℝ 1 3) (od ℝ 1) (od ℝ 2) = 0 := by
        have hjac := superWedge_jacobi (abelianGrading ℝ 1 3) (od ℝ 2)
          (ev_mem_zero ℝ 0) (od_mem_one ℝ 2)
        rw [l13_5_br_a_gamma, hbr_oo 2 2, map_zero, koszulSign_zero_left,
          one_smul, zero_sub, superWedge_skew_oo _ (od_mem_one ℝ 2) (od_mem_one ℝ 1)] at hjac
        exact superWedge_eq_zero_of_eq_neg _ hjac
      rw [h0]; exact zero_mem _
    · rw [← l13_5_u_1]; exact Submodule.subset_span (Or.inl (Or.inl ⟨1, rfl⟩))

private lemma l13_5_hα_s (l₁ l₂ : Fin 2) :
    let _ := l13_5Lie
    l13_5_alpha l₁ (exteriorKappa (abelianGrading ℝ 1 3) (l13_5_s l₂)) =
      if l₁ = l₂ then 1 else 0 := by
  let _ := l13_5Lie; dsimp only
  rcases fin2_cases l₁ with rfl | rfl <;> rcases fin2_cases l₂ with rfl | rfl
  · rw [l13_5_alpha_0, l13_5_kappa_s0]; simp
  · rw [l13_5_alpha_0, l13_5_kappa_s1]; simp
  · rw [l13_5_alpha_1, l13_5_kappa_s0]; simp
  · rw [l13_5_alpha_1, l13_5_kappa_s1]; simp

/-- Schur multiplier isomorphism `M(L_{1,3}^{(5)}) ≃ A(2 | 1)`. -/
noncomputable def l13_5_schurEquiv :
    let _ := l13_5Lie
    let _ := decompositionSchurMultiplier (abelianGrading ℝ 1 3)
    let _ := schurMultiplierLieSuperalgebra (abelianGrading ℝ 1 3)
    let _ := abelianModel ℝ 2 1
    LieSuperalgebra.Equiv ℝ (schurMultiplierGrading ℝ (abelianGrading ℝ 1 3))
      (abelianGrading ℝ 2 1) :=
  let _ := l13_5Lie
  schurBasisEquivAbelian (abelianGrading ℝ 1 3) l13_5_u l13_5_v l13_5_s
    l13_5_Phi l13_5_Psi l13_5_alpha
    (fun i ↦ by
      rcases fin2_cases i with rfl | rfl
      · rw [l13_5_u_0]
        simpa [zmod2_one_add_one] using superWedge_mem_grading (abelianGrading ℝ 1 3)
          (od_mem_one ℝ 0) (od_mem_one ℝ 2)
      · rw [l13_5_u_1]
        simpa [zmod2_one_add_one] using superWedge_mem_grading (abelianGrading ℝ 1 3)
          (od_mem_one ℝ 2) (od_mem_one ℝ 2))
    (fun j ↦ by
      obtain rfl := Fin.eq_zero j; rw [l13_5_v_0]
      simpa using superWedge_mem_grading (abelianGrading ℝ 1 3)
        (ev_mem_zero ℝ 0) (od_mem_one ℝ 0))
    l13_5_u_ker l13_5_v_ker l13_5_hspan
    (fun i₁ i₂ ↦ by
      rcases fin2_cases i₁ with rfl | rfl <;> rcases fin2_cases i₂ with rfl | rfl
      · change l13_5_Phi 0 (l13_5_u 0) = 1; rw [l13_5_u_0]
        change evenCocycleLift _ _ _ _ _ _ _ _ _ _ _ _ (superWedge _ _ _) = 1
        rw [evenCocycleLift_superWedge]; simp
      · change l13_5_Phi 0 (l13_5_u 1) = 0; rw [l13_5_u_1]
        change evenCocycleLift _ _ _ _ _ _ _ _ _ _ _ _ (superWedge _ _ _) = 0
        rw [evenCocycleLift_superWedge]; simp
      · change l13_5_Phi 1 (l13_5_u 0) = 0; rw [l13_5_u_0]
        change evenCocycleLift _ _ _ _ _ _ _ _ _ _ _ _ (superWedge _ _ _) = 0
        rw [evenCocycleLift_superWedge]; simp
      · change l13_5_Phi 1 (l13_5_u 1) = 1; rw [l13_5_u_1]
        change evenCocycleLift _ _ _ _ _ _ _ _ _ _ _ _ (superWedge _ _ _) = 1
        rw [evenCocycleLift_superWedge]; simp)
    (fun i j ↦ by
      obtain rfl := Fin.eq_zero j
      rcases fin2_cases i with rfl | rfl
      · change l13_5_Phi 0 (l13_5_v 0) = 0; rw [l13_5_v_0]
        change evenCocycleLift _ _ _ _ _ _ _ _ _ _ _ _ (superWedge _ _ _) = 0
        rw [evenCocycleLift_superWedge]; simp
      · change l13_5_Phi 1 (l13_5_v 0) = 0; rw [l13_5_v_0]
        change evenCocycleLift _ _ _ _ _ _ _ _ _ _ _ _ (superWedge _ _ _) = 0
        rw [evenCocycleLift_superWedge]; simp)
    (fun j i ↦ by
      obtain rfl := Fin.eq_zero j
      rcases fin2_cases i with rfl | rfl
      · change l13_5_Psi 0 (l13_5_u 0) = 0; rw [l13_5_u_0]
        change oddCocycleLift _ _ _ _ _ _ _ _ _ (superWedge _ _ _) = 0
        rw [oddCocycleLift_superWedge]; simp
      · change l13_5_Psi 0 (l13_5_u 1) = 0; rw [l13_5_u_1]
        change oddCocycleLift _ _ _ _ _ _ _ _ _ (superWedge _ _ _) = 0
        rw [oddCocycleLift_superWedge]; simp)
    (fun j₁ j₂ ↦ by
      obtain rfl := Fin.eq_zero j₁; obtain rfl := Fin.eq_zero j₂
      change l13_5_Psi 0 (l13_5_v 0) = 1; rw [l13_5_v_0]
      change oddCocycleLift _ _ _ _ _ _ _ _ _ (superWedge _ _ _) = 1
      rw [oddCocycleLift_superWedge]; simp)
    l13_5_hα_s

theorem l13_5_schurSuperDim :
    let _ := l13_5Lie
    schurSuperDim (abelianGrading ℝ 1 3) = (2, 1) :=
  let _ := l13_5Lie
  schurSuperDim_eq_of_equiv _ l13_5_schurEquiv

theorem l13_5_schurDim :
    let _ := l13_5Lie
    schurDim (abelianGrading ℝ 1 3) = 3 :=
  let _ := l13_5Lie
  schurDim_eq_of_equiv _ l13_5_schurEquiv

theorem l13_5_derivedSubmodule :
    let _ := l13_5Lie
    derivedSubmodule (abelianGrading ℝ 1 3) = Submodule.span ℝ {od ℝ 0, od ℝ 1} := by
  let _ := l13_5Lie; dsimp only
  rw [derivedSubmodule_eq_span_of_schurBasis (abelianGrading ℝ 1 3)
    l13_5_u l13_5_v l13_5_s l13_5_u_ker l13_5_v_ker
    (fun l ↦ by
      rcases fin2_cases l with rfl | rfl
      · rw [l13_5_s_0, exteriorKappa_superWedge]; exact bracket_mem_derivedSubmodule _ _ _
      · rw [l13_5_s_1, exteriorKappa_superWedge]; exact bracket_mem_derivedSubmodule _ _ _)
    l13_5_hspan]
  congr 1; ext z
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨l, rfl⟩
    rcases fin2_cases l with rfl | rfl
    · left; exact l13_5_kappa_s0
    · right; exact l13_5_kappa_s1
  · rintro (rfl | rfl)
    · exact ⟨0, l13_5_kappa_s0⟩
    · exact ⟨1, l13_5_kappa_s1⟩

theorem l13_5_finrank_derived :
    let _ := l13_5Lie
    Module.finrank ℝ ↥(derivedSubmodule (abelianGrading ℝ 1 3)) = 2 :=
  let _ := l13_5Lie
  finrank_derivedSubmodule_eq_of_schurBasis (abelianGrading ℝ 1 3)
    l13_5_u l13_5_v l13_5_s l13_5_alpha l13_5_u_ker l13_5_v_ker
    (fun l ↦ by
      rcases fin2_cases l with rfl | rfl
      · rw [l13_5_s_0, exteriorKappa_superWedge]; exact bracket_mem_derivedSubmodule _ _ _
      · rw [l13_5_s_1, exteriorKappa_superWedge]; exact bracket_mem_derivedSubmodule _ _ _)
    l13_5_hspan l13_5_hα_s

theorem l13_5_hasNilpotencyClass :
    let _ := l13_5Lie
    HasNilpotencyClass (abelianGrading ℝ 1 3) 3 := by
  let _ := l13_5Lie; dsimp only
  refine hasNilpotencyClass_three_of_span (abelianGrading ℝ 1 3) l13_5_derivedSubmodule
    (fun a ha y ↦ ?_) (fun b hb ↦ ?_) (fun b hb y ↦ ?_)
    (Set.mem_singleton (od ℝ 0)) (od_ne_zero ℝ 0)
  · refine bracket_mem_submodule_of_ev_od (fun i ↦ ?_) (fun c ↦ ?_) y
    · obtain rfl := Fin.eq_zero i
      rcases ha with rfl | ha
      · rw [bracket_skew (od_mem_one ℝ 0) (ev_mem_zero ℝ 0), koszulSign_zero_right, one_smul,
          l13_5_br_a_alpha, neg_zero]
        exact zero_mem _
      · rw [Set.mem_singleton_iff] at ha; subst ha
        rw [bracket_skew (od_mem_one ℝ 1) (ev_mem_zero ℝ 0), koszulSign_zero_right, one_smul,
          l13_5_br_a_beta]
        exact neg_mem (Submodule.subset_span (Set.mem_singleton _))
    · rcases ha with rfl | ha
      · have h0 : l13_5Lie.bracket (od ℝ 0) (od ℝ c) = (0 : (Fin 1 → ℝ) × (Fin 3 → ℝ)) := by
          rw [l13_5Lie_bracket]
          refine Prod.ext rfl (funext fun k ↦ ?_)
          rcases fin3_cases k with rfl | rfl | rfl <;> simp
        rw [h0]; exact zero_mem _
      · rw [Set.mem_singleton_iff] at ha; subst ha
        have h0 : l13_5Lie.bracket (od ℝ 1) (od ℝ c) = (0 : (Fin 1 → ℝ) × (Fin 3 → ℝ)) := by
          rw [l13_5Lie_bracket]
          refine Prod.ext rfl (funext fun k ↦ ?_)
          rcases fin3_cases k with rfl | rfl | rfl <;> simp
        rw [h0]; exact zero_mem _
  · rw [Set.mem_singleton_iff] at hb; subst hb
    rw [← l13_5_br_a_beta, bracket_skew (ev_mem_zero ℝ 0) (od_mem_one ℝ 1),
      koszulSign_zero_left, one_smul]
    refine neg_mem (bracket_mem_bracketSubmodule _ ?_ trivial)
    rw [← l13_5_br_a_gamma]; exact bracket_mem_derivedSubmodule _ _ _
  · rw [Set.mem_singleton_iff] at hb; subst hb
    rw [l13_5Lie_bracket]
    refine Prod.ext (funext fun _ ↦ by simp) (funext fun k ↦ ?_)
    rcases fin3_cases k with rfl | rfl | rfl <;> simp

theorem l13_5_isNilpotent :
    let _ := l13_5Lie
    IsNilpotent (abelianGrading ℝ 1 3) :=
  let _ := l13_5Lie
  l13_5_hasNilpotencyClass.isNilpotent

theorem l13_5_isMaximalClass :
    let _ := l13_5Lie
    IsMaximalClass (abelianGrading ℝ 1 3) :=
  let _ := l13_5Lie
  isMaximalClass_of_finrank (abelianGrading ℝ 1 3)
    (finrank_abelianGrading_zero ℝ 1 3) (finrank_abelianGrading_one ℝ 1 3) l13_5_finrank_derived rfl

theorem l13_5_isStrictMaximalClass :
    let _ := l13_5Lie
    IsStrictMaximalClass (abelianGrading ℝ 1 3) :=
  let _ := l13_5Lie
  isStrictMaximalClass_of_class (abelianGrading ℝ 1 3)
    (finrank_abelianGrading_zero ℝ 1 3) (finrank_abelianGrading_one ℝ 1 3)
    l13_5_hasNilpotencyClass rfl

theorem l13_5_sInvariant :
    let _ := l13_5Lie
    sInvariant (abelianGrading ℝ 1 3) = 4 := by
  let _ := l13_5Lie; dsimp only
  rw [sInvariant_eq_of_dim (abelianGrading ℝ 1 3)
    (finrank_abelianGrading_zero ℝ 1 3) (finrank_abelianGrading_one ℝ 1 3) l13_5_schurDim]
  norm_num

end Table2

end Papers.arxiv_2309_05415
