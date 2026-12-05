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

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Table 3 Lie Superalgebras (`L_{2,2}^{(9)}`, `L_{2,2}^{(10)}`, `L_{2,2}^{(11)}`, `L_{2,2}^{(12)}`)

This module constructs the four `(2 | 2)`-dimensional non-trivial nilpotent Lie superalgebras from
Table 3 (`main.tex:222-238`) and computes their derived submodules, nilpotency classes, exact
Schur multiplier equivalences `M(L) ≃ A(p | q)`, `schurSuperDim`, `schurDim`, and `sInvariant`:
- `L_{2,2}^{(9)}`: `M ≃ A(1 | 0)`, `dim M = 1`, `s = 5`.
- `L_{2,2}^{(10)}`: `M ≃ A(1 | 0)`, `dim M = 1`, `s = 5`.
- `L_{2,2}^{(11)}(p)`: `M ≃ A(1 | 0)`, `dim M = 1`, `s = 5` for `p ≠ ±1/2`, and the exact
  exception `M ≃ A(1 | 1)`, `dim M = 2`, `s = 4` at `p = 1/2` (`p > 0`).
- `L_{2,2}^{(12)}(p)`: `M ≃ A(1 | 0)`, `dim M = 1`, `s = 5` for all `p : ℝ`.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source correspondence
- `main.tex` (`arXiv:2309.05415v2`): Table 3 (`L222-238`),
  Theorem `t` / Table 7 (`L290-313`), and Table 8 (`L336-366`).

## Formalization notes
- `main.tex:230,305,349`: Tables 3, 7, and 8 claim `M(L_{2,2}^{(9)}) ≃ A(1 | 1)` (`dim = 2`,
  `s = 4`), whereas Jacobi gives `[α, α] ∧ β = 2(α ∧ [α, β]) = 0` and `[β, β] ∧ α = 0`, so the
  true Schur multiplier is `A(1 | 0)` (`dim = 1`, `s = 5`).
- `main.tex:232-233,303,351`: Tables 3, 7, and 8 omit the `p = 1/2` (`p > 0`) exception in
  `L_{2,2}^{(11)}(p)`, where `(1 - 4p²) = 0` leaves `a ∧ β = -(b ∧ α) ≠ 0` and gives
  `M(L_{2,2}^{(11)}(1/2)) ≃ A(1 | 1)` (`dim = 2`, `s = 4`).
-/

public section

namespace Papers.arxiv_2309_05415

open Superalgebra LieSuperalgebra

/-! ### Table 3 (`L_{2,2}^{(9)}`, `(2 | 2)`, `[α, α] = a`, `[β, β] = b`) -/

section L22_9

private def l22_9_b11 : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
  mkPiBilinear (fun u v i ↦ if i = 0 then u 0 * v 0 else u 1 * v 1)
    (fun _ _ _ _ ↦ by simp only [Pi.add_apply]; split_ifs <;> ring)
    (fun _ _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring)
    (fun _ _ _ _ ↦ by simp only [Pi.add_apply]; split_ifs <;> ring)
    (fun _ _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring)

private lemma l22_9_b11_apply (u v : Fin 2 → ℝ) (i : Fin 2) :
    l22_9_b11 u v i = if i = 0 then u 0 * v 0 else u 1 * v 1 := by
  simp [l22_9_b11]

/-- Table 3 (`L230`): `L_{2,2}^{(9)}` of superdimension `(2 | 2)` with `[α, α] = a`,
`[β, β] = b`. -/
@[instance_reducible]
def l22_9Lie : LieSuperalgebra ℝ (abelianGrading ℝ 2 2) :=
  mkZeroEvenLieSuperalgebra 0 l22_9_b11
    (fun _ _ ↦ funext fun i ↦ by rcases fin2_cases i with rfl | rfl <;>
      simp [l22_9_b11_apply, mul_comm])
    (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp)

@[simp]
theorem l22_9Lie_bracket (x y : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    l22_9Lie.bracket x y =
      (fun i ↦ if i = 0 then x.2 0 * y.2 0 else x.2 1 * y.2 1, 0) := by
  rw [l22_9Lie, mkZeroEvenLieSuperalgebra_bracket, mkTableBracket_apply]
  refine Prod.ext (funext fun i ↦ ?_) (funext fun _ ↦ by simp)
  rcases fin2_cases i with rfl | rfl <;> simp [l22_9_b11_apply]

private lemma l22_9_br_alpha_alpha :
    l22_9Lie.bracket (od ℝ 0) (od ℝ 0) = (ev ℝ 0 : (Fin 2 → ℝ) × (Fin 2 → ℝ)) := by
  rw [l22_9Lie_bracket]
  refine Prod.ext (funext fun i ↦ ?_) (funext fun _ ↦ by simp)
  rcases fin2_cases i with rfl | rfl <;> simp

private lemma l22_9_br_beta_beta :
    l22_9Lie.bracket (od ℝ 1) (od ℝ 1) = (ev ℝ 1 : (Fin 2 → ℝ) × (Fin 2 → ℝ)) := by
  rw [l22_9Lie_bracket]
  refine Prod.ext (funext fun i ↦ ?_) (funext fun _ ↦ by simp)
  rcases fin2_cases i with rfl | rfl <;> simp

private lemma l22_9_br_alpha_beta :
    l22_9Lie.bracket (od ℝ 0) (od ℝ 1) = (0 : (Fin 2 → ℝ) × (Fin 2 → ℝ)) := by
  rw [l22_9Lie_bracket]
  exact Prod.ext (funext fun i ↦ by rcases fin2_cases i with rfl | rfl <;> simp) rfl

private lemma l22_9_br_ev_any (i : Fin 2) (y : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    l22_9Lie.bracket (ev ℝ i) y = 0 := by
  rw [l22_9Lie_bracket]
  exact Prod.ext (funext fun j ↦ by rcases fin2_cases j with rfl | rfl <;> simp) rfl

private noncomputable def l22_9_u :
    let _ := l22_9Lie
    Fin 1 → SuperExteriorSquare ℝ (abelianGrading ℝ 2 2) :=
  let _ := l22_9Lie
  ![superWedge (abelianGrading ℝ 2 2) (od ℝ 0) (od ℝ 1)]

private noncomputable def l22_9_s :
    let _ := l22_9Lie
    Fin 2 → SuperExteriorSquare ℝ (abelianGrading ℝ 2 2) :=
  let _ := l22_9Lie
  ![superWedge (abelianGrading ℝ 2 2) (od ℝ 0) (od ℝ 0),
    superWedge (abelianGrading ℝ 2 2) (od ℝ 1) (od ℝ 1)]

private lemma l22_9_u_0 :
    let _ := l22_9Lie
    l22_9_u 0 = superWedge (abelianGrading ℝ 2 2) (od ℝ 0) (od ℝ 1) :=
  let _ := l22_9Lie; rfl

private lemma l22_9_s_0 :
    let _ := l22_9Lie
    l22_9_s 0 = superWedge (abelianGrading ℝ 2 2) (od ℝ 0) (od ℝ 0) :=
  let _ := l22_9Lie; rfl

private lemma l22_9_s_1 :
    let _ := l22_9Lie
    l22_9_s 1 = superWedge (abelianGrading ℝ 2 2) (od ℝ 1) (od ℝ 1) :=
  let _ := l22_9Lie; rfl

private lemma l22_9_kappa_s0 :
    let _ := l22_9Lie
    exteriorKappa (abelianGrading ℝ 2 2) (l22_9_s 0) = ev ℝ 0 := by
  let _ := l22_9Lie; dsimp only
  rw [l22_9_s_0, exteriorKappa_superWedge]; exact l22_9_br_alpha_alpha

private lemma l22_9_kappa_s1 :
    let _ := l22_9Lie
    exteriorKappa (abelianGrading ℝ 2 2) (l22_9_s 1) = ev ℝ 1 := by
  let _ := l22_9Lie; dsimp only
  rw [l22_9_s_1, exteriorKappa_superWedge]; exact l22_9_br_beta_beta

private def l22_9_alpha : Fin 2 → (Fin 2 → ℝ) × (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
  ![fstCoord ℝ 0, fstCoord ℝ 1]

private lemma l22_9_alpha_0 : l22_9_alpha 0 = fstCoord ℝ 0 := by rfl
private lemma l22_9_alpha_1 : l22_9_alpha 1 = fstCoord ℝ 1 := by rfl

private lemma l22_9_u_ker (i : Fin 1) :
    let _ := l22_9Lie
    exteriorKappa (abelianGrading ℝ 2 2) (l22_9_u i) = 0 := by
  let _ := l22_9Lie; dsimp only
  obtain rfl := Fin.eq_zero i
  rw [l22_9_u_0, exteriorKappa_superWedge]
  exact l22_9_br_alpha_beta

private noncomputable def l22_9_Phi :
    let _ := l22_9Lie
    Fin 1 → SuperExteriorSquare ℝ (abelianGrading ℝ 2 2) →ₗ[ℝ] ℝ :=
  let _ := l22_9Lie
  ![evenCocycleLift 0 0 l22_9_b11 l22_9Lie
    (fun x y ↦ by rw [l22_9Lie, mkZeroEvenLieSuperalgebra_bracket]) 0
    (mkFormBilinear (fun u v ↦ u 0 * v 1 + u 1 * v 0)
      (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
      (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
      (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
      (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring))
    (fun _ _ ↦ by simp) (fun _ ↦ by simp) (fun _ _ ↦ by simp only [mkFormBilinear_apply]; ring)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)]

private lemma l22_9_hspan (x y : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    let _ := l22_9Lie
    superWedge (abelianGrading ℝ 2 2) x y ∈
      Submodule.span ℝ (Set.range l22_9_u ∪
        Set.range (Fin.elim0 : Fin 0 → _) ∪ Set.range l22_9_s) := by
  let _ := l22_9Lie; dsimp only
  refine span_superWedge_of_ev_od (K := ℝ) (m := 2) (n := 2) _ ?_ ?_ ?_ x y
  · intro i j hij
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
    · omega
    · have hjac := superWedge_jacobi (abelianGrading ℝ 2 2) (ev ℝ 1)
        (od_mem_one ℝ 0) (od_mem_one ℝ 0)
      rw [l22_9_br_alpha_alpha] at hjac
      have h01 : l22_9Lie.bracket (od ℝ 0) (ev ℝ 1) = 0 := by
        rw [bracket_skew (od_mem_one ℝ 0) (ev_mem_zero ℝ 1), l22_9_br_ev_any, smul_zero, neg_zero]
      rw [h01, map_zero, smul_zero, sub_self] at hjac
      rw [hjac]; exact zero_mem _
    · omega
    · omega
  · intro i b
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases b with rfl | rfl
    · rw [← l22_9_br_alpha_alpha, superWedge_bracket_self_self_eq_zero _ (od_mem_one ℝ 0)]
      exact zero_mem _
    · have hjac := superWedge_jacobi (abelianGrading ℝ 2 2) (od ℝ 1)
        (od_mem_one ℝ 0) (od_mem_one ℝ 0)
      rw [l22_9_br_alpha_alpha, l22_9_br_alpha_beta, map_zero, smul_zero, sub_self] at hjac
      rw [hjac]; exact zero_mem _
    · have hjac := superWedge_jacobi (abelianGrading ℝ 2 2) (od ℝ 0)
        (od_mem_one ℝ 1) (od_mem_one ℝ 1)
      have hba : l22_9Lie.bracket (od ℝ 1) (od ℝ 0) = 0 := by
        rw [bracket_skew (od_mem_one ℝ 1) (od_mem_one ℝ 0), l22_9_br_alpha_beta, smul_zero,
          neg_zero]
      rw [l22_9_br_beta_beta, hba, map_zero, smul_zero, sub_self] at hjac
      rw [hjac]; exact zero_mem _
    · rw [← l22_9_br_beta_beta, superWedge_bracket_self_self_eq_zero _ (od_mem_one ℝ 1)]
      exact zero_mem _
  · intro a b hab
    rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl
    · rw [← l22_9_s_0]; exact Submodule.subset_span (Or.inr ⟨0, rfl⟩)
    · rw [← l22_9_u_0]; exact Submodule.subset_span (Or.inl (Or.inl ⟨0, rfl⟩))
    · omega
    · rw [← l22_9_s_1]; exact Submodule.subset_span (Or.inr ⟨1, rfl⟩)

private lemma l22_9_hα_s (l₁ l₂ : Fin 2) :
    let _ := l22_9Lie
    l22_9_alpha l₁ (exteriorKappa (abelianGrading ℝ 2 2) (l22_9_s l₂)) =
      if l₁ = l₂ then 1 else 0 := by
  let _ := l22_9Lie; dsimp only
  rcases fin2_cases l₁ with rfl | rfl <;> rcases fin2_cases l₂ with rfl | rfl
  · rw [l22_9_alpha_0, l22_9_kappa_s0]; simp
  · rw [l22_9_alpha_0, l22_9_kappa_s1]; simp
  · rw [l22_9_alpha_1, l22_9_kappa_s0]; simp
  · rw [l22_9_alpha_1, l22_9_kappa_s1]; simp

/-- Schur multiplier isomorphism `M(L_{2,2}^{(9)}) ≃ A(1 | 0)`. -/
noncomputable def l22_9_schurEquiv :
    let _ := l22_9Lie
    let _ := decompositionSchurMultiplier (abelianGrading ℝ 2 2)
    let _ := schurMultiplierLieSuperalgebra (abelianGrading ℝ 2 2)
    let _ := abelianModel ℝ 1 0
    LieSuperalgebra.Equiv ℝ (schurMultiplierGrading ℝ (abelianGrading ℝ 2 2))
      (abelianGrading ℝ 1 0) :=
  let _ := l22_9Lie
  schurBasisEquivAbelian (abelianGrading ℝ 2 2) l22_9_u Fin.elim0 l22_9_s
    l22_9_Phi Fin.elim0 l22_9_alpha
    (fun i ↦ by
      obtain rfl := Fin.eq_zero i; rw [l22_9_u_0]
      rw [show (0 : ZMod 2) = 1 + 1 by decide]
      exact superWedge_mem_grading (abelianGrading ℝ 2 2) (od_mem_one ℝ 0) (od_mem_one ℝ 1))
    (fun j ↦ Fin.elim0 j) l22_9_u_ker (fun j ↦ Fin.elim0 j) l22_9_hspan
    (fun i₁ i₂ ↦ by
      obtain rfl := Fin.eq_zero i₁; obtain rfl := Fin.eq_zero i₂
      change l22_9_Phi 0 (l22_9_u 0) = 1; rw [l22_9_u_0]
      change evenCocycleLift _ _ _ _ _ _ _ _ _ _ _ _ (superWedge _ _ _) = 1
      rw [evenCocycleLift_superWedge]; simp)
    (fun _ j ↦ Fin.elim0 j) (fun j _ ↦ Fin.elim0 j) (fun j _ ↦ Fin.elim0 j) l22_9_hα_s

theorem l22_9_schurSuperDim :
    let _ := l22_9Lie
    schurSuperDim (abelianGrading ℝ 2 2) = (1, 0) :=
  let _ := l22_9Lie; schurSuperDim_eq_of_equiv _ l22_9_schurEquiv

theorem l22_9_schurDim :
    let _ := l22_9Lie
    schurDim (abelianGrading ℝ 2 2) = 1 :=
  let _ := l22_9Lie; schurDim_eq_of_equiv _ l22_9_schurEquiv

theorem l22_9_derivedSubmodule :
    let _ := l22_9Lie
    derivedSubmodule (abelianGrading ℝ 2 2) = Submodule.span ℝ {ev ℝ 0, ev ℝ 1} := by
  let _ := l22_9Lie; dsimp only
  rw [derivedSubmodule_eq_span_of_schurBasis (abelianGrading ℝ 2 2)
    l22_9_u Fin.elim0 l22_9_s l22_9_u_ker (fun j ↦ Fin.elim0 j)
    (fun l ↦ by
      rcases fin2_cases l with rfl | rfl
      · rw [l22_9_s_0, exteriorKappa_superWedge]; exact bracket_mem_derivedSubmodule _ _ _
      · rw [l22_9_s_1, exteriorKappa_superWedge]; exact bracket_mem_derivedSubmodule _ _ _)
    l22_9_hspan]
  congr 1; ext z
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨l, rfl⟩
    rcases fin2_cases l with rfl | rfl
    · left; exact l22_9_kappa_s0
    · right; exact l22_9_kappa_s1
  · rintro (rfl | rfl)
    · exact ⟨0, l22_9_kappa_s0⟩
    · exact ⟨1, l22_9_kappa_s1⟩

theorem l22_9_finrank_derived :
    let _ := l22_9Lie
    Module.finrank ℝ ↥(derivedSubmodule (abelianGrading ℝ 2 2)) = 2 :=
  let _ := l22_9Lie
  finrank_derivedSubmodule_eq_of_schurBasis (abelianGrading ℝ 2 2)
    l22_9_u Fin.elim0 l22_9_s l22_9_alpha l22_9_u_ker (fun j ↦ Fin.elim0 j)
    (fun l ↦ by
      rcases fin2_cases l with rfl | rfl
      · rw [l22_9_s_0, exteriorKappa_superWedge]; exact bracket_mem_derivedSubmodule _ _ _
      · rw [l22_9_s_1, exteriorKappa_superWedge]; exact bracket_mem_derivedSubmodule _ _ _)
    l22_9_hspan l22_9_hα_s

theorem l22_9_hasNilpotencyClass :
    let _ := l22_9Lie
    HasNilpotencyClass (abelianGrading ℝ 2 2) 2 := by
  let _ := l22_9Lie; dsimp only
  refine hasNilpotencyClass_two_of_span (abelianGrading ℝ 2 2) l22_9_derivedSubmodule
    (fun a ha y ↦ ?_) (Set.mem_insert (ev ℝ 0) _) (ev_ne_zero ℝ 0)
  rcases ha with rfl | rfl
  · exact l22_9_br_ev_any 0 y
  · exact l22_9_br_ev_any 1 y

theorem l22_9_isNilpotent :
    let _ := l22_9Lie
    IsNilpotent (abelianGrading ℝ 2 2) :=
  let _ := l22_9Lie; l22_9_hasNilpotencyClass.isNilpotent

theorem l22_9_isMaximalClass :
    let _ := l22_9Lie
    IsMaximalClass (abelianGrading ℝ 2 2) :=
  let _ := l22_9Lie
  isMaximalClass_of_finrank (abelianGrading ℝ 2 2)
    (finrank_abelianGrading_zero ℝ 2 2) (finrank_abelianGrading_one ℝ 2 2) l22_9_finrank_derived rfl

theorem l22_9_sInvariant :
    let _ := l22_9Lie
    sInvariant (abelianGrading ℝ 2 2) = 5 := by
  let _ := l22_9Lie; dsimp only
  rw [sInvariant_eq_of_dim (abelianGrading ℝ 2 2)
    (finrank_abelianGrading_zero ℝ 2 2) (finrank_abelianGrading_one ℝ 2 2) l22_9_schurDim]
  norm_num

end L22_9

/-! ### Table 3 (`L_{2,2}^{(10)}`, `(2 | 2)`, `[α, α] = a`, `[β, β] = b`, `[α, β] = a`) -/

section L22_10

private def l22_10_b11 : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
  mkPiBilinear (fun u v i ↦ if i = 0 then u 0 * v 0 + u 0 * v 1 + u 1 * v 0 else u 1 * v 1)
    (fun _ _ _ _ ↦ by simp only [Pi.add_apply]; split_ifs <;> ring)
    (fun _ _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring)
    (fun _ _ _ _ ↦ by simp only [Pi.add_apply]; split_ifs <;> ring)
    (fun _ _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring)

private lemma l22_10_b11_apply (u v : Fin 2 → ℝ) (i : Fin 2) :
    l22_10_b11 u v i = if i = 0 then u 0 * v 0 + u 0 * v 1 + u 1 * v 0 else u 1 * v 1 := by
  simp [l22_10_b11]

/-- Table 3 (`L231`): `L_{2,2}^{(10)}` of superdimension `(2 | 2)` with `[α, α] = a`,
`[β, β] = b`, `[α, β] = a`. -/
@[instance_reducible]
def l22_10Lie : LieSuperalgebra ℝ (abelianGrading ℝ 2 2) :=
  mkZeroEvenLieSuperalgebra 0 l22_10_b11
    (fun _ _ ↦ funext fun i ↦ by
      rcases fin2_cases i with rfl | rfl <;> (simp [l22_10_b11_apply]; ring))
    (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp)

@[simp]
theorem l22_10Lie_bracket (x y : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    l22_10Lie.bracket x y =
      (fun i ↦ if i = 0 then x.2 0 * y.2 0 + x.2 0 * y.2 1 + x.2 1 * y.2 0 else x.2 1 * y.2 1,
        0) := by
  rw [l22_10Lie, mkZeroEvenLieSuperalgebra_bracket, mkTableBracket_apply]
  refine Prod.ext (funext fun i ↦ ?_) (funext fun _ ↦ by simp)
  rcases fin2_cases i with rfl | rfl <;> simp [l22_10_b11_apply]

private lemma l22_10_br_alpha_alpha :
    l22_10Lie.bracket (od ℝ 0) (od ℝ 0) = (ev ℝ 0 : (Fin 2 → ℝ) × (Fin 2 → ℝ)) := by
  rw [l22_10Lie_bracket]
  exact Prod.ext (funext fun i ↦ by rcases fin2_cases i with rfl | rfl <;> simp) (by simp)

private lemma l22_10_br_beta_beta :
    l22_10Lie.bracket (od ℝ 1) (od ℝ 1) = (ev ℝ 1 : (Fin 2 → ℝ) × (Fin 2 → ℝ)) := by
  rw [l22_10Lie_bracket]
  exact Prod.ext (funext fun i ↦ by rcases fin2_cases i with rfl | rfl <;> simp) (by simp)

private lemma l22_10_br_alpha_beta :
    l22_10Lie.bracket (od ℝ 0) (od ℝ 1) = (ev ℝ 0 : (Fin 2 → ℝ) × (Fin 2 → ℝ)) := by
  rw [l22_10Lie_bracket]
  exact Prod.ext (funext fun i ↦ by rcases fin2_cases i with rfl | rfl <;> simp) (by simp)

private lemma l22_10_br_ev_any (i : Fin 2) (y : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    l22_10Lie.bracket (ev ℝ i) y = 0 := by
  rw [l22_10Lie_bracket]
  exact Prod.ext (funext fun j ↦ by rcases fin2_cases j with rfl | rfl <;> simp) (by simp)

private noncomputable def l22_10_u :
    let _ := l22_10Lie
    Fin 1 → SuperExteriorSquare ℝ (abelianGrading ℝ 2 2) :=
  let _ := l22_10Lie
  ![superWedge (abelianGrading ℝ 2 2) (od ℝ 0) (od ℝ 1) -
    superWedge (abelianGrading ℝ 2 2) (od ℝ 0) (od ℝ 0)]

private noncomputable def l22_10_s :
    let _ := l22_10Lie
    Fin 2 → SuperExteriorSquare ℝ (abelianGrading ℝ 2 2) :=
  let _ := l22_10Lie
  ![superWedge (abelianGrading ℝ 2 2) (od ℝ 0) (od ℝ 0),
    superWedge (abelianGrading ℝ 2 2) (od ℝ 1) (od ℝ 1)]

private lemma l22_10_u_0 :
    let _ := l22_10Lie
    l22_10_u 0 = superWedge (abelianGrading ℝ 2 2) (od ℝ 0) (od ℝ 1) -
      superWedge (abelianGrading ℝ 2 2) (od ℝ 0) (od ℝ 0) :=
  let _ := l22_10Lie; rfl

private lemma l22_10_s_0 :
    let _ := l22_10Lie
    l22_10_s 0 = superWedge (abelianGrading ℝ 2 2) (od ℝ 0) (od ℝ 0) :=
  let _ := l22_10Lie; rfl

private lemma l22_10_s_1 :
    let _ := l22_10Lie
    l22_10_s 1 = superWedge (abelianGrading ℝ 2 2) (od ℝ 1) (od ℝ 1) :=
  let _ := l22_10Lie; rfl

private lemma l22_10_kappa_s0 :
    let _ := l22_10Lie
    exteriorKappa (abelianGrading ℝ 2 2) (l22_10_s 0) = ev ℝ 0 := by
  let _ := l22_10Lie; dsimp only
  rw [l22_10_s_0, exteriorKappa_superWedge]; exact l22_10_br_alpha_alpha

private lemma l22_10_kappa_s1 :
    let _ := l22_10Lie
    exteriorKappa (abelianGrading ℝ 2 2) (l22_10_s 1) = ev ℝ 1 := by
  let _ := l22_10Lie; dsimp only
  rw [l22_10_s_1, exteriorKappa_superWedge]; exact l22_10_br_beta_beta

private def l22_10_alpha : Fin 2 → (Fin 2 → ℝ) × (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
  ![fstCoord ℝ 0, fstCoord ℝ 1]

private lemma l22_10_alpha_0 : l22_10_alpha 0 = fstCoord ℝ 0 := by rfl
private lemma l22_10_alpha_1 : l22_10_alpha 1 = fstCoord ℝ 1 := by rfl

private lemma l22_10_u_ker (i : Fin 1) :
    let _ := l22_10Lie
    exteriorKappa (abelianGrading ℝ 2 2) (l22_10_u i) = 0 := by
  let _ := l22_10Lie; dsimp only
  obtain rfl := Fin.eq_zero i
  rw [l22_10_u_0, map_sub, exteriorKappa_superWedge, exteriorKappa_superWedge,
    l22_10_br_alpha_beta, l22_10_br_alpha_alpha, sub_self]

private noncomputable def l22_10_Phi :
    let _ := l22_10Lie
    Fin 1 → SuperExteriorSquare ℝ (abelianGrading ℝ 2 2) →ₗ[ℝ] ℝ :=
  let _ := l22_10Lie
  ![evenCocycleLift 0 0 l22_10_b11 l22_10Lie
    (fun x y ↦ by rw [l22_10Lie, mkZeroEvenLieSuperalgebra_bracket]) 0
    (mkFormBilinear (fun u v ↦ u 0 * v 1 + u 1 * v 0)
      (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
      (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
      (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
      (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring))
    (fun _ _ ↦ by simp) (fun _ ↦ by simp) (fun _ _ ↦ by simp only [mkFormBilinear_apply]; ring)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)]

private lemma l22_10_hspan (x y : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    let _ := l22_10Lie
    superWedge (abelianGrading ℝ 2 2) x y ∈
      Submodule.span ℝ (Set.range l22_10_u ∪
        Set.range (Fin.elim0 : Fin 0 → _) ∪ Set.range l22_10_s) := by
  let _ := l22_10Lie; dsimp only
  have ha_alpha : superWedge (abelianGrading ℝ 2 2) (ev ℝ 0) (od ℝ 0) = 0 := by
    rw [← l22_10_br_alpha_alpha]
    exact superWedge_bracket_self_self_eq_zero _ (od_mem_one ℝ 0)
  have hb_beta : superWedge (abelianGrading ℝ 2 2) (ev ℝ 1) (od ℝ 1) = 0 := by
    rw [← l22_10_br_beta_beta]
    exact superWedge_bracket_self_self_eq_zero _ (od_mem_one ℝ 1)
  have ha_beta : superWedge (abelianGrading ℝ 2 2) (ev ℝ 0) (od ℝ 1) = 0 := by
    have hjac := superWedge_jacobi (abelianGrading ℝ 2 2) (od ℝ 1)
      (od_mem_one ℝ 0) (od_mem_one ℝ 0)
    rw [l22_10_br_alpha_alpha, l22_10_br_alpha_beta, koszulSign_one_one, Units.neg_smul,
      one_smul, sub_neg_eq_add, superWedge_skew_oe _ (od_mem_one ℝ 0) (ev_mem_zero ℝ 0),
      ha_alpha, neg_zero, add_zero] at hjac
    exact hjac
  refine span_superWedge_of_ev_od (K := ℝ) (m := 2) (n := 2) _ ?_ ?_ ?_ x y
  · intro i j hij
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
    · omega
    · have hjac := superWedge_jacobi (abelianGrading ℝ 2 2) (ev ℝ 1)
        (od_mem_one ℝ 0) (od_mem_one ℝ 0)
      rw [l22_10_br_alpha_alpha] at hjac
      have h01 : l22_10Lie.bracket (od ℝ 0) (ev ℝ 1) = 0 := by
        rw [bracket_skew (od_mem_one ℝ 0) (ev_mem_zero ℝ 1), l22_10_br_ev_any, smul_zero, neg_zero]
      rw [h01, map_zero, smul_zero, sub_self] at hjac
      rw [hjac]; exact zero_mem _
    · omega
    · omega
  · intro i b
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases b with rfl | rfl
    · rw [ha_alpha]; exact zero_mem _
    · rw [ha_beta]; exact zero_mem _
    · have hjac := superWedge_jacobi (abelianGrading ℝ 2 2) (od ℝ 0)
        (od_mem_one ℝ 1) (od_mem_one ℝ 1)
      have hba : l22_10Lie.bracket (od ℝ 1) (od ℝ 0) = ev ℝ 0 := by
        rw [bracket_skew (od_mem_one ℝ 1) (od_mem_one ℝ 0), koszulSign_one_one, Units.neg_smul,
          one_smul, neg_neg, l22_10_br_alpha_beta]
      rw [l22_10_br_beta_beta, hba, koszulSign_one_one, Units.neg_smul, one_smul, sub_neg_eq_add,
        superWedge_skew_oe _ (od_mem_one ℝ 1) (ev_mem_zero ℝ 0), ha_beta, neg_zero,
        add_zero] at hjac
      rw [hjac]; exact zero_mem _
    · rw [hb_beta]; exact zero_mem _
  · intro a b hab
    rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl
    · rw [← l22_10_s_0]; exact Submodule.subset_span (Or.inr ⟨0, rfl⟩)
    · have heq : superWedge (abelianGrading ℝ 2 2) (od ℝ 0) (od ℝ 1) =
          l22_10_u 0 + l22_10_s 0 := by
        rw [l22_10_u_0, l22_10_s_0, sub_add_cancel]
      rw [heq]
      exact add_mem (Submodule.subset_span (Or.inl (Or.inl ⟨0, rfl⟩)))
        (Submodule.subset_span (Or.inr ⟨0, rfl⟩))
    · omega
    · rw [← l22_10_s_1]; exact Submodule.subset_span (Or.inr ⟨1, rfl⟩)

private lemma l22_10_hα_s (l₁ l₂ : Fin 2) :
    let _ := l22_10Lie
    l22_10_alpha l₁ (exteriorKappa (abelianGrading ℝ 2 2) (l22_10_s l₂)) =
      if l₁ = l₂ then 1 else 0 := by
  let _ := l22_10Lie; dsimp only
  rcases fin2_cases l₁ with rfl | rfl <;> rcases fin2_cases l₂ with rfl | rfl
  · rw [l22_10_alpha_0, l22_10_kappa_s0]; simp
  · rw [l22_10_alpha_0, l22_10_kappa_s1]; simp
  · rw [l22_10_alpha_1, l22_10_kappa_s0]; simp
  · rw [l22_10_alpha_1, l22_10_kappa_s1]; simp

/-- Schur multiplier isomorphism `M(L_{2,2}^{(10)}) ≃ A(1 | 0)`. -/
noncomputable def l22_10_schurEquiv :
    let _ := l22_10Lie
    let _ := decompositionSchurMultiplier (abelianGrading ℝ 2 2)
    let _ := schurMultiplierLieSuperalgebra (abelianGrading ℝ 2 2)
    let _ := abelianModel ℝ 1 0
    LieSuperalgebra.Equiv ℝ (schurMultiplierGrading ℝ (abelianGrading ℝ 2 2))
      (abelianGrading ℝ 1 0) :=
  let _ := l22_10Lie
  schurBasisEquivAbelian (abelianGrading ℝ 2 2) l22_10_u Fin.elim0 l22_10_s
    l22_10_Phi Fin.elim0 l22_10_alpha
    (fun i ↦ by
      obtain rfl := Fin.eq_zero i; rw [l22_10_u_0]
      rw [show (0 : ZMod 2) = 1 + 1 by decide]
      exact sub_mem
        (superWedge_mem_grading (abelianGrading ℝ 2 2) (od_mem_one ℝ 0) (od_mem_one ℝ 1))
        (superWedge_mem_grading (abelianGrading ℝ 2 2) (od_mem_one ℝ 0) (od_mem_one ℝ 0)))
    (fun j ↦ Fin.elim0 j) l22_10_u_ker (fun j ↦ Fin.elim0 j) l22_10_hspan
    (fun i₁ i₂ ↦ by
      obtain rfl := Fin.eq_zero i₁; obtain rfl := Fin.eq_zero i₂
      change l22_10_Phi 0 (l22_10_u 0) = 1; rw [l22_10_u_0, map_sub]
      change evenCocycleLift _ _ _ _ _ _ _ _ _ _ _ _ (superWedge _ _ _) -
        evenCocycleLift _ _ _ _ _ _ _ _ _ _ _ _ (superWedge _ _ _) = 1
      rw [evenCocycleLift_superWedge, evenCocycleLift_superWedge]; simp)
    (fun _ j ↦ Fin.elim0 j) (fun j _ ↦ Fin.elim0 j) (fun j _ ↦ Fin.elim0 j) l22_10_hα_s

theorem l22_10_schurSuperDim :
    let _ := l22_10Lie
    schurSuperDim (abelianGrading ℝ 2 2) = (1, 0) :=
  let _ := l22_10Lie; schurSuperDim_eq_of_equiv _ l22_10_schurEquiv

theorem l22_10_schurDim :
    let _ := l22_10Lie
    schurDim (abelianGrading ℝ 2 2) = 1 :=
  let _ := l22_10Lie; schurDim_eq_of_equiv _ l22_10_schurEquiv

theorem l22_10_derivedSubmodule :
    let _ := l22_10Lie
    derivedSubmodule (abelianGrading ℝ 2 2) = Submodule.span ℝ {ev ℝ 0, ev ℝ 1} := by
  let _ := l22_10Lie; dsimp only
  rw [derivedSubmodule_eq_span_of_schurBasis (abelianGrading ℝ 2 2)
    l22_10_u Fin.elim0 l22_10_s l22_10_u_ker (fun j ↦ Fin.elim0 j)
    (fun l ↦ by
      rcases fin2_cases l with rfl | rfl
      · rw [l22_10_s_0, exteriorKappa_superWedge]; exact bracket_mem_derivedSubmodule _ _ _
      · rw [l22_10_s_1, exteriorKappa_superWedge]; exact bracket_mem_derivedSubmodule _ _ _)
    l22_10_hspan]
  congr 1; ext z
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨l, rfl⟩
    rcases fin2_cases l with rfl | rfl
    · left; exact l22_10_kappa_s0
    · right; exact l22_10_kappa_s1
  · rintro (rfl | rfl)
    · exact ⟨0, l22_10_kappa_s0⟩
    · exact ⟨1, l22_10_kappa_s1⟩

theorem l22_10_finrank_derived :
    let _ := l22_10Lie
    Module.finrank ℝ ↥(derivedSubmodule (abelianGrading ℝ 2 2)) = 2 :=
  let _ := l22_10Lie
  finrank_derivedSubmodule_eq_of_schurBasis (abelianGrading ℝ 2 2)
    l22_10_u Fin.elim0 l22_10_s l22_10_alpha l22_10_u_ker (fun j ↦ Fin.elim0 j)
    (fun l ↦ by
      rcases fin2_cases l with rfl | rfl
      · rw [l22_10_s_0, exteriorKappa_superWedge]; exact bracket_mem_derivedSubmodule _ _ _
      · rw [l22_10_s_1, exteriorKappa_superWedge]; exact bracket_mem_derivedSubmodule _ _ _)
    l22_10_hspan l22_10_hα_s

theorem l22_10_hasNilpotencyClass :
    let _ := l22_10Lie
    HasNilpotencyClass (abelianGrading ℝ 2 2) 2 := by
  let _ := l22_10Lie; dsimp only
  refine hasNilpotencyClass_two_of_span (abelianGrading ℝ 2 2) l22_10_derivedSubmodule
    (fun a ha y ↦ ?_) (Set.mem_insert (ev ℝ 0) _) (ev_ne_zero ℝ 0)
  rcases ha with rfl | rfl
  · exact l22_10_br_ev_any 0 y
  · exact l22_10_br_ev_any 1 y

theorem l22_10_isNilpotent :
    let _ := l22_10Lie
    IsNilpotent (abelianGrading ℝ 2 2) :=
  let _ := l22_10Lie; l22_10_hasNilpotencyClass.isNilpotent

theorem l22_10_isMaximalClass :
    let _ := l22_10Lie
    IsMaximalClass (abelianGrading ℝ 2 2) :=
  let _ := l22_10Lie
  isMaximalClass_of_finrank (abelianGrading ℝ 2 2)
    (finrank_abelianGrading_zero ℝ 2 2)
      (finrank_abelianGrading_one ℝ 2 2) l22_10_finrank_derived rfl

theorem l22_10_sInvariant :
    let _ := l22_10Lie
    sInvariant (abelianGrading ℝ 2 2) = 5 := by
  let _ := l22_10Lie; dsimp only
  rw [sInvariant_eq_of_dim (abelianGrading ℝ 2 2)
    (finrank_abelianGrading_zero ℝ 2 2) (finrank_abelianGrading_one ℝ 2 2) l22_10_schurDim]
  norm_num

end L22_10

/-! ### Table 3 (`L_{2,2}^{(11)}(p)`, `(2 | 2)`, `[α, α] = a`, `[β, β] = b`, `[α, β] = p(a+b)`) -/

section L22_11

private def l22_11_b11 (p : ℝ) : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
  mkPiBilinear (fun u v i ↦
      if i = 0 then u 0 * v 0 + p * (u 0 * v 1 + u 1 * v 0)
      else u 1 * v 1 + p * (u 0 * v 1 + u 1 * v 0))
    (fun _ _ _ _ ↦ by simp only [Pi.add_apply]; split_ifs <;> ring)
    (fun _ _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring)
    (fun _ _ _ _ ↦ by simp only [Pi.add_apply]; split_ifs <;> ring)
    (fun _ _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring)

private lemma l22_11_b11_apply (p : ℝ) (u v : Fin 2 → ℝ) (i : Fin 2) :
    l22_11_b11 p u v i =
      if i = 0 then u 0 * v 0 + p * (u 0 * v 1 + u 1 * v 0)
      else u 1 * v 1 + p * (u 0 * v 1 + u 1 * v 0) := by
  simp [l22_11_b11]

/-- Table 3 (`L232-233`): `L_{2,2}^{(11)}(p)` of superdimension `(2 | 2)` with `[α, α] = a`,
`[β, β] = b`, `[α, β] = p(a + b)`. -/
@[instance_reducible]
def l22_11Lie (p : ℝ) : LieSuperalgebra ℝ (abelianGrading ℝ 2 2) :=
  mkZeroEvenLieSuperalgebra 0 (l22_11_b11 p)
    (fun _ _ ↦ funext fun i ↦ by
      rcases fin2_cases i with rfl | rfl <;> (simp [l22_11_b11_apply]; ring))
    (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp)

@[simp]
theorem l22_11Lie_bracket (p : ℝ) (x y : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    (l22_11Lie p).bracket x y =
      (fun i ↦ if i = 0 then x.2 0 * y.2 0 + p * (x.2 0 * y.2 1 + x.2 1 * y.2 0)
        else x.2 1 * y.2 1 + p * (x.2 0 * y.2 1 + x.2 1 * y.2 0), 0) := by
  rw [l22_11Lie, mkZeroEvenLieSuperalgebra_bracket, mkTableBracket_apply]
  refine Prod.ext (funext fun i ↦ ?_) (funext fun _ ↦ by simp)
  rcases fin2_cases i with rfl | rfl <;> simp [l22_11_b11_apply]

private lemma l22_11_br_alpha_alpha (p : ℝ) :
    (l22_11Lie p).bracket (od ℝ 0) (od ℝ 0) = (ev ℝ 0 : (Fin 2 → ℝ) × (Fin 2 → ℝ)) := by
  rw [l22_11Lie_bracket]
  exact Prod.ext (funext fun i ↦ by rcases fin2_cases i with rfl | rfl <;> simp) (by simp)

private lemma l22_11_br_beta_beta (p : ℝ) :
    (l22_11Lie p).bracket (od ℝ 1) (od ℝ 1) = (ev ℝ 1 : (Fin 2 → ℝ) × (Fin 2 → ℝ)) := by
  rw [l22_11Lie_bracket]
  exact Prod.ext (funext fun i ↦ by rcases fin2_cases i with rfl | rfl <;> simp) (by simp)

private lemma l22_11_br_alpha_beta (p : ℝ) :
    (l22_11Lie p).bracket (od ℝ 0) (od ℝ 1) =
      p • ((ev ℝ 0 : (Fin 2 → ℝ) × (Fin 2 → ℝ)) + ev ℝ 1) := by
  rw [l22_11Lie_bracket]
  exact Prod.ext (funext fun i ↦ by rcases fin2_cases i with rfl | rfl <;> simp) (by simp)

private lemma l22_11_br_ev_any (p : ℝ) (i : Fin 2) (y : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    (l22_11Lie p).bracket (ev ℝ i) y = 0 := by
  rw [l22_11Lie_bracket]
  exact Prod.ext (funext fun j ↦ by rcases fin2_cases j with rfl | rfl <;> simp) (by simp)

private lemma l22_11_wedge_relations (p : ℝ) :
    let _ := l22_11Lie p
    (superWedge (abelianGrading ℝ 2 2) (ev ℝ 0) (ev ℝ 1) = 0) ∧
    (superWedge (abelianGrading ℝ 2 2) (ev ℝ 0) (od ℝ 0) = 0) ∧
    (superWedge (abelianGrading ℝ 2 2) (ev ℝ 1) (od ℝ 1) = 0) ∧
    (superWedge (abelianGrading ℝ 2 2) (ev ℝ 0) (od ℝ 1) =
      -(2 * p) • superWedge (abelianGrading ℝ 2 2) (ev ℝ 1) (od ℝ 0)) ∧
    (superWedge (abelianGrading ℝ 2 2) (ev ℝ 1) (od ℝ 0) =
      -(2 * p) • superWedge (abelianGrading ℝ 2 2) (ev ℝ 0) (od ℝ 1)) := by
  let _ := l22_11Lie p; dsimp only
  have haa : superWedge (abelianGrading ℝ 2 2) (ev ℝ 0) (od ℝ 0) = 0 := by
    rw [← l22_11_br_alpha_alpha p]
    exact superWedge_bracket_self_self_eq_zero _ (od_mem_one ℝ 0)
  have hbb : superWedge (abelianGrading ℝ 2 2) (ev ℝ 1) (od ℝ 1) = 0 := by
    rw [← l22_11_br_beta_beta p]
    exact superWedge_bracket_self_self_eq_zero _ (od_mem_one ℝ 1)
  have hab : superWedge (abelianGrading ℝ 2 2) (ev ℝ 0) (ev ℝ 1) = 0 := by
    have hjac := superWedge_jacobi (abelianGrading ℝ 2 2) (ev ℝ 1)
      (od_mem_one ℝ 0) (od_mem_one ℝ 0)
    have h01 : (l22_11Lie p).bracket (od ℝ 0) (ev ℝ 1) = 0 := by
      rw [bracket_skew (od_mem_one ℝ 0) (ev_mem_zero ℝ 1), l22_11_br_ev_any, smul_zero, neg_zero]
    rw [l22_11_br_alpha_alpha, h01, map_zero, smul_zero, sub_self] at hjac
    exact hjac
  have hba_eq : (l22_11Lie p).bracket (od ℝ 1) (od ℝ 0) =
      p • ((ev ℝ 0 : (Fin 2 → ℝ) × (Fin 2 → ℝ)) + ev ℝ 1) := by
    rw [bracket_skew (od_mem_one ℝ 1) (od_mem_one ℝ 0), koszulSign_one_one, Units.neg_smul,
      one_smul, neg_neg, l22_11_br_alpha_beta]
  have habeta : superWedge (abelianGrading ℝ 2 2) (ev ℝ 0) (od ℝ 1) =
      -(2 * p) • superWedge (abelianGrading ℝ 2 2) (ev ℝ 1) (od ℝ 0) := by
    have hjac := superWedge_jacobi (abelianGrading ℝ 2 2) (od ℝ 1)
      (od_mem_one ℝ 0) (od_mem_one ℝ 0)
    rw [l22_11_br_alpha_alpha, l22_11_br_alpha_beta, koszulSign_one_one, Units.neg_smul,
      one_smul, sub_neg_eq_add, map_smul, map_add,
      superWedge_skew_oe _ (od_mem_one ℝ 0) (ev_mem_zero ℝ 0),
      superWedge_skew_oe _ (od_mem_one ℝ 0) (ev_mem_zero ℝ 1), haa, neg_zero, zero_add] at hjac
    rw [hjac]; simp only [smul_neg, neg_smul]; module
  have hbalpha : superWedge (abelianGrading ℝ 2 2) (ev ℝ 1) (od ℝ 0) =
      -(2 * p) • superWedge (abelianGrading ℝ 2 2) (ev ℝ 0) (od ℝ 1) := by
    have hjac := superWedge_jacobi (abelianGrading ℝ 2 2) (od ℝ 0)
      (od_mem_one ℝ 1) (od_mem_one ℝ 1)
    rw [l22_11_br_beta_beta, hba_eq, koszulSign_one_one, Units.neg_smul, one_smul, sub_neg_eq_add,
      map_smul, map_add,
      superWedge_skew_oe _ (od_mem_one ℝ 1) (ev_mem_zero ℝ 0),
      superWedge_skew_oe _ (od_mem_one ℝ 1) (ev_mem_zero ℝ 1), hbb, neg_zero, add_zero] at hjac
    rw [hjac]; simp only [smul_neg, neg_smul]; module
  exact ⟨hab, haa, hbb, habeta, hbalpha⟩

private noncomputable def l22_11_u (p : ℝ) :
    let _ := l22_11Lie p
    Fin 1 → SuperExteriorSquare ℝ (abelianGrading ℝ 2 2) :=
  let _ := l22_11Lie p
  ![superWedge (abelianGrading ℝ 2 2) (od ℝ 0) (od ℝ 1) -
    p • (superWedge (abelianGrading ℝ 2 2) (od ℝ 0) (od ℝ 0) +
      superWedge (abelianGrading ℝ 2 2) (od ℝ 1) (od ℝ 1))]

private noncomputable def l22_11_s (p : ℝ) :
    let _ := l22_11Lie p
    Fin 2 → SuperExteriorSquare ℝ (abelianGrading ℝ 2 2) :=
  let _ := l22_11Lie p
  ![superWedge (abelianGrading ℝ 2 2) (od ℝ 0) (od ℝ 0),
    superWedge (abelianGrading ℝ 2 2) (od ℝ 1) (od ℝ 1)]

private lemma l22_11_u_0 (p : ℝ) :
    let _ := l22_11Lie p
    l22_11_u p 0 = superWedge (abelianGrading ℝ 2 2) (od ℝ 0) (od ℝ 1) -
      p • (superWedge (abelianGrading ℝ 2 2) (od ℝ 0) (od ℝ 0) +
        superWedge (abelianGrading ℝ 2 2) (od ℝ 1) (od ℝ 1)) :=
  let _ := l22_11Lie p; rfl

private lemma l22_11_s_0 (p : ℝ) :
    let _ := l22_11Lie p
    l22_11_s p 0 = superWedge (abelianGrading ℝ 2 2) (od ℝ 0) (od ℝ 0) :=
  let _ := l22_11Lie p; rfl

private lemma l22_11_s_1 (p : ℝ) :
    let _ := l22_11Lie p
    l22_11_s p 1 = superWedge (abelianGrading ℝ 2 2) (od ℝ 1) (od ℝ 1) :=
  let _ := l22_11Lie p; rfl

private lemma l22_11_kappa_s0 (p : ℝ) :
    let _ := l22_11Lie p
    exteriorKappa (abelianGrading ℝ 2 2) (l22_11_s p 0) = ev ℝ 0 := by
  let _ := l22_11Lie p; dsimp only
  rw [l22_11_s_0, exteriorKappa_superWedge]; exact l22_11_br_alpha_alpha p

private lemma l22_11_kappa_s1 (p : ℝ) :
    let _ := l22_11Lie p
    exteriorKappa (abelianGrading ℝ 2 2) (l22_11_s p 1) = ev ℝ 1 := by
  let _ := l22_11Lie p; dsimp only
  rw [l22_11_s_1, exteriorKappa_superWedge]; exact l22_11_br_beta_beta p

private def l22_11_alpha : Fin 2 → (Fin 2 → ℝ) × (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
  ![fstCoord ℝ 0, fstCoord ℝ 1]

private lemma l22_11_alpha_0 : l22_11_alpha 0 = fstCoord ℝ 0 := by rfl
private lemma l22_11_alpha_1 : l22_11_alpha 1 = fstCoord ℝ 1 := by rfl

private lemma l22_11_u_ker (p : ℝ) (i : Fin 1) :
    let _ := l22_11Lie p
    exteriorKappa (abelianGrading ℝ 2 2) (l22_11_u p i) = 0 := by
  let _ := l22_11Lie p; dsimp only
  obtain rfl := Fin.eq_zero i
  rw [l22_11_u_0, map_sub, map_smul, map_add, exteriorKappa_superWedge, exteriorKappa_superWedge,
    exteriorKappa_superWedge, l22_11_br_alpha_beta, l22_11_br_alpha_alpha, l22_11_br_beta_beta,
    sub_self]

private noncomputable def l22_11_Phi (p : ℝ) :
    let _ := l22_11Lie p
    Fin 1 → SuperExteriorSquare ℝ (abelianGrading ℝ 2 2) →ₗ[ℝ] ℝ :=
  let _ := l22_11Lie p
  ![evenCocycleLift 0 0 (l22_11_b11 p) (l22_11Lie p)
    (fun x y ↦ by rw [l22_11Lie, mkZeroEvenLieSuperalgebra_bracket]) 0
    (mkFormBilinear (fun u v ↦ u 0 * v 1 + u 1 * v 0)
      (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
      (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
      (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
      (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring))
    (fun _ _ ↦ by simp) (fun _ ↦ by simp) (fun _ _ ↦ by simp only [mkFormBilinear_apply]; ring)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)]

private lemma l22_11_hspan_ne (p : ℝ) (hp : p ≠ 1 / 2 ∧ p ≠ -1 / 2)
    (x y : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    let _ := l22_11Lie p
    superWedge (abelianGrading ℝ 2 2) x y ∈
      Submodule.span ℝ (Set.range (l22_11_u p) ∪
        Set.range (Fin.elim0 : Fin 0 → _) ∪ Set.range (l22_11_s p)) := by
  let _ := l22_11Lie p; dsimp only
  obtain ⟨hab, haa, hbb, habeta, hbalpha⟩ := l22_11_wedge_relations p
  have h14 : (1 - 4 * p ^ 2 : ℝ) ≠ 0 := by
    intro h0
    have hsq : (2 * p - 1) * (2 * p + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hsq with h | h
    · exact hp.1 (by linarith)
    · exact hp.2 (by linarith)
  have ha_beta_zero : superWedge (abelianGrading ℝ 2 2) (ev ℝ 0) (od ℝ 1) = 0 := by
    have hmul : (1 - 4 * p ^ 2) •
        superWedge (abelianGrading ℝ 2 2) (ev ℝ 0) (od ℝ 1) = 0 := by
      have hcomb := habeta
      rw [hbalpha, smul_smul] at hcomb
      have hsub : (1 : ℝ) • superWedge (abelianGrading ℝ 2 2) (ev ℝ 0) (od ℝ 1) -
          (-(2 * p) * -(2 * p)) • superWedge (abelianGrading ℝ 2 2) (ev ℝ 0) (od ℝ 1) = 0 := by
        rw [one_smul]; exact sub_eq_zero.mpr hcomb
      rw [← sub_smul] at hsub
      convert hsub using 2; ring
    rw [← one_smul ℝ (superWedge _ (ev ℝ 0) (od ℝ 1)), ← inv_mul_cancel₀ h14, mul_smul, hmul,
      smul_zero]
  have hb_alpha_zero : superWedge (abelianGrading ℝ 2 2) (ev ℝ 1) (od ℝ 0) = 0 := by
    rw [hbalpha, ha_beta_zero, smul_zero]
  refine span_superWedge_of_ev_od (K := ℝ) (m := 2) (n := 2) _ ?_ ?_ ?_ x y
  · intro i j hij
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
    · omega
    · rw [hab]; exact zero_mem _
    · omega
    · omega
  · intro i b
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases b with rfl | rfl
    · rw [haa]; exact zero_mem _
    · rw [ha_beta_zero]; exact zero_mem _
    · rw [hb_alpha_zero]; exact zero_mem _
    · rw [hbb]; exact zero_mem _
  · intro a b hab'
    rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl
    · rw [← l22_11_s_0]; exact Submodule.subset_span (Or.inr ⟨0, rfl⟩)
    · have heq : superWedge (abelianGrading ℝ 2 2) (od ℝ 0) (od ℝ 1) =
          l22_11_u p 0 + p • (l22_11_s p 0 + l22_11_s p 1) := by
        rw [l22_11_u_0, l22_11_s_0, l22_11_s_1, sub_add_cancel]
      rw [heq]
      exact add_mem (Submodule.subset_span (Or.inl (Or.inl ⟨0, rfl⟩)))
        (Submodule.smul_mem _ p (add_mem (Submodule.subset_span (Or.inr ⟨0, rfl⟩))
          (Submodule.subset_span (Or.inr ⟨1, rfl⟩))))
    · omega
    · rw [← l22_11_s_1]; exact Submodule.subset_span (Or.inr ⟨1, rfl⟩)

private lemma l22_11_hα_s (p : ℝ) (l₁ l₂ : Fin 2) :
    let _ := l22_11Lie p
    l22_11_alpha l₁ (exteriorKappa (abelianGrading ℝ 2 2) (l22_11_s p l₂)) =
      if l₁ = l₂ then 1 else 0 := by
  let _ := l22_11Lie p; dsimp only
  rcases fin2_cases l₁ with rfl | rfl <;> rcases fin2_cases l₂ with rfl | rfl
  · rw [l22_11_alpha_0, l22_11_kappa_s0]; simp
  · rw [l22_11_alpha_0, l22_11_kappa_s1]; simp
  · rw [l22_11_alpha_1, l22_11_kappa_s0]; simp
  · rw [l22_11_alpha_1, l22_11_kappa_s1]; simp

/-- Schur multiplier isomorphism `M(L_{2,2}^{(11)}(p)) ≃ A(1 | 0)` for `p ≠ ±1/2`. -/
noncomputable def l22_11_schurEquiv {p : ℝ} (hp : p ≠ 1 / 2 ∧ p ≠ -1 / 2) :
    let _ := l22_11Lie p
    let _ := decompositionSchurMultiplier (abelianGrading ℝ 2 2)
    let _ := schurMultiplierLieSuperalgebra (abelianGrading ℝ 2 2)
    let _ := abelianModel ℝ 1 0
    LieSuperalgebra.Equiv ℝ (schurMultiplierGrading ℝ (abelianGrading ℝ 2 2))
      (abelianGrading ℝ 1 0) :=
  let _ := l22_11Lie p
  schurBasisEquivAbelian (abelianGrading ℝ 2 2) (l22_11_u p) Fin.elim0 (l22_11_s p)
    (l22_11_Phi p) Fin.elim0 l22_11_alpha
    (fun i ↦ by
      obtain rfl := Fin.eq_zero i; rw [l22_11_u_0]
      rw [show (0 : ZMod 2) = 1 + 1 by decide]
      exact sub_mem
        (superWedge_mem_grading (abelianGrading ℝ 2 2) (od_mem_one ℝ 0) (od_mem_one ℝ 1))
        (Submodule.smul_mem _ p (add_mem
          (superWedge_mem_grading (abelianGrading ℝ 2 2) (od_mem_one ℝ 0) (od_mem_one ℝ 0))
          (superWedge_mem_grading (abelianGrading ℝ 2 2)
            (od_mem_one ℝ 1) (od_mem_one ℝ 1)))))
    (fun j ↦ Fin.elim0 j) (l22_11_u_ker p) (fun j ↦ Fin.elim0 j) (l22_11_hspan_ne p hp)
    (fun i₁ i₂ ↦ by
      obtain rfl := Fin.eq_zero i₁; obtain rfl := Fin.eq_zero i₂
      change l22_11_Phi p 0 (l22_11_u p 0) = 1; rw [l22_11_u_0, map_sub, map_smul, map_add]
      change evenCocycleLift _ _ _ _ _ _ _ _ _ _ _ _ (superWedge _ _ _) -
        p * (evenCocycleLift _ _ _ _ _ _ _ _ _ _ _ _ (superWedge _ _ _) +
          evenCocycleLift _ _ _ _ _ _ _ _ _ _ _ _ (superWedge _ _ _)) = 1
      rw [evenCocycleLift_superWedge, evenCocycleLift_superWedge, evenCocycleLift_superWedge]
      simp)
    (fun _ j ↦ Fin.elim0 j) (fun j _ ↦ Fin.elim0 j) (fun j _ ↦ Fin.elim0 j) (l22_11_hα_s p)

theorem l22_11_schurSuperDim {p : ℝ} (hp : p ≠ 1 / 2 ∧ p ≠ -1 / 2) :
    let _ := l22_11Lie p
    schurSuperDim (abelianGrading ℝ 2 2) = (1, 0) :=
  let _ := l22_11Lie p; schurSuperDim_eq_of_equiv _ (l22_11_schurEquiv hp)

theorem l22_11_schurDim {p : ℝ} (hp : p ≠ 1 / 2 ∧ p ≠ -1 / 2) :
    let _ := l22_11Lie p
    schurDim (abelianGrading ℝ 2 2) = 1 :=
  let _ := l22_11Lie p; schurDim_eq_of_equiv _ (l22_11_schurEquiv hp)

theorem l22_11_sInvariant {p : ℝ} (hp : p ≠ 1 / 2 ∧ p ≠ -1 / 2) :
    let _ := l22_11Lie p
    sInvariant (abelianGrading ℝ 2 2) = 5 := by
  let _ := l22_11Lie p; dsimp only
  rw [sInvariant_eq_of_dim (abelianGrading ℝ 2 2)
    (finrank_abelianGrading_zero ℝ 2 2) (finrank_abelianGrading_one ℝ 2 2) (l22_11_schurDim hp)]
  norm_num

/-! #### Exact exception at `p = 1 / 2` (`p > 0`): `M(L_{2,2}^{(11)}(1/2)) ≃ A(1 | 1)` -/

private noncomputable def l22_11_half_v :
    let _ := l22_11Lie (1 / 2)
    Fin 1 → SuperExteriorSquare ℝ (abelianGrading ℝ 2 2) :=
  let _ := l22_11Lie (1 / 2)
  ![superWedge (abelianGrading ℝ 2 2) (ev ℝ 0) (od ℝ 1)]

private lemma l22_11_half_v_0 :
    let _ := l22_11Lie (1 / 2)
    l22_11_half_v 0 = superWedge (abelianGrading ℝ 2 2) (ev ℝ 0) (od ℝ 1) :=
  let _ := l22_11Lie (1 / 2); rfl

private lemma l22_11_half_v_ker (j : Fin 1) :
    let _ := l22_11Lie (1 / 2)
    exteriorKappa (abelianGrading ℝ 2 2) (l22_11_half_v j) = 0 := by
  let _ := l22_11Lie (1 / 2); dsimp only
  obtain rfl := Fin.eq_zero j
  rw [l22_11_half_v_0, exteriorKappa_superWedge]
  exact l22_11_br_ev_any (1 / 2) 0 (od ℝ 1)

private noncomputable def l22_11_half_Psi :
    let _ := l22_11Lie (1 / 2)
    Fin 1 → SuperExteriorSquare ℝ (abelianGrading ℝ 2 2) →ₗ[ℝ] ℝ :=
  let _ := l22_11Lie (1 / 2)
  ![oddCocycleLift 0 0 (l22_11_b11 (1 / 2)) (l22_11Lie (1 / 2))
    (fun x y ↦ by rw [l22_11Lie, mkZeroEvenLieSuperalgebra_bracket])
    (fun _ _ ↦ funext fun i ↦ by
      rcases fin2_cases i with rfl | rfl <;> (simp [l22_11_b11_apply]; ring))
    (mkFormBilinear (fun x w ↦ x 0 * w 1 - x 1 * w 0)
      (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
      (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
      (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
      (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring))
    (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp [mkFormBilinear_apply, l22_11_b11_apply]; ring)]

private lemma l22_11_half_hspan (x y : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    let _ := l22_11Lie (1 / 2)
    superWedge (abelianGrading ℝ 2 2) x y ∈
      Submodule.span ℝ (Set.range (l22_11_u (1 / 2)) ∪
        Set.range l22_11_half_v ∪ Set.range (l22_11_s (1 / 2))) := by
  let _ := l22_11Lie (1 / 2); dsimp only
  obtain ⟨hab, haa, hbb, _, hbalpha⟩ := l22_11_wedge_relations (1 / 2)
  refine span_superWedge_of_ev_od (K := ℝ) (m := 2) (n := 2) _ ?_ ?_ ?_ x y
  · intro i j hij
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
    · omega
    · rw [hab]; exact zero_mem _
    · omega
    · omega
  · intro i b
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases b with rfl | rfl
    · rw [haa]; exact zero_mem _
    · rw [← l22_11_half_v_0]; exact Submodule.subset_span (Or.inl (Or.inr ⟨0, rfl⟩))
    · rw [hbalpha, show -(2 * (1 / 2 : ℝ)) = -1 by norm_num, neg_one_smul, ← l22_11_half_v_0]
      exact neg_mem (Submodule.subset_span (Or.inl (Or.inr ⟨0, rfl⟩)))
    · rw [hbb]; exact zero_mem _
  · intro a b hab'
    rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl
    · rw [← l22_11_s_0]; exact Submodule.subset_span (Or.inr ⟨0, rfl⟩)
    · have heq : superWedge (abelianGrading ℝ 2 2) (od ℝ 0) (od ℝ 1) =
          l22_11_u (1 / 2) 0 + (1 / 2 : ℝ) • (l22_11_s (1 / 2) 0 + l22_11_s (1 / 2) 1) := by
        rw [l22_11_u_0, l22_11_s_0, l22_11_s_1, sub_add_cancel]
      rw [heq]
      exact add_mem (Submodule.subset_span (Or.inl (Or.inl ⟨0, rfl⟩)))
        (Submodule.smul_mem _ (1 / 2 : ℝ) (add_mem (Submodule.subset_span (Or.inr ⟨0, rfl⟩))
          (Submodule.subset_span (Or.inr ⟨1, rfl⟩))))
    · omega
    · rw [← l22_11_s_1]; exact Submodule.subset_span (Or.inr ⟨1, rfl⟩)

/-- Schur multiplier isomorphism `M(L_{2,2}^{(11)}(1/2)) ≃ A(1 | 1)`. -/
noncomputable def l22_11_half_schurEquiv :
    let _ := l22_11Lie (1 / 2)
    let _ := decompositionSchurMultiplier (abelianGrading ℝ 2 2)
    let _ := schurMultiplierLieSuperalgebra (abelianGrading ℝ 2 2)
    let _ := abelianModel ℝ 1 1
    LieSuperalgebra.Equiv ℝ (schurMultiplierGrading ℝ (abelianGrading ℝ 2 2))
      (abelianGrading ℝ 1 1) :=
  let _ := l22_11Lie (1 / 2)
  schurBasisEquivAbelian (abelianGrading ℝ 2 2) (l22_11_u (1 / 2)) l22_11_half_v
    (l22_11_s (1 / 2)) (l22_11_Phi (1 / 2)) l22_11_half_Psi l22_11_alpha
    (fun i ↦ by
      obtain rfl := Fin.eq_zero i; rw [l22_11_u_0]
      rw [show (0 : ZMod 2) = 1 + 1 by decide]
      exact sub_mem
        (superWedge_mem_grading (abelianGrading ℝ 2 2) (od_mem_one ℝ 0) (od_mem_one ℝ 1))
        (Submodule.smul_mem _ (1 / 2 : ℝ) (add_mem
          (superWedge_mem_grading (abelianGrading ℝ 2 2) (od_mem_one ℝ 0) (od_mem_one ℝ 0))
          (superWedge_mem_grading (abelianGrading ℝ 2 2)
            (od_mem_one ℝ 1) (od_mem_one ℝ 1)))))
    (fun j ↦ by
      obtain rfl := Fin.eq_zero j; rw [l22_11_half_v_0]
      rw [show (1 : ZMod 2) = 0 + 1 by decide]
      exact superWedge_mem_grading (abelianGrading ℝ 2 2) (ev_mem_zero ℝ 0) (od_mem_one ℝ 1))
    (l22_11_u_ker (1 / 2)) l22_11_half_v_ker l22_11_half_hspan
    (fun i₁ i₂ ↦ by
      obtain rfl := Fin.eq_zero i₁; obtain rfl := Fin.eq_zero i₂
      change l22_11_Phi (1 / 2) 0 (l22_11_u (1 / 2) 0) = 1
      rw [l22_11_u_0, map_sub, map_smul, map_add]
      change evenCocycleLift _ _ _ _ _ _ _ _ _ _ _ _ (superWedge _ _ _) -
        (1 / 2 : ℝ) * (evenCocycleLift _ _ _ _ _ _ _ _ _ _ _ _ (superWedge _ _ _) +
          evenCocycleLift _ _ _ _ _ _ _ _ _ _ _ _ (superWedge _ _ _)) = 1
      rw [evenCocycleLift_superWedge, evenCocycleLift_superWedge, evenCocycleLift_superWedge]
      simp)
    (fun i j ↦ by
      obtain rfl := Fin.eq_zero i; obtain rfl := Fin.eq_zero j
      change l22_11_Phi (1 / 2) 0 (l22_11_half_v 0) = 0; rw [l22_11_half_v_0]
      change evenCocycleLift _ _ _ _ _ _ _ _ _ _ _ _ (superWedge _ _ _) = 0
      rw [evenCocycleLift_superWedge]; simp)
    (fun j i ↦ by
      obtain rfl := Fin.eq_zero j; obtain rfl := Fin.eq_zero i
      change l22_11_half_Psi 0 (l22_11_u (1 / 2) 0) = 0
      rw [l22_11_u_0, map_sub, map_smul, map_add]
      change oddCocycleLift _ _ _ _ _ _ _ _ _ (superWedge _ _ _) -
        (1 / 2 : ℝ) * (oddCocycleLift _ _ _ _ _ _ _ _ _ (superWedge _ _ _) +
          oddCocycleLift _ _ _ _ _ _ _ _ _ (superWedge _ _ _)) = 0
      rw [oddCocycleLift_superWedge, oddCocycleLift_superWedge, oddCocycleLift_superWedge]
      simp)
    (fun j₁ j₂ ↦ by
      obtain rfl := Fin.eq_zero j₁; obtain rfl := Fin.eq_zero j₂
      change l22_11_half_Psi 0 (l22_11_half_v 0) = 1; rw [l22_11_half_v_0]
      change oddCocycleLift _ _ _ _ _ _ _ _ _ (superWedge _ _ _) = 1
      rw [oddCocycleLift_superWedge]; simp)
    (l22_11_hα_s (1 / 2))

theorem l22_11_half_schurSuperDim :
    let _ := l22_11Lie (1 / 2)
    schurSuperDim (abelianGrading ℝ 2 2) = (1, 1) :=
  let _ := l22_11Lie (1 / 2); schurSuperDim_eq_of_equiv _ l22_11_half_schurEquiv

theorem l22_11_half_schurDim :
    let _ := l22_11Lie (1 / 2)
    schurDim (abelianGrading ℝ 2 2) = 2 :=
  let _ := l22_11Lie (1 / 2); schurDim_eq_of_equiv _ l22_11_half_schurEquiv

theorem l22_11_half_sInvariant :
    let _ := l22_11Lie (1 / 2)
    sInvariant (abelianGrading ℝ 2 2) = 4 := by
  let _ := l22_11Lie (1 / 2); dsimp only
  rw [sInvariant_eq_of_dim (abelianGrading ℝ 2 2)
    (finrank_abelianGrading_zero ℝ 2 2) (finrank_abelianGrading_one ℝ 2 2) l22_11_half_schurDim]
  norm_num

theorem l22_11_derivedSubmodule (p : ℝ) :
    let _ := l22_11Lie p
    derivedSubmodule (abelianGrading ℝ 2 2) = Submodule.span ℝ {ev ℝ 0, ev ℝ 1} := by
  let _ := l22_11Lie p; dsimp only
  refine le_antisymm ?_ ?_
  · rw [derivedSubmodule_le_iff]
    intro x y
    rw [l22_11Lie_bracket]
    have hvec : (fun i : Fin 2 ↦ if i = 0 then x.2 0 * y.2 0 + p * (x.2 0 * y.2 1 + x.2 1 * y.2 0)
        else x.2 1 * y.2 1 + p * (x.2 0 * y.2 1 + x.2 1 * y.2 0), (0 : Fin 2 → ℝ)) =
        (x.2 0 * y.2 0 + p * (x.2 0 * y.2 1 + x.2 1 * y.2 0)) • (ev ℝ 0 : (Fin 2 → ℝ) × (Fin 2 →
          ℝ)) +
        (x.2 1 * y.2 1 + p * (x.2 0 * y.2 1 + x.2 1 * y.2 0)) • ev ℝ 1 := by
      refine Prod.ext (funext fun i ↦ ?_) (funext fun _ ↦ by simp)
      rcases fin2_cases i with rfl | rfl <;> simp
    rw [hvec]
    exact add_mem
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _
        (Set.mem_singleton _))))
  · rw [Submodule.span_le]
    rintro z (rfl | rfl)
    · rw [← l22_11_br_alpha_alpha p]; exact bracket_mem_derivedSubmodule _ _ _
    · rw [← l22_11_br_beta_beta p]; exact bracket_mem_derivedSubmodule _ _ _

theorem l22_11_finrank_derived (p : ℝ) :
    let _ := l22_11Lie p
    Module.finrank ℝ ↥(derivedSubmodule (abelianGrading ℝ 2 2)) = 2 := by
  let _ := l22_11Lie p; dsimp only
  have hlin : LinearIndependent ℝ ![ (ev ℝ 0 : (Fin 2 → ℝ) × (Fin 2 → ℝ)), ev ℝ 1 ] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hi := congrArg (fstCoord ℝ i) hc
    rw [map_sum, map_zero] at hi
    rcases fin2_cases i with rfl | rfl
    · simpa [Fin.sum_univ_two] using hi
    · simpa [Fin.sum_univ_two] using hi
  rw [l22_11_derivedSubmodule p, show ({ev ℝ 0, ev ℝ 1} : Set ((Fin 2 → ℝ) × (Fin 2 → ℝ))) =
      Set.range ![ (ev ℝ 0 : (Fin 2 → ℝ) × (Fin 2 → ℝ)), ev ℝ 1 ] by
    ext x; simp [or_comm], finrank_span_eq_card hlin, Fintype.card_fin]

theorem l22_11_hasNilpotencyClass (p : ℝ) :
    let _ := l22_11Lie p
    HasNilpotencyClass (abelianGrading ℝ 2 2) 2 := by
  let _ := l22_11Lie p; dsimp only
  refine hasNilpotencyClass_two_of_span (abelianGrading ℝ 2 2) (l22_11_derivedSubmodule p)
    (fun a ha y ↦ ?_) (Set.mem_insert (ev ℝ 0) _) (ev_ne_zero ℝ 0)
  rcases ha with rfl | rfl
  · exact l22_11_br_ev_any p 0 y
  · exact l22_11_br_ev_any p 1 y

theorem l22_11_isNilpotent (p : ℝ) :
    let _ := l22_11Lie p
    IsNilpotent (abelianGrading ℝ 2 2) :=
  let _ := l22_11Lie p; (l22_11_hasNilpotencyClass p).isNilpotent

theorem l22_11_isMaximalClass (p : ℝ) :
    let _ := l22_11Lie p
    IsMaximalClass (abelianGrading ℝ 2 2) :=
  let _ := l22_11Lie p
  isMaximalClass_of_finrank (abelianGrading ℝ 2 2)
    (finrank_abelianGrading_zero ℝ 2 2) (finrank_abelianGrading_one ℝ 2 2)
    (l22_11_finrank_derived p) rfl

end L22_11

/-! ### Table 3 (`L_{2,2}^{(12)}(p)`, `(2 | 2)`, `[α, α] = a`, `[β, β] = b`, `[α, β] = p(a-b)`) -/

section L22_12

private def l22_12_b11 (p : ℝ) : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
  mkPiBilinear (fun u v i ↦
      if i = 0 then u 0 * v 0 + p * (u 0 * v 1 + u 1 * v 0)
      else u 1 * v 1 - p * (u 0 * v 1 + u 1 * v 0))
    (fun _ _ _ _ ↦ by simp only [Pi.add_apply]; split_ifs <;> ring)
    (fun _ _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring)
    (fun _ _ _ _ ↦ by simp only [Pi.add_apply]; split_ifs <;> ring)
    (fun _ _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring)

private lemma l22_12_b11_apply (p : ℝ) (u v : Fin 2 → ℝ) (i : Fin 2) :
    l22_12_b11 p u v i =
      if i = 0 then u 0 * v 0 + p * (u 0 * v 1 + u 1 * v 0)
      else u 1 * v 1 - p * (u 0 * v 1 + u 1 * v 0) := by
  simp [l22_12_b11]

/-- Table 3 (`L234-235`): `L_{2,2}^{(12)}(p)` of superdimension `(2 | 2)` with `[α, α] = a`,
`[β, β] = b`, `[α, β] = p(a - b)`. -/
@[instance_reducible]
def l22_12Lie (p : ℝ) : LieSuperalgebra ℝ (abelianGrading ℝ 2 2) :=
  mkZeroEvenLieSuperalgebra 0 (l22_12_b11 p)
    (fun _ _ ↦ funext fun i ↦ by
      rcases fin2_cases i with rfl | rfl <;> (simp [l22_12_b11_apply]; ring))
    (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp)

@[simp]
theorem l22_12Lie_bracket (p : ℝ) (x y : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    (l22_12Lie p).bracket x y =
      (fun i ↦ if i = 0 then x.2 0 * y.2 0 + p * (x.2 0 * y.2 1 + x.2 1 * y.2 0)
        else x.2 1 * y.2 1 - p * (x.2 0 * y.2 1 + x.2 1 * y.2 0), 0) := by
  rw [l22_12Lie, mkZeroEvenLieSuperalgebra_bracket, mkTableBracket_apply]
  refine Prod.ext (funext fun i ↦ ?_) (funext fun _ ↦ by simp)
  rcases fin2_cases i with rfl | rfl <;> simp [l22_12_b11_apply]

private lemma l22_12_br_alpha_alpha (p : ℝ) :
    (l22_12Lie p).bracket (od ℝ 0) (od ℝ 0) = (ev ℝ 0 : (Fin 2 → ℝ) × (Fin 2 → ℝ)) := by
  rw [l22_12Lie_bracket]
  exact Prod.ext (funext fun i ↦ by rcases fin2_cases i with rfl | rfl <;> simp) (by simp)

private lemma l22_12_br_beta_beta (p : ℝ) :
    (l22_12Lie p).bracket (od ℝ 1) (od ℝ 1) = (ev ℝ 1 : (Fin 2 → ℝ) × (Fin 2 → ℝ)) := by
  rw [l22_12Lie_bracket]
  exact Prod.ext (funext fun i ↦ by rcases fin2_cases i with rfl | rfl <;> simp) (by simp)

private lemma l22_12_br_alpha_beta (p : ℝ) :
    (l22_12Lie p).bracket (od ℝ 0) (od ℝ 1) =
      p • ((ev ℝ 0 : (Fin 2 → ℝ) × (Fin 2 → ℝ)) - ev ℝ 1) := by
  rw [l22_12Lie_bracket]
  exact Prod.ext (funext fun i ↦ by rcases fin2_cases i with rfl | rfl <;> simp) (by simp)

private lemma l22_12_br_ev_any (p : ℝ) (i : Fin 2) (y : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    (l22_12Lie p).bracket (ev ℝ i) y = 0 := by
  rw [l22_12Lie_bracket]
  exact Prod.ext (funext fun j ↦ by rcases fin2_cases j with rfl | rfl <;> simp) (by simp)

private noncomputable def l22_12_u (p : ℝ) :
    let _ := l22_12Lie p
    Fin 1 → SuperExteriorSquare ℝ (abelianGrading ℝ 2 2) :=
  let _ := l22_12Lie p
  ![superWedge (abelianGrading ℝ 2 2) (od ℝ 0) (od ℝ 1) -
    p • (superWedge (abelianGrading ℝ 2 2) (od ℝ 0) (od ℝ 0) -
      superWedge (abelianGrading ℝ 2 2) (od ℝ 1) (od ℝ 1))]

private noncomputable def l22_12_s (p : ℝ) :
    let _ := l22_12Lie p
    Fin 2 → SuperExteriorSquare ℝ (abelianGrading ℝ 2 2) :=
  let _ := l22_12Lie p
  ![superWedge (abelianGrading ℝ 2 2) (od ℝ 0) (od ℝ 0),
    superWedge (abelianGrading ℝ 2 2) (od ℝ 1) (od ℝ 1)]

private lemma l22_12_u_0 (p : ℝ) :
    let _ := l22_12Lie p
    l22_12_u p 0 = superWedge (abelianGrading ℝ 2 2) (od ℝ 0) (od ℝ 1) -
      p • (superWedge (abelianGrading ℝ 2 2) (od ℝ 0) (od ℝ 0) -
        superWedge (abelianGrading ℝ 2 2) (od ℝ 1) (od ℝ 1)) :=
  let _ := l22_12Lie p; rfl

private lemma l22_12_s_0 (p : ℝ) :
    let _ := l22_12Lie p
    l22_12_s p 0 = superWedge (abelianGrading ℝ 2 2) (od ℝ 0) (od ℝ 0) :=
  let _ := l22_12Lie p; rfl

private lemma l22_12_s_1 (p : ℝ) :
    let _ := l22_12Lie p
    l22_12_s p 1 = superWedge (abelianGrading ℝ 2 2) (od ℝ 1) (od ℝ 1) :=
  let _ := l22_12Lie p; rfl

private lemma l22_12_kappa_s0 (p : ℝ) :
    let _ := l22_12Lie p
    exteriorKappa (abelianGrading ℝ 2 2) (l22_12_s p 0) = ev ℝ 0 := by
  let _ := l22_12Lie p; dsimp only
  rw [l22_12_s_0, exteriorKappa_superWedge]; exact l22_12_br_alpha_alpha p

private lemma l22_12_kappa_s1 (p : ℝ) :
    let _ := l22_12Lie p
    exteriorKappa (abelianGrading ℝ 2 2) (l22_12_s p 1) = ev ℝ 1 := by
  let _ := l22_12Lie p; dsimp only
  rw [l22_12_s_1, exteriorKappa_superWedge]; exact l22_12_br_beta_beta p

private def l22_12_alpha : Fin 2 → (Fin 2 → ℝ) × (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
  ![fstCoord ℝ 0, fstCoord ℝ 1]

private lemma l22_12_alpha_0 : l22_12_alpha 0 = fstCoord ℝ 0 := by rfl
private lemma l22_12_alpha_1 : l22_12_alpha 1 = fstCoord ℝ 1 := by rfl

private lemma l22_12_u_ker (p : ℝ) (i : Fin 1) :
    let _ := l22_12Lie p
    exteriorKappa (abelianGrading ℝ 2 2) (l22_12_u p i) = 0 := by
  let _ := l22_12Lie p; dsimp only
  obtain rfl := Fin.eq_zero i
  rw [l22_12_u_0, map_sub, map_smul, map_sub, exteriorKappa_superWedge, exteriorKappa_superWedge,
    exteriorKappa_superWedge, l22_12_br_alpha_beta, l22_12_br_alpha_alpha, l22_12_br_beta_beta,
    sub_self]

private noncomputable def l22_12_Phi (p : ℝ) :
    let _ := l22_12Lie p
    Fin 1 → SuperExteriorSquare ℝ (abelianGrading ℝ 2 2) →ₗ[ℝ] ℝ :=
  let _ := l22_12Lie p
  ![evenCocycleLift 0 0 (l22_12_b11 p) (l22_12Lie p)
    (fun x y ↦ by rw [l22_12Lie, mkZeroEvenLieSuperalgebra_bracket]) 0
    (mkFormBilinear (fun u v ↦ u 0 * v 1 + u 1 * v 0)
      (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
      (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
      (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
      (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring))
    (fun _ _ ↦ by simp) (fun _ ↦ by simp) (fun _ _ ↦ by simp only [mkFormBilinear_apply]; ring)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)]

private lemma l22_12_hspan (p : ℝ) (x y : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    let _ := l22_12Lie p
    superWedge (abelianGrading ℝ 2 2) x y ∈
      Submodule.span ℝ (Set.range (l22_12_u p) ∪
        Set.range (Fin.elim0 : Fin 0 → _) ∪ Set.range (l22_12_s p)) := by
  let _ := l22_12Lie p; dsimp only
  have haa : superWedge (abelianGrading ℝ 2 2) (ev ℝ 0) (od ℝ 0) = 0 := by
    rw [← l22_12_br_alpha_alpha p]
    exact superWedge_bracket_self_self_eq_zero _ (od_mem_one ℝ 0)
  have hbb : superWedge (abelianGrading ℝ 2 2) (ev ℝ 1) (od ℝ 1) = 0 := by
    rw [← l22_12_br_beta_beta p]
    exact superWedge_bracket_self_self_eq_zero _ (od_mem_one ℝ 1)
  have hab : superWedge (abelianGrading ℝ 2 2) (ev ℝ 0) (ev ℝ 1) = 0 := by
    have hjac := superWedge_jacobi (abelianGrading ℝ 2 2) (ev ℝ 1)
      (od_mem_one ℝ 0) (od_mem_one ℝ 0)
    have h01 : (l22_12Lie p).bracket (od ℝ 0) (ev ℝ 1) = 0 := by
      rw [bracket_skew (od_mem_one ℝ 0) (ev_mem_zero ℝ 1), l22_12_br_ev_any, smul_zero, neg_zero]
    rw [l22_12_br_alpha_alpha, h01, map_zero, smul_zero, sub_self] at hjac
    exact hjac
  have hba_eq : (l22_12Lie p).bracket (od ℝ 1) (od ℝ 0) =
      p • ((ev ℝ 0 : (Fin 2 → ℝ) × (Fin 2 → ℝ)) - ev ℝ 1) := by
    rw [bracket_skew (od_mem_one ℝ 1) (od_mem_one ℝ 0), koszulSign_one_one, Units.neg_smul,
      one_smul, neg_neg, l22_12_br_alpha_beta]
  have habeta : superWedge (abelianGrading ℝ 2 2) (ev ℝ 0) (od ℝ 1) =
      (2 * p) • superWedge (abelianGrading ℝ 2 2) (ev ℝ 1) (od ℝ 0) := by
    have hjac := superWedge_jacobi (abelianGrading ℝ 2 2) (od ℝ 1)
      (od_mem_one ℝ 0) (od_mem_one ℝ 0)
    rw [l22_12_br_alpha_alpha, l22_12_br_alpha_beta, koszulSign_one_one, Units.neg_smul,
      one_smul, sub_neg_eq_add, map_smul, map_sub,
      superWedge_skew_oe _ (od_mem_one ℝ 0) (ev_mem_zero ℝ 0),
      superWedge_skew_oe _ (od_mem_one ℝ 0) (ev_mem_zero ℝ 1), haa, neg_zero, zero_sub] at hjac
    rw [hjac]; simp only [neg_neg]; module
  have hbalpha : superWedge (abelianGrading ℝ 2 2) (ev ℝ 1) (od ℝ 0) =
      -(2 * p) • superWedge (abelianGrading ℝ 2 2) (ev ℝ 0) (od ℝ 1) := by
    have hjac := superWedge_jacobi (abelianGrading ℝ 2 2) (od ℝ 0)
      (od_mem_one ℝ 1) (od_mem_one ℝ 1)
    rw [l22_12_br_beta_beta, hba_eq, koszulSign_one_one, Units.neg_smul, one_smul, sub_neg_eq_add,
      map_smul, map_sub,
      superWedge_skew_oe _ (od_mem_one ℝ 1) (ev_mem_zero ℝ 0),
      superWedge_skew_oe _ (od_mem_one ℝ 1) (ev_mem_zero ℝ 1), hbb, neg_zero, sub_zero] at hjac
    rw [hjac]; simp only [smul_neg, neg_smul]; module
  have h14 : (1 + 4 * p ^ 2 : ℝ) ≠ 0 := by nlinarith [sq_nonneg p]
  have ha_beta_zero : superWedge (abelianGrading ℝ 2 2) (ev ℝ 0) (od ℝ 1) = 0 := by
    have hmul : (1 + 4 * p ^ 2) •
        superWedge (abelianGrading ℝ 2 2) (ev ℝ 0) (od ℝ 1) = 0 := by
      have hcomb := habeta
      rw [hbalpha, smul_smul] at hcomb
      have hsub : (1 : ℝ) • superWedge (abelianGrading ℝ 2 2) (ev ℝ 0) (od ℝ 1) -
          ((2 * p) * -(2 * p)) • superWedge (abelianGrading ℝ 2 2) (ev ℝ 0) (od ℝ 1) = 0 := by
        rw [one_smul]; exact sub_eq_zero.mpr hcomb
      rw [← sub_smul] at hsub
      convert hsub using 2; ring
    rw [← one_smul ℝ (superWedge _ (ev ℝ 0) (od ℝ 1)), ← inv_mul_cancel₀ h14, mul_smul, hmul,
      smul_zero]
  have hb_alpha_zero : superWedge (abelianGrading ℝ 2 2) (ev ℝ 1) (od ℝ 0) = 0 := by
    rw [hbalpha, ha_beta_zero, smul_zero]
  refine span_superWedge_of_ev_od (K := ℝ) (m := 2) (n := 2) _ ?_ ?_ ?_ x y
  · intro i j hij
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
    · omega
    · rw [hab]; exact zero_mem _
    · omega
    · omega
  · intro i b
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases b with rfl | rfl
    · rw [haa]; exact zero_mem _
    · rw [ha_beta_zero]; exact zero_mem _
    · rw [hb_alpha_zero]; exact zero_mem _
    · rw [hbb]; exact zero_mem _
  · intro a b hab'
    rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl
    · rw [← l22_12_s_0]; exact Submodule.subset_span (Or.inr ⟨0, rfl⟩)
    · have heq : superWedge (abelianGrading ℝ 2 2) (od ℝ 0) (od ℝ 1) =
          l22_12_u p 0 + p • (l22_12_s p 0 - l22_12_s p 1) := by
        rw [l22_12_u_0, l22_12_s_0, l22_12_s_1, sub_add_cancel]
      rw [heq]
      exact add_mem (Submodule.subset_span (Or.inl (Or.inl ⟨0, rfl⟩)))
        (Submodule.smul_mem _ p (sub_mem (Submodule.subset_span (Or.inr ⟨0, rfl⟩))
          (Submodule.subset_span (Or.inr ⟨1, rfl⟩))))
    · omega
    · rw [← l22_12_s_1]; exact Submodule.subset_span (Or.inr ⟨1, rfl⟩)

private lemma l22_12_hα_s (p : ℝ) (l₁ l₂ : Fin 2) :
    let _ := l22_12Lie p
    l22_12_alpha l₁ (exteriorKappa (abelianGrading ℝ 2 2) (l22_12_s p l₂)) =
      if l₁ = l₂ then 1 else 0 := by
  let _ := l22_12Lie p; dsimp only
  rcases fin2_cases l₁ with rfl | rfl <;> rcases fin2_cases l₂ with rfl | rfl
  · rw [l22_12_alpha_0, l22_12_kappa_s0]; simp
  · rw [l22_12_alpha_0, l22_12_kappa_s1]; simp
  · rw [l22_12_alpha_1, l22_12_kappa_s0]; simp
  · rw [l22_12_alpha_1, l22_12_kappa_s1]; simp

/-- Schur multiplier isomorphism `M(L_{2,2}^{(12)}(p)) ≃ A(1 | 0)`. -/
noncomputable def l22_12_schurEquiv (p : ℝ) :
    let _ := l22_12Lie p
    let _ := decompositionSchurMultiplier (abelianGrading ℝ 2 2)
    let _ := schurMultiplierLieSuperalgebra (abelianGrading ℝ 2 2)
    let _ := abelianModel ℝ 1 0
    LieSuperalgebra.Equiv ℝ (schurMultiplierGrading ℝ (abelianGrading ℝ 2 2))
      (abelianGrading ℝ 1 0) :=
  let _ := l22_12Lie p
  schurBasisEquivAbelian (abelianGrading ℝ 2 2) (l22_12_u p) Fin.elim0 (l22_12_s p)
    (l22_12_Phi p) Fin.elim0 l22_12_alpha
    (fun i ↦ by
      obtain rfl := Fin.eq_zero i; rw [l22_12_u_0]
      rw [show (0 : ZMod 2) = 1 + 1 by decide]
      exact sub_mem
        (superWedge_mem_grading (abelianGrading ℝ 2 2) (od_mem_one ℝ 0) (od_mem_one ℝ 1))
        (Submodule.smul_mem _ p (sub_mem
          (superWedge_mem_grading (abelianGrading ℝ 2 2) (od_mem_one ℝ 0) (od_mem_one ℝ 0))
          (superWedge_mem_grading (abelianGrading ℝ 2 2)
            (od_mem_one ℝ 1) (od_mem_one ℝ 1)))))
    (fun j ↦ Fin.elim0 j) (l22_12_u_ker p) (fun j ↦ Fin.elim0 j) (l22_12_hspan p)
    (fun i₁ i₂ ↦ by
      obtain rfl := Fin.eq_zero i₁; obtain rfl := Fin.eq_zero i₂
      change l22_12_Phi p 0 (l22_12_u p 0) = 1; rw [l22_12_u_0, map_sub, map_smul, map_sub]
      change evenCocycleLift _ _ _ _ _ _ _ _ _ _ _ _ (superWedge _ _ _) -
        p * (evenCocycleLift _ _ _ _ _ _ _ _ _ _ _ _ (superWedge _ _ _) -
          evenCocycleLift _ _ _ _ _ _ _ _ _ _ _ _ (superWedge _ _ _)) = 1
      rw [evenCocycleLift_superWedge, evenCocycleLift_superWedge, evenCocycleLift_superWedge]
      simp)
    (fun _ j ↦ Fin.elim0 j) (fun j _ ↦ Fin.elim0 j) (fun j _ ↦ Fin.elim0 j) (l22_12_hα_s p)

theorem l22_12_schurSuperDim (p : ℝ) :
    let _ := l22_12Lie p
    schurSuperDim (abelianGrading ℝ 2 2) = (1, 0) :=
  let _ := l22_12Lie p; schurSuperDim_eq_of_equiv _ (l22_12_schurEquiv p)

theorem l22_12_schurDim (p : ℝ) :
    let _ := l22_12Lie p
    schurDim (abelianGrading ℝ 2 2) = 1 :=
  let _ := l22_12Lie p; schurDim_eq_of_equiv _ (l22_12_schurEquiv p)

theorem l22_12_derivedSubmodule (p : ℝ) :
    let _ := l22_12Lie p
    derivedSubmodule (abelianGrading ℝ 2 2) = Submodule.span ℝ {ev ℝ 0, ev ℝ 1} := by
  let _ := l22_12Lie p; dsimp only
  rw [derivedSubmodule_eq_span_of_schurBasis (abelianGrading ℝ 2 2)
    (l22_12_u p) Fin.elim0 (l22_12_s p) (l22_12_u_ker p) (fun j ↦ Fin.elim0 j)
    (fun l ↦ by
      rcases fin2_cases l with rfl | rfl
      · rw [l22_12_s_0, exteriorKappa_superWedge]; exact bracket_mem_derivedSubmodule _ _ _
      · rw [l22_12_s_1, exteriorKappa_superWedge]; exact bracket_mem_derivedSubmodule _ _ _)
    (l22_12_hspan p)]
  congr 1; ext z
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨l, rfl⟩
    rcases fin2_cases l with rfl | rfl
    · left; exact l22_12_kappa_s0 p
    · right; exact l22_12_kappa_s1 p
  · rintro (rfl | rfl)
    · exact ⟨0, l22_12_kappa_s0 p⟩
    · exact ⟨1, l22_12_kappa_s1 p⟩

theorem l22_12_finrank_derived (p : ℝ) :
    let _ := l22_12Lie p
    Module.finrank ℝ ↥(derivedSubmodule (abelianGrading ℝ 2 2)) = 2 :=
  let _ := l22_12Lie p
  finrank_derivedSubmodule_eq_of_schurBasis (abelianGrading ℝ 2 2)
    (l22_12_u p) Fin.elim0 (l22_12_s p) l22_12_alpha (l22_12_u_ker p) (fun j ↦ Fin.elim0 j)
    (fun l ↦ by
      rcases fin2_cases l with rfl | rfl
      · rw [l22_12_s_0, exteriorKappa_superWedge]; exact bracket_mem_derivedSubmodule _ _ _
      · rw [l22_12_s_1, exteriorKappa_superWedge]; exact bracket_mem_derivedSubmodule _ _ _)
    (l22_12_hspan p) (l22_12_hα_s p)

theorem l22_12_hasNilpotencyClass (p : ℝ) :
    let _ := l22_12Lie p
    HasNilpotencyClass (abelianGrading ℝ 2 2) 2 := by
  let _ := l22_12Lie p; dsimp only
  refine hasNilpotencyClass_two_of_span (abelianGrading ℝ 2 2) (l22_12_derivedSubmodule p)
    (fun a ha y ↦ ?_) (Set.mem_insert (ev ℝ 0) _) (ev_ne_zero ℝ 0)
  rcases ha with rfl | rfl
  · exact l22_12_br_ev_any p 0 y
  · exact l22_12_br_ev_any p 1 y

theorem l22_12_isNilpotent (p : ℝ) :
    let _ := l22_12Lie p
    IsNilpotent (abelianGrading ℝ 2 2) :=
  let _ := l22_12Lie p; (l22_12_hasNilpotencyClass p).isNilpotent

theorem l22_12_isMaximalClass (p : ℝ) :
    let _ := l22_12Lie p
    IsMaximalClass (abelianGrading ℝ 2 2) :=
  let _ := l22_12Lie p
  isMaximalClass_of_finrank (abelianGrading ℝ 2 2)
    (finrank_abelianGrading_zero ℝ 2 2) (finrank_abelianGrading_one ℝ 2 2)
    (l22_12_finrank_derived p) rfl

theorem l22_12_sInvariant (p : ℝ) :
    let _ := l22_12Lie p
    sInvariant (abelianGrading ℝ 2 2) = 5 := by
  let _ := l22_12Lie p; dsimp only
  rw [sInvariant_eq_of_dim (abelianGrading ℝ 2 2)
    (finrank_abelianGrading_zero ℝ 2 2) (finrank_abelianGrading_one ℝ 2 2) (l22_12_schurDim p)]
  norm_num

end L22_12

end Papers.arxiv_2309_05415
