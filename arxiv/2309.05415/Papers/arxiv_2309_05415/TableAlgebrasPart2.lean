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
# Benchmark Lie Superalgebras (`Heis(1|1)`, `A(1|0) ⊕ Heis(1|1)`, `Q_{2,2}`, `L_4`)

This module constructs concrete `ℝ`-Lie superalgebras and computes their derived submodules,
nilpotency classes, graded `LieSuperalgebra.Equiv` Schur multiplier isomorphisms `M(L) ≃ A(p | q)`,
`schurSuperDim`, `schurDim`, `sInvariant`, and `tInvariant` for the four benchmark and
counterexample algebras (all proved under standard Lean axioms `propext`, `Classical.choice`,
`Quot.sound`):
- `Heis(1 | 1)` (`(1 | 1)`, `[α, α] = a`)
- `A(1 | 0) ⊕ Heis(1 | 1)` (`(2 | 1)`, `[α, α] = b`)
- `Q_{2,2}` (`(2 | 2)`, `[a, β] = α, [β, β] = b`)
- `L_4` (`(4 | 0)`, `[e₀, e₁] = e₂, [e₀, e₂] = e₃`)

## Source correspondence
- `main.tex` (`arXiv:2309.05415v2`): Theorem `t1.14` (`L135-141`),
  Theorem `t3` / Table 8 (`L332-377`), Proposition `p1` (`L381-388`), and final Proposition
  (`L390-401`).
-/

public section

namespace Papers.arxiv_2309_05415

open Superalgebra LieSuperalgebra
open scoped LieSuperalgebra

/-! ### Benchmark 1: `Heis(1 | 1)` (`(1 | 1)`, `[α, α] = a`) -/

section Heis11

private def heis11_b11 : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ) :=
  mkPiBilinear (fun u v _ ↦ u 0 * v 0)
    (fun _ _ _ _ ↦ by simp only [Pi.add_apply]; ring)
    (fun _ _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ _ ↦ by simp only [Pi.add_apply]; ring)
    (fun _ _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)

private lemma heis11_b11_apply (u v : Fin 1 → ℝ) (i : Fin 1) :
    heis11_b11 u v i = u 0 * v 0 := by
  simp [heis11_b11]

/-- The `(1 | 1)`-dimensional Heisenberg Lie superalgebra `Heis(1 | 1)` with `[α, α] = a`. -/
@[instance_reducible]
def heis11Lie : LieSuperalgebra ℝ (abelianGrading ℝ 1 1) :=
  mkZeroEvenLieSuperalgebra 0 heis11_b11
    (fun _ _ ↦ funext fun _ ↦ by simp only [heis11_b11_apply]; ring)
    (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ funext fun _ ↦ by simp)
    (fun _ _ _ ↦ by simp)

@[simp]
theorem heis11Lie_bracket (x y : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    heis11Lie.bracket x y = (fun _ ↦ x.2 0 * y.2 0, 0) := by
  rw [heis11Lie, mkZeroEvenLieSuperalgebra_bracket, mkTableBracket_apply]
  refine Prod.ext (funext fun i ↦ ?_) (funext fun a ↦ ?_)
  · simp [heis11_b11_apply]
  · simp

private lemma heis11_br_od_od :
    heis11Lie.bracket (od ℝ 0) (od ℝ 0) = (ev ℝ 0 : (Fin 1 → ℝ) × (Fin 1 → ℝ)) := by
  rw [heis11Lie_bracket]
  refine Prod.ext (funext fun i ↦ ?_) (funext fun a ↦ ?_)
  · obtain rfl := Fin.eq_zero i; simp
  · simp

private noncomputable def heis11_s :
    let _ := heis11Lie
    Fin 1 → SuperExteriorSquare ℝ (abelianGrading ℝ 1 1) :=
  let _ := heis11Lie
  ![superWedge (abelianGrading ℝ 1 1) (od ℝ 0) (od ℝ 0)]

private lemma heis11_s_0 :
    let _ := heis11Lie
    heis11_s 0 = superWedge (abelianGrading ℝ 1 1) (od ℝ 0) (od ℝ 0) :=
  let _ := heis11Lie; rfl

private lemma heis11_kappa_s0 :
    let _ := heis11Lie
    exteriorKappa (abelianGrading ℝ 1 1) (heis11_s 0) = ev ℝ 0 := by
  let _ := heis11Lie; dsimp only
  rw [heis11_s_0, exteriorKappa_superWedge]
  exact heis11_br_od_od

private def heis11_alpha : Fin 1 → ((Fin 1 → ℝ) × (Fin 1 → ℝ)) →ₗ[ℝ] ℝ :=
  ![fstCoord ℝ 0]

private lemma heis11_alpha_0 : heis11_alpha 0 = fstCoord ℝ 0 := by rfl

private lemma heis11_hspan (x y : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    let _ := heis11Lie
    superWedge (abelianGrading ℝ 1 1) x y ∈
      Submodule.span ℝ (Set.range (Fin.elim0 : Fin 0 → _) ∪
        Set.range (Fin.elim0 : Fin 0 → _) ∪ Set.range heis11_s) := by
  let _ := heis11Lie; dsimp only
  refine span_superWedge_of_ev_od (K := ℝ) (m := 1) (n := 1) _ ?_ ?_ ?_ x y
  · intro i j hij; omega
  · intro i b
    obtain rfl := Fin.eq_zero i
    obtain rfl := Fin.eq_zero b
    have h0 : superWedge (abelianGrading ℝ 1 1) (ev ℝ 0) (od ℝ 0) = 0 := by
      rw [← heis11_br_od_od]
      exact superWedge_bracket_self_self_eq_zero _ (od_mem_one ℝ 0)
    rw [h0]; exact zero_mem _
  · intro a b _
    obtain rfl := Fin.eq_zero a
    obtain rfl := Fin.eq_zero b
    rw [← heis11_s_0]
    exact Submodule.subset_span (Or.inr ⟨0, rfl⟩)

private lemma heis11_hα_s (l₁ l₂ : Fin 1) :
    let _ := heis11Lie
    heis11_alpha l₁ (exteriorKappa (abelianGrading ℝ 1 1) (heis11_s l₂)) =
      if l₁ = l₂ then 1 else 0 := by
  let _ := heis11Lie; dsimp only
  obtain rfl := Fin.eq_zero l₁
  obtain rfl := Fin.eq_zero l₂
  rw [heis11_alpha_0, heis11_kappa_s0]
  simp

/-- Schur multiplier isomorphism `M(H(1, 1)) ≃ A(0 | 0)`. -/
noncomputable def heis11_schurEquiv :
    let _ := heis11Lie
    let _ := decompositionSchurMultiplier (abelianGrading ℝ 1 1)
    let _ := schurMultiplierLieSuperalgebra (abelianGrading ℝ 1 1)
    let _ := abelianModel ℝ 0 0
    LieSuperalgebra.Equiv ℝ (schurMultiplierGrading ℝ (abelianGrading ℝ 1 1))
      (abelianGrading ℝ 0 0) :=
  let _ := heis11Lie
  schurBasisEquivAbelian (abelianGrading ℝ 1 1) Fin.elim0 Fin.elim0 heis11_s
    Fin.elim0 Fin.elim0 heis11_alpha
    (fun i ↦ Fin.elim0 i) (fun j ↦ Fin.elim0 j) (fun i ↦ Fin.elim0 i) (fun j ↦ Fin.elim0 j)
    heis11_hspan (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i) (fun j ↦ Fin.elim0 j)
    (fun j ↦ Fin.elim0 j) heis11_hα_s

theorem heis11_schurMultiplier_eq_bot :
    let _ := heis11Lie
    SchurMultiplier ℝ (abelianGrading ℝ 1 1) = ⊥ := by
  let _ := heis11Lie; dsimp only
  rw [schurMultiplier_eq_span_of_schurBasis (abelianGrading ℝ 1 1)
    Fin.elim0 Fin.elim0 heis11_s heis11_alpha
    (fun i ↦ Fin.elim0 i) (fun j ↦ Fin.elim0 j) heis11_hspan heis11_hα_s]
  simp

theorem heis11_schurSuperDim :
    let _ := heis11Lie
    schurSuperDim (abelianGrading ℝ 1 1) = (0, 0) :=
  let _ := heis11Lie
  schurSuperDim_eq_of_equiv _ heis11_schurEquiv

theorem heis11_schurDim :
    let _ := heis11Lie
    schurDim (abelianGrading ℝ 1 1) = 0 :=
  let _ := heis11Lie
  schurDim_eq_of_equiv _ heis11_schurEquiv

theorem heis11_derivedSubmodule :
    let _ := heis11Lie
    derivedSubmodule (abelianGrading ℝ 1 1) = Submodule.span ℝ {ev ℝ 0} := by
  let _ := heis11Lie; dsimp only
  rw [derivedSubmodule_eq_span_of_schurBasis (abelianGrading ℝ 1 1)
    Fin.elim0 Fin.elim0 heis11_s (fun i ↦ Fin.elim0 i) (fun j ↦ Fin.elim0 j)
    (fun l ↦ by
      obtain rfl := Fin.eq_zero l
      rw [heis11_s_0, exteriorKappa_superWedge]
      exact bracket_mem_derivedSubmodule _ _ _)
    heis11_hspan]
  congr 1; ext z
  simp only [Set.mem_range, Set.mem_singleton_iff]
  constructor
  · rintro ⟨l, rfl⟩; obtain rfl := Fin.eq_zero l; exact heis11_kappa_s0
  · rintro rfl; exact ⟨0, heis11_kappa_s0⟩

theorem heis11_finrank_derived :
    let _ := heis11Lie
    Module.finrank ℝ ↥(derivedSubmodule (abelianGrading ℝ 1 1)) = 1 :=
  let _ := heis11Lie
  finrank_derivedSubmodule_eq_of_schurBasis (abelianGrading ℝ 1 1)
    Fin.elim0 Fin.elim0 heis11_s heis11_alpha
    (fun i ↦ Fin.elim0 i) (fun j ↦ Fin.elim0 j)
    (fun l ↦ by
      obtain rfl := Fin.eq_zero l
      rw [heis11_s_0, exteriorKappa_superWedge]
      exact bracket_mem_derivedSubmodule _ _ _)
    heis11_hspan heis11_hα_s

theorem heis11_hasNilpotencyClass :
    let _ := heis11Lie
    HasNilpotencyClass (abelianGrading ℝ 1 1) 2 := by
  let _ := heis11Lie; dsimp only
  refine hasNilpotencyClass_two_of_span (abelianGrading ℝ 1 1) heis11_derivedSubmodule
    (fun a ha y ↦ ?_) (Set.mem_singleton (ev ℝ 0)) (ev_ne_zero ℝ 0)
  rw [Set.mem_singleton_iff] at ha; subst ha
  rw [heis11Lie_bracket]
  exact Prod.ext (funext fun _ ↦ by simp) rfl

theorem heis11_isNilpotent :
    let _ := heis11Lie
    IsNilpotent (abelianGrading ℝ 1 1) :=
  let _ := heis11Lie
  heis11_hasNilpotencyClass.isNilpotent

theorem heis11_not_isMaximalClass :
    let _ := heis11Lie
    ¬ IsMaximalClass (abelianGrading ℝ 1 1) := by
  let _ := heis11Lie; dsimp only
  rw [isMaximalClass_iff, finrank_abelianGrading_zero, finrank_abelianGrading_one,
    heis11_finrank_derived]
  decide

theorem heis11_sInvariant :
    let _ := heis11Lie
    sInvariant (abelianGrading ℝ 1 1) = 2 := by
  let _ := heis11Lie; dsimp only
  rw [sInvariant_eq_of_dim (abelianGrading ℝ 1 1)
    (finrank_abelianGrading_zero ℝ 1 1) (finrank_abelianGrading_one ℝ 1 1) heis11_schurDim]
  norm_num

theorem heis11_tInvariant :
    let _ := heis11Lie
    tInvariant (abelianGrading ℝ 1 1) = 2 := by
  let _ := heis11Lie; dsimp only
  rw [tInvariant_eq_of_dim (abelianGrading ℝ 1 1)
    (finrank_abelianGrading_zero ℝ 1 1) (finrank_abelianGrading_one ℝ 1 1) heis11_schurDim]
  norm_num

end Heis11

/-! ### Benchmark 2: `A(1 | 0) ⊕ Heis(1 | 1)` (`(2 | 1)`, `[α, α] = b`) -/

section A10Heis11

private def a10Heis11_b11 : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
  mkPiBilinear (fun u v i ↦ if i = 1 then u 0 * v 0 else 0)
    (fun _ _ _ _ ↦ by simp only [Pi.add_apply]; split_ifs <;> ring)
    (fun _ _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring)
    (fun _ _ _ _ ↦ by simp only [Pi.add_apply]; split_ifs <;> ring)
    (fun _ _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring)

private lemma a10Heis11_b11_apply (u v : Fin 1 → ℝ) (i : Fin 2) :
    a10Heis11_b11 u v i = if i = 1 then u 0 * v 0 else 0 := by
  simp [a10Heis11_b11]

/-- The `(2 | 1)`-dimensional Lie superalgebra `A(1 | 0) ⊕ Heis(1 | 1)` with `[α, α] = b`. -/
@[instance_reducible]
def a10Heis11Lie : LieSuperalgebra ℝ (abelianGrading ℝ 2 1) :=
  mkZeroEvenLieSuperalgebra 0 a10Heis11_b11
    (fun _ _ ↦ funext fun i ↦ by simp only [a10Heis11_b11_apply]; split_ifs <;> ring)
    (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ funext fun i ↦ by simp)
    (fun _ _ _ ↦ by simp)

@[simp]
theorem a10Heis11Lie_bracket (x y : (Fin 2 → ℝ) × (Fin 1 → ℝ)) :
    a10Heis11Lie.bracket x y = (fun i ↦ if i = 1 then x.2 0 * y.2 0 else 0, 0) := by
  rw [a10Heis11Lie, mkZeroEvenLieSuperalgebra_bracket, mkTableBracket_apply]
  refine Prod.ext (funext fun i ↦ ?_) (funext fun a ↦ ?_)
  · simp [a10Heis11_b11_apply]
  · simp

private lemma a10Heis11_br_od_od :
    a10Heis11Lie.bracket (od ℝ 0) (od ℝ 0) = (ev ℝ 1 : (Fin 2 → ℝ) × (Fin 1 → ℝ)) := by
  rw [a10Heis11Lie_bracket]
  refine Prod.ext (funext fun i ↦ ?_) (funext fun a ↦ ?_)
  · rcases fin2_cases i with rfl | rfl <;> simp
  · simp

private lemma a10Heis11_br_od_ev0 :
    a10Heis11Lie.bracket (od ℝ 0) (ev ℝ 0) = (0 : (Fin 2 → ℝ) × (Fin 1 → ℝ)) := by
  rw [a10Heis11Lie_bracket]
  refine Prod.ext (funext fun i ↦ ?_) (funext fun a ↦ ?_) <;> simp

private noncomputable def a10Heis11_v :
    let _ := a10Heis11Lie
    Fin 1 → SuperExteriorSquare ℝ (abelianGrading ℝ 2 1) :=
  let _ := a10Heis11Lie
  ![superWedge (abelianGrading ℝ 2 1) (ev ℝ 0) (od ℝ 0)]

private lemma a10Heis11_v_0 :
    let _ := a10Heis11Lie
    a10Heis11_v 0 = superWedge (abelianGrading ℝ 2 1) (ev ℝ 0) (od ℝ 0) :=
  let _ := a10Heis11Lie; rfl

private noncomputable def a10Heis11_s :
    let _ := a10Heis11Lie
    Fin 1 → SuperExteriorSquare ℝ (abelianGrading ℝ 2 1) :=
  let _ := a10Heis11Lie
  ![superWedge (abelianGrading ℝ 2 1) (od ℝ 0) (od ℝ 0)]

private lemma a10Heis11_s_0 :
    let _ := a10Heis11Lie
    a10Heis11_s 0 = superWedge (abelianGrading ℝ 2 1) (od ℝ 0) (od ℝ 0) :=
  let _ := a10Heis11Lie; rfl

private lemma a10Heis11_v_ker (j : Fin 1) :
    let _ := a10Heis11Lie
    exteriorKappa (abelianGrading ℝ 2 1) (a10Heis11_v j) = 0 := by
  let _ := a10Heis11Lie; dsimp only
  obtain rfl := Fin.eq_zero j
  rw [a10Heis11_v_0, exteriorKappa_superWedge, a10Heis11Lie_bracket]
  exact Prod.ext (funext fun _ ↦ by simp) rfl

private lemma a10Heis11_kappa_s0 :
    let _ := a10Heis11Lie
    exteriorKappa (abelianGrading ℝ 2 1) (a10Heis11_s 0) = ev ℝ 1 := by
  let _ := a10Heis11Lie; dsimp only
  rw [a10Heis11_s_0, exteriorKappa_superWedge]
  exact a10Heis11_br_od_od

private def a10Heis11_alpha : Fin 1 → ((Fin 2 → ℝ) × (Fin 1 → ℝ)) →ₗ[ℝ] ℝ :=
  ![fstCoord ℝ 1]

private lemma a10Heis11_alpha_0 : a10Heis11_alpha 0 = fstCoord ℝ 1 := by rfl

private noncomputable def a10Heis11_Psi :
    let _ := a10Heis11Lie
    Fin 1 → SuperExteriorSquare ℝ (abelianGrading ℝ 2 1) →ₗ[ℝ] ℝ :=
  let _ := a10Heis11Lie
  ![oddCocycleLift 0 0 a10Heis11_b11 a10Heis11Lie
    (fun x y ↦ by rw [a10Heis11Lie, mkZeroEvenLieSuperalgebra_bracket])
    (fun _ _ ↦ funext fun i ↦ by simp only [a10Heis11_b11_apply]; split_ifs <;> ring)
    (mkFormBilinear (fun x u ↦ x 0 * u 0)
      (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
      (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
      (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
      (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring))
    (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp [mkFormBilinear_apply, a10Heis11_b11_apply])]

private lemma a10Heis11_hspan (x y : (Fin 2 → ℝ) × (Fin 1 → ℝ)) :
    let _ := a10Heis11Lie
    superWedge (abelianGrading ℝ 2 1) x y ∈
      Submodule.span ℝ (Set.range (Fin.elim0 : Fin 0 → _) ∪
        Set.range a10Heis11_v ∪ Set.range a10Heis11_s) := by
  let _ := a10Heis11Lie; dsimp only
  refine span_superWedge_of_ev_od (K := ℝ) (m := 2) (n := 1) _ ?_ ?_ ?_ x y
  · intro i j hij
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
    · omega
    · have hjac := superWedge_jacobi (abelianGrading ℝ 2 1) (ev ℝ 0)
        (od_mem_one ℝ 0) (od_mem_one ℝ 0)
      rw [a10Heis11_br_od_od, a10Heis11_br_od_ev0, map_zero, smul_zero, sub_self] at hjac
      rw [superWedge_skew_ee _ (ev_mem_zero ℝ 0) (ev_mem_zero ℝ 1), hjac, neg_zero]
      exact zero_mem _
    · omega
    · omega
  · intro i b
    obtain rfl := Fin.eq_zero b
    rcases fin2_cases i with rfl | rfl
    · rw [← a10Heis11_v_0]
      exact Submodule.subset_span (Or.inl (Or.inr ⟨0, rfl⟩))
    · have h0 : superWedge (abelianGrading ℝ 2 1) (ev ℝ 1) (od ℝ 0) = 0 := by
        rw [← a10Heis11_br_od_od]
        exact superWedge_bracket_self_self_eq_zero _ (od_mem_one ℝ 0)
      rw [h0]; exact zero_mem _
  · intro a b _
    obtain rfl := Fin.eq_zero a; obtain rfl := Fin.eq_zero b
    rw [← a10Heis11_s_0]; exact Submodule.subset_span (Or.inr ⟨0, rfl⟩)

private lemma a10Heis11_hα_s (l₁ l₂ : Fin 1) :
    let _ := a10Heis11Lie
    a10Heis11_alpha l₁ (exteriorKappa (abelianGrading ℝ 2 1) (a10Heis11_s l₂)) =
      if l₁ = l₂ then 1 else 0 := by
  let _ := a10Heis11Lie; dsimp only
  obtain rfl := Fin.eq_zero l₁; obtain rfl := Fin.eq_zero l₂
  rw [a10Heis11_alpha_0, a10Heis11_kappa_s0]; simp

/-- Schur multiplier isomorphism `M(A(1 | 0) ⊕ H(1, 1)) ≃ A(0 | 1)`. -/
noncomputable def a10Heis11_schurEquiv :
    let _ := a10Heis11Lie
    let _ := decompositionSchurMultiplier (abelianGrading ℝ 2 1)
    let _ := schurMultiplierLieSuperalgebra (abelianGrading ℝ 2 1)
    let _ := abelianModel ℝ 0 1
    LieSuperalgebra.Equiv ℝ (schurMultiplierGrading ℝ (abelianGrading ℝ 2 1))
      (abelianGrading ℝ 0 1) :=
  let _ := a10Heis11Lie
  schurBasisEquivAbelian (abelianGrading ℝ 2 1) Fin.elim0 a10Heis11_v a10Heis11_s
    Fin.elim0 a10Heis11_Psi a10Heis11_alpha
    (fun i ↦ Fin.elim0 i)
    (fun j ↦ by
      obtain rfl := Fin.eq_zero j; rw [a10Heis11_v_0]
      simpa using superWedge_mem_grading (abelianGrading ℝ 2 1)
        (ev_mem_zero ℝ 0) (od_mem_one ℝ 0))
    (fun i ↦ Fin.elim0 i) a10Heis11_v_ker a10Heis11_hspan
    (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i) (fun _ i ↦ Fin.elim0 i)
    (fun j₁ j₂ ↦ by
      obtain rfl := Fin.eq_zero j₁; obtain rfl := Fin.eq_zero j₂
      change a10Heis11_Psi 0 (a10Heis11_v 0) = 1
      rw [a10Heis11_v_0]
      change oddCocycleLift _ _ _ _ _ _ _ _ _ (superWedge _ _ _) = 1
      rw [oddCocycleLift_superWedge]; simp)
    a10Heis11_hα_s

theorem a10Heis11_schurMultiplier_eq_span :
    let _ := a10Heis11Lie
    SchurMultiplier ℝ (abelianGrading ℝ 2 1) =
      Submodule.span ℝ {superWedge (abelianGrading ℝ 2 1) (ev ℝ 0) (od ℝ 0)} := by
  let _ := a10Heis11Lie; dsimp only
  rw [schurMultiplier_eq_span_of_schurBasis (abelianGrading ℝ 2 1)
    Fin.elim0 a10Heis11_v a10Heis11_s a10Heis11_alpha
    (fun i ↦ Fin.elim0 i) a10Heis11_v_ker a10Heis11_hspan a10Heis11_hα_s]
  congr 1; ext z
  simp only [Set.mem_union, Set.mem_range, IsEmpty.exists_iff, false_or, Set.mem_singleton_iff]
  constructor
  · rintro ⟨j, rfl⟩; obtain rfl := Fin.eq_zero j; exact a10Heis11_v_0
  · rintro rfl; exact ⟨0, a10Heis11_v_0⟩

theorem a10Heis11_schurSuperDim :
    let _ := a10Heis11Lie
    schurSuperDim (abelianGrading ℝ 2 1) = (0, 1) :=
  let _ := a10Heis11Lie
  schurSuperDim_eq_of_equiv _ a10Heis11_schurEquiv

theorem a10Heis11_schurDim :
    let _ := a10Heis11Lie
    schurDim (abelianGrading ℝ 2 1) = 1 :=
  let _ := a10Heis11Lie
  schurDim_eq_of_equiv _ a10Heis11_schurEquiv

theorem a10Heis11_derivedSubmodule :
    let _ := a10Heis11Lie
    derivedSubmodule (abelianGrading ℝ 2 1) = Submodule.span ℝ {ev ℝ 1} := by
  let _ := a10Heis11Lie; dsimp only
  rw [derivedSubmodule_eq_span_of_schurBasis (abelianGrading ℝ 2 1)
    Fin.elim0 a10Heis11_v a10Heis11_s (fun i ↦ Fin.elim0 i) a10Heis11_v_ker
    (fun l ↦ by
      obtain rfl := Fin.eq_zero l; rw [a10Heis11_s_0, exteriorKappa_superWedge]
      exact bracket_mem_derivedSubmodule _ _ _)
    a10Heis11_hspan]
  congr 1; ext z
  simp only [Set.mem_range, Set.mem_singleton_iff]
  constructor
  · rintro ⟨l, rfl⟩; obtain rfl := Fin.eq_zero l; exact a10Heis11_kappa_s0
  · rintro rfl; exact ⟨0, a10Heis11_kappa_s0⟩

theorem a10Heis11_finrank_derived :
    let _ := a10Heis11Lie
    Module.finrank ℝ ↥(derivedSubmodule (abelianGrading ℝ 2 1)) = 1 :=
  let _ := a10Heis11Lie
  finrank_derivedSubmodule_eq_of_schurBasis (abelianGrading ℝ 2 1)
    Fin.elim0 a10Heis11_v a10Heis11_s a10Heis11_alpha
    (fun i ↦ Fin.elim0 i) a10Heis11_v_ker
    (fun l ↦ by
      obtain rfl := Fin.eq_zero l; rw [a10Heis11_s_0, exteriorKappa_superWedge]
      exact bracket_mem_derivedSubmodule _ _ _)
    a10Heis11_hspan a10Heis11_hα_s

theorem a10Heis11_hasNilpotencyClass :
    let _ := a10Heis11Lie
    HasNilpotencyClass (abelianGrading ℝ 2 1) 2 := by
  let _ := a10Heis11Lie; dsimp only
  refine hasNilpotencyClass_two_of_span (abelianGrading ℝ 2 1) a10Heis11_derivedSubmodule
    (fun a ha y ↦ ?_) (Set.mem_singleton (ev ℝ 1)) (ev_ne_zero ℝ 1)
  rw [Set.mem_singleton_iff] at ha; subst ha
  rw [a10Heis11Lie_bracket]
  exact Prod.ext (funext fun _ ↦ by simp) rfl

theorem a10Heis11_isNilpotent :
    let _ := a10Heis11Lie
    IsNilpotent (abelianGrading ℝ 2 1) :=
  let _ := a10Heis11Lie
  a10Heis11_hasNilpotencyClass.isNilpotent

theorem a10Heis11_isMaximalClass :
    let _ := a10Heis11Lie
    IsMaximalClass (abelianGrading ℝ 2 1) :=
  let _ := a10Heis11Lie
  isMaximalClass_of_finrank (abelianGrading ℝ 2 1)
    (finrank_abelianGrading_zero ℝ 2 1) (finrank_abelianGrading_one ℝ 2 1)
    a10Heis11_finrank_derived rfl

theorem a10Heis11_isStrictMaximalClass :
    let _ := a10Heis11Lie
    IsStrictMaximalClass (abelianGrading ℝ 2 1) :=
  let _ := a10Heis11Lie
  isStrictMaximalClass_of_class (abelianGrading ℝ 2 1)
    (finrank_abelianGrading_zero ℝ 2 1) (finrank_abelianGrading_one ℝ 2 1)
    a10Heis11_hasNilpotencyClass rfl

theorem a10Heis11_ev_mem_center (i : Fin 2) :
    let _ := a10Heis11Lie
    ev ℝ i ∈ centerSubmodule (abelianGrading ℝ 2 1) := by
  let _ := a10Heis11Lie; dsimp only
  refine mem_centerSubmodule_of_ev_od (fun j ↦ ?_) (fun a ↦ ?_)
  · rw [a10Heis11Lie_bracket]; exact Prod.ext (funext fun _ ↦ by simp) rfl
  · rw [a10Heis11Lie_bracket]; exact Prod.ext (funext fun _ ↦ by simp) rfl

theorem a10Heis11_sInvariant :
    let _ := a10Heis11Lie
    sInvariant (abelianGrading ℝ 2 1) = 2 := by
  let _ := a10Heis11Lie; dsimp only
  rw [sInvariant_eq_of_dim (abelianGrading ℝ 2 1)
    (finrank_abelianGrading_zero ℝ 2 1) (finrank_abelianGrading_one ℝ 2 1) a10Heis11_schurDim]
  norm_num

end A10Heis11

/-! ### Benchmark 3: `Q_{2,2}` (`(2 | 2)`, `[a, β] = α, [β, β] = b`) -/

section Q22

private def q22_b01 : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
  mkPiBilinear (fun x u k ↦ if k = 0 then x 0 * u 1 else 0)
    (fun _ _ _ _ ↦ by simp only [Pi.add_apply]; split_ifs <;> ring)
    (fun _ _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring)
    (fun _ _ _ _ ↦ by simp only [Pi.add_apply]; split_ifs <;> ring)
    (fun _ _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring)

private lemma q22_b01_apply (x u : Fin 2 → ℝ) (k : Fin 2) :
    q22_b01 x u k = if k = 0 then x 0 * u 1 else 0 := by
  simp [q22_b01]

private def q22_b11 : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
  mkPiBilinear (fun u v i ↦ if i = 1 then u 1 * v 1 else 0)
    (fun _ _ _ _ ↦ by simp only [Pi.add_apply]; split_ifs <;> ring)
    (fun _ _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring)
    (fun _ _ _ _ ↦ by simp only [Pi.add_apply]; split_ifs <;> ring)
    (fun _ _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring)

private lemma q22_b11_apply (u v : Fin 2 → ℝ) (i : Fin 2) :
    q22_b11 u v i = if i = 1 then u 1 * v 1 else 0 := by
  simp [q22_b11]

/-- The `(2 | 2)`-dimensional Lie superalgebra `Q_{2,2}` with `[a, β] = α`, `[β, β] = b`. -/
@[instance_reducible]
def q22Lie : LieSuperalgebra ℝ (abelianGrading ℝ 2 2) :=
  mkZeroEvenLieSuperalgebra q22_b01 q22_b11
    (fun _ _ ↦ funext fun i ↦ by simp only [q22_b11_apply]; split_ifs <;> ring)
    (fun _ _ _ ↦ funext fun k ↦ by rcases fin2_cases k with rfl | rfl <;> simp [q22_b01_apply])
    (fun _ _ _ ↦ funext fun i ↦ by
      rcases fin2_cases i with rfl | rfl <;> simp [q22_b11_apply, q22_b01_apply])
    (fun _ _ _ ↦ funext fun k ↦ by
      rcases fin2_cases k with rfl | rfl <;> simp [q22_b01_apply, q22_b11_apply])

@[simp]
theorem q22Lie_bracket (x y : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    q22Lie.bracket x y =
      (fun i ↦ if i = 1 then x.2 1 * y.2 1 else 0,
       fun k ↦ if k = 0 then x.1 0 * y.2 1 - y.1 0 * x.2 1 else 0) := by
  rw [q22Lie, mkZeroEvenLieSuperalgebra_bracket, mkTableBracket_apply]
  refine Prod.ext (funext fun i ↦ ?_) (funext fun k ↦ ?_)
  · simp [q22_b11_apply]
  · rcases fin2_cases k with rfl | rfl <;> simp [q22_b01_apply]

private lemma q22_br_a_beta :
    q22Lie.bracket (ev ℝ 0) (od ℝ 1) = (od ℝ 0 : (Fin 2 → ℝ) × (Fin 2 → ℝ)) := by
  rw [q22Lie_bracket]
  refine Prod.ext (funext fun i ↦ ?_) (funext fun k ↦ ?_)
  · rcases fin2_cases i with rfl | rfl <;> simp
  · rcases fin2_cases k with rfl | rfl <;> simp

private lemma q22_br_beta_beta :
    q22Lie.bracket (od ℝ 1) (od ℝ 1) = (ev ℝ 1 : (Fin 2 → ℝ) × (Fin 2 → ℝ)) := by
  rw [q22Lie_bracket]
  refine Prod.ext (funext fun i ↦ ?_) (funext fun k ↦ ?_)
  · rcases fin2_cases i with rfl | rfl <;> simp
  · rcases fin2_cases k with rfl | rfl <;> simp

private lemma q22_br_a_alpha :
    q22Lie.bracket (ev ℝ 0) (od ℝ 0) = (0 : (Fin 2 → ℝ) × (Fin 2 → ℝ)) := by
  rw [q22Lie_bracket]; refine Prod.ext (funext fun _ ↦ by simp) (funext fun k ↦ by
    rcases fin2_cases k with rfl | rfl <;> simp)

private lemma q22_br_alpha_beta :
    q22Lie.bracket (od ℝ 0) (od ℝ 1) = (0 : (Fin 2 → ℝ) × (Fin 2 → ℝ)) := by
  rw [q22Lie_bracket]; refine Prod.ext (funext fun i ↦ by
    rcases fin2_cases i with rfl | rfl <;> simp) (funext fun _ ↦ by simp)

private lemma q22_br_beta_alpha :
    q22Lie.bracket (od ℝ 1) (od ℝ 0) = (0 : (Fin 2 → ℝ) × (Fin 2 → ℝ)) := by
  rw [q22Lie_bracket]; refine Prod.ext (funext fun i ↦ by
    rcases fin2_cases i with rfl | rfl <;> simp) (funext fun _ ↦ by simp)

private noncomputable def q22_u :
    let _ := q22Lie
    Fin 1 → SuperExteriorSquare ℝ (abelianGrading ℝ 2 2) :=
  let _ := q22Lie
  ![superWedge (abelianGrading ℝ 2 2) (ev ℝ 0) (ev ℝ 1)]

private noncomputable def q22_v :
    let _ := q22Lie
    Fin 1 → SuperExteriorSquare ℝ (abelianGrading ℝ 2 2) :=
  let _ := q22Lie
  ![superWedge (abelianGrading ℝ 2 2) (ev ℝ 0) (od ℝ 0)]

private noncomputable def q22_s :
    let _ := q22Lie
    Fin 2 → SuperExteriorSquare ℝ (abelianGrading ℝ 2 2) :=
  let _ := q22Lie
  ![superWedge (abelianGrading ℝ 2 2) (ev ℝ 0) (od ℝ 1),
    superWedge (abelianGrading ℝ 2 2) (od ℝ 1) (od ℝ 1)]

private lemma q22_u_0 :
    let _ := q22Lie
    q22_u 0 = superWedge (abelianGrading ℝ 2 2) (ev ℝ 0) (ev ℝ 1) :=
  let _ := q22Lie; rfl

private lemma q22_v_0 :
    let _ := q22Lie
    q22_v 0 = superWedge (abelianGrading ℝ 2 2) (ev ℝ 0) (od ℝ 0) :=
  let _ := q22Lie; rfl

private lemma q22_s_0 :
    let _ := q22Lie
    q22_s 0 = superWedge (abelianGrading ℝ 2 2) (ev ℝ 0) (od ℝ 1) :=
  let _ := q22Lie; rfl

private lemma q22_s_1 :
    let _ := q22Lie
    q22_s 1 = superWedge (abelianGrading ℝ 2 2) (od ℝ 1) (od ℝ 1) :=
  let _ := q22Lie; rfl

private lemma q22_kappa_s0 :
    let _ := q22Lie
    exteriorKappa (abelianGrading ℝ 2 2) (q22_s 0) = od ℝ 0 := by
  let _ := q22Lie; dsimp only
  rw [q22_s_0, exteriorKappa_superWedge]; exact q22_br_a_beta

private lemma q22_kappa_s1 :
    let _ := q22Lie
    exteriorKappa (abelianGrading ℝ 2 2) (q22_s 1) = ev ℝ 1 := by
  let _ := q22Lie; dsimp only
  rw [q22_s_1, exteriorKappa_superWedge]; exact q22_br_beta_beta

private def q22_alpha : Fin 2 → ((Fin 2 → ℝ) × (Fin 2 → ℝ)) →ₗ[ℝ] ℝ :=
  ![sndCoord ℝ 0, fstCoord ℝ 1]

private lemma q22_alpha_0 : q22_alpha 0 = sndCoord ℝ 0 := rfl
private lemma q22_alpha_1 : q22_alpha 1 = fstCoord ℝ 1 := rfl

private lemma q22_u_ker (i : Fin 1) :
    let _ := q22Lie
    exteriorKappa (abelianGrading ℝ 2 2) (q22_u i) = 0 := by
  let _ := q22Lie; dsimp only
  obtain rfl := Fin.eq_zero i
  rw [q22_u_0, exteriorKappa_superWedge, q22Lie_bracket]
  exact Prod.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp)

private lemma q22_v_ker (j : Fin 1) :
    let _ := q22Lie
    exteriorKappa (abelianGrading ℝ 2 2) (q22_v j) = 0 := by
  let _ := q22Lie; dsimp only
  obtain rfl := Fin.eq_zero j
  rw [q22_v_0, exteriorKappa_superWedge]; exact q22_br_a_alpha

private noncomputable def q22_Phi :
    let _ := q22Lie
    Fin 1 → SuperExteriorSquare ℝ (abelianGrading ℝ 2 2) →ₗ[ℝ] ℝ :=
  let _ := q22Lie
  ![evenCocycleLift 0 q22_b01 q22_b11 q22Lie
    (fun x y ↦ by rw [q22Lie, mkZeroEvenLieSuperalgebra_bracket])
    (mkFormBilinear (fun x y ↦ x 0 * y 1 - x 1 * y 0)
      (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
      (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
      (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
      (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring))
    (mkFormBilinear (fun u v ↦ (1 / 2 : ℝ) * (u 0 * v 1 + u 1 * v 0))
      (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
      (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
      (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
      (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring))
    (fun _ _ ↦ by simp only [mkFormBilinear_apply]; ring)
    (fun _ ↦ by simp only [mkFormBilinear_apply]; ring)
    (fun _ _ ↦ by simp only [mkFormBilinear_apply]; ring)
    (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp [mkFormBilinear_apply, q22_b11_apply, q22_b01_apply]; ring)]

private noncomputable def q22_Psi :
    let _ := q22Lie
    Fin 1 → SuperExteriorSquare ℝ (abelianGrading ℝ 2 2) →ₗ[ℝ] ℝ :=
  let _ := q22Lie
  ![oddCocycleLift 0 q22_b01 q22_b11 q22Lie
    (fun x y ↦ by rw [q22Lie, mkZeroEvenLieSuperalgebra_bracket])
    (fun _ _ ↦ funext fun i ↦ by simp only [q22_b11_apply]; split_ifs <;> ring)
    (mkFormBilinear (fun x u ↦ x 0 * u 0)
      (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
      (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
      (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
      (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring))
    (fun _ _ _ ↦ by simp [mkFormBilinear_apply, q22_b01_apply]; ring)
    (fun _ _ _ ↦ by simp [mkFormBilinear_apply, q22_b11_apply])]

private lemma q22_hspan (x y : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    let _ := q22Lie
    superWedge (abelianGrading ℝ 2 2) x y ∈
      Submodule.span ℝ (Set.range q22_u ∪ Set.range q22_v ∪ Set.range q22_s) := by
  let _ := q22Lie; dsimp only
  refine span_superWedge_of_ev_od (K := ℝ) (m := 2) (n := 2) _ ?_ ?_ ?_ x y
  · intro i j hij
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
    · omega
    · rw [← q22_u_0]; exact Submodule.subset_span (Or.inl (Or.inl ⟨0, rfl⟩))
    · omega
    · omega
  · intro i b
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases b with rfl | rfl
    · rw [← q22_v_0]; exact Submodule.subset_span (Or.inl (Or.inr ⟨0, rfl⟩))
    · rw [← q22_s_0]; exact Submodule.subset_span (Or.inr ⟨0, rfl⟩)
    · have h0 : superWedge (abelianGrading ℝ 2 2) (ev ℝ 1) (od ℝ 0) = 0 := by
        have hjac := superWedge_jacobi (abelianGrading ℝ 2 2) (od ℝ 0)
          (od_mem_one ℝ 1) (od_mem_one ℝ 1)
        rw [q22_br_beta_beta, q22_br_beta_alpha, map_zero, smul_zero, sub_self] at hjac
        exact hjac
      rw [h0]; exact zero_mem _
    · have h0 : superWedge (abelianGrading ℝ 2 2) (ev ℝ 1) (od ℝ 1) = 0 := by
        rw [← q22_br_beta_beta]
        exact superWedge_bracket_self_self_eq_zero _ (od_mem_one ℝ 1)
      rw [h0]; exact zero_mem _
  · intro a b hab
    rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl
    · have h0 : superWedge (abelianGrading ℝ 2 2) (od ℝ 0) (od ℝ 0) = 0 := by
        have hjac := superWedge_jacobi (abelianGrading ℝ 2 2) (od ℝ 0)
          (ev_mem_zero ℝ 0) (od_mem_one ℝ 1)
        rw [q22_br_a_beta, q22_br_beta_alpha, q22_br_a_alpha, map_zero, map_zero, smul_zero,
          sub_self] at hjac
        exact hjac
      rw [h0]; exact zero_mem _
    · have hjac := superWedge_jacobi (abelianGrading ℝ 2 2) (od ℝ 1)
        (ev_mem_zero ℝ 0) (od_mem_one ℝ 1)
      rw [q22_br_a_beta, q22_br_beta_beta, koszulSign_zero_left, one_smul,
        superWedge_skew_oo _ (od_mem_one ℝ 1) (od_mem_one ℝ 0)] at hjac
      have h2 : (2 : ℝ) • superWedge (abelianGrading ℝ 2 2) (od ℝ 0) (od ℝ 1) =
          q22_u 0 := by
        rw [two_smul, q22_u_0]
        exact add_eq_of_eq_sub hjac
      have hhalf : superWedge (abelianGrading ℝ 2 2) (od ℝ 0) (od ℝ 1) =
          (1 / 2 : ℝ) • q22_u 0 := by
        rw [← h2, smul_smul]; norm_num
      rw [hhalf]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl (Or.inl ⟨0, rfl⟩)))
    · omega
    · rw [← q22_s_1]; exact Submodule.subset_span (Or.inr ⟨1, rfl⟩)

private lemma q22_hα_s (l₁ l₂ : Fin 2) :
    let _ := q22Lie
    q22_alpha l₁ (exteriorKappa (abelianGrading ℝ 2 2) (q22_s l₂)) =
      if l₁ = l₂ then 1 else 0 := by
  let _ := q22Lie; dsimp only
  rcases fin2_cases l₁ with rfl | rfl <;> rcases fin2_cases l₂ with rfl | rfl
  · rw [q22_alpha_0, q22_kappa_s0]; simp
  · rw [q22_alpha_0, q22_kappa_s1]; simp
  · rw [q22_alpha_1, q22_kappa_s0]; simp
  · rw [q22_alpha_1, q22_kappa_s1]; simp

/-- Schur multiplier isomorphism `M(Q_{2,2}) ≃ A(1 | 1)`. -/
noncomputable def q22_schurEquiv :
    let _ := q22Lie
    let _ := decompositionSchurMultiplier (abelianGrading ℝ 2 2)
    let _ := schurMultiplierLieSuperalgebra (abelianGrading ℝ 2 2)
    let _ := abelianModel ℝ 1 1
    LieSuperalgebra.Equiv ℝ (schurMultiplierGrading ℝ (abelianGrading ℝ 2 2))
      (abelianGrading ℝ 1 1) :=
  let _ := q22Lie
  schurBasisEquivAbelian (abelianGrading ℝ 2 2) q22_u q22_v q22_s
    q22_Phi q22_Psi q22_alpha
    (fun i ↦ by
      obtain rfl := Fin.eq_zero i; rw [q22_u_0]
      simpa using superWedge_mem_grading (abelianGrading ℝ 2 2)
        (ev_mem_zero ℝ 0) (ev_mem_zero ℝ 1))
    (fun j ↦ by
      obtain rfl := Fin.eq_zero j; rw [q22_v_0]
      simpa using superWedge_mem_grading (abelianGrading ℝ 2 2)
        (ev_mem_zero ℝ 0) (od_mem_one ℝ 0))
    q22_u_ker q22_v_ker q22_hspan
    (fun i₁ i₂ ↦ by
      obtain rfl := Fin.eq_zero i₁; obtain rfl := Fin.eq_zero i₂
      change q22_Phi 0 (q22_u 0) = 1; rw [q22_u_0]
      change evenCocycleLift _ _ _ _ _ _ _ _ _ _ _ _ (superWedge _ _ _) = 1
      rw [evenCocycleLift_superWedge]; simp)
    (fun i j ↦ by
      obtain rfl := Fin.eq_zero i; obtain rfl := Fin.eq_zero j
      change q22_Phi 0 (q22_v 0) = 0; rw [q22_v_0]
      change evenCocycleLift _ _ _ _ _ _ _ _ _ _ _ _ (superWedge _ _ _) = 0
      rw [evenCocycleLift_superWedge]; simp)
    (fun j i ↦ by
      obtain rfl := Fin.eq_zero j; obtain rfl := Fin.eq_zero i
      change q22_Psi 0 (q22_u 0) = 0; rw [q22_u_0]
      change oddCocycleLift _ _ _ _ _ _ _ _ _ (superWedge _ _ _) = 0
      rw [oddCocycleLift_superWedge]; simp)
    (fun j₁ j₂ ↦ by
      obtain rfl := Fin.eq_zero j₁; obtain rfl := Fin.eq_zero j₂
      change q22_Psi 0 (q22_v 0) = 1; rw [q22_v_0]
      change oddCocycleLift _ _ _ _ _ _ _ _ _ (superWedge _ _ _) = 1
      rw [oddCocycleLift_superWedge]; simp)
    q22_hα_s

theorem q22_schurSuperDim :
    let _ := q22Lie
    schurSuperDim (abelianGrading ℝ 2 2) = (1, 1) :=
  let _ := q22Lie
  schurSuperDim_eq_of_equiv _ q22_schurEquiv

theorem q22_schurDim :
    let _ := q22Lie
    schurDim (abelianGrading ℝ 2 2) = 2 :=
  let _ := q22Lie
  schurDim_eq_of_equiv _ q22_schurEquiv

theorem q22_derivedSubmodule :
    let _ := q22Lie
    derivedSubmodule (abelianGrading ℝ 2 2) = Submodule.span ℝ {od ℝ 0, ev ℝ 1} := by
  let _ := q22Lie; dsimp only
  rw [derivedSubmodule_eq_span_of_schurBasis (abelianGrading ℝ 2 2)
    q22_u q22_v q22_s q22_u_ker q22_v_ker
    (fun l ↦ by
      rcases fin2_cases l with rfl | rfl
      · rw [q22_s_0, exteriorKappa_superWedge]; exact bracket_mem_derivedSubmodule _ _ _
      · rw [q22_s_1, exteriorKappa_superWedge]; exact bracket_mem_derivedSubmodule _ _ _)
    q22_hspan]
  congr 1; ext z
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨l, rfl⟩
    rcases fin2_cases l with rfl | rfl
    · left; exact q22_kappa_s0
    · right; exact q22_kappa_s1
  · rintro (rfl | rfl)
    · exact ⟨0, q22_kappa_s0⟩
    · exact ⟨1, q22_kappa_s1⟩

theorem q22_finrank_derived :
    let _ := q22Lie
    Module.finrank ℝ ↥(derivedSubmodule (abelianGrading ℝ 2 2)) = 2 :=
  let _ := q22Lie
  finrank_derivedSubmodule_eq_of_schurBasis (abelianGrading ℝ 2 2)
    q22_u q22_v q22_s q22_alpha q22_u_ker q22_v_ker
    (fun l ↦ by
      rcases fin2_cases l with rfl | rfl
      · rw [q22_s_0, exteriorKappa_superWedge]; exact bracket_mem_derivedSubmodule _ _ _
      · rw [q22_s_1, exteriorKappa_superWedge]; exact bracket_mem_derivedSubmodule _ _ _)
    q22_hspan q22_hα_s

theorem q22_hasNilpotencyClass :
    let _ := q22Lie
    HasNilpotencyClass (abelianGrading ℝ 2 2) 2 := by
  let _ := q22Lie; dsimp only
  refine hasNilpotencyClass_two_of_span (abelianGrading ℝ 2 2) q22_derivedSubmodule
    (fun a ha y ↦ ?_) (Set.mem_insert (od ℝ 0) _) (od_ne_zero ℝ 0)
  rcases ha with rfl | ha
  · rw [q22Lie_bracket]
    refine Prod.ext (funext fun i ↦ by rcases fin2_cases i with rfl | rfl <;> simp)
      (funext fun k ↦ by rcases fin2_cases k with rfl | rfl <;> simp)
  · rw [Set.mem_singleton_iff] at ha; subst ha
    rw [q22Lie_bracket]
    refine Prod.ext (funext fun i ↦ by rcases fin2_cases i with rfl | rfl <;> simp)
      (funext fun k ↦ by rcases fin2_cases k with rfl | rfl <;> simp)

theorem q22_isNilpotent :
    let _ := q22Lie
    IsNilpotent (abelianGrading ℝ 2 2) :=
  let _ := q22Lie
  q22_hasNilpotencyClass.isNilpotent

theorem q22_isMaximalClass :
    let _ := q22Lie
    IsMaximalClass (abelianGrading ℝ 2 2) :=
  let _ := q22Lie
  isMaximalClass_of_finrank (abelianGrading ℝ 2 2)
    (finrank_abelianGrading_zero ℝ 2 2) (finrank_abelianGrading_one ℝ 2 2) q22_finrank_derived rfl

theorem q22_sInvariant :
    let _ := q22Lie
    sInvariant (abelianGrading ℝ 2 2) = 4 := by
  let _ := q22Lie; dsimp only
  rw [sInvariant_eq_of_dim (abelianGrading ℝ 2 2)
    (finrank_abelianGrading_zero ℝ 2 2) (finrank_abelianGrading_one ℝ 2 2) q22_schurDim]
  norm_num

end Q22

/-! ### Benchmark 4: `L_4` (`(4 | 0)`, `[e₀, e₁] = e₂, [e₀, e₂] = e₃`) -/

section L4

private def l4_b00 : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  mkPiBilinear
    (fun x y k ↦
      if k = 2 then x 0 * y 1 - x 1 * y 0
      else if k = 3 then x 0 * y 2 - x 2 * y 0 else 0)
    (fun _ _ _ _ ↦ by simp only [Pi.add_apply]; split_ifs <;> ring)
    (fun _ _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring)
    (fun _ _ _ _ ↦ by simp only [Pi.add_apply]; split_ifs <;> ring)
    (fun _ _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring)

private lemma l4_b00_apply (x y : Fin 4 → ℝ) (k : Fin 4) :
    l4_b00 x y k =
      if k = 2 then x 0 * y 1 - x 1 * y 0
      else if k = 3 then x 0 * y 2 - x 2 * y 0 else 0 := by
  simp [l4_b00]

/-- The `(4 | 0)`-dimensional filiform Lie superalgebra `L_4` with `[e₀, e₁] = e₂`,
`[e₀, e₂] = e₃`. -/
@[instance_reducible]
def l4Lie : LieSuperalgebra ℝ (abelianGrading ℝ 4 0) :=
  mkTableLieSuperalgebra l4_b00 0 0
    (fun _ _ ↦ funext fun k ↦ by simp only [l4_b00_apply, Pi.neg_apply]; split_ifs <;> ring)
    (fun _ _ ↦ by simp)
    (fun _ _ _ ↦ funext fun k ↦ by
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;> simp [l4_b00_apply]
      ring)
    (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ funext fun k ↦ by simp [l4_b00_apply])
    (fun _ _ _ ↦ by simp)

@[simp]
theorem l4Lie_bracket (x y : (Fin 4 → ℝ) × (Fin 0 → ℝ)) :
    l4Lie.bracket x y =
      (fun k ↦
        if k = 2 then x.1 0 * y.1 1 - x.1 1 * y.1 0
        else if k = 3 then x.1 0 * y.1 2 - x.1 2 * y.1 0 else 0,
       0) := by
  rw [l4Lie, mkTableLieSuperalgebra_bracket, mkTableBracket_apply]
  refine Prod.ext (funext fun k ↦ ?_) (funext fun a ↦ ?_)
  · simp [l4_b00_apply]
  · exact Fin.elim0 a

private lemma l4_br_0_1 : l4Lie.bracket (ev ℝ 0) (ev ℝ 1) = (ev ℝ 2 : (Fin 4 → ℝ) × (Fin 0 →
    ℝ)) := by
  rw [l4Lie_bracket]
  refine Prod.ext (funext fun k ↦ ?_) (funext fun a ↦ Fin.elim0 a)
  rcases fin4_cases k with rfl | rfl | rfl | rfl <;> simp

private lemma l4_br_0_2 : l4Lie.bracket (ev ℝ 0) (ev ℝ 2) = (ev ℝ 3 : (Fin 4 → ℝ) × (Fin 0 →
    ℝ)) := by
  rw [l4Lie_bracket]
  refine Prod.ext (funext fun k ↦ ?_) (funext fun a ↦ Fin.elim0 a)
  rcases fin4_cases k with rfl | rfl | rfl | rfl <;> simp

private lemma l4_br_0_3 : l4Lie.bracket (ev ℝ 0) (ev ℝ 3) = (0 : (Fin 4 → ℝ) × (Fin 0 → ℝ)) := by
  rw [l4Lie_bracket]
  refine Prod.ext (funext fun k ↦ ?_) (funext fun a ↦ Fin.elim0 a)
  rcases fin4_cases k with rfl | rfl | rfl | rfl <;> simp

private lemma l4_br_1_3 : l4Lie.bracket (ev ℝ 1) (ev ℝ 3) = (0 : (Fin 4 → ℝ) × (Fin 0 → ℝ)) := by
  rw [l4Lie_bracket]
  refine Prod.ext (funext fun k ↦ ?_) (funext fun a ↦ Fin.elim0 a)
  rcases fin4_cases k with rfl | rfl | rfl | rfl <;> simp

private lemma l4_br_2_1 : l4Lie.bracket (ev ℝ 2) (ev ℝ 1) = (0 : (Fin 4 → ℝ) × (Fin 0 → ℝ)) := by
  rw [l4Lie_bracket]
  refine Prod.ext (funext fun k ↦ ?_) (funext fun a ↦ Fin.elim0 a)
  rcases fin4_cases k with rfl | rfl | rfl | rfl <;> simp

private noncomputable def l4_u :
    let _ := l4Lie
    Fin 2 → SuperExteriorSquare ℝ (abelianGrading ℝ 4 0) :=
  let _ := l4Lie
  ![superWedge (abelianGrading ℝ 4 0) (ev ℝ 0) (ev ℝ 3),
    superWedge (abelianGrading ℝ 4 0) (ev ℝ 1) (ev ℝ 2)]

private noncomputable def l4_s :
    let _ := l4Lie
    Fin 2 → SuperExteriorSquare ℝ (abelianGrading ℝ 4 0) :=
  let _ := l4Lie
  ![superWedge (abelianGrading ℝ 4 0) (ev ℝ 0) (ev ℝ 1),
    superWedge (abelianGrading ℝ 4 0) (ev ℝ 0) (ev ℝ 2)]

private lemma l4_u_0 :
    let _ := l4Lie
    l4_u 0 = superWedge (abelianGrading ℝ 4 0) (ev ℝ 0) (ev ℝ 3) :=
  let _ := l4Lie; rfl

private lemma l4_u_1 :
    let _ := l4Lie
    l4_u 1 = superWedge (abelianGrading ℝ 4 0) (ev ℝ 1) (ev ℝ 2) :=
  let _ := l4Lie; rfl

private lemma l4_s_0 :
    let _ := l4Lie
    l4_s 0 = superWedge (abelianGrading ℝ 4 0) (ev ℝ 0) (ev ℝ 1) :=
  let _ := l4Lie; rfl

private lemma l4_s_1 :
    let _ := l4Lie
    l4_s 1 = superWedge (abelianGrading ℝ 4 0) (ev ℝ 0) (ev ℝ 2) :=
  let _ := l4Lie; rfl

private lemma l4_kappa_s0 :
    let _ := l4Lie
    exteriorKappa (abelianGrading ℝ 4 0) (l4_s 0) = ev ℝ 2 := by
  let _ := l4Lie; dsimp only; rw [l4_s_0, exteriorKappa_superWedge]; exact l4_br_0_1

private lemma l4_kappa_s1 :
    let _ := l4Lie
    exteriorKappa (abelianGrading ℝ 4 0) (l4_s 1) = ev ℝ 3 := by
  let _ := l4Lie; dsimp only; rw [l4_s_1, exteriorKappa_superWedge]; exact l4_br_0_2

private def l4_alpha : Fin 2 → ((Fin 4 → ℝ) × (Fin 0 → ℝ)) →ₗ[ℝ] ℝ :=
  ![fstCoord ℝ 2, fstCoord ℝ 3]

private lemma l4_alpha_0 : l4_alpha 0 = fstCoord ℝ 2 := rfl
private lemma l4_alpha_1 : l4_alpha 1 = fstCoord ℝ 3 := rfl

private lemma l4_u_ker (i : Fin 2) :
    let _ := l4Lie
    exteriorKappa (abelianGrading ℝ 4 0) (l4_u i) = 0 := by
  let _ := l4Lie; dsimp only
  rcases fin2_cases i with rfl | rfl
  · rw [l4_u_0, exteriorKappa_superWedge]; exact l4_br_0_3
  · rw [l4_u_1, exteriorKappa_superWedge, l4Lie_bracket]
    exact Prod.ext (funext fun k ↦ by rcases fin4_cases k with rfl | rfl | rfl | rfl <;> simp)
      (funext fun a ↦ Fin.elim0 a)

private noncomputable def l4_Phi :
    let _ := l4Lie
    Fin 2 → SuperExteriorSquare ℝ (abelianGrading ℝ 4 0) →ₗ[ℝ] ℝ :=
  let _ := l4Lie
  ![evenCocycleLift l4_b00 0 0 l4Lie (fun x y ↦ by rw [l4Lie, mkTableLieSuperalgebra_bracket])
      (mkFormBilinear (fun x y ↦ x 0 * y 3 - x 3 * y 0)
        (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
        (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
        (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
        (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring))
      0 (fun _ _ ↦ by simp only [mkFormBilinear_apply]; ring)
      (fun _ ↦ by simp only [mkFormBilinear_apply]; ring) (fun _ _ ↦ by simp)
      (fun _ _ _ ↦ by simp [mkFormBilinear_apply, l4_b00_apply]; ring)
      (fun _ _ _ ↦ by simp),
    evenCocycleLift l4_b00 0 0 l4Lie (fun x y ↦ by rw [l4Lie, mkTableLieSuperalgebra_bracket])
      (mkFormBilinear (fun x y ↦ x 1 * y 2 - x 2 * y 1)
        (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
        (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
        (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
        (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring))
      0 (fun _ _ ↦ by simp only [mkFormBilinear_apply]; ring)
      (fun _ ↦ by simp only [mkFormBilinear_apply]; ring) (fun _ _ ↦ by simp)
      (fun _ _ _ ↦ by simp [mkFormBilinear_apply, l4_b00_apply]; ring)
      (fun _ _ _ ↦ by simp)]

private lemma l4_hspan (x y : (Fin 4 → ℝ) × (Fin 0 → ℝ)) :
    let _ := l4Lie
    superWedge (abelianGrading ℝ 4 0) x y ∈
      Submodule.span ℝ (Set.range l4_u ∪ Set.range (Fin.elim0 : Fin 0 → _) ∪ Set.range l4_s) := by
  let _ := l4Lie; dsimp only
  refine span_superWedge_of_ev_od (K := ℝ) (m := 4) (n := 0) _ ?_
    (fun _ b ↦ Fin.elim0 b) (fun a _ ↦ Fin.elim0 a) x y
  intro i j hij
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases j with rfl | rfl | rfl | rfl
  all_goals try omega
  · rw [← l4_s_0]; exact Submodule.subset_span (Or.inr ⟨0, rfl⟩)
  · rw [← l4_s_1]; exact Submodule.subset_span (Or.inr ⟨1, rfl⟩)
  · rw [← l4_u_0]; exact Submodule.subset_span (Or.inl (Or.inl ⟨0, rfl⟩))
  · rw [← l4_u_1]; exact Submodule.subset_span (Or.inl (Or.inl ⟨1, rfl⟩))
  · have hjac := superWedge_jacobi (abelianGrading ℝ 4 0) (ev ℝ 1)
      (ev_mem_zero ℝ 0) (ev_mem_zero ℝ 2)
    rw [l4_br_0_2, l4_br_2_1, l4_br_0_1, map_zero, superWedge_self_even _ (ev_mem_zero ℝ 2),
      smul_zero, sub_self, superWedge_skew_ee _ (ev_mem_zero ℝ 3) (ev_mem_zero ℝ 1)] at hjac
    have h0 : superWedge (abelianGrading ℝ 4 0) (ev ℝ 1) (ev ℝ 3) = 0 :=
      neg_eq_zero.mp hjac
    rw [h0]; exact zero_mem _
  · have hjac := superWedge_jacobi (abelianGrading ℝ 4 0) (ev ℝ 3)
      (ev_mem_zero ℝ 0) (ev_mem_zero ℝ 1)
    rw [l4_br_0_1, l4_br_1_3, l4_br_0_3, map_zero, map_zero, smul_zero, sub_self] at hjac
    rw [hjac]; exact zero_mem _

private lemma l4_hα_s (l₁ l₂ : Fin 2) :
    let _ := l4Lie
    l4_alpha l₁ (exteriorKappa (abelianGrading ℝ 4 0) (l4_s l₂)) =
      if l₁ = l₂ then 1 else 0 := by
  let _ := l4Lie; dsimp only
  rcases fin2_cases l₁ with rfl | rfl <;> rcases fin2_cases l₂ with rfl | rfl
  · rw [l4_alpha_0, l4_kappa_s0]; simp
  · rw [l4_alpha_0, l4_kappa_s1]; simp
  · rw [l4_alpha_1, l4_kappa_s0]; simp
  · rw [l4_alpha_1, l4_kappa_s1]; simp

/-- Schur multiplier isomorphism `M(L_4) ≃ A(2 | 0)`. -/
noncomputable def l4_schurEquiv :
    let _ := l4Lie
    let _ := decompositionSchurMultiplier (abelianGrading ℝ 4 0)
    let _ := schurMultiplierLieSuperalgebra (abelianGrading ℝ 4 0)
    let _ := abelianModel ℝ 2 0
    LieSuperalgebra.Equiv ℝ (schurMultiplierGrading ℝ (abelianGrading ℝ 4 0))
      (abelianGrading ℝ 2 0) :=
  let _ := l4Lie
  schurBasisEquivAbelian (abelianGrading ℝ 4 0) l4_u Fin.elim0 l4_s
    l4_Phi Fin.elim0 l4_alpha
    (fun i ↦ by
      rcases fin2_cases i with rfl | rfl
      · rw [l4_u_0]; simpa using superWedge_mem_grading (abelianGrading ℝ 4 0)
          (ev_mem_zero ℝ 0) (ev_mem_zero ℝ 3)
      · rw [l4_u_1]; simpa using superWedge_mem_grading (abelianGrading ℝ 4 0)
          (ev_mem_zero ℝ 1) (ev_mem_zero ℝ 2))
    (fun j ↦ Fin.elim0 j) l4_u_ker (fun j ↦ Fin.elim0 j) l4_hspan
    (fun i₁ i₂ ↦ by
      rcases fin2_cases i₁ with rfl | rfl <;> rcases fin2_cases i₂ with rfl | rfl
      · change l4_Phi 0 (l4_u 0) = 1; rw [l4_u_0]
        change evenCocycleLift _ _ _ _ _ _ _ _ _ _ _ _ (superWedge _ _ _) = 1
        rw [evenCocycleLift_superWedge]; simp
      · change l4_Phi 0 (l4_u 1) = 0; rw [l4_u_1]
        change evenCocycleLift _ _ _ _ _ _ _ _ _ _ _ _ (superWedge _ _ _) = 0
        rw [evenCocycleLift_superWedge]; simp
      · change l4_Phi 1 (l4_u 0) = 0; rw [l4_u_0]
        change evenCocycleLift _ _ _ _ _ _ _ _ _ _ _ _ (superWedge _ _ _) = 0
        rw [evenCocycleLift_superWedge]; simp
      · change l4_Phi 1 (l4_u 1) = 1; rw [l4_u_1]
        change evenCocycleLift _ _ _ _ _ _ _ _ _ _ _ _ (superWedge _ _ _) = 1
        rw [evenCocycleLift_superWedge]; simp)
    (fun _ j ↦ Fin.elim0 j) (fun j ↦ Fin.elim0 j) (fun j ↦ Fin.elim0 j) l4_hα_s

theorem l4_schurSuperDim :
    let _ := l4Lie
    schurSuperDim (abelianGrading ℝ 4 0) = (2, 0) :=
  let _ := l4Lie
  schurSuperDim_eq_of_equiv _ l4_schurEquiv

theorem l4_schurDim :
    let _ := l4Lie
    schurDim (abelianGrading ℝ 4 0) = 2 :=
  let _ := l4Lie
  schurDim_eq_of_equiv _ l4_schurEquiv

theorem l4_derivedSubmodule :
    let _ := l4Lie
    derivedSubmodule (abelianGrading ℝ 4 0) = Submodule.span ℝ {ev ℝ 2, ev ℝ 3} := by
  let _ := l4Lie; dsimp only
  rw [derivedSubmodule_eq_span_of_schurBasis (abelianGrading ℝ 4 0)
    l4_u Fin.elim0 l4_s l4_u_ker (fun j ↦ Fin.elim0 j)
    (fun l ↦ by
      rcases fin2_cases l with rfl | rfl
      · rw [l4_s_0, exteriorKappa_superWedge]; exact bracket_mem_derivedSubmodule _ _ _
      · rw [l4_s_1, exteriorKappa_superWedge]; exact bracket_mem_derivedSubmodule _ _ _)
    l4_hspan]
  congr 1; ext z
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨l, rfl⟩
    rcases fin2_cases l with rfl | rfl
    · left; exact l4_kappa_s0
    · right; exact l4_kappa_s1
  · rintro (rfl | rfl)
    · exact ⟨0, l4_kappa_s0⟩
    · exact ⟨1, l4_kappa_s1⟩

theorem l4_finrank_derived :
    let _ := l4Lie
    Module.finrank ℝ ↥(derivedSubmodule (abelianGrading ℝ 4 0)) = 2 :=
  let _ := l4Lie
  finrank_derivedSubmodule_eq_of_schurBasis (abelianGrading ℝ 4 0)
    l4_u Fin.elim0 l4_s l4_alpha l4_u_ker (fun j ↦ Fin.elim0 j)
    (fun l ↦ by
      rcases fin2_cases l with rfl | rfl
      · rw [l4_s_0, exteriorKappa_superWedge]; exact bracket_mem_derivedSubmodule _ _ _
      · rw [l4_s_1, exteriorKappa_superWedge]; exact bracket_mem_derivedSubmodule _ _ _)
    l4_hspan l4_hα_s

theorem l4_hasNilpotencyClass :
    let _ := l4Lie
    HasNilpotencyClass (abelianGrading ℝ 4 0) 3 := by
  let _ := l4Lie; dsimp only
  refine hasNilpotencyClass_three_of_span (abelianGrading ℝ 4 0) l4_derivedSubmodule
    (fun a ha y ↦ ?_) (fun b hb ↦ ?_) (fun b hb y ↦ ?_)
    (Set.mem_singleton (ev ℝ 3)) (ev_ne_zero ℝ 3)
  · refine bracket_mem_submodule_of_ev_od (fun i ↦ ?_) (fun b ↦ Fin.elim0 b) y
    rcases ha with rfl | ha
    · rcases fin4_cases i with rfl | rfl | rfl | rfl
      · rw [bracket_skew (ev_mem_zero ℝ 2) (ev_mem_zero ℝ 0), koszulSign_zero_left, one_smul,
          l4_br_0_2]
        exact neg_mem (Submodule.subset_span (Set.mem_singleton _))
      · rw [l4_br_2_1]; exact zero_mem _
      · have h0 : l4Lie.bracket (ev ℝ 2) (ev ℝ 2) = (0 : (Fin 4 → ℝ) × (Fin 0 → ℝ)) := by
          rw [l4Lie_bracket]
          refine Prod.ext (funext fun k ↦ ?_) (funext fun a ↦ Fin.elim0 a)
          rcases fin4_cases k with rfl | rfl | rfl | rfl <;> simp
        rw [h0]; exact zero_mem _
      · have h0 : l4Lie.bracket (ev ℝ 2) (ev ℝ 3) = (0 : (Fin 4 → ℝ) × (Fin 0 → ℝ)) := by
          rw [l4Lie_bracket]
          refine Prod.ext (funext fun k ↦ ?_) (funext fun a ↦ Fin.elim0 a)
          rcases fin4_cases k with rfl | rfl | rfl | rfl <;> simp
        rw [h0]; exact zero_mem _
    · rw [Set.mem_singleton_iff] at ha; subst ha
      have h0 : l4Lie.bracket (ev ℝ 3) (ev ℝ i) = (0 : (Fin 4 → ℝ) × (Fin 0 → ℝ)) := by
        rw [l4Lie_bracket]
        refine Prod.ext (funext fun k ↦ ?_) (funext fun a ↦ Fin.elim0 a)
        rcases fin4_cases k with rfl | rfl | rfl | rfl <;> simp
      rw [h0]; exact zero_mem _
  · rw [Set.mem_singleton_iff] at hb; subst hb
    rw [← l4_br_0_2, bracket_skew (ev_mem_zero ℝ 0) (ev_mem_zero ℝ 2),
      koszulSign_zero_left, one_smul]
    refine neg_mem (bracket_mem_bracketSubmodule _ ?_ trivial)
    rw [← l4_br_0_1]; exact bracket_mem_derivedSubmodule _ _ _
  · rw [Set.mem_singleton_iff] at hb; subst hb
    rw [l4Lie_bracket]
    refine Prod.ext (funext fun k ↦ ?_) (funext fun a ↦ Fin.elim0 a)
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;> simp

theorem l4_isNilpotent :
    let _ := l4Lie
    IsNilpotent (abelianGrading ℝ 4 0) :=
  let _ := l4Lie
  l4_hasNilpotencyClass.isNilpotent

theorem l4_isMaximalClass :
    let _ := l4Lie
    IsMaximalClass (abelianGrading ℝ 4 0) :=
  let _ := l4Lie
  isMaximalClass_of_finrank (abelianGrading ℝ 4 0)
    (finrank_abelianGrading_zero ℝ 4 0) (finrank_abelianGrading_one ℝ 4 0) l4_finrank_derived rfl

theorem l4_isStrictMaximalClass :
    let _ := l4Lie
    IsStrictMaximalClass (abelianGrading ℝ 4 0) :=
  let _ := l4Lie
  isStrictMaximalClass_of_class (abelianGrading ℝ 4 0)
    (finrank_abelianGrading_zero ℝ 4 0) (finrank_abelianGrading_one ℝ 4 0) l4_hasNilpotencyClass rfl

theorem l4_sInvariant :
    let _ := l4Lie
    sInvariant (abelianGrading ℝ 4 0) = 2 := by
  let _ := l4Lie; dsimp only
  rw [sInvariant_eq_of_dim (abelianGrading ℝ 4 0)
    (finrank_abelianGrading_zero ℝ 4 0) (finrank_abelianGrading_one ℝ 4 0) l4_schurDim]
  norm_num

end L4

end Papers.arxiv_2309_05415
