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
# Table 4 and Table 5 Lie Superalgebras (`E^{22}` and `3A_{1,1} + 2A`)

This module constructs the `(1 | 4)`-dimensional Lie superalgebra `E^{22}` (`main.tex:248`) and
the `(3 | 2)`-dimensional Lie superalgebra `3A_{1,1} + 2A` (`main.tex:262`), and computes their
derived submodules, nilpotency classes, exact Schur multiplier equivalences `M(L) ≃ A(p | q)`,
`schurSuperDim`, `schurDim`, and `sInvariant`:
- `E^{22}`: `M ≃ A(2 | 1)`, `dim M = 3`, `s = 8`, nilpotency class `4`.
- `3A_{1,1} + 2A`: `M ≃ A(0 | 2)`, `dim M = 2`, `s = 7`, nilpotency class `2`.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source correspondence
- `main.tex` (`arXiv:2309.05415v2`): Table 4 (`L240-251`),
  Table 5 (`L253-264`), Theorem `t` / Table 7 (`L290-313`), and Table 8 (`L336-366`).

## Formalization notes
- `main.tex:248,307,351`: Tables 4, 7, and 8 claim `M(E^{22}) ≃ A(5 | 1)` (`dim = 6`, `s = 5`),
  whereas Jacobi gives `α ∧ δ = β ∧ δ = γ ∧ γ = γ ∧ δ = δ ∧ δ = α ∧ β = β ∧ γ = 0` and
  `α ∧ γ = -(β ∧ β)`, leaving only `(α ∧ α, β ∧ β | a ∧ δ)` so `M(E^{22}) ≃ A(2 | 1)`
  (`dim = 3`, `s = 8`).
- `main.tex:262,309,353,383`: Tables 5, 7, 8 and Proposition `p1` claim `M(3A_{1,1} + 2A) ≃
  A(1 | 2)` (`dim = 3`, `s = 6`), whereas `a ∧ β = -2(c ∧ α)` and `b ∧ α = -2(c ∧ β)` and all
  even generators lie in `span {α ∧ α, β ∧ β, α ∧ β}` on which `κ` is injective, so
  `M(3A_{1,1} + 2A) ≃ A(0 | 2)` (`dim = 2`, `s = 7`).
-/

public section

namespace Papers.arxiv_2309_05415

open Superalgebra LieSuperalgebra

/-! ### Table 4: `E^{22}` (`(1 | 4)`, `[a, α] = β`, `[a, β] = γ`, `[a, γ] = δ`) -/

section E22

private def e22_b01 : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  mkPiBilinear (fun x u k ↦
      if k = 1 then x 0 * u 0
      else if k = 2 then x 0 * u 1
      else if k = 3 then x 0 * u 2
      else 0)
    (fun _ _ _ _ ↦ by simp only [Pi.add_apply]; split_ifs <;> ring)
    (fun _ _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring)
    (fun _ _ _ _ ↦ by simp only [Pi.add_apply]; split_ifs <;> ring)
    (fun _ _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring)

private lemma e22_b01_apply (x : Fin 1 → ℝ) (u : Fin 4 → ℝ) (k : Fin 4) :
    e22_b01 x u k =
      if k = 1 then x 0 * u 0
      else if k = 2 then x 0 * u 1
      else if k = 3 then x 0 * u 2
      else 0 := by
  simp [e22_b01]

/-- Table 4 (`L248`): `E^{22}` of superdimension `(1 | 4)` with `[a, α] = β`, `[a, β] = γ`,
`[a, γ] = δ`. -/
@[instance_reducible]
def e22Lie : LieSuperalgebra ℝ (abelianGrading ℝ 1 4) :=
  mkZeroEvenLieSuperalgebra e22_b01 0
    (fun _ _ ↦ by simp)
    (fun x y u ↦ funext fun k ↦ by
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp [e22_b01_apply] <;> ring)
    (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp)

@[simp]
theorem e22Lie_bracket (x y : (Fin 1 → ℝ) × (Fin 4 → ℝ)) :
    e22Lie.bracket x y =
      (0, fun k ↦
        if k = 1 then x.1 0 * y.2 0 - y.1 0 * x.2 0
        else if k = 2 then x.1 0 * y.2 1 - y.1 0 * x.2 1
        else if k = 3 then x.1 0 * y.2 2 - y.1 0 * x.2 2
        else 0) := by
  rw [e22Lie, mkZeroEvenLieSuperalgebra_bracket, mkTableBracket_apply]
  refine Prod.ext (funext fun _ ↦ by simp) (funext fun k ↦ ?_)
  rcases fin4_cases k with rfl | rfl | rfl | rfl <;> simp [e22_b01_apply]

private lemma e22_br_a_alpha :
    e22Lie.bracket (ev ℝ 0) (od ℝ 0) = (od ℝ 1 : (Fin 1 → ℝ) × (Fin 4 → ℝ)) := by
  rw [e22Lie_bracket]
  exact Prod.ext (by simp)
    (funext fun k ↦ by rcases fin4_cases k with rfl | rfl | rfl | rfl <;> simp)

private lemma e22_br_a_beta :
    e22Lie.bracket (ev ℝ 0) (od ℝ 1) = (od ℝ 2 : (Fin 1 → ℝ) × (Fin 4 → ℝ)) := by
  rw [e22Lie_bracket]
  exact Prod.ext (by simp)
    (funext fun k ↦ by rcases fin4_cases k with rfl | rfl | rfl | rfl <;> simp)

private lemma e22_br_a_gamma :
    e22Lie.bracket (ev ℝ 0) (od ℝ 2) = (od ℝ 3 : (Fin 1 → ℝ) × (Fin 4 → ℝ)) := by
  rw [e22Lie_bracket]
  exact Prod.ext (by simp)
    (funext fun k ↦ by rcases fin4_cases k with rfl | rfl | rfl | rfl <;> simp)

private lemma e22_br_a_delta :
    e22Lie.bracket (ev ℝ 0) (od ℝ 3) = (0 : (Fin 1 → ℝ) × (Fin 4 → ℝ)) := by
  rw [e22Lie_bracket]
  exact Prod.ext rfl (funext fun k ↦ by rcases fin4_cases k with rfl | rfl | rfl | rfl <;> simp)

private lemma e22_br_oo (p q : Fin 4) :
    e22Lie.bracket (od ℝ p) (od ℝ q) = 0 := by
  rw [e22Lie_bracket]
  exact Prod.ext rfl (funext fun k ↦ by rcases fin4_cases k with rfl | rfl | rfl | rfl <;> simp)

private noncomputable def e22_u :
    let _ := e22Lie
    Fin 2 → SuperExteriorSquare ℝ (abelianGrading ℝ 1 4) :=
  let _ := e22Lie
  ![superWedge (abelianGrading ℝ 1 4) (od ℝ 0) (od ℝ 0),
    superWedge (abelianGrading ℝ 1 4) (od ℝ 1) (od ℝ 1)]

private noncomputable def e22_v :
    let _ := e22Lie
    Fin 1 → SuperExteriorSquare ℝ (abelianGrading ℝ 1 4) :=
  let _ := e22Lie
  ![superWedge (abelianGrading ℝ 1 4) (ev ℝ 0) (od ℝ 3)]

private noncomputable def e22_s :
    let _ := e22Lie
    Fin 3 → SuperExteriorSquare ℝ (abelianGrading ℝ 1 4) :=
  let _ := e22Lie
  ![superWedge (abelianGrading ℝ 1 4) (ev ℝ 0) (od ℝ 0),
    superWedge (abelianGrading ℝ 1 4) (ev ℝ 0) (od ℝ 1),
    superWedge (abelianGrading ℝ 1 4) (ev ℝ 0) (od ℝ 2)]

private lemma e22_u_0 :
    let _ := e22Lie
    e22_u 0 = superWedge (abelianGrading ℝ 1 4) (od ℝ 0) (od ℝ 0) :=
  let _ := e22Lie; rfl

private lemma e22_u_1 :
    let _ := e22Lie
    e22_u 1 = superWedge (abelianGrading ℝ 1 4) (od ℝ 1) (od ℝ 1) :=
  let _ := e22Lie; rfl

private lemma e22_v_0 :
    let _ := e22Lie
    e22_v 0 = superWedge (abelianGrading ℝ 1 4) (ev ℝ 0) (od ℝ 3) :=
  let _ := e22Lie; rfl

private lemma e22_s_0 :
    let _ := e22Lie
    e22_s 0 = superWedge (abelianGrading ℝ 1 4) (ev ℝ 0) (od ℝ 0) :=
  let _ := e22Lie; rfl

private lemma e22_s_1 :
    let _ := e22Lie
    e22_s 1 = superWedge (abelianGrading ℝ 1 4) (ev ℝ 0) (od ℝ 1) :=
  let _ := e22Lie; rfl

private lemma e22_s_2 :
    let _ := e22Lie
    e22_s 2 = superWedge (abelianGrading ℝ 1 4) (ev ℝ 0) (od ℝ 2) :=
  let _ := e22Lie; rfl

private lemma e22_kappa_s0 :
    let _ := e22Lie
    exteriorKappa (abelianGrading ℝ 1 4) (e22_s 0) = od ℝ 1 := by
  let _ := e22Lie; dsimp only; rw [e22_s_0, exteriorKappa_superWedge]; exact e22_br_a_alpha

private lemma e22_kappa_s1 :
    let _ := e22Lie
    exteriorKappa (abelianGrading ℝ 1 4) (e22_s 1) = od ℝ 2 := by
  let _ := e22Lie; dsimp only; rw [e22_s_1, exteriorKappa_superWedge]; exact e22_br_a_beta

private lemma e22_kappa_s2 :
    let _ := e22Lie
    exteriorKappa (abelianGrading ℝ 1 4) (e22_s 2) = od ℝ 3 := by
  let _ := e22Lie; dsimp only; rw [e22_s_2, exteriorKappa_superWedge]; exact e22_br_a_gamma

private def e22_alpha : Fin 3 → (Fin 1 → ℝ) × (Fin 4 → ℝ) →ₗ[ℝ] ℝ :=
  ![sndCoord ℝ 1, sndCoord ℝ 2, sndCoord ℝ 3]

private lemma e22_alpha_0 : e22_alpha 0 = sndCoord ℝ 1 := by rfl
private lemma e22_alpha_1 : e22_alpha 1 = sndCoord ℝ 2 := by rfl
private lemma e22_alpha_2 : e22_alpha 2 = sndCoord ℝ 3 := by rfl

private lemma e22_u_ker (i : Fin 2) :
    let _ := e22Lie
    exteriorKappa (abelianGrading ℝ 1 4) (e22_u i) = 0 := by
  let _ := e22Lie; dsimp only
  rcases fin2_cases i with rfl | rfl
  · rw [e22_u_0, exteriorKappa_superWedge]; exact e22_br_oo 0 0
  · rw [e22_u_1, exteriorKappa_superWedge]; exact e22_br_oo 1 1

private lemma e22_v_ker (j : Fin 1) :
    let _ := e22Lie
    exteriorKappa (abelianGrading ℝ 1 4) (e22_v j) = 0 := by
  let _ := e22Lie; dsimp only
  obtain rfl := Fin.eq_zero j; rw [e22_v_0, exteriorKappa_superWedge]; exact e22_br_a_delta

private noncomputable def e22_Phi :
    let _ := e22Lie
    Fin 2 → SuperExteriorSquare ℝ (abelianGrading ℝ 1 4) →ₗ[ℝ] ℝ :=
  let _ := e22Lie
  ![evenCocycleLift 0 e22_b01 0 e22Lie
      (fun x y ↦ by rw [e22Lie, mkZeroEvenLieSuperalgebra_bracket]) 0
      (mkFormBilinear (fun u v ↦ u 0 * v 0)
        (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
        (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
        (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
        (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring))
      (fun _ _ ↦ by simp) (fun _ ↦ by simp) (fun _ _ ↦ by simp only [mkFormBilinear_apply]; ring)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp [mkFormBilinear_apply, e22_b01_apply]),
    evenCocycleLift 0 e22_b01 0 e22Lie
      (fun x y ↦ by rw [e22Lie, mkZeroEvenLieSuperalgebra_bracket]) 0
      (mkFormBilinear (fun u v ↦ u 1 * v 1 - u 0 * v 2 - u 2 * v 0)
        (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
        (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
        (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
        (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring))
      (fun _ _ ↦ by simp) (fun _ ↦ by simp) (fun _ _ ↦ by simp only [mkFormBilinear_apply]; ring)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp [mkFormBilinear_apply, e22_b01_apply]; ring)]

private noncomputable def e22_Psi :
    let _ := e22Lie
    Fin 1 → SuperExteriorSquare ℝ (abelianGrading ℝ 1 4) →ₗ[ℝ] ℝ :=
  let _ := e22Lie
  ![oddCocycleLift 0 e22_b01 0 e22Lie
    (fun x y ↦ by rw [e22Lie, mkZeroEvenLieSuperalgebra_bracket]) (fun _ _ ↦ by simp)
    (mkFormBilinear (fun x w ↦ x 0 * w 3)
      (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
      (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
      (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
      (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring))
    (fun _ _ _ ↦ by simp [mkFormBilinear_apply, e22_b01_apply]; ring) (fun _ _ _ ↦ by simp)]

private lemma e22_hspan (x y : (Fin 1 → ℝ) × (Fin 4 → ℝ)) :
    let _ := e22Lie
    superWedge (abelianGrading ℝ 1 4) x y ∈
      Submodule.span ℝ (Set.range e22_u ∪ Set.range e22_v ∪ Set.range e22_s) := by
  let _ := e22Lie; dsimp only
  have h01 : superWedge (abelianGrading ℝ 1 4) (od ℝ 0) (od ℝ 1) = 0 := by
    have hjac := superWedge_jacobi (abelianGrading ℝ 1 4) (od ℝ 0)
      (ev_mem_zero ℝ 0) (od_mem_one ℝ 0)
    rw [e22_br_a_alpha, e22_br_oo 0 0, map_zero, koszulSign_zero_left,
      one_smul, zero_sub, superWedge_skew_oo _ (od_mem_one ℝ 1) (od_mem_one ℝ 0)] at hjac
    exact superWedge_eq_zero_of_eq_neg _ hjac
  have h12 : superWedge (abelianGrading ℝ 1 4) (od ℝ 1) (od ℝ 2) = 0 := by
    have hjac := superWedge_jacobi (abelianGrading ℝ 1 4) (od ℝ 1)
      (ev_mem_zero ℝ 0) (od_mem_one ℝ 1)
    rw [e22_br_a_beta, e22_br_oo 1 1, map_zero, koszulSign_zero_left,
      one_smul, zero_sub, superWedge_skew_oo _ (od_mem_one ℝ 2) (od_mem_one ℝ 1)] at hjac
    exact superWedge_eq_zero_of_eq_neg _ hjac
  have h03 : superWedge (abelianGrading ℝ 1 4) (od ℝ 0) (od ℝ 3) = 0 := by
    have hjac := superWedge_jacobi (abelianGrading ℝ 1 4) (od ℝ 0)
      (ev_mem_zero ℝ 0) (od_mem_one ℝ 2)
    rw [e22_br_a_gamma, e22_br_oo 2 0, e22_br_a_alpha, map_zero, koszulSign_zero_left,
      one_smul, zero_sub, superWedge_skew_oo _ (od_mem_one ℝ 2) (od_mem_one ℝ 1),
      h12, neg_zero] at hjac
    rw [superWedge_skew_oo _ (od_mem_one ℝ 0) (od_mem_one ℝ 3), hjac]
  have h13 : superWedge (abelianGrading ℝ 1 4) (od ℝ 1) (od ℝ 3) = 0 := by
    have hjac := superWedge_jacobi (abelianGrading ℝ 1 4) (od ℝ 3)
      (ev_mem_zero ℝ 0) (od_mem_one ℝ 0)
    rw [e22_br_a_alpha, e22_br_oo 0 3, e22_br_a_delta] at hjac
    simp only [map_zero, smul_zero, sub_self] at hjac
    exact hjac
  have h22 : superWedge (abelianGrading ℝ 1 4) (od ℝ 2) (od ℝ 2) = 0 := by
    have hjac := superWedge_jacobi (abelianGrading ℝ 1 4) (od ℝ 2)
      (ev_mem_zero ℝ 0) (od_mem_one ℝ 1)
    rw [e22_br_a_beta, e22_br_oo 1 2, e22_br_a_gamma, map_zero, koszulSign_zero_left,
      one_smul, zero_sub, h13, neg_zero] at hjac
    exact hjac
  have h23 : superWedge (abelianGrading ℝ 1 4) (od ℝ 2) (od ℝ 3) = 0 := by
    have hjac := superWedge_jacobi (abelianGrading ℝ 1 4) (od ℝ 2)
      (ev_mem_zero ℝ 0) (od_mem_one ℝ 2)
    rw [e22_br_a_gamma, e22_br_oo 2 2, map_zero, koszulSign_zero_left,
      one_smul, zero_sub, superWedge_skew_oo _ (od_mem_one ℝ 3) (od_mem_one ℝ 2)] at hjac
    exact superWedge_eq_zero_of_eq_neg _ hjac
  have h33 : superWedge (abelianGrading ℝ 1 4) (od ℝ 3) (od ℝ 3) = 0 := by
    have hjac := superWedge_jacobi (abelianGrading ℝ 1 4) (od ℝ 3)
      (ev_mem_zero ℝ 0) (od_mem_one ℝ 2)
    rw [e22_br_a_gamma, e22_br_oo 2 3, e22_br_a_delta] at hjac
    simp only [map_zero, smul_zero, sub_self] at hjac
    exact hjac
  refine span_superWedge_of_ev_od (K := ℝ) (m := 1) (n := 4) _ ?_ ?_ ?_ x y
  · intro i j hij; omega
  · intro i b
    obtain rfl := Fin.eq_zero i
    rcases fin4_cases b with rfl | rfl | rfl | rfl
    · rw [← e22_s_0]; exact Submodule.subset_span (Or.inr ⟨0, rfl⟩)
    · rw [← e22_s_1]; exact Submodule.subset_span (Or.inr ⟨1, rfl⟩)
    · rw [← e22_s_2]; exact Submodule.subset_span (Or.inr ⟨2, rfl⟩)
    · rw [← e22_v_0]; exact Submodule.subset_span (Or.inl (Or.inr ⟨0, rfl⟩))
  · intro a b hab
    rcases fin4_cases a with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases b with rfl | rfl | rfl | rfl
    all_goals try omega
    · rw [← e22_u_0]; exact Submodule.subset_span (Or.inl (Or.inl ⟨0, rfl⟩))
    · rw [h01]; exact zero_mem _
    · have h02 : superWedge (abelianGrading ℝ 1 4) (od ℝ 0) (od ℝ 2) = -e22_u 1 := by
        have hjac := superWedge_jacobi (abelianGrading ℝ 1 4) (od ℝ 1)
          (ev_mem_zero ℝ 0) (od_mem_one ℝ 0)
        rw [e22_br_a_alpha, e22_br_oo 0 1, e22_br_a_beta, map_zero, koszulSign_zero_left,
          one_smul, zero_sub, ← e22_u_1] at hjac
        exact (neg_eq_iff_eq_neg.mpr hjac).symm
      rw [h02]; exact neg_mem (Submodule.subset_span (Or.inl (Or.inl ⟨1, rfl⟩)))
    · rw [h03]; exact zero_mem _
    · rw [← e22_u_1]; exact Submodule.subset_span (Or.inl (Or.inl ⟨1, rfl⟩))
    · rw [h12]; exact zero_mem _
    · rw [h13]; exact zero_mem _
    · rw [h22]; exact zero_mem _
    · rw [h23]; exact zero_mem _
    · rw [h33]; exact zero_mem _

private lemma e22_hα_s (l₁ l₂ : Fin 3) :
    let _ := e22Lie
    e22_alpha l₁ (exteriorKappa (abelianGrading ℝ 1 4) (e22_s l₂)) =
      if l₁ = l₂ then 1 else 0 := by
  let _ := e22Lie; dsimp only
  rcases fin3_cases l₁ with rfl | rfl | rfl <;> rcases fin3_cases l₂ with rfl | rfl | rfl
  · rw [e22_alpha_0, e22_kappa_s0]; simp
  · rw [e22_alpha_0, e22_kappa_s1]; simp
  · rw [e22_alpha_0, e22_kappa_s2]; simp
  · rw [e22_alpha_1, e22_kappa_s0]; simp
  · rw [e22_alpha_1, e22_kappa_s1]; simp
  · rw [e22_alpha_1, e22_kappa_s2]; simp
  · rw [e22_alpha_2, e22_kappa_s0]; simp
  · rw [e22_alpha_2, e22_kappa_s1]; simp
  · rw [e22_alpha_2, e22_kappa_s2]; simp

/-- Schur multiplier isomorphism `M(E^{22}) ≃ A(2 | 1)`. -/
noncomputable def e22_schurEquiv :
    let _ := e22Lie
    let _ := decompositionSchurMultiplier (abelianGrading ℝ 1 4)
    let _ := schurMultiplierLieSuperalgebra (abelianGrading ℝ 1 4)
    let _ := abelianModel ℝ 2 1
    LieSuperalgebra.Equiv ℝ (schurMultiplierGrading ℝ (abelianGrading ℝ 1 4))
      (abelianGrading ℝ 2 1) :=
  let _ := e22Lie
  schurBasisEquivAbelian (abelianGrading ℝ 1 4) e22_u e22_v e22_s
    e22_Phi e22_Psi e22_alpha
    (fun i ↦ by
      rw [show (0 : ZMod 2) = 1 + 1 by decide]
      rcases fin2_cases i with rfl | rfl
      · rw [e22_u_0]
        exact superWedge_mem_grading (abelianGrading ℝ 1 4) (od_mem_one ℝ 0) (od_mem_one ℝ 0)
      · rw [e22_u_1]
        exact superWedge_mem_grading (abelianGrading ℝ 1 4) (od_mem_one ℝ 1) (od_mem_one ℝ 1))
    (fun j ↦ by
      obtain rfl := Fin.eq_zero j; rw [e22_v_0]
      rw [show (1 : ZMod 2) = 0 + 1 by decide]
      exact superWedge_mem_grading (abelianGrading ℝ 1 4) (ev_mem_zero ℝ 0) (od_mem_one ℝ 3))
    e22_u_ker e22_v_ker e22_hspan
    (fun i₁ i₂ ↦ by
      rcases fin2_cases i₁ with rfl | rfl <;> rcases fin2_cases i₂ with rfl | rfl
      · change e22_Phi 0 (e22_u 0) = 1; rw [e22_u_0]
        change evenCocycleLift _ _ _ _ _ _ _ _ _ _ _ _ (superWedge _ _ _) = 1
        rw [evenCocycleLift_superWedge]; simp
      · change e22_Phi 0 (e22_u 1) = 0; rw [e22_u_1]
        change evenCocycleLift _ _ _ _ _ _ _ _ _ _ _ _ (superWedge _ _ _) = 0
        rw [evenCocycleLift_superWedge]; simp
      · change e22_Phi 1 (e22_u 0) = 0; rw [e22_u_0]
        change evenCocycleLift _ _ _ _ _ _ _ _ _ _ _ _ (superWedge _ _ _) = 0
        rw [evenCocycleLift_superWedge]; simp
      · change e22_Phi 1 (e22_u 1) = 1; rw [e22_u_1]
        change evenCocycleLift _ _ _ _ _ _ _ _ _ _ _ _ (superWedge _ _ _) = 1
        rw [evenCocycleLift_superWedge]; simp)
    (fun i j ↦ by
      obtain rfl := Fin.eq_zero j
      rcases fin2_cases i with rfl | rfl
      · change e22_Phi 0 (e22_v 0) = 0; rw [e22_v_0]
        change evenCocycleLift _ _ _ _ _ _ _ _ _ _ _ _ (superWedge _ _ _) = 0
        rw [evenCocycleLift_superWedge]; simp
      · change e22_Phi 1 (e22_v 0) = 0; rw [e22_v_0]
        change evenCocycleLift _ _ _ _ _ _ _ _ _ _ _ _ (superWedge _ _ _) = 0
        rw [evenCocycleLift_superWedge]; simp)
    (fun j i ↦ by
      obtain rfl := Fin.eq_zero j
      rcases fin2_cases i with rfl | rfl
      · change e22_Psi 0 (e22_u 0) = 0; rw [e22_u_0]
        change oddCocycleLift _ _ _ _ _ _ _ _ _ (superWedge _ _ _) = 0
        rw [oddCocycleLift_superWedge]; simp
      · change e22_Psi 0 (e22_u 1) = 0; rw [e22_u_1]
        change oddCocycleLift _ _ _ _ _ _ _ _ _ (superWedge _ _ _) = 0
        rw [oddCocycleLift_superWedge]; simp)
    (fun j₁ j₂ ↦ by
      obtain rfl := Fin.eq_zero j₁; obtain rfl := Fin.eq_zero j₂
      change e22_Psi 0 (e22_v 0) = 1; rw [e22_v_0]
      change oddCocycleLift _ _ _ _ _ _ _ _ _ (superWedge _ _ _) = 1
      rw [oddCocycleLift_superWedge]; simp)
    e22_hα_s

theorem e22_schurSuperDim :
    let _ := e22Lie
    schurSuperDim (abelianGrading ℝ 1 4) = (2, 1) :=
  let _ := e22Lie; schurSuperDim_eq_of_equiv _ e22_schurEquiv

theorem e22_schurDim :
    let _ := e22Lie
    schurDim (abelianGrading ℝ 1 4) = 3 :=
  let _ := e22Lie; schurDim_eq_of_equiv _ e22_schurEquiv

theorem e22_derivedSubmodule :
    let _ := e22Lie
    derivedSubmodule (abelianGrading ℝ 1 4) = Submodule.span ℝ {od ℝ 1, od ℝ 2, od ℝ 3} := by
  let _ := e22Lie; dsimp only
  rw [derivedSubmodule_eq_span_of_schurBasis (abelianGrading ℝ 1 4)
    e22_u e22_v e22_s e22_u_ker e22_v_ker
    (fun l ↦ by
      rcases fin3_cases l with rfl | rfl | rfl
      · rw [e22_s_0, exteriorKappa_superWedge]; exact bracket_mem_derivedSubmodule _ _ _
      · rw [e22_s_1, exteriorKappa_superWedge]; exact bracket_mem_derivedSubmodule _ _ _
      · rw [e22_s_2, exteriorKappa_superWedge]; exact bracket_mem_derivedSubmodule _ _ _)
    e22_hspan]
  congr 1; ext z
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨l, rfl⟩
    rcases fin3_cases l with rfl | rfl | rfl
    · left; exact e22_kappa_s0
    · right; left; exact e22_kappa_s1
    · right; right; exact e22_kappa_s2
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, e22_kappa_s0⟩
    · exact ⟨1, e22_kappa_s1⟩
    · exact ⟨2, e22_kappa_s2⟩

theorem e22_finrank_derived :
    let _ := e22Lie
    Module.finrank ℝ ↥(derivedSubmodule (abelianGrading ℝ 1 4)) = 3 :=
  let _ := e22Lie
  finrank_derivedSubmodule_eq_of_schurBasis (abelianGrading ℝ 1 4)
    e22_u e22_v e22_s e22_alpha e22_u_ker e22_v_ker
    (fun l ↦ by
      rcases fin3_cases l with rfl | rfl | rfl
      · rw [e22_s_0, exteriorKappa_superWedge]; exact bracket_mem_derivedSubmodule _ _ _
      · rw [e22_s_1, exteriorKappa_superWedge]; exact bracket_mem_derivedSubmodule _ _ _
      · rw [e22_s_2, exteriorKappa_superWedge]; exact bracket_mem_derivedSubmodule _ _ _)
    e22_hspan e22_hα_s

theorem e22_hasNilpotencyClass :
    let _ := e22Lie
    HasNilpotencyClass (abelianGrading ℝ 1 4) 4 := by
  let _ := e22Lie; dsimp only
  have hmem1 :
      (od ℝ 1 : (Fin 1 → ℝ) × (Fin 4 → ℝ)) ∈ derivedSubmodule (abelianGrading ℝ 1 4) := by
    rw [← e22_br_a_alpha]; exact bracket_mem_derivedSubmodule _ _ _
  have hmem2 :
      (od ℝ 2 : (Fin 1 → ℝ) × (Fin 4 → ℝ)) ∈ derivedSubmodule (abelianGrading ℝ 1 4) := by
    rw [← e22_br_a_beta]; exact bracket_mem_derivedSubmodule _ _ _
  have h2_eq : e22Lie.bracket (od ℝ 1) (-ev ℝ 0) = (od ℝ 2 : (Fin 1 → ℝ) × (Fin 4 → ℝ)) := by
    rw [map_neg, bracket_skew (od_mem_one ℝ 1) (ev_mem_zero ℝ 0), koszulSign_zero_right,
      one_smul, e22_br_a_beta, neg_neg]
  have h3_eq : e22Lie.bracket (od ℝ 2) (-ev ℝ 0) = (od ℝ 3 : (Fin 1 → ℝ) × (Fin 4 → ℝ)) := by
    rw [map_neg, bracket_skew (od_mem_one ℝ 2) (ev_mem_zero ℝ 0), koszulSign_zero_right,
      one_smul, e22_br_a_gamma, neg_neg]
  have hmem2_lcs3 : (od ℝ 2 : (Fin 1 → ℝ) × (Fin 4 → ℝ)) ∈
      lowerCentralSeries (abelianGrading ℝ 1 4) 3 := by
    rw [lowerCentralSeries_add_one _ 2 (by decide), lowerCentralSeries_two, ← h2_eq]
    exact bracket_mem_bracketSubmodule _ hmem1 trivial
  refine hasNilpotencyClass_four_of_span (abelianGrading ℝ 1 4) e22_derivedSubmodule
    (s₃ := {od ℝ 2, od ℝ 3}) (s₄ := {od ℝ 3})
    (fun a ha y ↦ ?_) (fun b hb ↦ ?_) (fun b hb y ↦ ?_) (fun c hc ↦ ?_) (fun c hc y ↦ ?_)
    (Set.mem_singleton (od ℝ 3)) (od_ne_zero ℝ 3)
  · refine bracket_mem_submodule_of_ev_od (fun i ↦ ?_) (fun c ↦ ?_) y
    · obtain rfl := Fin.eq_zero i
      rcases ha with rfl | rfl | rfl
      · rw [bracket_skew (od_mem_one ℝ 1) (ev_mem_zero ℝ 0), koszulSign_zero_right, one_smul,
          e22_br_a_beta]
        exact neg_mem (Submodule.subset_span (Set.mem_insert _ _))
      · rw [bracket_skew (od_mem_one ℝ 2) (ev_mem_zero ℝ 0), koszulSign_zero_right, one_smul,
          e22_br_a_gamma]
        exact neg_mem (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      · rw [bracket_skew (od_mem_one ℝ 3) (ev_mem_zero ℝ 0), koszulSign_zero_right, one_smul,
          e22_br_a_delta, neg_zero]
        exact zero_mem _
    · rcases ha with rfl | rfl | rfl
      · rw [e22_br_oo]; exact zero_mem _
      · rw [e22_br_oo]; exact zero_mem _
      · rw [e22_br_oo]; exact zero_mem _
  · rcases hb with rfl | rfl
    · rw [← h2_eq]
      exact bracket_mem_bracketSubmodule _ hmem1 trivial
    · rw [← h3_eq]
      exact bracket_mem_bracketSubmodule _ hmem2 trivial
  · refine bracket_mem_submodule_of_ev_od (fun i ↦ ?_) (fun c ↦ ?_) y
    · obtain rfl := Fin.eq_zero i
      rcases hb with rfl | rfl
      · rw [bracket_skew (od_mem_one ℝ 2) (ev_mem_zero ℝ 0), koszulSign_zero_right, one_smul,
          e22_br_a_gamma]
        exact neg_mem (Submodule.subset_span (Set.mem_singleton _))
      · rw [bracket_skew (od_mem_one ℝ 3) (ev_mem_zero ℝ 0), koszulSign_zero_right, one_smul,
          e22_br_a_delta, neg_zero]
        exact zero_mem _
    · rcases hb with rfl | rfl
      · rw [e22_br_oo]; exact zero_mem _
      · rw [e22_br_oo]; exact zero_mem _
  · rw [Set.mem_singleton_iff] at hc; subst hc
    rw [← h3_eq]
    exact bracket_mem_bracketSubmodule _ hmem2_lcs3 trivial
  · rw [Set.mem_singleton_iff] at hc; subst hc
    rw [e22Lie_bracket]
    exact Prod.ext rfl (funext fun k ↦ by rcases fin4_cases k with rfl | rfl | rfl | rfl <;> simp)

theorem e22_isNilpotent :
    let _ := e22Lie
    IsNilpotent (abelianGrading ℝ 1 4) :=
  let _ := e22Lie; e22_hasNilpotencyClass.isNilpotent

theorem e22_isMaximalClass :
    let _ := e22Lie
    IsMaximalClass (abelianGrading ℝ 1 4) :=
  let _ := e22Lie
  isMaximalClass_of_finrank (abelianGrading ℝ 1 4)
    (finrank_abelianGrading_zero ℝ 1 4) (finrank_abelianGrading_one ℝ 1 4) e22_finrank_derived rfl

theorem e22_isStrictMaximalClass :
    let _ := e22Lie
    IsStrictMaximalClass (abelianGrading ℝ 1 4) :=
  let _ := e22Lie
  isStrictMaximalClass_of_class (abelianGrading ℝ 1 4)
    (finrank_abelianGrading_zero ℝ 1 4) (finrank_abelianGrading_one ℝ 1 4)
    e22_hasNilpotencyClass rfl

theorem e22_sInvariant :
    let _ := e22Lie
    sInvariant (abelianGrading ℝ 1 4) = 8 := by
  let _ := e22Lie; dsimp only
  rw [sInvariant_eq_of_dim (abelianGrading ℝ 1 4)
    (finrank_abelianGrading_zero ℝ 1 4) (finrank_abelianGrading_one ℝ 1 4) e22_schurDim]
  norm_num

end E22

/-! ### Table 5: `3A_{1,1} + 2A` (`(3 | 2)`, `[α, α] = a`, `[β, β] = b`, `[α, β] = c`) -/

section ThreeA11_2A

private def threeA11_b11 : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
  mkPiBilinear (fun u v i ↦
      if i = 0 then u 0 * v 0
      else if i = 1 then u 1 * v 1
      else u 0 * v 1 + u 1 * v 0)
    (fun _ _ _ _ ↦ by simp only [Pi.add_apply]; split_ifs <;> ring)
    (fun _ _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring)
    (fun _ _ _ _ ↦ by simp only [Pi.add_apply]; split_ifs <;> ring)
    (fun _ _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring)

private lemma threeA11_b11_apply (u v : Fin 2 → ℝ) (i : Fin 3) :
    threeA11_b11 u v i =
      if i = 0 then u 0 * v 0
      else if i = 1 then u 1 * v 1
      else u 0 * v 1 + u 1 * v 0 := by
  simp [threeA11_b11]

/-- Table 5 (`L262`): `3A_{1,1} + 2A` of superdimension `(3 | 2)` with `[α, α] = a`, `[β, β] = b`,
`[α, β] = c`. -/
@[instance_reducible]
def threeA11Lie : LieSuperalgebra ℝ (abelianGrading ℝ 3 2) :=
  mkZeroEvenLieSuperalgebra 0 threeA11_b11
    (fun _ _ ↦ funext fun i ↦ by rcases fin3_cases i with rfl | rfl | rfl <;>
      simp [threeA11_b11_apply] <;> ring)
    (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp)

@[simp]
theorem threeA11Lie_bracket (x y : (Fin 3 → ℝ) × (Fin 2 → ℝ)) :
    threeA11Lie.bracket x y =
      (fun i ↦ if i = 0 then x.2 0 * y.2 0
        else if i = 1 then x.2 1 * y.2 1
        else x.2 0 * y.2 1 + x.2 1 * y.2 0, 0) := by
  rw [threeA11Lie, mkZeroEvenLieSuperalgebra_bracket, mkTableBracket_apply]
  refine Prod.ext (funext fun i ↦ ?_) (funext fun _ ↦ by simp)
  rcases fin3_cases i with rfl | rfl | rfl <;> simp [threeA11_b11_apply]

private lemma threeA11_br_alpha_alpha :
    threeA11Lie.bracket (od ℝ 0) (od ℝ 0) = (ev ℝ 0 : (Fin 3 → ℝ) × (Fin 2 → ℝ)) := by
  rw [threeA11Lie_bracket]
  exact Prod.ext (funext fun i ↦ by rcases fin3_cases i with rfl | rfl | rfl <;> simp) (by simp)

private lemma threeA11_br_beta_beta :
    threeA11Lie.bracket (od ℝ 1) (od ℝ 1) = (ev ℝ 1 : (Fin 3 → ℝ) × (Fin 2 → ℝ)) := by
  rw [threeA11Lie_bracket]
  exact Prod.ext (funext fun i ↦ by rcases fin3_cases i with rfl | rfl | rfl <;> simp) (by simp)

private lemma threeA11_br_alpha_beta :
    threeA11Lie.bracket (od ℝ 0) (od ℝ 1) = (ev ℝ 2 : (Fin 3 → ℝ) × (Fin 2 → ℝ)) := by
  rw [threeA11Lie_bracket]
  exact Prod.ext (funext fun i ↦ by rcases fin3_cases i with rfl | rfl | rfl <;> simp) (by simp)

private lemma threeA11_br_ev_any (i : Fin 3) (y : (Fin 3 → ℝ) × (Fin 2 → ℝ)) :
    threeA11Lie.bracket (ev ℝ i) y = 0 := by
  rw [threeA11Lie_bracket]
  exact Prod.ext (funext fun j ↦ by rcases fin3_cases j with rfl | rfl | rfl <;> simp) rfl

private noncomputable def threeA11_v :
    let _ := threeA11Lie
    Fin 2 → SuperExteriorSquare ℝ (abelianGrading ℝ 3 2) :=
  let _ := threeA11Lie
  ![superWedge (abelianGrading ℝ 3 2) (ev ℝ 2) (od ℝ 0),
    superWedge (abelianGrading ℝ 3 2) (ev ℝ 2) (od ℝ 1)]

private noncomputable def threeA11_s :
    let _ := threeA11Lie
    Fin 3 → SuperExteriorSquare ℝ (abelianGrading ℝ 3 2) :=
  let _ := threeA11Lie
  ![superWedge (abelianGrading ℝ 3 2) (od ℝ 0) (od ℝ 0),
    superWedge (abelianGrading ℝ 3 2) (od ℝ 1) (od ℝ 1),
    superWedge (abelianGrading ℝ 3 2) (od ℝ 0) (od ℝ 1)]

private lemma threeA11_v_0 :
    let _ := threeA11Lie
    threeA11_v 0 = superWedge (abelianGrading ℝ 3 2) (ev ℝ 2) (od ℝ 0) :=
  let _ := threeA11Lie; rfl

private lemma threeA11_v_1 :
    let _ := threeA11Lie
    threeA11_v 1 = superWedge (abelianGrading ℝ 3 2) (ev ℝ 2) (od ℝ 1) :=
  let _ := threeA11Lie; rfl

private lemma threeA11_s_0 :
    let _ := threeA11Lie
    threeA11_s 0 = superWedge (abelianGrading ℝ 3 2) (od ℝ 0) (od ℝ 0) :=
  let _ := threeA11Lie; rfl

private lemma threeA11_s_1 :
    let _ := threeA11Lie
    threeA11_s 1 = superWedge (abelianGrading ℝ 3 2) (od ℝ 1) (od ℝ 1) :=
  let _ := threeA11Lie; rfl

private lemma threeA11_s_2 :
    let _ := threeA11Lie
    threeA11_s 2 = superWedge (abelianGrading ℝ 3 2) (od ℝ 0) (od ℝ 1) :=
  let _ := threeA11Lie; rfl

private lemma threeA11_kappa_s0 :
    let _ := threeA11Lie
    exteriorKappa (abelianGrading ℝ 3 2) (threeA11_s 0) = ev ℝ 0 := by
  let _ := threeA11Lie; dsimp only
  rw [threeA11_s_0, exteriorKappa_superWedge]; exact threeA11_br_alpha_alpha

private lemma threeA11_kappa_s1 :
    let _ := threeA11Lie
    exteriorKappa (abelianGrading ℝ 3 2) (threeA11_s 1) = ev ℝ 1 := by
  let _ := threeA11Lie; dsimp only
  rw [threeA11_s_1, exteriorKappa_superWedge]; exact threeA11_br_beta_beta

private lemma threeA11_kappa_s2 :
    let _ := threeA11Lie
    exteriorKappa (abelianGrading ℝ 3 2) (threeA11_s 2) = ev ℝ 2 := by
  let _ := threeA11Lie; dsimp only
  rw [threeA11_s_2, exteriorKappa_superWedge]; exact threeA11_br_alpha_beta

private def threeA11_alpha : Fin 3 → (Fin 3 → ℝ) × (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
  ![fstCoord ℝ 0, fstCoord ℝ 1, fstCoord ℝ 2]

private lemma threeA11_alpha_0 : threeA11_alpha 0 = fstCoord ℝ 0 := by rfl
private lemma threeA11_alpha_1 : threeA11_alpha 1 = fstCoord ℝ 1 := by rfl
private lemma threeA11_alpha_2 : threeA11_alpha 2 = fstCoord ℝ 2 := by rfl

private lemma threeA11_v_ker (j : Fin 2) :
    let _ := threeA11Lie
    exteriorKappa (abelianGrading ℝ 3 2) (threeA11_v j) = 0 := by
  let _ := threeA11Lie; dsimp only
  rcases fin2_cases j with rfl | rfl
  · rw [threeA11_v_0, exteriorKappa_superWedge]; exact threeA11_br_ev_any 2 (od ℝ 0)
  · rw [threeA11_v_1, exteriorKappa_superWedge]; exact threeA11_br_ev_any 2 (od ℝ 1)

private noncomputable def threeA11_Psi :
    let _ := threeA11Lie
    Fin 2 → SuperExteriorSquare ℝ (abelianGrading ℝ 3 2) →ₗ[ℝ] ℝ :=
  let _ := threeA11Lie
  ![oddCocycleLift 0 0 threeA11_b11 threeA11Lie
      (fun x y ↦ by rw [threeA11Lie, mkZeroEvenLieSuperalgebra_bracket])
      (fun _ _ ↦ funext fun i ↦ by rcases fin3_cases i with rfl | rfl | rfl <;>
        simp [threeA11_b11_apply] <;> ring)
      (mkFormBilinear (fun x w ↦ x 2 * w 0 - 2 * x 0 * w 1)
        (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
        (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
        (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
        (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring))
      (fun _ _ _ ↦ by simp)
      (fun _ _ _ ↦ by simp [mkFormBilinear_apply, threeA11_b11_apply]; ring),
    oddCocycleLift 0 0 threeA11_b11 threeA11Lie
      (fun x y ↦ by rw [threeA11Lie, mkZeroEvenLieSuperalgebra_bracket])
      (fun _ _ ↦ funext fun i ↦ by rcases fin3_cases i with rfl | rfl | rfl <;>
        simp [threeA11_b11_apply] <;> ring)
      (mkFormBilinear (fun x w ↦ x 2 * w 1 - 2 * x 1 * w 0)
        (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
        (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
        (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
        (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring))
      (fun _ _ _ ↦ by simp)
      (fun _ _ _ ↦ by simp [mkFormBilinear_apply, threeA11_b11_apply]; ring)]

private lemma threeA11_hspan (x y : (Fin 3 → ℝ) × (Fin 2 → ℝ)) :
    let _ := threeA11Lie
    superWedge (abelianGrading ℝ 3 2) x y ∈
      Submodule.span ℝ (Set.range (Fin.elim0 : Fin 0 → _) ∪
        Set.range threeA11_v ∪ Set.range threeA11_s) := by
  let _ := threeA11Lie; dsimp only
  have hba : threeA11Lie.bracket (od ℝ 1) (od ℝ 0) = ev ℝ 2 := by
    rw [bracket_skew (od_mem_one ℝ 1) (od_mem_one ℝ 0), koszulSign_one_one, Units.neg_smul,
      one_smul, neg_neg, threeA11_br_alpha_beta]
  have hev_eq_zero : ∀ j : Fin 3,
      superWedge (abelianGrading ℝ 3 2) (ev ℝ 0) (ev ℝ j) = 0 ∧
      superWedge (abelianGrading ℝ 3 2) (ev ℝ 1) (ev ℝ j) = 0 := by
    intro j
    constructor
    · have hjac := superWedge_jacobi (abelianGrading ℝ 3 2) (ev ℝ j)
        (od_mem_one ℝ 0) (od_mem_one ℝ 0)
      have h0j : threeA11Lie.bracket (od ℝ 0) (ev ℝ j) = 0 := by
        rw [bracket_skew (od_mem_one ℝ 0) (ev_mem_zero ℝ j), threeA11_br_ev_any,
          smul_zero, neg_zero]
      rw [threeA11_br_alpha_alpha, h0j, map_zero, smul_zero, sub_self] at hjac
      exact hjac
    · have hjac := superWedge_jacobi (abelianGrading ℝ 3 2) (ev ℝ j)
        (od_mem_one ℝ 1) (od_mem_one ℝ 1)
      have h1j : threeA11Lie.bracket (od ℝ 1) (ev ℝ j) = 0 := by
        rw [bracket_skew (od_mem_one ℝ 1) (ev_mem_zero ℝ j), threeA11_br_ev_any,
          smul_zero, neg_zero]
      rw [threeA11_br_beta_beta, h1j, map_zero, smul_zero, sub_self] at hjac
      exact hjac
  refine span_superWedge_of_ev_od (K := ℝ) (m := 3) (n := 2) _ ?_ ?_ ?_ x y
  · intro i j hij
    rcases fin3_cases i with rfl | rfl | rfl
    · rw [(hev_eq_zero j).1]; exact zero_mem _
    · rw [(hev_eq_zero j).2]; exact zero_mem _
    · omega
  · intro i b
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin2_cases b with rfl | rfl
    · rw [← threeA11_br_alpha_alpha, superWedge_bracket_self_self_eq_zero _ (od_mem_one ℝ 0)]
      exact zero_mem _
    · have hv0 : threeA11_v 0 ∈ Submodule.span ℝ (Set.range (Fin.elim0 : Fin 0 → _) ∪
          Set.range threeA11_v ∪ Set.range threeA11_s) :=
        Submodule.subset_span (Or.inl (Or.inr ⟨0, rfl⟩))
      have hjac := superWedge_jacobi (abelianGrading ℝ 3 2) (od ℝ 1)
        (od_mem_one ℝ 0) (od_mem_one ℝ 0)
      rw [threeA11_br_alpha_alpha, threeA11_br_alpha_beta, koszulSign_one_one, Units.neg_smul,
        one_smul, sub_neg_eq_add, superWedge_skew_oe _ (od_mem_one ℝ 0) (ev_mem_zero ℝ 2),
        ← two_smul ℝ, ← threeA11_v_0] at hjac
      rw [hjac, smul_neg]
      exact neg_mem (Submodule.smul_mem _ (2 : ℝ) hv0)
    · have hv1 : threeA11_v 1 ∈ Submodule.span ℝ (Set.range (Fin.elim0 : Fin 0 → _) ∪
          Set.range threeA11_v ∪ Set.range threeA11_s) :=
        Submodule.subset_span (Or.inl (Or.inr ⟨1, rfl⟩))
      have hjac := superWedge_jacobi (abelianGrading ℝ 3 2) (od ℝ 0)
        (od_mem_one ℝ 1) (od_mem_one ℝ 1)
      rw [threeA11_br_beta_beta, hba, koszulSign_one_one, Units.neg_smul,
        one_smul, sub_neg_eq_add, superWedge_skew_oe _ (od_mem_one ℝ 1) (ev_mem_zero ℝ 2),
        ← two_smul ℝ, ← threeA11_v_1] at hjac
      rw [hjac, smul_neg]
      exact neg_mem (Submodule.smul_mem _ (2 : ℝ) hv1)
    · rw [← threeA11_br_beta_beta, superWedge_bracket_self_self_eq_zero _ (od_mem_one ℝ 1)]
      exact zero_mem _
    · rw [← threeA11_v_0]; exact Submodule.subset_span (Or.inl (Or.inr ⟨0, rfl⟩))
    · rw [← threeA11_v_1]; exact Submodule.subset_span (Or.inl (Or.inr ⟨1, rfl⟩))
  · intro a b hab
    rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl
    · rw [← threeA11_s_0]; exact Submodule.subset_span (Or.inr ⟨0, rfl⟩)
    · rw [← threeA11_s_2]; exact Submodule.subset_span (Or.inr ⟨2, rfl⟩)
    · omega
    · rw [← threeA11_s_1]; exact Submodule.subset_span (Or.inr ⟨1, rfl⟩)

private lemma threeA11_hα_s (l₁ l₂ : Fin 3) :
    let _ := threeA11Lie
    threeA11_alpha l₁ (exteriorKappa (abelianGrading ℝ 3 2) (threeA11_s l₂)) =
      if l₁ = l₂ then 1 else 0 := by
  let _ := threeA11Lie; dsimp only
  rcases fin3_cases l₁ with rfl | rfl | rfl <;> rcases fin3_cases l₂ with rfl | rfl | rfl
  · rw [threeA11_alpha_0, threeA11_kappa_s0]; simp
  · rw [threeA11_alpha_0, threeA11_kappa_s1]; simp
  · rw [threeA11_alpha_0, threeA11_kappa_s2]; simp
  · rw [threeA11_alpha_1, threeA11_kappa_s0]; simp
  · rw [threeA11_alpha_1, threeA11_kappa_s1]; simp
  · rw [threeA11_alpha_1, threeA11_kappa_s2]; simp
  · rw [threeA11_alpha_2, threeA11_kappa_s0]; simp
  · rw [threeA11_alpha_2, threeA11_kappa_s1]; simp
  · rw [threeA11_alpha_2, threeA11_kappa_s2]; simp

/-- Schur multiplier isomorphism `M(3A_{1,1}+2A) ≃ A(0 | 2)`. -/
noncomputable def threeA11_schurEquiv :
    let _ := threeA11Lie
    let _ := decompositionSchurMultiplier (abelianGrading ℝ 3 2)
    let _ := schurMultiplierLieSuperalgebra (abelianGrading ℝ 3 2)
    let _ := abelianModel ℝ 0 2
    LieSuperalgebra.Equiv ℝ (schurMultiplierGrading ℝ (abelianGrading ℝ 3 2))
      (abelianGrading ℝ 0 2) :=
  let _ := threeA11Lie
  schurBasisEquivAbelian (abelianGrading ℝ 3 2) Fin.elim0 threeA11_v threeA11_s
    Fin.elim0 threeA11_Psi threeA11_alpha
    (fun i ↦ Fin.elim0 i)
    (fun j ↦ by
      rw [show (1 : ZMod 2) = 0 + 1 by decide]
      rcases fin2_cases j with rfl | rfl
      · rw [threeA11_v_0]
        exact superWedge_mem_grading (abelianGrading ℝ 3 2) (ev_mem_zero ℝ 2) (od_mem_one ℝ 0)
      · rw [threeA11_v_1]
        exact superWedge_mem_grading (abelianGrading ℝ 3 2) (ev_mem_zero ℝ 2) (od_mem_one ℝ 1))
    (fun i ↦ Fin.elim0 i) threeA11_v_ker threeA11_hspan
    (fun i _ ↦ Fin.elim0 i) (fun i _ ↦ Fin.elim0 i) (fun _ i ↦ Fin.elim0 i)
    (fun j₁ j₂ ↦ by
      rcases fin2_cases j₁ with rfl | rfl <;> rcases fin2_cases j₂ with rfl | rfl
      · change threeA11_Psi 0 (threeA11_v 0) = 1; rw [threeA11_v_0]
        change oddCocycleLift _ _ _ _ _ _ _ _ _ (superWedge _ _ _) = 1
        rw [oddCocycleLift_superWedge]; simp
      · change threeA11_Psi 0 (threeA11_v 1) = 0; rw [threeA11_v_1]
        change oddCocycleLift _ _ _ _ _ _ _ _ _ (superWedge _ _ _) = 0
        rw [oddCocycleLift_superWedge]; simp
      · change threeA11_Psi 1 (threeA11_v 0) = 0; rw [threeA11_v_0]
        change oddCocycleLift _ _ _ _ _ _ _ _ _ (superWedge _ _ _) = 0
        rw [oddCocycleLift_superWedge]; simp
      · change threeA11_Psi 1 (threeA11_v 1) = 1; rw [threeA11_v_1]
        change oddCocycleLift _ _ _ _ _ _ _ _ _ (superWedge _ _ _) = 1
        rw [oddCocycleLift_superWedge]; simp)
    threeA11_hα_s

theorem threeA11_schurSuperDim :
    let _ := threeA11Lie
    schurSuperDim (abelianGrading ℝ 3 2) = (0, 2) :=
  let _ := threeA11Lie; schurSuperDim_eq_of_equiv _ threeA11_schurEquiv

theorem threeA11_schurDim :
    let _ := threeA11Lie
    schurDim (abelianGrading ℝ 3 2) = 2 :=
  let _ := threeA11Lie; schurDim_eq_of_equiv _ threeA11_schurEquiv

theorem threeA11_derivedSubmodule :
    let _ := threeA11Lie
    derivedSubmodule (abelianGrading ℝ 3 2) =
      Submodule.span ℝ {ev ℝ 0, ev ℝ 1, ev ℝ 2} := by
  let _ := threeA11Lie; dsimp only
  rw [derivedSubmodule_eq_span_of_schurBasis (abelianGrading ℝ 3 2)
    Fin.elim0 threeA11_v threeA11_s (fun i ↦ Fin.elim0 i) threeA11_v_ker
    (fun l ↦ by
      rcases fin3_cases l with rfl | rfl | rfl
      · rw [threeA11_s_0, exteriorKappa_superWedge]; exact bracket_mem_derivedSubmodule _ _ _
      · rw [threeA11_s_1, exteriorKappa_superWedge]; exact bracket_mem_derivedSubmodule _ _ _
      · rw [threeA11_s_2, exteriorKappa_superWedge]; exact bracket_mem_derivedSubmodule _ _ _)
    threeA11_hspan]
  congr 1; ext z
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨l, rfl⟩
    rcases fin3_cases l with rfl | rfl | rfl
    · left; exact threeA11_kappa_s0
    · right; left; exact threeA11_kappa_s1
    · right; right; exact threeA11_kappa_s2
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, threeA11_kappa_s0⟩
    · exact ⟨1, threeA11_kappa_s1⟩
    · exact ⟨2, threeA11_kappa_s2⟩

theorem threeA11_finrank_derived :
    let _ := threeA11Lie
    Module.finrank ℝ ↥(derivedSubmodule (abelianGrading ℝ 3 2)) = 3 :=
  let _ := threeA11Lie
  finrank_derivedSubmodule_eq_of_schurBasis (abelianGrading ℝ 3 2)
    Fin.elim0 threeA11_v threeA11_s threeA11_alpha (fun i ↦ Fin.elim0 i) threeA11_v_ker
    (fun l ↦ by
      rcases fin3_cases l with rfl | rfl | rfl
      · rw [threeA11_s_0, exteriorKappa_superWedge]; exact bracket_mem_derivedSubmodule _ _ _
      · rw [threeA11_s_1, exteriorKappa_superWedge]; exact bracket_mem_derivedSubmodule _ _ _
      · rw [threeA11_s_2, exteriorKappa_superWedge]; exact bracket_mem_derivedSubmodule _ _ _)
    threeA11_hspan threeA11_hα_s

theorem threeA11_hasNilpotencyClass :
    let _ := threeA11Lie
    HasNilpotencyClass (abelianGrading ℝ 3 2) 2 := by
  let _ := threeA11Lie; dsimp only
  refine hasNilpotencyClass_two_of_span (abelianGrading ℝ 3 2) threeA11_derivedSubmodule
    (fun a ha y ↦ ?_) (Set.mem_insert (ev ℝ 0) _) (ev_ne_zero ℝ 0)
  rcases ha with rfl | rfl | rfl
  · exact threeA11_br_ev_any 0 y
  · exact threeA11_br_ev_any 1 y
  · exact threeA11_br_ev_any 2 y

theorem threeA11_isNilpotent :
    let _ := threeA11Lie
    IsNilpotent (abelianGrading ℝ 3 2) :=
  let _ := threeA11Lie; threeA11_hasNilpotencyClass.isNilpotent

theorem threeA11_isMaximalClass :
    let _ := threeA11Lie
    IsMaximalClass (abelianGrading ℝ 3 2) :=
  let _ := threeA11Lie
  isMaximalClass_of_finrank (abelianGrading ℝ 3 2)
    (finrank_abelianGrading_zero ℝ 3 2)
      (finrank_abelianGrading_one ℝ 3 2) threeA11_finrank_derived rfl

theorem threeA11_sInvariant :
    let _ := threeA11Lie
    sInvariant (abelianGrading ℝ 3 2) = 7 := by
  let _ := threeA11Lie; dsimp only
  rw [sInvariant_eq_of_dim (abelianGrading ℝ 3 2)
    (finrank_abelianGrading_zero ℝ 3 2) (finrank_abelianGrading_one ℝ 3 2) threeA11_schurDim]
  norm_num

end ThreeA11_2A

end Papers.arxiv_2309_05415
