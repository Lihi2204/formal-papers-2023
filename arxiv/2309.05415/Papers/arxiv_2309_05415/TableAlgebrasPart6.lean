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
# Table 6 Lie Superalgebras (`(D^{15} + A_{1,1})^{(1..4)}`)

This module constructs the four `(2 | 3)`-dimensional non-trivial nilpotent Lie superalgebras from
Table 6 (`main.tex:266-287`) and computes their derived submodules, nilpotency classes, exact
Schur multiplier equivalences `M(L) ≃ A(p | q)`, `schurSuperDim`, `schurDim`, and `sInvariant`:
- `(D^{15}+A_{1,1})^1`: `M ≃ A(2 | 1)`, `dim M = 3`, `s = 7`, nilpotency class `3`, maximal class.
- `(D^{15}+A_{1,1})^2`: `M ≃ A(1 | 1)`, `dim M = 2`, `s = 8`, nilpotency class `4`, strict maximal.
- `(D^{15}+A_{1,1})^3`: `M ≃ A(1 | 1)`, `dim M = 2`, `s = 8`, nilpotency class `4`, strict maximal.
- `(D^{15}+A_{1,1})^4`: `M ≃ A(1 | 1)`, `dim M = 2`, `s = 8`, nilpotency class `4`, strict maximal.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source correspondence
- `main.tex` (`arXiv:2309.05415v2`): Table 6 (`L266-287`),
  Theorem `t` / Table 7 (`L290-330`), Table 8 (`L336-366`), and Proposition `p1` (`L381-388`).

## Formalization notes
- `main.tex:275,311,361`: Tables 6, 7, and 8 claim `M((D^{15}+A_{1,1})^1) ≃ A(0 | 1)` (`dim = 1`,
  `s = 9`), whereas `a ∧ b = 2(β ∧ γ)` and `α ∧ γ = -(β ∧ β)` survive, giving `M ≃ A(2 | 1)`
  (`dim = 3`, `s = 7`).
- `main.tex:278`: Table 6 prints `[a, γ] = -b` alongside `[a, γ] = β` in `(D^{15}+A_{1,1})^2`;
  we repair this typographical collision to `[α, γ] = -b` matching rows `3` and `4`.
- `main.tex:280,299,355,383`: Tables 6, 7, 8 and Proposition `p1` claim `M((D^{15}+A_{1,1})^3) ≃
  A(2 | 1)` (`dim = 3`, `s = 7`), whereas Jacobi forces `a ∧ b = α ∧ β = α ∧ α = β ∧ γ = 0` and
  `α ∧ γ = -(β ∧ β)`, leaving only `(β ∧ β - γ ∧ γ | a ∧ α)` so `M ≃ A(1 | 1)` (`dim = 2`,
  `s = 8`).
-/

public section

namespace Papers.arxiv_2309_05415

open Superalgebra LieSuperalgebra

/-! ### Common `(2 | 3)` Table 6 family `d15Lie cβ cγ` -/

section D15Common

private def d15_b01 : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
  mkPiBilinear (fun x u k ↦ if k = 0 then x 0 * u 1 else if k = 1 then x 0 * u 2 else 0)
    (fun _ _ _ _ ↦ by simp only [Pi.add_apply]; split_ifs <;> ring)
    (fun _ _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring)
    (fun _ _ _ _ ↦ by simp only [Pi.add_apply]; split_ifs <;> ring)
    (fun _ _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring)

private lemma d15_b01_apply (x : Fin 2 → ℝ) (u : Fin 3 → ℝ) (k : Fin 3) :
    d15_b01 x u k = if k = 0 then x 0 * u 1 else if k = 1 then x 0 * u 2 else 0 := by
  simp [d15_b01]

private def d15_b11 (cβ cγ : ℝ) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
  mkPiBilinear (fun u v i ↦
      if i = 1 then cβ * (u 1 * v 1 - u 0 * v 2 - u 2 * v 0) + cγ * (u 2 * v 2) else 0)
    (fun _ _ _ _ ↦ by simp only [Pi.add_apply]; split_ifs <;> ring)
    (fun _ _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring)
    (fun _ _ _ _ ↦ by simp only [Pi.add_apply]; split_ifs <;> ring)
    (fun _ _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring)

private lemma d15_b11_apply (cβ cγ : ℝ) (u v : Fin 3 → ℝ) (i : Fin 2) :
    d15_b11 cβ cγ u v i =
      if i = 1 then cβ * (u 1 * v 1 - u 0 * v 2 - u 2 * v 0) + cγ * (u 2 * v 2) else 0 := by
  simp [d15_b11]

/-- Common parameterized realization of the Table 6 `(2 | 3)` Lie superalgebras:
`[a, β] = α`, `[a, γ] = β`, `[β, β] = cβ • b`, `[γ, γ] = cγ • b`, `[α, γ] = -cβ • b`. -/
@[instance_reducible]
def d15Lie (cβ cγ : ℝ) : LieSuperalgebra ℝ (abelianGrading ℝ 2 3) :=
  mkZeroEvenLieSuperalgebra d15_b01 (d15_b11 cβ cγ)
    (fun _ _ ↦ funext fun i ↦ by
      rcases fin2_cases i with rfl | rfl
      · simp [d15_b11_apply]
      · simp [d15_b11_apply]; ring)
    (fun _ _ _ ↦ funext fun k ↦ by
      rcases fin3_cases k with rfl | rfl | rfl
      · simp [d15_b01_apply]; ring
      · simp [d15_b01_apply]
      · simp [d15_b01_apply])
    (fun _ _ _ ↦ funext fun i ↦ by
      rcases fin2_cases i with rfl | rfl
      · simp [d15_b11_apply]
      · simp [d15_b11_apply, d15_b01_apply]; ring)
    (fun _ _ _ ↦ funext fun k ↦ by
      rcases fin3_cases k with rfl | rfl | rfl <;> simp [d15_b01_apply, d15_b11_apply])

@[simp]
theorem d15Lie_bracket (cβ cγ : ℝ) (x y : (Fin 2 → ℝ) × (Fin 3 → ℝ)) :
    (d15Lie cβ cγ).bracket x y =
      (fun i ↦ if i = 1 then cβ * (x.2 1 * y.2 1 - x.2 0 * y.2 2 - x.2 2 * y.2 0) +
        cγ * (x.2 2 * y.2 2) else 0,
       fun k ↦ if k = 0 then x.1 0 * y.2 1 - y.1 0 * x.2 1
        else if k = 1 then x.1 0 * y.2 2 - y.1 0 * x.2 2 else 0) := by
  rw [d15Lie, mkZeroEvenLieSuperalgebra_bracket, mkTableBracket_apply]
  refine Prod.ext (funext fun i ↦ ?_) (funext fun k ↦ ?_)
  · rcases fin2_cases i with rfl | rfl <;> simp [d15_b11_apply]
  · rcases fin3_cases k with rfl | rfl | rfl <;> simp [d15_b01_apply]

private lemma d15_br_a_alpha (cβ cγ : ℝ) :
    (d15Lie cβ cγ).bracket (ev ℝ 0) (od ℝ 0) = (0 : (Fin 2 → ℝ) × (Fin 3 → ℝ)) := by
  rw [d15Lie_bracket]
  exact Prod.ext (funext fun i ↦ by rcases fin2_cases i with rfl | rfl <;> simp)
    (funext fun k ↦ by rcases fin3_cases k with rfl | rfl | rfl <;> simp)

private lemma d15_br_a_beta (cβ cγ : ℝ) :
    (d15Lie cβ cγ).bracket (ev ℝ 0) (od ℝ 1) = (od ℝ 0 : (Fin 2 → ℝ) × (Fin 3 → ℝ)) := by
  rw [d15Lie_bracket]
  exact Prod.ext (funext fun i ↦ by rcases fin2_cases i with rfl | rfl <;> simp)
    (funext fun k ↦ by rcases fin3_cases k with rfl | rfl | rfl <;> simp)

private lemma d15_br_a_gamma (cβ cγ : ℝ) :
    (d15Lie cβ cγ).bracket (ev ℝ 0) (od ℝ 2) = (od ℝ 1 : (Fin 2 → ℝ) × (Fin 3 → ℝ)) := by
  rw [d15Lie_bracket]
  exact Prod.ext (funext fun i ↦ by rcases fin2_cases i with rfl | rfl <;> simp)
    (funext fun k ↦ by rcases fin3_cases k with rfl | rfl | rfl <;> simp)

private lemma d15_br_b_any (cβ cγ : ℝ) (y : (Fin 2 → ℝ) × (Fin 3 → ℝ)) :
    (d15Lie cβ cγ).bracket (ev ℝ 1) y = 0 := by
  rw [d15Lie_bracket]
  exact Prod.ext (funext fun i ↦ by rcases fin2_cases i with rfl | rfl <;> simp)
    (funext fun k ↦ by rcases fin3_cases k with rfl | rfl | rfl <;> simp)

private lemma d15_br_a_b (cβ cγ : ℝ) :
    (d15Lie cβ cγ).bracket (ev ℝ 0) (ev ℝ 1) = 0 := by
  rw [d15Lie_bracket]
  exact Prod.ext (funext fun i ↦ by rcases fin2_cases i with rfl | rfl <;> simp)
    (funext fun k ↦ by rcases fin3_cases k with rfl | rfl | rfl <;> simp)

private lemma d15_br_alpha_alpha (cβ cγ : ℝ) :
    (d15Lie cβ cγ).bracket (od ℝ 0) (od ℝ 0) = (0 : (Fin 2 → ℝ) × (Fin 3 → ℝ)) := by
  rw [d15Lie_bracket]
  exact Prod.ext (funext fun i ↦ by rcases fin2_cases i with rfl | rfl <;> simp)
    (funext fun k ↦ by rcases fin3_cases k with rfl | rfl | rfl <;> simp)

private lemma d15_br_alpha_beta (cβ cγ : ℝ) :
    (d15Lie cβ cγ).bracket (od ℝ 0) (od ℝ 1) = (0 : (Fin 2 → ℝ) × (Fin 3 → ℝ)) := by
  rw [d15Lie_bracket]
  exact Prod.ext (funext fun i ↦ by rcases fin2_cases i with rfl | rfl <;> simp)
    (funext fun k ↦ by rcases fin3_cases k with rfl | rfl | rfl <;> simp)

private lemma d15_br_beta_gamma (cβ cγ : ℝ) :
    (d15Lie cβ cγ).bracket (od ℝ 1) (od ℝ 2) = (0 : (Fin 2 → ℝ) × (Fin 3 → ℝ)) := by
  rw [d15Lie_bracket]
  exact Prod.ext (funext fun i ↦ by rcases fin2_cases i with rfl | rfl <;> simp)
    (funext fun k ↦ by rcases fin3_cases k with rfl | rfl | rfl <;> simp)

private lemma d15_br_alpha_gamma (cβ cγ : ℝ) :
    (d15Lie cβ cγ).bracket (od ℝ 0) (od ℝ 2) =
      (-cβ) • (ev ℝ 1 : (Fin 2 → ℝ) × (Fin 3 → ℝ)) := by
  rw [d15Lie_bracket]
  exact Prod.ext (funext fun i ↦ by rcases fin2_cases i with rfl | rfl <;> simp)
    (funext fun k ↦ by rcases fin3_cases k with rfl | rfl | rfl <;> simp)

private lemma d15_br_beta_beta (cβ cγ : ℝ) :
    (d15Lie cβ cγ).bracket (od ℝ 1) (od ℝ 1) =
      cβ • (ev ℝ 1 : (Fin 2 → ℝ) × (Fin 3 → ℝ)) := by
  rw [d15Lie_bracket]
  exact Prod.ext (funext fun i ↦ by rcases fin2_cases i with rfl | rfl <;> simp)
    (funext fun k ↦ by rcases fin3_cases k with rfl | rfl | rfl <;> simp)

private lemma d15_br_gamma_gamma (cβ cγ : ℝ) :
    (d15Lie cβ cγ).bracket (od ℝ 2) (od ℝ 2) =
      cγ • (ev ℝ 1 : (Fin 2 → ℝ) × (Fin 3 → ℝ)) := by
  rw [d15Lie_bracket]
  exact Prod.ext (funext fun i ↦ by rcases fin2_cases i with rfl | rfl <;> simp)
    (funext fun k ↦ by rcases fin3_cases k with rfl | rfl | rfl <;> simp)

private lemma d15_common_wedges (cβ cγ : ℝ) :
    let _ := d15Lie cβ cγ
    (superWedge (abelianGrading ℝ 2 3) (od ℝ 0) (od ℝ 0) = 0) ∧
    (superWedge (abelianGrading ℝ 2 3) (od ℝ 0) (od ℝ 2) =
      -superWedge (abelianGrading ℝ 2 3) (od ℝ 1) (od ℝ 1)) := by
  let _ := d15Lie cβ cγ; dsimp only
  have h00 : superWedge (abelianGrading ℝ 2 3) (od ℝ 0) (od ℝ 0) = 0 := by
    have hjac := superWedge_jacobi (abelianGrading ℝ 2 3) (od ℝ 0)
      (ev_mem_zero ℝ 0) (od_mem_one ℝ 1)
    have h10 : (d15Lie cβ cγ).bracket (od ℝ 1) (od ℝ 0) = 0 := by
      rw [bracket_skew (od_mem_one ℝ 1) (od_mem_one ℝ 0), d15_br_alpha_beta, smul_zero, neg_zero]
    simp only [d15_br_a_beta, h10, d15_br_a_alpha, map_zero, smul_zero, sub_self] at hjac
    exact hjac
  have h02 : superWedge (abelianGrading ℝ 2 3) (od ℝ 0) (od ℝ 2) =
      -superWedge (abelianGrading ℝ 2 3) (od ℝ 1) (od ℝ 1) := by
    have hjac := superWedge_jacobi (abelianGrading ℝ 2 3) (od ℝ 2)
      (ev_mem_zero ℝ 0) (od_mem_one ℝ 1)
    rw [d15_br_a_beta, d15_br_beta_gamma, d15_br_a_gamma, map_zero, koszulSign_zero_left,
      one_smul, zero_sub] at hjac
    exact hjac
  exact ⟨h00, h02⟩

private lemma d15_derived_subset (cβ cγ : ℝ) :
    let _ := d15Lie cβ cγ
    derivedSubmodule (abelianGrading ℝ 2 3) ≤
      Submodule.span ℝ {od ℝ 0, od ℝ 1, ev ℝ 1} := by
  let _ := d15Lie cβ cγ; dsimp only
  rw [derivedSubmodule_le_iff]
  intro x y
  rw [d15Lie_bracket]
  have hvec : ((fun i ↦ if i = 1 then cβ * (x.2 1 * y.2 1 - x.2 0 * y.2 2 - x.2 2 * y.2 0) +
        cγ * (x.2 2 * y.2 2) else 0,
       fun k ↦ if k = 0 then x.1 0 * y.2 1 - y.1 0 * x.2 1
        else if k = 1 then x.1 0 * y.2 2 - y.1 0 * x.2 2 else 0) : (Fin 2 → ℝ) × (Fin 3 → ℝ)) =
      (x.1 0 * y.2 1 - y.1 0 * x.2 1) • od ℝ 0 +
      (x.1 0 * y.2 2 - y.1 0 * x.2 2) • od ℝ 1 +
      (cβ * (x.2 1 * y.2 1 - x.2 0 * y.2 2 - x.2 2 * y.2 0) + cγ * (x.2 2 * y.2 2)) • ev ℝ 1 := by
    refine Prod.ext (funext fun i ↦ ?_) (funext fun k ↦ ?_)
    · rcases fin2_cases i with rfl | rfl <;> simp
    · rcases fin3_cases k with rfl | rfl | rfl <;> simp
  rw [hvec]
  exact add_mem
    (add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _
        (Set.mem_insert _ _)))))
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _
      (Set.mem_insert_of_mem _ (Set.mem_singleton _)))))

private noncomputable def d15_Psi_common (cβ cγ : ℝ) :
    let _ := d15Lie cβ cγ
    SuperExteriorSquare ℝ (abelianGrading ℝ 2 3) →ₗ[ℝ] ℝ :=
  let _ := d15Lie cβ cγ
  oddCocycleLift 0 d15_b01 (d15_b11 cβ cγ) (d15Lie cβ cγ)
    (fun x y ↦ by rw [d15Lie, mkZeroEvenLieSuperalgebra_bracket])
    (fun _ _ ↦ funext fun i ↦ by
      rcases fin2_cases i with rfl | rfl
      · simp [d15_b11_apply]
      · simp [d15_b11_apply]; ring)
    (mkFormBilinear (fun x w ↦ x 0 * w 0)
      (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
      (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
      (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
      (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring))
    (fun _ _ _ ↦ by simp [mkFormBilinear_apply, d15_b01_apply]; ring)
    (fun _ _ _ ↦ by simp [mkFormBilinear_apply, d15_b11_apply])

private def d15_alpha_common : Fin 3 → (Fin 2 → ℝ) × (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
  ![sndCoord ℝ 0, sndCoord ℝ 1, fstCoord ℝ 1]

private lemma d15_alpha_0 : d15_alpha_common 0 = sndCoord ℝ 0 := by rfl
private lemma d15_alpha_1 : d15_alpha_common 1 = sndCoord ℝ 1 := by rfl
private lemma d15_alpha_2 : d15_alpha_common 2 = fstCoord ℝ 1 := by rfl

end D15Common

/-! ### Table 6 (`(D^{15}+A_{1,1})^1`, `(2 | 3)`, `[a,β]=α`, `[a,γ]=β`, `[γ,γ]=b`) -/

section D15_1

/-- Table 6 (`L275`): `(D^{15}+A_{1,1})^1` of superdimension `(2 | 3)` with
`[a, β] = α`, `[a, γ] = β`, `[γ, γ] = b`. -/
@[instance_reducible]
def d15_1Lie : LieSuperalgebra ℝ (abelianGrading ℝ 2 3) := d15Lie 0 1

private noncomputable def d15_1_u :
    let _ := d15_1Lie
    Fin 2 → SuperExteriorSquare ℝ (abelianGrading ℝ 2 3) :=
  let _ := d15_1Lie
  ![superWedge (abelianGrading ℝ 2 3) (od ℝ 1) (od ℝ 1),
    superWedge (abelianGrading ℝ 2 3) (ev ℝ 0) (ev ℝ 1)]

private noncomputable def d15_1_v :
    let _ := d15_1Lie
    Fin 1 → SuperExteriorSquare ℝ (abelianGrading ℝ 2 3) :=
  let _ := d15_1Lie
  ![superWedge (abelianGrading ℝ 2 3) (ev ℝ 0) (od ℝ 0)]

private noncomputable def d15_1_s :
    let _ := d15_1Lie
    Fin 3 → SuperExteriorSquare ℝ (abelianGrading ℝ 2 3) :=
  let _ := d15_1Lie
  ![superWedge (abelianGrading ℝ 2 3) (ev ℝ 0) (od ℝ 1),
    superWedge (abelianGrading ℝ 2 3) (ev ℝ 0) (od ℝ 2),
    superWedge (abelianGrading ℝ 2 3) (od ℝ 2) (od ℝ 2)]

private lemma d15_1_u_0 :
    let _ := d15_1Lie
    d15_1_u 0 = superWedge (abelianGrading ℝ 2 3) (od ℝ 1) (od ℝ 1) :=
  let _ := d15_1Lie; rfl

private lemma d15_1_u_1 :
    let _ := d15_1Lie
    d15_1_u 1 = superWedge (abelianGrading ℝ 2 3) (ev ℝ 0) (ev ℝ 1) :=
  let _ := d15_1Lie; rfl

private lemma d15_1_v_0 :
    let _ := d15_1Lie
    d15_1_v 0 = superWedge (abelianGrading ℝ 2 3) (ev ℝ 0) (od ℝ 0) :=
  let _ := d15_1Lie; rfl

private lemma d15_1_s_0 :
    let _ := d15_1Lie
    d15_1_s 0 = superWedge (abelianGrading ℝ 2 3) (ev ℝ 0) (od ℝ 1) :=
  let _ := d15_1Lie; rfl

private lemma d15_1_s_1 :
    let _ := d15_1Lie
    d15_1_s 1 = superWedge (abelianGrading ℝ 2 3) (ev ℝ 0) (od ℝ 2) :=
  let _ := d15_1Lie; rfl

private lemma d15_1_s_2 :
    let _ := d15_1Lie
    d15_1_s 2 = superWedge (abelianGrading ℝ 2 3) (od ℝ 2) (od ℝ 2) :=
  let _ := d15_1Lie; rfl

private lemma d15_1_kappa_s0 :
    let _ := d15_1Lie
    exteriorKappa (abelianGrading ℝ 2 3) (d15_1_s 0) = od ℝ 0 := by
  let _ := d15_1Lie; dsimp only; rw [d15_1_s_0, exteriorKappa_superWedge]; exact d15_br_a_beta 0 1

private lemma d15_1_kappa_s1 :
    let _ := d15_1Lie
    exteriorKappa (abelianGrading ℝ 2 3) (d15_1_s 1) = od ℝ 1 := by
  let _ := d15_1Lie; dsimp only
  rw [d15_1_s_1, exteriorKappa_superWedge]; exact d15_br_a_gamma 0 1

private lemma d15_1_kappa_s2 :
    let _ := d15_1Lie
    exteriorKappa (abelianGrading ℝ 2 3) (d15_1_s 2) = ev ℝ 1 := by
  let _ := d15_1Lie; dsimp only; rw [d15_1_s_2, exteriorKappa_superWedge]
  simpa using d15_br_gamma_gamma 0 1

private lemma d15_1_u_ker (i : Fin 2) :
    let _ := d15_1Lie
    exteriorKappa (abelianGrading ℝ 2 3) (d15_1_u i) = 0 := by
  let _ := d15_1Lie; dsimp only
  rcases fin2_cases i with rfl | rfl
  · rw [d15_1_u_0, exteriorKappa_superWedge]; simpa using d15_br_beta_beta 0 1
  · rw [d15_1_u_1, exteriorKappa_superWedge]; exact d15_br_a_b 0 1

private lemma d15_1_v_ker (j : Fin 1) :
    let _ := d15_1Lie
    exteriorKappa (abelianGrading ℝ 2 3) (d15_1_v j) = 0 := by
  let _ := d15_1Lie; dsimp only
  obtain rfl := Fin.eq_zero j; rw [d15_1_v_0, exteriorKappa_superWedge]; exact d15_br_a_alpha 0 1

private noncomputable def d15_1_Phi :
    let _ := d15_1Lie
    Fin 2 → SuperExteriorSquare ℝ (abelianGrading ℝ 2 3) →ₗ[ℝ] ℝ :=
  let _ := d15_1Lie
  ![evenCocycleLift 0 d15_b01 (d15_b11 0 1) d15_1Lie
      (fun x y ↦ by rw [d15_1Lie, d15Lie, mkZeroEvenLieSuperalgebra_bracket]) 0
      (mkFormBilinear (fun u v ↦ u 1 * v 1 - u 0 * v 2 - u 2 * v 0)
        (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
        (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
        (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
        (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring))
      (fun _ _ ↦ by simp) (fun _ ↦ by simp) (fun _ _ ↦ by simp only [mkFormBilinear_apply]; ring)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp [mkFormBilinear_apply, d15_b01_apply]; ring),
    evenCocycleLift 0 d15_b01 (d15_b11 0 1) d15_1Lie
      (fun x y ↦ by rw [d15_1Lie, d15Lie, mkZeroEvenLieSuperalgebra_bracket])
      (mkFormBilinear (fun x y ↦ x 0 * y 1 - x 1 * y 0)
        (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
        (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
        (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
        (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring))
      (mkFormBilinear (fun u v ↦ (1 / 2 : ℝ) * (u 1 * v 2 + u 2 * v 1))
        (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
        (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
        (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
        (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring))
      (fun _ _ ↦ by simp only [mkFormBilinear_apply]; ring)
      (fun _ ↦ by simp only [mkFormBilinear_apply]; ring)
      (fun _ _ ↦ by simp only [mkFormBilinear_apply]; ring)
      (fun _ _ _ ↦ by simp)
      (fun _ _ _ ↦ by simp [mkFormBilinear_apply, d15_b11_apply, d15_b01_apply]; ring)]

private noncomputable def d15_1_Psi :
    let _ := d15_1Lie
    Fin 1 → SuperExteriorSquare ℝ (abelianGrading ℝ 2 3) →ₗ[ℝ] ℝ :=
  let _ := d15_1Lie; ![d15_Psi_common 0 1]

private lemma d15_1_hspan (x y : (Fin 2 → ℝ) × (Fin 3 → ℝ)) :
    let _ := d15_1Lie
    superWedge (abelianGrading ℝ 2 3) x y ∈
      Submodule.span ℝ (Set.range d15_1_u ∪ Set.range d15_1_v ∪ Set.range d15_1_s) := by
  let _ := d15_1Lie; dsimp only
  obtain ⟨h00, h02⟩ := d15_common_wedges 0 1
  have hba_zero : superWedge (abelianGrading ℝ 2 3) (ev ℝ 1) (od ℝ 0) = 0 := by
    have hjac := superWedge_jacobi (abelianGrading ℝ 2 3) (od ℝ 0)
      (od_mem_one ℝ 2) (od_mem_one ℝ 2)
    have h20 : d15_1Lie.bracket (od ℝ 2) (od ℝ 0) = 0 := by
      change (d15Lie 0 1).bracket (od ℝ 2) (od ℝ 0) = 0
      rw [bracket_skew (od_mem_one ℝ 2) (od_mem_one ℝ 0), d15_br_alpha_gamma]
      simp
    simp only [d15_br_gamma_gamma, one_smul, h20, map_zero, smul_zero, sub_self] at hjac
    exact hjac
  have hbb_zero : superWedge (abelianGrading ℝ 2 3) (ev ℝ 1) (od ℝ 1) = 0 := by
    have hjac := superWedge_jacobi (abelianGrading ℝ 2 3) (od ℝ 1)
      (od_mem_one ℝ 2) (od_mem_one ℝ 2)
    have h21 : d15_1Lie.bracket (od ℝ 2) (od ℝ 1) = 0 := by
      rw [bracket_skew (od_mem_one ℝ 2) (od_mem_one ℝ 1), d15_br_beta_gamma, smul_zero, neg_zero]
    simp only [d15_br_gamma_gamma, one_smul, h21, map_zero, smul_zero, sub_self] at hjac
    exact hjac
  have hbg_zero : superWedge (abelianGrading ℝ 2 3) (ev ℝ 1) (od ℝ 2) = 0 := by
    have hself := superWedge_bracket_self_self_eq_zero (abelianGrading ℝ 2 3) (od_mem_one ℝ 2)
    rw [d15_br_gamma_gamma, one_smul] at hself
    exact hself
  have h01 : superWedge (abelianGrading ℝ 2 3) (od ℝ 0) (od ℝ 1) = 0 := by
    have hjac := superWedge_jacobi (abelianGrading ℝ 2 3) (od ℝ 0)
      (ev_mem_zero ℝ 0) (od_mem_one ℝ 2)
    have h20 : d15_1Lie.bracket (od ℝ 2) (od ℝ 0) = 0 := by
      change (d15Lie 0 1).bracket (od ℝ 2) (od ℝ 0) = 0
      rw [bracket_skew (od_mem_one ℝ 2) (od_mem_one ℝ 0), d15_br_alpha_gamma]
      simp
    simp only [d15_br_a_gamma, h20, d15_br_a_alpha, map_zero, smul_zero, sub_self,
      superWedge_skew_oo _ (od_mem_one ℝ 1) (od_mem_one ℝ 0)] at hjac
    exact hjac
  have h12 : superWedge (abelianGrading ℝ 2 3) (od ℝ 1) (od ℝ 2) =
      (1 / 2 : ℝ) • d15_1_u 1 := by
    have hjac := superWedge_jacobi (abelianGrading ℝ 2 3) (od ℝ 2)
      (ev_mem_zero ℝ 0) (od_mem_one ℝ 2)
    rw [d15_br_a_gamma, d15_br_gamma_gamma, one_smul, koszulSign_zero_left, one_smul,
      superWedge_skew_oo _ (od_mem_one ℝ 2) (od_mem_one ℝ 1), ← d15_1_u_1] at hjac
    have h2 : (2 : ℝ) • superWedge (abelianGrading ℝ 2 3) (od ℝ 1) (od ℝ 2) = d15_1_u 1 := by
      rw [two_smul]
      conv_lhs => rhs; rw [hjac]
      exact add_sub_cancel _ _
    rw [← one_smul ℝ (superWedge _ (od ℝ 1) (od ℝ 2)),
      ← inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), mul_smul, h2]
    norm_num
  refine span_superWedge_of_ev_od (K := ℝ) (m := 2) (n := 3) _ ?_ ?_ ?_ x y
  · intro i j hij
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
    · omega
    · rw [← d15_1_u_1]; exact Submodule.subset_span (Or.inl (Or.inl ⟨1, rfl⟩))
    · omega
    · omega
  · intro i b
    rcases fin2_cases i with rfl | rfl <;> rcases fin3_cases b with rfl | rfl | rfl
    · rw [← d15_1_v_0]; exact Submodule.subset_span (Or.inl (Or.inr ⟨0, rfl⟩))
    · rw [← d15_1_s_0]; exact Submodule.subset_span (Or.inr ⟨0, rfl⟩)
    · rw [← d15_1_s_1]; exact Submodule.subset_span (Or.inr ⟨1, rfl⟩)
    · rw [hba_zero]; exact zero_mem _
    · rw [hbb_zero]; exact zero_mem _
    · rw [hbg_zero]; exact zero_mem _
  · intro a b hab
    rcases fin3_cases a with rfl | rfl | rfl <;> rcases fin3_cases b with rfl | rfl | rfl
    all_goals try omega
    · rw [h00]; exact zero_mem _
    · rw [h01]; exact zero_mem _
    · rw [h02, ← d15_1_u_0]; exact neg_mem (Submodule.subset_span (Or.inl (Or.inl ⟨0, rfl⟩)))
    · rw [← d15_1_u_0]; exact Submodule.subset_span (Or.inl (Or.inl ⟨0, rfl⟩))
    · rw [h12]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl (Or.inl ⟨1, rfl⟩)))
    · rw [← d15_1_s_2]; exact Submodule.subset_span (Or.inr ⟨2, rfl⟩)

private lemma d15_1_hα_s (l₁ l₂ : Fin 3) :
    let _ := d15_1Lie
    d15_alpha_common l₁ (exteriorKappa (abelianGrading ℝ 2 3) (d15_1_s l₂)) =
      if l₁ = l₂ then 1 else 0 := by
  let _ := d15_1Lie; dsimp only
  rcases fin3_cases l₁ with rfl | rfl | rfl <;> rcases fin3_cases l₂ with rfl | rfl | rfl
  · rw [d15_alpha_0, d15_1_kappa_s0]; simp
  · rw [d15_alpha_0, d15_1_kappa_s1]; simp
  · rw [d15_alpha_0, d15_1_kappa_s2]; simp
  · rw [d15_alpha_1, d15_1_kappa_s0]; simp
  · rw [d15_alpha_1, d15_1_kappa_s1]; simp
  · rw [d15_alpha_1, d15_1_kappa_s2]; simp
  · rw [d15_alpha_2, d15_1_kappa_s0]; simp
  · rw [d15_alpha_2, d15_1_kappa_s1]; simp
  · rw [d15_alpha_2, d15_1_kappa_s2]; simp

/-- Schur multiplier isomorphism `M((D^{15}+A_{1,1})^1) ≃ A(2 | 1)`. -/
noncomputable def d15_1_schurEquiv :
    let _ := d15_1Lie
    let _ := decompositionSchurMultiplier (abelianGrading ℝ 2 3)
    let _ := schurMultiplierLieSuperalgebra (abelianGrading ℝ 2 3)
    let _ := abelianModel ℝ 2 1
    LieSuperalgebra.Equiv ℝ (schurMultiplierGrading ℝ (abelianGrading ℝ 2 3))
      (abelianGrading ℝ 2 1) :=
  let _ := d15_1Lie
  schurBasisEquivAbelian (abelianGrading ℝ 2 3) d15_1_u d15_1_v d15_1_s
    d15_1_Phi d15_1_Psi d15_alpha_common
    (fun i ↦ by
      rcases fin2_cases i with rfl | rfl
      · rw [d15_1_u_0, show (0 : ZMod 2) = 1 + 1 by decide]
        exact superWedge_mem_grading (abelianGrading ℝ 2 3) (od_mem_one ℝ 1) (od_mem_one ℝ 1)
      · rw [d15_1_u_1, show (0 : ZMod 2) = 0 + 0 by decide]
        exact superWedge_mem_grading (abelianGrading ℝ 2 3)
          (ev_mem_zero ℝ 0) (ev_mem_zero ℝ 1))
    (fun j ↦ by
      obtain rfl := Fin.eq_zero j; rw [d15_1_v_0, show (1 : ZMod 2) = 0 + 1 by decide]
      exact superWedge_mem_grading (abelianGrading ℝ 2 3) (ev_mem_zero ℝ 0) (od_mem_one ℝ 0))
    d15_1_u_ker d15_1_v_ker d15_1_hspan
    (fun i₁ i₂ ↦ by
      rcases fin2_cases i₁ with rfl | rfl <;> rcases fin2_cases i₂ with rfl | rfl
      · change d15_1_Phi 0 (d15_1_u 0) = 1; rw [d15_1_u_0]
        change evenCocycleLift _ _ _ _ _ _ _ _ _ _ _ _ (superWedge _ _ _) = 1
        rw [evenCocycleLift_superWedge]; simp
      · change d15_1_Phi 0 (d15_1_u 1) = 0; rw [d15_1_u_1]
        change evenCocycleLift _ _ _ _ _ _ _ _ _ _ _ _ (superWedge _ _ _) = 0
        rw [evenCocycleLift_superWedge]; simp
      · change d15_1_Phi 1 (d15_1_u 0) = 0; rw [d15_1_u_0]
        change evenCocycleLift _ _ _ _ _ _ _ _ _ _ _ _ (superWedge _ _ _) = 0
        rw [evenCocycleLift_superWedge]; simp
      · change d15_1_Phi 1 (d15_1_u 1) = 1; rw [d15_1_u_1]
        change evenCocycleLift _ _ _ _ _ _ _ _ _ _ _ _ (superWedge _ _ _) = 1
        rw [evenCocycleLift_superWedge]; simp)
    (fun i j ↦ by
      obtain rfl := Fin.eq_zero j
      rcases fin2_cases i with rfl | rfl
      · change d15_1_Phi 0 (d15_1_v 0) = 0; rw [d15_1_v_0]
        change evenCocycleLift _ _ _ _ _ _ _ _ _ _ _ _ (superWedge _ _ _) = 0
        rw [evenCocycleLift_superWedge]; simp
      · change d15_1_Phi 1 (d15_1_v 0) = 0; rw [d15_1_v_0]
        change evenCocycleLift _ _ _ _ _ _ _ _ _ _ _ _ (superWedge _ _ _) = 0
        rw [evenCocycleLift_superWedge]; simp)
    (fun j i ↦ by
      obtain rfl := Fin.eq_zero j
      rcases fin2_cases i with rfl | rfl
      · change d15_1_Psi 0 (d15_1_u 0) = 0; rw [d15_1_u_0]
        change oddCocycleLift _ _ _ _ _ _ _ _ _ (superWedge _ _ _) = 0
        rw [oddCocycleLift_superWedge]; simp
      · change d15_1_Psi 0 (d15_1_u 1) = 0; rw [d15_1_u_1]
        change oddCocycleLift _ _ _ _ _ _ _ _ _ (superWedge _ _ _) = 0
        rw [oddCocycleLift_superWedge]; simp)
    (fun j₁ j₂ ↦ by
      obtain rfl := Fin.eq_zero j₁; obtain rfl := Fin.eq_zero j₂
      change d15_1_Psi 0 (d15_1_v 0) = 1; rw [d15_1_v_0]
      change oddCocycleLift _ _ _ _ _ _ _ _ _ (superWedge _ _ _) = 1
      rw [oddCocycleLift_superWedge]; simp)
    d15_1_hα_s

theorem d15_1_schurSuperDim :
    let _ := d15_1Lie
    schurSuperDim (abelianGrading ℝ 2 3) = (2, 1) :=
  let _ := d15_1Lie; schurSuperDim_eq_of_equiv _ d15_1_schurEquiv

theorem d15_1_schurDim :
    let _ := d15_1Lie
    schurDim (abelianGrading ℝ 2 3) = 3 :=
  let _ := d15_1Lie; schurDim_eq_of_equiv _ d15_1_schurEquiv

theorem d15_1_derivedSubmodule :
    let _ := d15_1Lie
    derivedSubmodule (abelianGrading ℝ 2 3) =
      Submodule.span ℝ {od ℝ 0, od ℝ 1, ev ℝ 1} := by
  let _ := d15_1Lie; dsimp only
  refine le_antisymm (d15_derived_subset 0 1) (Submodule.span_le.mpr ?_)
  rintro z (rfl | rfl | rfl)
  · rw [← d15_br_a_beta 0 1]; exact bracket_mem_derivedSubmodule _ _ _
  · rw [← d15_br_a_gamma 0 1]; exact bracket_mem_derivedSubmodule _ _ _
  · rw [← one_smul ℝ (ev ℝ 1 : (Fin 2 → ℝ) × (Fin 3 → ℝ)), ← d15_br_gamma_gamma 0 1]
    exact bracket_mem_derivedSubmodule _ _ _

theorem d15_1_finrank_derived :
    let _ := d15_1Lie
    Module.finrank ℝ ↥(derivedSubmodule (abelianGrading ℝ 2 3)) = 3 :=
  let _ := d15_1Lie
  finrank_derivedSubmodule_eq_of_schurBasis (abelianGrading ℝ 2 3)
    d15_1_u d15_1_v d15_1_s d15_alpha_common d15_1_u_ker d15_1_v_ker
    (fun l ↦ by
      rcases fin3_cases l with rfl | rfl | rfl
      · rw [d15_1_s_0, exteriorKappa_superWedge]; exact bracket_mem_derivedSubmodule _ _ _
      · rw [d15_1_s_1, exteriorKappa_superWedge]; exact bracket_mem_derivedSubmodule _ _ _
      · rw [d15_1_s_2, exteriorKappa_superWedge]; exact bracket_mem_derivedSubmodule _ _ _)
    d15_1_hspan d15_1_hα_s

theorem d15_1_hasNilpotencyClass :
    let _ := d15_1Lie
    HasNilpotencyClass (abelianGrading ℝ 2 3) 3 := by
  let _ := d15_1Lie; dsimp only
  have hmem1 : (od ℝ 1 : (Fin 2 → ℝ) × (Fin 3 → ℝ)) ∈
      derivedSubmodule (abelianGrading ℝ 2 3) := by
    rw [← d15_br_a_gamma 0 1]; exact bracket_mem_derivedSubmodule _ _ _
  refine hasNilpotencyClass_three_of_span (abelianGrading ℝ 2 3) d15_1_derivedSubmodule
    (s₃ := {od ℝ 0}) (fun a ha y ↦ ?_) (fun b hb ↦ ?_) (fun b hb y ↦ ?_)
    (Set.mem_singleton (od ℝ 0)) (od_ne_zero ℝ 0)
  · refine bracket_mem_submodule_of_ev_od (fun i ↦ ?_) (fun c ↦ ?_) y
    · rcases fin2_cases i with rfl | rfl
      · rcases ha with rfl | rfl | rfl
        · rw [bracket_skew (od_mem_one ℝ 0) (ev_mem_zero ℝ 0), koszulSign_zero_right, one_smul,
            d15_br_a_alpha, neg_zero]
          exact zero_mem _
        · rw [bracket_skew (od_mem_one ℝ 1) (ev_mem_zero ℝ 0), koszulSign_zero_right, one_smul,
            d15_br_a_beta]
          exact neg_mem (Submodule.subset_span (Set.mem_singleton _))
        · rw [bracket_skew (ev_mem_zero ℝ 1) (ev_mem_zero ℝ 0), d15_br_a_b, smul_zero, neg_zero]
          exact zero_mem _
      · rcases ha with rfl | rfl | rfl
        · rw [bracket_skew (od_mem_one ℝ 0) (ev_mem_zero ℝ 1), d15_br_b_any, smul_zero, neg_zero]
          exact zero_mem _
        · rw [bracket_skew (od_mem_one ℝ 1) (ev_mem_zero ℝ 1), d15_br_b_any, smul_zero, neg_zero]
          exact zero_mem _
        · rw [d15_br_b_any]; exact zero_mem _
    · rcases ha with rfl | rfl | rfl
      · rcases fin3_cases c with rfl | rfl | rfl
        · rw [d15_br_alpha_alpha]; exact zero_mem _
        · rw [d15_br_alpha_beta]; exact zero_mem _
        · rw [d15_br_alpha_gamma, neg_zero, zero_smul]; exact zero_mem _
      · rcases fin3_cases c with rfl | rfl | rfl
        · rw [bracket_skew (od_mem_one ℝ 1) (od_mem_one ℝ 0), d15_br_alpha_beta, smul_zero,
            neg_zero]
          exact zero_mem _
        · rw [d15_br_beta_beta, zero_smul]; exact zero_mem _
        · rw [d15_br_beta_gamma]; exact zero_mem _
      · rw [d15_br_b_any]; exact zero_mem _
  · rw [Set.mem_singleton_iff] at hb; subst hb
    have heq : d15_1Lie.bracket (od ℝ 1) (-ev ℝ 0) = (od ℝ 0 : (Fin 2 → ℝ) × (Fin 3 → ℝ)) := by
      rw [map_neg, bracket_skew (od_mem_one ℝ 1) (ev_mem_zero ℝ 0), koszulSign_zero_right,
        one_smul, d15_br_a_beta, neg_neg]
    rw [← heq]
    exact bracket_mem_bracketSubmodule _ hmem1 trivial
  · rw [Set.mem_singleton_iff] at hb; subst hb
    refine bracket_eq_zero_of_ev_od (fun i ↦ ?_) (fun c ↦ ?_) y
    · rcases fin2_cases i with rfl | rfl
      · rw [bracket_skew (od_mem_one ℝ 0) (ev_mem_zero ℝ 0), koszulSign_zero_right, one_smul,
          d15_br_a_alpha, neg_zero]
      · rw [bracket_skew (od_mem_one ℝ 0) (ev_mem_zero ℝ 1), d15_br_b_any, smul_zero, neg_zero]
    · rcases fin3_cases c with rfl | rfl | rfl
      · rw [d15_br_alpha_alpha]
      · rw [d15_br_alpha_beta]
      · rw [d15_br_alpha_gamma, neg_zero, zero_smul]

theorem d15_1_isNilpotent :
    let _ := d15_1Lie
    IsNilpotent (abelianGrading ℝ 2 3) :=
  let _ := d15_1Lie; d15_1_hasNilpotencyClass.isNilpotent

theorem d15_1_isMaximalClass :
    let _ := d15_1Lie
    IsMaximalClass (abelianGrading ℝ 2 3) :=
  let _ := d15_1Lie
  isMaximalClass_of_finrank (abelianGrading ℝ 2 3)
    (finrank_abelianGrading_zero ℝ 2 3) (finrank_abelianGrading_one ℝ 2 3) d15_1_finrank_derived rfl

theorem d15_1_sInvariant :
    let _ := d15_1Lie
    sInvariant (abelianGrading ℝ 2 3) = 7 := by
  let _ := d15_1Lie; dsimp only
  rw [sInvariant_eq_of_dim (abelianGrading ℝ 2 3)
    (finrank_abelianGrading_zero ℝ 2 3) (finrank_abelianGrading_one ℝ 2 3) d15_1_schurDim]
  norm_num

end D15_1

/-! ### Shared framework for `(D^{15}+A_{1,1})^{(2,3,4)}` (`cβ = 1`) -/

section D15_234Common

private lemma d15_234_wedges (cγ : ℝ) :
    let _ := d15Lie 1 cγ
    (superWedge (abelianGrading ℝ 2 3) (ev ℝ 0) (ev ℝ 1) = 0) ∧
    (superWedge (abelianGrading ℝ 2 3) (ev ℝ 1) (od ℝ 0) = 0) ∧
    (superWedge (abelianGrading ℝ 2 3) (ev ℝ 1) (od ℝ 1) = 0) ∧
    (superWedge (abelianGrading ℝ 2 3) (ev ℝ 1) (od ℝ 2) = 0) ∧
    (superWedge (abelianGrading ℝ 2 3) (od ℝ 0) (od ℝ 1) = 0) ∧
    (superWedge (abelianGrading ℝ 2 3) (od ℝ 1) (od ℝ 2) = 0) := by
  let _ := d15Lie 1 cγ; dsimp only
  have hba : superWedge (abelianGrading ℝ 2 3) (ev ℝ 1) (od ℝ 0) = 0 := by
    have hjac := superWedge_jacobi (abelianGrading ℝ 2 3) (od ℝ 0)
      (od_mem_one ℝ 0) (od_mem_one ℝ 2)
    have h20 : (d15Lie 1 cγ).bracket (od ℝ 2) (od ℝ 0) =
        -(ev ℝ 1 : (Fin 2 → ℝ) × (Fin 3 → ℝ)) := by
      rw [bracket_skew (od_mem_one ℝ 2) (od_mem_one ℝ 0), koszulSign_one_one, Units.neg_smul,
        one_smul, neg_neg, d15_br_alpha_gamma, neg_one_smul]
    simp only [d15_br_alpha_gamma, d15_br_alpha_alpha, h20, neg_one_smul, map_neg,
      LinearMap.neg_apply, map_zero, smul_zero, sub_zero,
      superWedge_skew_oe _ (od_mem_one ℝ 0) (ev_mem_zero ℝ 1), neg_neg] at hjac
    exact superWedge_eq_zero_of_eq_neg _ (neg_eq_iff_eq_neg.mp hjac)
  have hbb : superWedge (abelianGrading ℝ 2 3) (ev ℝ 1) (od ℝ 1) = 0 := by
    have hself := superWedge_bracket_self_self_eq_zero (abelianGrading ℝ 2 3) (od_mem_one ℝ 1)
    rw [d15_br_beta_beta, one_smul] at hself
    exact hself
  have hbg : superWedge (abelianGrading ℝ 2 3) (ev ℝ 1) (od ℝ 2) = 0 := by
    have hjac := superWedge_jacobi (abelianGrading ℝ 2 3) (od ℝ 2)
      (od_mem_one ℝ 1) (od_mem_one ℝ 1)
    rw [d15_br_beta_beta, d15_br_beta_gamma, one_smul, map_zero, smul_zero, sub_self] at hjac
    exact hjac
  have h1 : superWedge (abelianGrading ℝ 2 3) (ev ℝ 0) (ev ℝ 1) =
      (2 : ℝ) • superWedge (abelianGrading ℝ 2 3) (od ℝ 0) (od ℝ 1) := by
    have hjac := superWedge_jacobi (abelianGrading ℝ 2 3) (od ℝ 1)
      (ev_mem_zero ℝ 0) (od_mem_one ℝ 1)
    rw [d15_br_a_beta, d15_br_beta_beta, one_smul, koszulSign_zero_left, one_smul,
      superWedge_skew_oo _ (od_mem_one ℝ 1) (od_mem_one ℝ 0)] at hjac
    rw [eq_add_of_sub_eq hjac.symm, two_smul]
  have h2 : superWedge (abelianGrading ℝ 2 3) (od ℝ 0) (od ℝ 1) =
      -superWedge (abelianGrading ℝ 2 3) (ev ℝ 0) (ev ℝ 1) := by
    have hjac := superWedge_jacobi (abelianGrading ℝ 2 3) (od ℝ 0)
      (ev_mem_zero ℝ 0) (od_mem_one ℝ 2)
    have h20 : (d15Lie 1 cγ).bracket (od ℝ 2) (od ℝ 0) =
        -(ev ℝ 1 : (Fin 2 → ℝ) × (Fin 3 → ℝ)) := by
      rw [bracket_skew (od_mem_one ℝ 2) (od_mem_one ℝ 0), koszulSign_one_one, Units.neg_smul,
        one_smul, neg_neg, d15_br_alpha_gamma, neg_one_smul]
    simp only [d15_br_a_gamma, h20, d15_br_a_alpha, map_neg, map_zero, smul_zero, sub_zero,
      superWedge_skew_oo _ (od_mem_one ℝ 1) (od_mem_one ℝ 0)] at hjac
    exact hjac
  have h01 : superWedge (abelianGrading ℝ 2 3) (od ℝ 0) (od ℝ 1) = 0 := by
    have h3 : (3 : ℝ) • superWedge (abelianGrading ℝ 2 3) (od ℝ 0) (od ℝ 1) = 0 := by
      have hcomb := h2
      rw [h1] at hcomb
      rw [show (3 : ℝ) = 1 + 2 by norm_num, add_smul, one_smul]
      conv_lhs => lhs; rw [hcomb]
      exact neg_add_cancel _
    rw [← one_smul ℝ (superWedge _ (od ℝ 0) (od ℝ 1)),
      ← inv_mul_cancel₀ (by norm_num : (3 : ℝ) ≠ 0), mul_smul, h3, smul_zero]
  have hab : superWedge (abelianGrading ℝ 2 3) (ev ℝ 0) (ev ℝ 1) = 0 := by
    rw [h1, h01, smul_zero]
  have h12 : superWedge (abelianGrading ℝ 2 3) (od ℝ 1) (od ℝ 2) = 0 := by
    have hjac := superWedge_jacobi (abelianGrading ℝ 2 3) (od ℝ 2)
      (ev_mem_zero ℝ 0) (od_mem_one ℝ 2)
    rw [d15_br_a_gamma, d15_br_gamma_gamma, map_smul, hab, smul_zero, zero_sub,
      koszulSign_zero_left, one_smul,
      superWedge_skew_oo _ (od_mem_one ℝ 2) (od_mem_one ℝ 1)] at hjac
    exact superWedge_eq_zero_of_eq_neg _ hjac
  exact ⟨hab, hba, hbb, hbg, h01, h12⟩

private lemma d15_234_hspan (cγ : ℝ)
    (u : let _ := d15Lie 1 cγ
      Fin 1 → SuperExteriorSquare ℝ (abelianGrading ℝ 2 3))
    (hgg : let _ := d15Lie 1 cγ
      superWedge (abelianGrading ℝ 2 3) (od ℝ 2) (od ℝ 2) ∈
        Submodule.span ℝ {u 0, superWedge (abelianGrading ℝ 2 3) (od ℝ 1) (od ℝ 1)})
    (x y : (Fin 2 → ℝ) × (Fin 3 → ℝ)) :
    let _ := d15Lie 1 cγ
    let v : Fin 1 → SuperExteriorSquare ℝ (abelianGrading ℝ 2 3) :=
      ![superWedge (abelianGrading ℝ 2 3) (ev ℝ 0) (od ℝ 0)]
    let s : Fin 3 → SuperExteriorSquare ℝ (abelianGrading ℝ 2 3) :=
      ![superWedge (abelianGrading ℝ 2 3) (ev ℝ 0) (od ℝ 1),
        superWedge (abelianGrading ℝ 2 3) (ev ℝ 0) (od ℝ 2),
        superWedge (abelianGrading ℝ 2 3) (od ℝ 1) (od ℝ 1)]
    superWedge (abelianGrading ℝ 2 3) x y ∈
      Submodule.span ℝ (Set.range u ∪ Set.range v ∪ Set.range s) := by
  let _ := d15Lie 1 cγ; dsimp only
  obtain ⟨h00, h02⟩ := d15_common_wedges 1 cγ
  obtain ⟨hab, hba, hbb, hbg, h01, h12⟩ := d15_234_wedges cγ
  have hspan_sub :
      Submodule.span ℝ {u 0, superWedge (abelianGrading ℝ 2 3) (od ℝ 1) (od ℝ 1)} ≤
      Submodule.span ℝ (Set.range u ∪
        Set.range ![superWedge (abelianGrading ℝ 2 3) (ev ℝ 0) (od ℝ 0)] ∪
        Set.range ![superWedge (abelianGrading ℝ 2 3) (ev ℝ 0) (od ℝ 1),
          superWedge (abelianGrading ℝ 2 3) (ev ℝ 0) (od ℝ 2),
          superWedge (abelianGrading ℝ 2 3) (od ℝ 1) (od ℝ 1)]) := by
    rw [Submodule.span_le]
    rintro z (rfl | hz)
    · exact Submodule.subset_span (Or.inl (Or.inl ⟨0, rfl⟩))
    · rw [Set.mem_singleton_iff] at hz; subst hz
      exact Submodule.subset_span (Or.inr ⟨2, rfl⟩)
  refine span_superWedge_of_ev_od (K := ℝ) (m := 2) (n := 3) _ ?_ ?_ ?_ x y
  · intro i j hij
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
    · omega
    · rw [hab]; exact zero_mem _
    · omega
    · omega
  · intro i b
    rcases fin2_cases i with rfl | rfl <;> rcases fin3_cases b with rfl | rfl | rfl
    · exact Submodule.subset_span (Or.inl (Or.inr ⟨0, rfl⟩))
    · exact Submodule.subset_span (Or.inr ⟨0, rfl⟩)
    · exact Submodule.subset_span (Or.inr ⟨1, rfl⟩)
    · rw [hba]; exact zero_mem _
    · rw [hbb]; exact zero_mem _
    · rw [hbg]; exact zero_mem _
  · intro a b hab'
    rcases fin3_cases a with rfl | rfl | rfl <;> rcases fin3_cases b with rfl | rfl | rfl
    all_goals try omega
    · rw [h00]; exact zero_mem _
    · rw [h01]; exact zero_mem _
    · rw [h02]; exact neg_mem (Submodule.subset_span (Or.inr ⟨2, rfl⟩))
    · exact Submodule.subset_span (Or.inr ⟨2, rfl⟩)
    · rw [h12]; exact zero_mem _
    · exact hspan_sub hgg

private noncomputable def d15_234_Phi (cγ k : ℝ) :
    let _ := d15Lie 1 cγ
    Fin 1 → SuperExteriorSquare ℝ (abelianGrading ℝ 2 3) →ₗ[ℝ] ℝ :=
  let _ := d15Lie 1 cγ
  ![evenCocycleLift 0 d15_b01 (d15_b11 1 cγ) (d15Lie 1 cγ)
    (fun x y ↦ by rw [d15Lie, mkZeroEvenLieSuperalgebra_bracket]) 0
    (mkFormBilinear (fun u v ↦ k * (u 2 * v 2))
      (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
      (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
      (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
      (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring))
    (fun _ _ ↦ by simp) (fun _ ↦ by simp) (fun _ _ ↦ by simp only [mkFormBilinear_apply]; ring)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp [mkFormBilinear_apply, d15_b01_apply])]

private noncomputable def d15_234_schurEquiv_of (cγ k : ℝ)
    (u : let _ := d15Lie 1 cγ
      Fin 1 → SuperExteriorSquare ℝ (abelianGrading ℝ 2 3))
    (hu_grade :
      let _ := d15Lie 1 cγ; ∀ i, u i ∈ superExteriorGrading (abelianGrading ℝ 2 3) 0)
    (hu_ker : let _ := d15Lie 1 cγ; ∀ i, exteriorKappa (abelianGrading ℝ 2 3) (u i) = 0)
    (hgg : let _ := d15Lie 1 cγ
      superWedge (abelianGrading ℝ 2 3) (od ℝ 2) (od ℝ 2) ∈
        Submodule.span ℝ {u 0, superWedge (abelianGrading ℝ 2 3) (od ℝ 1) (od ℝ 1)})
    (hPhi_u : let _ := d15Lie 1 cγ; d15_234_Phi cγ k 0 (u 0) = 1)
    (hPsi_u : let _ := d15Lie 1 cγ; d15_Psi_common 1 cγ (u 0) = 0) :
    let _ := d15Lie 1 cγ
    let _ := decompositionSchurMultiplier (abelianGrading ℝ 2 3)
    let _ := schurMultiplierLieSuperalgebra (abelianGrading ℝ 2 3)
    let _ := abelianModel ℝ 1 1
    LieSuperalgebra.Equiv ℝ (schurMultiplierGrading ℝ (abelianGrading ℝ 2 3))
      (abelianGrading ℝ 1 1) :=
  let _ := d15Lie 1 cγ
  let v : Fin 1 → SuperExteriorSquare ℝ (abelianGrading ℝ 2 3) :=
    ![superWedge (abelianGrading ℝ 2 3) (ev ℝ 0) (od ℝ 0)]
  let s : Fin 3 → SuperExteriorSquare ℝ (abelianGrading ℝ 2 3) :=
    ![superWedge (abelianGrading ℝ 2 3) (ev ℝ 0) (od ℝ 1),
      superWedge (abelianGrading ℝ 2 3) (ev ℝ 0) (od ℝ 2),
      superWedge (abelianGrading ℝ 2 3) (od ℝ 1) (od ℝ 1)]
  schurBasisEquivAbelian (abelianGrading ℝ 2 3) u v s
    (d15_234_Phi cγ k) ![d15_Psi_common 1 cγ] d15_alpha_common hu_grade
    (fun j ↦ by
      obtain rfl := Fin.eq_zero j
      rw [show (1 : ZMod 2) = 0 + 1 by decide]
      exact superWedge_mem_grading (abelianGrading ℝ 2 3) (ev_mem_zero ℝ 0) (od_mem_one ℝ 0))
    hu_ker
    (fun j ↦ by
      obtain rfl := Fin.eq_zero j
      change exteriorKappa _ (superWedge _ (ev ℝ 0) (od ℝ 0)) = 0
      rw [exteriorKappa_superWedge]; exact d15_br_a_alpha 1 cγ)
    (d15_234_hspan cγ u hgg)
    (fun i₁ i₂ ↦ by obtain rfl := Fin.eq_zero i₁; obtain rfl := Fin.eq_zero i₂; exact hPhi_u)
    (fun i j ↦ by
      obtain rfl := Fin.eq_zero i; obtain rfl := Fin.eq_zero j
      change d15_234_Phi cγ k 0 (superWedge _ (ev ℝ 0) (od ℝ 0)) = 0
      change evenCocycleLift _ _ _ _ _ _ _ _ _ _ _ _ (superWedge _ _ _) = 0
      rw [evenCocycleLift_superWedge]; simp)
    (fun j i ↦ by
      obtain rfl := Fin.eq_zero j; obtain rfl := Fin.eq_zero i
      exact hPsi_u)
    (fun j₁ j₂ ↦ by
      obtain rfl := Fin.eq_zero j₁; obtain rfl := Fin.eq_zero j₂
      change d15_Psi_common 1 cγ (superWedge _ (ev ℝ 0) (od ℝ 0)) = 1
      change oddCocycleLift _ _ _ _ _ _ _ _ _ (superWedge _ _ _) = 1
      rw [oddCocycleLift_superWedge]; simp)
    (fun l₁ l₂ ↦ by
      rcases fin3_cases l₁ with rfl | rfl | rfl <;> rcases fin3_cases l₂ with rfl | rfl | rfl
      · dsimp [s]; rw [d15_alpha_0, exteriorKappa_superWedge, d15_br_a_beta]; simp
      · dsimp [s]; rw [d15_alpha_0, exteriorKappa_superWedge, d15_br_a_gamma]; simp
      · dsimp [s]; rw [d15_alpha_0, exteriorKappa_superWedge, d15_br_beta_beta]; simp
      · dsimp [s]; rw [d15_alpha_1, exteriorKappa_superWedge, d15_br_a_beta]; simp
      · dsimp [s]; rw [d15_alpha_1, exteriorKappa_superWedge, d15_br_a_gamma]; simp
      · dsimp [s]; rw [d15_alpha_1, exteriorKappa_superWedge, d15_br_beta_beta]; simp
      · dsimp [s]; rw [d15_alpha_2, exteriorKappa_superWedge, d15_br_a_beta]; simp
      · dsimp [s]; rw [d15_alpha_2, exteriorKappa_superWedge, d15_br_a_gamma]; simp
      · dsimp [s]; rw [d15_alpha_2, exteriorKappa_superWedge, d15_br_beta_beta]; simp)

private lemma d15_234_derivedSubmodule (cγ : ℝ) :
    let _ := d15Lie 1 cγ
    derivedSubmodule (abelianGrading ℝ 2 3) =
      Submodule.span ℝ {od ℝ 0, od ℝ 1, ev ℝ 1} := by
  let _ := d15Lie 1 cγ; dsimp only
  refine le_antisymm (d15_derived_subset 1 cγ) (Submodule.span_le.mpr ?_)
  rintro z (rfl | rfl | rfl)
  · rw [← d15_br_a_beta 1 cγ]; exact bracket_mem_derivedSubmodule _ _ _
  · rw [← d15_br_a_gamma 1 cγ]; exact bracket_mem_derivedSubmodule _ _ _
  · rw [← one_smul ℝ (ev ℝ 1 : (Fin 2 → ℝ) × (Fin 3 → ℝ)), ← d15_br_beta_beta 1 cγ]
    exact bracket_mem_derivedSubmodule _ _ _

private lemma d15_234_finrank_derived (cγ : ℝ) :
    let _ := d15Lie 1 cγ
    Module.finrank ℝ ↥(derivedSubmodule (abelianGrading ℝ 2 3)) = 3 := by
  let _ := d15Lie 1 cγ; dsimp only
  have hlin :
      LinearIndependent ℝ ![ (od ℝ 0 : (Fin 2 → ℝ) × (Fin 3 → ℝ)), od ℝ 1, ev ℝ 1 ] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hi := congrArg (d15_alpha_common i) hc
    rw [map_sum, map_zero] at hi
    rcases fin3_cases i with rfl | rfl | rfl <;>
      simpa [d15_alpha_0, d15_alpha_1, d15_alpha_2, Fin.sum_univ_three] using hi
  have hset : ({od ℝ 0, od ℝ 1, ev ℝ 1} : Set ((Fin 2 → ℝ) × (Fin 3 → ℝ))) =
      Set.range ![ (od ℝ 0 : (Fin 2 → ℝ) × (Fin 3 → ℝ)), od ℝ 1, ev ℝ 1 ] := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    · rintro ⟨i, rfl⟩
      rcases fin3_cases i with rfl | rfl | rfl <;> simp
  rw [d15_234_derivedSubmodule cγ, hset, finrank_span_eq_card hlin, Fintype.card_fin]

private lemma d15_234_hasNilpotencyClass (cγ : ℝ) :
    let _ := d15Lie 1 cγ
    HasNilpotencyClass (abelianGrading ℝ 2 3) 4 := by
  let _ := d15Lie 1 cγ; dsimp only
  have hmem1 :
      (od ℝ 1 : (Fin 2 → ℝ) × (Fin 3 → ℝ)) ∈ derivedSubmodule (abelianGrading ℝ 2 3) := by
    rw [← d15_br_a_gamma 1 cγ]; exact bracket_mem_derivedSubmodule _ _ _
  have h0_eq : (d15Lie 1 cγ).bracket (od ℝ 1) (-ev ℝ 0) =
      (od ℝ 0 : (Fin 2 → ℝ) × (Fin 3 → ℝ)) := by
    rw [map_neg, bracket_skew (od_mem_one ℝ 1) (ev_mem_zero ℝ 0), koszulSign_zero_right,
      one_smul, d15_br_a_beta, neg_neg]
  have h1_eq : (d15Lie 1 cγ).bracket (od ℝ 0) (-od ℝ 2) =
      (ev ℝ 1 : (Fin 2 → ℝ) × (Fin 3 → ℝ)) := by
    rw [map_neg, d15_br_alpha_gamma, neg_one_smul, neg_neg]
  have hmem0_lcs3 : (od ℝ 0 : (Fin 2 → ℝ) × (Fin 3 → ℝ)) ∈
      lowerCentralSeries (abelianGrading ℝ 2 3) 3 := by
    rw [lowerCentralSeries_add_one _ 2 (by decide), lowerCentralSeries_two, ← h0_eq]
    exact bracket_mem_bracketSubmodule _ hmem1 trivial
  refine hasNilpotencyClass_four_of_span (abelianGrading ℝ 2 3) (d15_234_derivedSubmodule cγ)
    (s₃ := {od ℝ 0, ev ℝ 1}) (s₄ := {ev ℝ 1})
    (fun a ha y ↦ ?_) (fun b hb ↦ ?_) (fun b hb y ↦ ?_) (fun c hc ↦ ?_) (fun c hc y ↦ ?_)
    (Set.mem_singleton (ev ℝ 1)) (ev_ne_zero ℝ 1)
  · refine bracket_mem_submodule_of_ev_od (fun i ↦ ?_) (fun c ↦ ?_) y
    · rcases fin2_cases i with rfl | rfl
      · rcases ha with rfl | rfl | rfl
        · rw [bracket_skew (od_mem_one ℝ 0) (ev_mem_zero ℝ 0), koszulSign_zero_right, one_smul,
            d15_br_a_alpha, neg_zero]
          exact zero_mem _
        · rw [bracket_skew (od_mem_one ℝ 1) (ev_mem_zero ℝ 0), koszulSign_zero_right, one_smul,
            d15_br_a_beta]
          exact neg_mem (Submodule.subset_span (Set.mem_insert _ _))
        · rw [bracket_skew (ev_mem_zero ℝ 1) (ev_mem_zero ℝ 0), d15_br_a_b, smul_zero, neg_zero]
          exact zero_mem _
      · rcases ha with rfl | rfl | rfl
        · rw [bracket_skew (od_mem_one ℝ 0) (ev_mem_zero ℝ 1), d15_br_b_any, smul_zero, neg_zero]
          exact zero_mem _
        · rw [bracket_skew (od_mem_one ℝ 1) (ev_mem_zero ℝ 1), d15_br_b_any, smul_zero, neg_zero]
          exact zero_mem _
        · rw [d15_br_b_any]; exact zero_mem _
    · rcases ha with rfl | rfl | rfl
      · rcases fin3_cases c with rfl | rfl | rfl
        · rw [d15_br_alpha_alpha]; exact zero_mem _
        · rw [d15_br_alpha_beta]; exact zero_mem _
        · rw [d15_br_alpha_gamma, neg_one_smul]
          exact neg_mem (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      · rcases fin3_cases c with rfl | rfl | rfl
        · rw [bracket_skew (od_mem_one ℝ 1) (od_mem_one ℝ 0), d15_br_alpha_beta, smul_zero,
            neg_zero]
          exact zero_mem _
        · rw [d15_br_beta_beta, one_smul]
          exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
        · rw [d15_br_beta_gamma]; exact zero_mem _
      · rw [d15_br_b_any]; exact zero_mem _
  · rcases hb with rfl | rfl
    · rw [← h0_eq]
      exact bracket_mem_bracketSubmodule _ hmem1 trivial
    · rw [← one_smul ℝ (ev ℝ 1 : (Fin 2 → ℝ) × (Fin 3 → ℝ)), ← d15_br_beta_beta 1 cγ]
      exact bracket_mem_bracketSubmodule _ hmem1 trivial
  · refine bracket_mem_submodule_of_ev_od (fun i ↦ ?_) (fun c ↦ ?_) y
    · rcases fin2_cases i with rfl | rfl
      · rcases hb with rfl | rfl
        · rw [bracket_skew (od_mem_one ℝ 0) (ev_mem_zero ℝ 0), koszulSign_zero_right, one_smul,
            d15_br_a_alpha, neg_zero]
          exact zero_mem _
        · rw [bracket_skew (ev_mem_zero ℝ 1) (ev_mem_zero ℝ 0), d15_br_a_b, smul_zero, neg_zero]
          exact zero_mem _
      · rcases hb with rfl | rfl
        · rw [bracket_skew (od_mem_one ℝ 0) (ev_mem_zero ℝ 1), d15_br_b_any, smul_zero, neg_zero]
          exact zero_mem _
        · rw [d15_br_b_any]; exact zero_mem _
    · rcases hb with rfl | rfl
      · rcases fin3_cases c with rfl | rfl | rfl
        · rw [d15_br_alpha_alpha]; exact zero_mem _
        · rw [d15_br_alpha_beta]; exact zero_mem _
        · rw [d15_br_alpha_gamma, neg_one_smul]
          exact neg_mem (Submodule.subset_span (Set.mem_singleton _))
      · rw [d15_br_b_any]; exact zero_mem _
  · rw [Set.mem_singleton_iff] at hc; subst hc
    rw [← h1_eq]
    exact bracket_mem_bracketSubmodule _ hmem0_lcs3 trivial
  · rw [Set.mem_singleton_iff] at hc; subst hc
    exact d15_br_b_any 1 cγ y

end D15_234Common

/-! ### Table 6 (`(D^{15}+A_{1,1})^2`, `(2 | 3)`, `[a,β]=α`, `[a,γ]=β`, `[β,β]=b`, `[α,γ]=-b`) -/

section D15_2

/-- Table 6 (`L277-278`): `(D^{15}+A_{1,1})^2` of superdimension `(2 | 3)` with `[a, β] = α`,
`[a, γ] = β`, `[β, β] = b`, `[α, γ] = -b` (typo `[a, γ] = -b` repaired). -/
@[instance_reducible]
def d15_2Lie : LieSuperalgebra ℝ (abelianGrading ℝ 2 3) := d15Lie 1 0

private noncomputable def d15_2_u :
    let _ := d15_2Lie
    Fin 1 → SuperExteriorSquare ℝ (abelianGrading ℝ 2 3) :=
  let _ := d15_2Lie
  ![superWedge (abelianGrading ℝ 2 3) (od ℝ 2) (od ℝ 2)]

private lemma d15_2_u_0 :
    let _ := d15_2Lie
    d15_2_u 0 = superWedge (abelianGrading ℝ 2 3) (od ℝ 2) (od ℝ 2) :=
  let _ := d15_2Lie; rfl

/-- Schur multiplier isomorphism `M((D^{15}+A_{1,1})^2) ≃ A(1 | 1)`. -/
noncomputable def d15_2_schurEquiv :
    let _ := d15_2Lie
    let _ := decompositionSchurMultiplier (abelianGrading ℝ 2 3)
    let _ := schurMultiplierLieSuperalgebra (abelianGrading ℝ 2 3)
    let _ := abelianModel ℝ 1 1
    LieSuperalgebra.Equiv ℝ (schurMultiplierGrading ℝ (abelianGrading ℝ 2 3))
      (abelianGrading ℝ 1 1) :=
  let _ := d15_2Lie
  d15_234_schurEquiv_of 0 1 d15_2_u
    (fun i ↦ by
      obtain rfl := Fin.eq_zero i
      rw [d15_2_u_0, show (0 : ZMod 2) = 1 + 1 by decide]
      exact superWedge_mem_grading (abelianGrading ℝ 2 3) (od_mem_one ℝ 2) (od_mem_one ℝ 2))
    (fun i ↦ by
      obtain rfl := Fin.eq_zero i
      rw [d15_2_u_0, exteriorKappa_superWedge]
      simpa using d15_br_gamma_gamma 1 0)
    (by rw [d15_2_u_0]; exact Submodule.subset_span (Set.mem_insert _ _))
    (by
      rw [d15_2_u_0]
      change evenCocycleLift _ _ _ _ _ _ _ _ _ _ _ _ (superWedge _ _ _) = 1
      rw [evenCocycleLift_superWedge]; simp)
    (by
      rw [d15_2_u_0]
      change oddCocycleLift _ _ _ _ _ _ _ _ _ (superWedge _ _ _) = 0
      rw [oddCocycleLift_superWedge]; simp)

theorem d15_2_schurSuperDim :
    let _ := d15_2Lie
    schurSuperDim (abelianGrading ℝ 2 3) = (1, 1) :=
  let _ := d15_2Lie; schurSuperDim_eq_of_equiv _ d15_2_schurEquiv

theorem d15_2_schurDim :
    let _ := d15_2Lie
    schurDim (abelianGrading ℝ 2 3) = 2 :=
  let _ := d15_2Lie; schurDim_eq_of_equiv _ d15_2_schurEquiv

theorem d15_2_derivedSubmodule :
    let _ := d15_2Lie
    derivedSubmodule (abelianGrading ℝ 2 3) =
      Submodule.span ℝ {od ℝ 0, od ℝ 1, ev ℝ 1} :=
  d15_234_derivedSubmodule 0

theorem d15_2_finrank_derived :
    let _ := d15_2Lie
    Module.finrank ℝ ↥(derivedSubmodule (abelianGrading ℝ 2 3)) = 3 :=
  d15_234_finrank_derived 0

theorem d15_2_hasNilpotencyClass :
    let _ := d15_2Lie
    HasNilpotencyClass (abelianGrading ℝ 2 3) 4 :=
  d15_234_hasNilpotencyClass 0

theorem d15_2_isNilpotent :
    let _ := d15_2Lie
    IsNilpotent (abelianGrading ℝ 2 3) :=
  let _ := d15_2Lie; d15_2_hasNilpotencyClass.isNilpotent

theorem d15_2_isMaximalClass :
    let _ := d15_2Lie
    IsMaximalClass (abelianGrading ℝ 2 3) :=
  let _ := d15_2Lie
  isMaximalClass_of_finrank (abelianGrading ℝ 2 3)
    (finrank_abelianGrading_zero ℝ 2 3) (finrank_abelianGrading_one ℝ 2 3) d15_2_finrank_derived rfl

theorem d15_2_isStrictMaximalClass :
    let _ := d15_2Lie
    IsStrictMaximalClass (abelianGrading ℝ 2 3) :=
  let _ := d15_2Lie
  isStrictMaximalClass_of_class (abelianGrading ℝ 2 3)
    (finrank_abelianGrading_zero ℝ 2 3) (finrank_abelianGrading_one ℝ 2 3)
    d15_2_hasNilpotencyClass rfl

theorem d15_2_sInvariant :
    let _ := d15_2Lie
    sInvariant (abelianGrading ℝ 2 3) = 8 := by
  let _ := d15_2Lie; dsimp only
  rw [sInvariant_eq_of_dim (abelianGrading ℝ 2 3)
    (finrank_abelianGrading_zero ℝ 2 3) (finrank_abelianGrading_one ℝ 2 3) d15_2_schurDim]
  norm_num

end D15_2

/-! ### Table 6 (`(D^{15}+A_{1,1})^3`, `[a,β]=α`, `[a,γ]=β`, `[β,β]=b`, `[γ,γ]=b`, `[α,γ]=-b`) -/

section D15_3

/-- Table 6 (`L280-281`): `(D^{15}+A_{1,1})^3` of superdimension `(2 | 3)` with `[a, β] = α`,
`[a, γ] = β`, `[β, β] = b`, `[γ, γ] = b`, `[α, γ] = -b`. -/
@[instance_reducible]
def d15_3Lie : LieSuperalgebra ℝ (abelianGrading ℝ 2 3) := d15Lie 1 1

theorem d15_3Lie_bracket (x y : (Fin 2 → ℝ) × (Fin 3 → ℝ)) :
    d15_3Lie.bracket x y = (d15Lie 1 1).bracket x y := by
  rw [d15_3Lie]

private noncomputable def d15_3_u :
    let _ := d15_3Lie
    Fin 1 → SuperExteriorSquare ℝ (abelianGrading ℝ 2 3) :=
  let _ := d15_3Lie
  ![superWedge (abelianGrading ℝ 2 3) (od ℝ 1) (od ℝ 1) -
    superWedge (abelianGrading ℝ 2 3) (od ℝ 2) (od ℝ 2)]

private lemma d15_3_u_0 :
    let _ := d15_3Lie
    d15_3_u 0 = superWedge (abelianGrading ℝ 2 3) (od ℝ 1) (od ℝ 1) -
      superWedge (abelianGrading ℝ 2 3) (od ℝ 2) (od ℝ 2) :=
  let _ := d15_3Lie; rfl

/-- Schur multiplier isomorphism `M((D^{15}+A_{1,1})^3) ≃ A(1 | 1)`. -/
noncomputable def d15_3_schurEquiv :
    let _ := d15_3Lie
    let _ := decompositionSchurMultiplier (abelianGrading ℝ 2 3)
    let _ := schurMultiplierLieSuperalgebra (abelianGrading ℝ 2 3)
    let _ := abelianModel ℝ 1 1
    LieSuperalgebra.Equiv ℝ (schurMultiplierGrading ℝ (abelianGrading ℝ 2 3))
      (abelianGrading ℝ 1 1) :=
  let _ := d15_3Lie
  d15_234_schurEquiv_of 1 (-1) d15_3_u
    (fun i ↦ by
      obtain rfl := Fin.eq_zero i
      rw [d15_3_u_0, show (0 : ZMod 2) = 1 + 1 by decide]
      exact sub_mem
        (superWedge_mem_grading (abelianGrading ℝ 2 3) (od_mem_one ℝ 1) (od_mem_one ℝ 1))
        (superWedge_mem_grading (abelianGrading ℝ 2 3) (od_mem_one ℝ 2) (od_mem_one ℝ 2)))
    (fun i ↦ by
      obtain rfl := Fin.eq_zero i
      rw [d15_3_u_0, map_sub, exteriorKappa_superWedge, exteriorKappa_superWedge]
      rw [show (d15Lie 1 1).bracket (od ℝ 1) (od ℝ 1) = (ev ℝ 1 : (Fin 2 → ℝ) × (Fin 3 → ℝ)) by
        simpa using d15_br_beta_beta 1 1]
      rw [show (d15Lie 1 1).bracket (od ℝ 2) (od ℝ 2) = (ev ℝ 1 : (Fin 2 → ℝ) × (Fin 3 → ℝ)) by
        simpa using d15_br_gamma_gamma 1 1]
      exact sub_self _)
    (by
      dsimp only
      have heq : superWedge (abelianGrading ℝ 2 3) (od ℝ 2) (od ℝ 2) =
          superWedge (abelianGrading ℝ 2 3) (od ℝ 1) (od ℝ 1) - d15_3_u 0 := by
        rw [d15_3_u_0, sub_sub_cancel]
      rw [heq]
      exact sub_mem
        (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
        (Submodule.subset_span (Set.mem_insert _ _)))
    (by
      rw [d15_3_u_0, map_sub]
      change evenCocycleLift _ _ _ _ _ _ _ _ _ _ _ _ (superWedge _ _ _) -
        evenCocycleLift _ _ _ _ _ _ _ _ _ _ _ _ (superWedge _ _ _) = 1
      rw [evenCocycleLift_superWedge, evenCocycleLift_superWedge]; simp)
    (by
      rw [d15_3_u_0, map_sub]
      change oddCocycleLift _ _ _ _ _ _ _ _ _ (superWedge _ _ _) -
        oddCocycleLift _ _ _ _ _ _ _ _ _ (superWedge _ _ _) = 0
      rw [oddCocycleLift_superWedge, oddCocycleLift_superWedge]; simp)

theorem d15_3_schurSuperDim :
    let _ := d15_3Lie
    schurSuperDim (abelianGrading ℝ 2 3) = (1, 1) :=
  let _ := d15_3Lie; schurSuperDim_eq_of_equiv _ d15_3_schurEquiv

theorem d15_3_schurDim :
    let _ := d15_3Lie
    schurDim (abelianGrading ℝ 2 3) = 2 :=
  let _ := d15_3Lie; schurDim_eq_of_equiv _ d15_3_schurEquiv

theorem d15_3_derivedSubmodule :
    let _ := d15_3Lie
    derivedSubmodule (abelianGrading ℝ 2 3) =
      Submodule.span ℝ {od ℝ 0, od ℝ 1, ev ℝ 1} :=
  d15_234_derivedSubmodule 1

theorem d15_3_finrank_derived :
    let _ := d15_3Lie
    Module.finrank ℝ ↥(derivedSubmodule (abelianGrading ℝ 2 3)) = 3 :=
  d15_234_finrank_derived 1

theorem d15_3_hasNilpotencyClass :
    let _ := d15_3Lie
    HasNilpotencyClass (abelianGrading ℝ 2 3) 4 :=
  d15_234_hasNilpotencyClass 1

theorem d15_3_isNilpotent :
    let _ := d15_3Lie
    IsNilpotent (abelianGrading ℝ 2 3) :=
  let _ := d15_3Lie; d15_3_hasNilpotencyClass.isNilpotent

theorem d15_3_isMaximalClass :
    let _ := d15_3Lie
    IsMaximalClass (abelianGrading ℝ 2 3) :=
  let _ := d15_3Lie
  isMaximalClass_of_finrank (abelianGrading ℝ 2 3)
    (finrank_abelianGrading_zero ℝ 2 3) (finrank_abelianGrading_one ℝ 2 3) d15_3_finrank_derived rfl

theorem d15_3_isStrictMaximalClass :
    let _ := d15_3Lie
    IsStrictMaximalClass (abelianGrading ℝ 2 3) :=
  let _ := d15_3Lie
  isStrictMaximalClass_of_class (abelianGrading ℝ 2 3)
    (finrank_abelianGrading_zero ℝ 2 3) (finrank_abelianGrading_one ℝ 2 3)
    d15_3_hasNilpotencyClass rfl

theorem d15_3_sInvariant :
    let _ := d15_3Lie
    sInvariant (abelianGrading ℝ 2 3) = 8 := by
  let _ := d15_3Lie; dsimp only
  rw [sInvariant_eq_of_dim (abelianGrading ℝ 2 3)
    (finrank_abelianGrading_zero ℝ 2 3) (finrank_abelianGrading_one ℝ 2 3) d15_3_schurDim]
  norm_num

end D15_3

/-! ### Table 6 (`(D^{15}+A_{1,1})^4`, `[a,β]=α`, `[a,γ]=β`, `[β,β]=b`, `[γ,γ]=-b`, `[α,γ]=-b`) -/

section D15_4

/-- Table 6 (`L283-284`): `(D^{15}+A_{1,1})^4` of superdimension `(2 | 3)` with `[a, β] = α`,
`[a, γ] = β`, `[β, β] = b`, `[γ, γ] = -b`, `[α, γ] = -b`. -/
@[instance_reducible]
def d15_4Lie : LieSuperalgebra ℝ (abelianGrading ℝ 2 3) := d15Lie 1 (-1)

private noncomputable def d15_4_u :
    let _ := d15_4Lie
    Fin 1 → SuperExteriorSquare ℝ (abelianGrading ℝ 2 3) :=
  let _ := d15_4Lie
  ![superWedge (abelianGrading ℝ 2 3) (od ℝ 1) (od ℝ 1) +
    superWedge (abelianGrading ℝ 2 3) (od ℝ 2) (od ℝ 2)]

private lemma d15_4_u_0 :
    let _ := d15_4Lie
    d15_4_u 0 = superWedge (abelianGrading ℝ 2 3) (od ℝ 1) (od ℝ 1) +
      superWedge (abelianGrading ℝ 2 3) (od ℝ 2) (od ℝ 2) :=
  let _ := d15_4Lie; rfl

/-- Schur multiplier isomorphism `M((D^{15}+A_{1,1})^4) ≃ A(1 | 1)`. -/
noncomputable def d15_4_schurEquiv :
    let _ := d15_4Lie
    let _ := decompositionSchurMultiplier (abelianGrading ℝ 2 3)
    let _ := schurMultiplierLieSuperalgebra (abelianGrading ℝ 2 3)
    let _ := abelianModel ℝ 1 1
    LieSuperalgebra.Equiv ℝ (schurMultiplierGrading ℝ (abelianGrading ℝ 2 3))
      (abelianGrading ℝ 1 1) :=
  let _ := d15_4Lie
  d15_234_schurEquiv_of (-1) 1 d15_4_u
    (fun i ↦ by
      obtain rfl := Fin.eq_zero i
      rw [d15_4_u_0, show (0 : ZMod 2) = 1 + 1 by decide]
      exact add_mem
        (superWedge_mem_grading (abelianGrading ℝ 2 3) (od_mem_one ℝ 1) (od_mem_one ℝ 1))
        (superWedge_mem_grading (abelianGrading ℝ 2 3) (od_mem_one ℝ 2) (od_mem_one ℝ 2)))
    (fun i ↦ by
      obtain rfl := Fin.eq_zero i
      rw [d15_4_u_0, map_add, exteriorKappa_superWedge, exteriorKappa_superWedge]
      rw [show (d15Lie 1 (-1)).bracket (od ℝ 1) (od ℝ 1) = (ev ℝ 1 : (Fin 2 → ℝ) × (Fin 3 → ℝ)) by
        simpa using d15_br_beta_beta 1 (-1)]
      rw [show (d15Lie 1 (-1)).bracket (od ℝ 2) (od ℝ 2) =
          -(ev ℝ 1 : (Fin 2 → ℝ) × (Fin 3 → ℝ)) by
        simpa using d15_br_gamma_gamma 1 (-1)]
      exact add_neg_cancel _)
    (by
      dsimp only
      have heq : superWedge (abelianGrading ℝ 2 3) (od ℝ 2) (od ℝ 2) =
          d15_4_u 0 - superWedge (abelianGrading ℝ 2 3) (od ℝ 1) (od ℝ 1) := by
        rw [d15_4_u_0, add_sub_cancel_left]
      rw [heq]
      exact sub_mem
        (Submodule.subset_span (Set.mem_insert _ _))
        (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
    (by
      rw [d15_4_u_0, map_add]
      change evenCocycleLift _ _ _ _ _ _ _ _ _ _ _ _ (superWedge _ _ _) +
        evenCocycleLift _ _ _ _ _ _ _ _ _ _ _ _ (superWedge _ _ _) = 1
      rw [evenCocycleLift_superWedge, evenCocycleLift_superWedge]; simp)
    (by
      rw [d15_4_u_0, map_add]
      change oddCocycleLift _ _ _ _ _ _ _ _ _ (superWedge _ _ _) +
        oddCocycleLift _ _ _ _ _ _ _ _ _ (superWedge _ _ _) = 0
      rw [oddCocycleLift_superWedge, oddCocycleLift_superWedge]; simp)

theorem d15_4_schurSuperDim :
    let _ := d15_4Lie
    schurSuperDim (abelianGrading ℝ 2 3) = (1, 1) :=
  let _ := d15_4Lie; schurSuperDim_eq_of_equiv _ d15_4_schurEquiv

theorem d15_4_schurDim :
    let _ := d15_4Lie
    schurDim (abelianGrading ℝ 2 3) = 2 :=
  let _ := d15_4Lie; schurDim_eq_of_equiv _ d15_4_schurEquiv

theorem d15_4_derivedSubmodule :
    let _ := d15_4Lie
    derivedSubmodule (abelianGrading ℝ 2 3) =
      Submodule.span ℝ {od ℝ 0, od ℝ 1, ev ℝ 1} :=
  d15_234_derivedSubmodule (-1)

theorem d15_4_finrank_derived :
    let _ := d15_4Lie
    Module.finrank ℝ ↥(derivedSubmodule (abelianGrading ℝ 2 3)) = 3 :=
  d15_234_finrank_derived (-1)

theorem d15_4_hasNilpotencyClass :
    let _ := d15_4Lie
    HasNilpotencyClass (abelianGrading ℝ 2 3) 4 :=
  d15_234_hasNilpotencyClass (-1)

theorem d15_4_isNilpotent :
    let _ := d15_4Lie
    IsNilpotent (abelianGrading ℝ 2 3) :=
  let _ := d15_4Lie; d15_4_hasNilpotencyClass.isNilpotent

theorem d15_4_isMaximalClass :
    let _ := d15_4Lie
    IsMaximalClass (abelianGrading ℝ 2 3) :=
  let _ := d15_4Lie
  isMaximalClass_of_finrank (abelianGrading ℝ 2 3)
    (finrank_abelianGrading_zero ℝ 2 3) (finrank_abelianGrading_one ℝ 2 3) d15_4_finrank_derived rfl

theorem d15_4_isStrictMaximalClass :
    let _ := d15_4Lie
    IsStrictMaximalClass (abelianGrading ℝ 2 3) :=
  let _ := d15_4Lie
  isStrictMaximalClass_of_class (abelianGrading ℝ 2 3)
    (finrank_abelianGrading_zero ℝ 2 3) (finrank_abelianGrading_one ℝ 2 3)
    d15_4_hasNilpotencyClass rfl

theorem d15_4_sInvariant :
    let _ := d15_4Lie
    sInvariant (abelianGrading ℝ 2 3) = 8 := by
  let _ := d15_4Lie; dsimp only
  rw [sInvariant_eq_of_dim (abelianGrading ℝ 2 3)
    (finrank_abelianGrading_zero ℝ 2 3) (finrank_abelianGrading_one ℝ 2 3) d15_4_schurDim]
  norm_num

end D15_4

end Papers.arxiv_2309_05415

