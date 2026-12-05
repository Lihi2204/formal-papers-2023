module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gauthier Wissocq, Rémi Abgrall, "A new
   local and explicit kinetic method for linear and non-linear convection-diffusion problems
   with finite kinetic speeds: II. Multi-dimensional case", arXiv:2312.16323,
   https://arxiv.org/abs/2312.16323. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2312_16323/README.md.
-/

public import Papers.arxiv_2312_16323.Defs
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Moments Matrix Identities, Collision Conservation, and Jin--Xin Equivalence

Formalizes Section 3.1 (Footnote 2, projector extraction Eqs. (21)--(22), Proposition 1
, collision conservation `\mathbb{P}\Omega = \alpha\mathbb{P}`, macroscopic
conservation PDE) and Section 3.2 (moment-space collision permutation and Proposition 2
 equivalence of regularized collision-matrix models with Jin--Xin systems) of
Wissocq and Abgrall (`arXiv:2312.16323`).

## Main declarations

- `momentSelector0`, `momentSelector1`, `momentSelector01`, `momentSelector2`,
  `reducedMomentInclusion`: block row selectors and inclusions for `MomentRow d h p`.
- `exists_invertible_momentsMatrix`, `linearIndependent_reducedMomentsMatrix_of_isInvertible`:
  existence of an invertible moments matrix extending full-row-rank `Q̄` (Footnote 2).
- `highMomentZeroMatrix`, `proposition_HMzero`: construction of `H` with `H M(u) = 0` and
  `det(Q) = det(Q_*) ≠ 0` (Proposition 1).
- `kineticProjector_mul_collisionMatrix`, `macroscopic_conservation_of_kinetic`,
  `macroscopic_conservation_hasFDerivAt`: collision invariance and macroscopic conservation.
- `firstOrderBlock_mul_collisionMatrix`, `firstOrderBlock_mul_regCollisionInv`: block
  permutation identities for `Ω` and regularized `Ω⁻¹`.
- `reducedMomentsPinv`, `isReflexiveInverse_reducedMomentsPinv`, `jinXinAdvMatrix`,
  `proposition_regularized_jinXin_iff`: regularized Jin--Xin equivalence (Proposition 2).

## Source correspondence

- `main.tex` (`arXiv:2312.16323`):
  - Footnote 2: `exists_invertible_momentsMatrix`.
  - Eqs. (21)--(22): selector extraction lemmas.
  - Proposition 1: `highMomentZeroMatrix`, `proposition_HMzero`.
  - Eqs. (26)--(27): `macroscopic_conservation_of_kinetic`.
  - Eq.: `firstOrderBlock_mul_collisionMatrix`,
    `firstOrderBlock_mul_regCollisionInv`.
  - Proposition 2:
    `proposition_regularized_jinXin_iff`.

## Formalization Notes

Proposition 2 (`main.tex:823`) describes `{1,2}`-generalized inverses `Q̄ Q̄⁺ Q̄ = Q̄` and
`Q̄⁺ Q̄ Q̄⁺ = Q̄⁺` as uniquely determining `Q̄⁺`; `Errata.lean` exhibits distinct reflexive
inverses when `h ≥ 1, p ≥ 1`, while `reducedMomentsPinv` uses `Q⁻¹ [I_{(d+1)p}; 0]` from the
proof of Proposition 2 (`main.tex:879-885`).
-/

public section

open Matrix

namespace Papers.arxiv_2312_16323

/-! ### 1. Block Selectors, Inclusions, and Projector Extraction -/

section Selectors

/-- Block selector `[I_p, 0]` extracting zeroth-order moments from `MomentRow d h p`. -/
def momentSelector0 (d h p : ℕ) : Matrix (Fin p) (MomentRow d h p) ℝ :=
  Matrix.of fun r idx ↦ match idx with
    | Sum.inl (Sum.inl c) => if r = c then 1 else 0
    | _ => 0

lemma momentSelector0_def (d h p : ℕ) :
    momentSelector0 d h p =
      Matrix.of fun r idx ↦ match idx with
        | Sum.inl (Sum.inl c) => if r = c then 1 else 0
        | _ => 0 := by rfl

@[simp, grind =]
lemma momentSelector0_apply_inl_inl (d h p : ℕ) (r c : Fin p) :
    momentSelector0 d h p r (Sum.inl (Sum.inl c)) = if r = c then 1 else 0 := by rfl

@[simp, grind =]
lemma momentSelector0_apply_inl_inr (d h p : ℕ) (r : Fin p) (jc : Fin d × Fin p) :
    momentSelector0 d h p r (Sum.inl (Sum.inr jc)) = 0 := by rfl

@[simp, grind =]
lemma momentSelector0_apply_inr (d h p : ℕ) (r : Fin p) (lc : Fin h × Fin p) :
    momentSelector0 d h p r (Sum.inr lc) = 0 := by rfl

/-- Block selector `[0, I_{dp}, 0]` extracting first-order moments from `MomentRow d h p`. -/
def momentSelector1 (d h p : ℕ) : Matrix (Fin d × Fin p) (MomentRow d h p) ℝ :=
  Matrix.of fun ir idx ↦ match idx with
    | Sum.inl (Sum.inr jc) => if ir = jc then 1 else 0
    | _ => 0

lemma momentSelector1_def (d h p : ℕ) :
    momentSelector1 d h p =
      Matrix.of fun ir idx ↦ match idx with
        | Sum.inl (Sum.inr jc) => if ir = jc then 1 else 0
        | _ => 0 := by rfl

@[simp, grind =]
lemma momentSelector1_apply_inl_inl (d h p : ℕ) (ir : Fin d × Fin p) (c : Fin p) :
    momentSelector1 d h p ir (Sum.inl (Sum.inl c)) = 0 := by rfl

@[simp, grind =]
lemma momentSelector1_apply_inl_inr (d h p : ℕ) (ir jc : Fin d × Fin p) :
    momentSelector1 d h p ir (Sum.inl (Sum.inr jc)) = if ir = jc then 1 else 0 := by rfl

@[simp, grind =]
lemma momentSelector1_apply_inr (d h p : ℕ) (ir : Fin d × Fin p) (lc : Fin h × Fin p) :
    momentSelector1 d h p ir (Sum.inr lc) = 0 := by rfl

/-- Block selector `[I_{(d+1)p}, 0]` extracting reduced moments from `MomentRow d h p`. -/
def momentSelector01 (d h p : ℕ) : Matrix (ReducedMomentRow d p) (MomentRow d h p) ℝ :=
  Matrix.of fun r idx ↦ match idx with
    | Sum.inl c => if r = c then 1 else 0
    | Sum.inr _ => 0

lemma momentSelector01_def (d h p : ℕ) :
    momentSelector01 d h p =
      Matrix.of fun r idx ↦ match idx with
        | Sum.inl c => if r = c then 1 else 0
        | Sum.inr _ => 0 := by rfl

@[simp, grind =]
lemma momentSelector01_apply_inl (d h p : ℕ) (r c : ReducedMomentRow d p) :
    momentSelector01 d h p r (Sum.inl c) = if r = c then 1 else 0 := by rfl

@[simp, grind =]
lemma momentSelector01_apply_inr (d h p : ℕ) (r : ReducedMomentRow d p) (lc : Fin h × Fin p) :
    momentSelector01 d h p r (Sum.inr lc) = 0 := by rfl

/-- Block selector `[0, I_{hp}]` extracting high-order moments from `MomentRow d h p`. -/
def momentSelector2 (d h p : ℕ) : Matrix (Fin h × Fin p) (MomentRow d h p) ℝ :=
  Matrix.of fun lr idx ↦ match idx with
    | Sum.inl _ => 0
    | Sum.inr lc => if lr = lc then 1 else 0

lemma momentSelector2_def (d h p : ℕ) :
    momentSelector2 d h p =
      Matrix.of fun lr idx ↦ match idx with
        | Sum.inl _ => 0
        | Sum.inr lc => if lr = lc then 1 else 0 := by rfl

@[simp, grind =]
lemma momentSelector2_apply_inl (d h p : ℕ) (lr : Fin h × Fin p) (c : ReducedMomentRow d p) :
    momentSelector2 d h p lr (Sum.inl c) = 0 := by rfl

@[simp, grind =]
lemma momentSelector2_apply_inr (d h p : ℕ) (lr lc : Fin h × Fin p) :
    momentSelector2 d h p lr (Sum.inr lc) = if lr = lc then 1 else 0 := by rfl

/-- Block inclusion `[I_{(d+1)p}; 0]` embedding `ReducedMomentRow d p` into `MomentRow d h p`. -/
def reducedMomentInclusion (d h p : ℕ) : Matrix (MomentRow d h p) (ReducedMomentRow d p) ℝ :=
  (momentSelector01 d h p)ᵀ

lemma reducedMomentInclusion_def (d h p : ℕ) :
    reducedMomentInclusion d h p = (momentSelector01 d h p)ᵀ := by rfl

@[simp, grind =]
lemma reducedMomentInclusion_apply_inl (d h p : ℕ) (c r : ReducedMomentRow d p) :
    reducedMomentInclusion d h p (Sum.inl c) r = if r = c then 1 else 0 := by rfl

@[simp, grind =]
lemma reducedMomentInclusion_apply_inr (d h p : ℕ) (lc : Fin h × Fin p) (r : ReducedMomentRow d p) :
    reducedMomentInclusion d h p (Sum.inr lc) r = 0 := by rfl

/-- Eq. (21): `ℙ = [I_p, 0] Q`. -/
theorem kineticProjector_eq_momentSelector0_mul_momentsMatrix {d h k p : ℕ}
    (vel : Fin d → Fin k → ℝ) (H : Matrix (Fin h × Fin p) (Fin k × Fin p) ℝ) :
    kineticProjector k p = momentSelector0 d h p * momentsMatrix vel H := by
  ext r ⟨w, c⟩
  simp [Matrix.mul_apply, momentsMatrix_def, reducedMomentsMatrix_def, momentSelector0_def]

/-- Eq. (22): `[ℙ Λ₁; ...; ℙ Λ_d] = [0, I_{dp}, 0] Q`. -/
theorem firstOrderBlock_eq_momentSelector1_mul_momentsMatrix {d h k p : ℕ}
    (vel : Fin d → Fin k → ℝ) (H : Matrix (Fin h × Fin p) (Fin k × Fin p) ℝ) :
    firstOrderBlock p vel = momentSelector1 d h p * momentsMatrix vel H := by
  ext ⟨i, r⟩ ⟨w, c⟩
  simp [Matrix.mul_apply, momentsMatrix_def, reducedMomentsMatrix_def, momentSelector1_def]

/-- Reduced moments matrix extraction `Q̄ = [I_{(d+1)p}, 0] Q` (`main.tex:887-892`). -/
theorem reducedMomentsMatrix_eq_momentSelector01_mul_momentsMatrix {d h k p : ℕ}
    (vel : Fin d → Fin k → ℝ) (H : Matrix (Fin h × Fin p) (Fin k × Fin p) ℝ) :
    reducedMomentsMatrix p vel = momentSelector01 d h p * momentsMatrix vel H := by
  ext r c
  rcases r with r | ⟨i, r⟩
  · simp [Matrix.mul_apply, momentsMatrix_def, reducedMomentsMatrix_def, momentSelector01_def]
  · simp [Matrix.mul_apply, momentsMatrix_def, reducedMomentsMatrix_def, momentSelector01_def]

/-- High-order moments extraction `H = [0, I_{hp}] Q`. -/
theorem highMoment_eq_momentSelector2_mul_momentsMatrix {d h k p : ℕ}
    (vel : Fin d → Fin k → ℝ) (H : Matrix (Fin h × Fin p) (Fin k × Fin p) ℝ) :
    H = momentSelector2 d h p * momentsMatrix vel H := by
  ext lr c
  simp [Matrix.mul_apply, momentsMatrix_def, momentSelector2_def]

@[simp]
theorem momentSelector01_mul_reducedMomentInclusion (d h p : ℕ) :
    momentSelector01 d h p * reducedMomentInclusion d h p = 1 := by
  ext r c
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp only [momentSelector01_apply_inl, reducedMomentInclusion_apply_inl,
    momentSelector01_apply_inr, reducedMomentInclusion_apply_inr, mul_zero,
    Finset.sum_const_zero, add_zero, Matrix.one_apply]
  rw [Finset.sum_eq_single c]
  · simp
  · intro x _ hx; simp [hx.symm]
  · intro hc; exact absurd (Finset.mem_univ c) hc

@[simp]
theorem momentSelector2_mul_reducedMomentInclusion (d h p : ℕ) :
    momentSelector2 d h p * reducedMomentInclusion d h p = 0 := by
  ext lr c
  simp [Matrix.mul_apply, momentSelector2_def, reducedMomentInclusion_def]

theorem kineticProjector_mul_momentsInv {d h k p : ℕ} (hk : 1 + d + h = k)
    {vel : Fin d → Fin k → ℝ} {H : Matrix (Fin h × Fin p) (Fin k × Fin p) ℝ}
    (hQ : IsInvertibleMomentsMatrix hk (momentsMatrix vel H)) :
    kineticProjector k p * momentsInv hk (momentsMatrix vel H) = momentSelector0 d h p := by
  rw [kineticProjector_eq_momentSelector0_mul_momentsMatrix vel H, Matrix.mul_assoc,
    momentsMatrix_mul_inv hk hQ, Matrix.mul_one]

theorem firstOrderBlock_mul_momentsInv {d h k p : ℕ} (hk : 1 + d + h = k)
    {vel : Fin d → Fin k → ℝ} {H : Matrix (Fin h × Fin p) (Fin k × Fin p) ℝ}
    (hQ : IsInvertibleMomentsMatrix hk (momentsMatrix vel H)) :
    firstOrderBlock p vel * momentsInv hk (momentsMatrix vel H) = momentSelector1 d h p := by
  rw [firstOrderBlock_eq_momentSelector1_mul_momentsMatrix vel H, Matrix.mul_assoc,
    momentsMatrix_mul_inv hk hQ, Matrix.mul_one]

theorem reducedMomentsMatrix_mul_momentsInv {d h k p : ℕ} (hk : 1 + d + h = k)
    {vel : Fin d → Fin k → ℝ} {H : Matrix (Fin h × Fin p) (Fin k × Fin p) ℝ}
    (hQ : IsInvertibleMomentsMatrix hk (momentsMatrix vel H)) :
    reducedMomentsMatrix p vel * momentsInv hk (momentsMatrix vel H) =
      momentSelector01 d h p := by
  rw [reducedMomentsMatrix_eq_momentSelector01_mul_momentsMatrix vel H, Matrix.mul_assoc,
    momentsMatrix_mul_inv hk hQ, Matrix.mul_one]

theorem highMoment_mul_momentsInv {d h k p : ℕ} (hk : 1 + d + h = k)
    {vel : Fin d → Fin k → ℝ} {H : Matrix (Fin h × Fin p) (Fin k × Fin p) ℝ}
    (hQ : IsInvertibleMomentsMatrix hk (momentsMatrix vel H)) :
    H * momentsInv hk (momentsMatrix vel H) = momentSelector2 d h p := by
  nth_rw 1 [highMoment_eq_momentSelector2_mul_momentsMatrix vel H]
  rw [Matrix.mul_assoc, momentsMatrix_mul_inv hk hQ, Matrix.mul_one]

end Selectors

/-! ### 2. Footnote 2: Extending `Q̄` to an Invertible Moments Matrix `Q` -/

section ComplementarySpace

/-- If `Q = momentsMatrix vel H` is invertible, then the rows of `reducedMomentsMatrix p vel`
are linearly independent and `vecMul` is injective. -/
theorem linearIndependent_reducedMomentsMatrix_of_isInvertible {d h k p : ℕ}
    (hk : 1 + d + h = k) {vel : Fin d → Fin k → ℝ}
    {H : Matrix (Fin h × Fin p) (Fin k × Fin p) ℝ}
    (hQ : IsInvertibleMomentsMatrix hk (momentsMatrix vel H)) :
    LinearIndependent ℝ (reducedMomentsMatrix p vel).row ∧
      Function.Injective (reducedMomentsMatrix p vel).vecMul := by
  rw [isInvertibleMomentsMatrix_def] at hQ
  have hRowsSq : LinearIndependent ℝ (momentsMatrixSq hk (momentsMatrix vel H)).row :=
    Matrix.linearIndependent_row_iff_isUnit.mpr hQ
  have hRows : LinearIndependent ℝ (momentsMatrix vel H).row := by
    have hcomp : (momentsMatrix vel H).row =
        (momentsMatrixSq hk (momentsMatrix vel H)).row ∘ momentRowEquiv hk := by
      ext r c; simp [momentsMatrixSq_def]
    rw [hcomp]
    exact hRowsSq.comp _ (momentRowEquiv hk).injective
  have hRed : LinearIndependent ℝ (reducedMomentsMatrix p vel).row := by
    have hcomp : (reducedMomentsMatrix p vel).row =
        (momentsMatrix vel H).row ∘ Sum.inl := by
      ext r c; simp [momentsMatrix_def]
    rw [hcomp]
    exact hRows.comp _ Sum.inl_injective
  refine ⟨hRed, ?_⟩
  intro x y hxy
  change x ᵥ* reducedMomentsMatrix p vel = y ᵥ* reducedMomentsMatrix p vel at hxy
  rw [← sub_eq_zero]
  have h0 : (x - y) ᵥ* reducedMomentsMatrix p vel = 0 := by
    rw [Matrix.sub_vecMul, hxy, sub_self]
  rw [Fintype.linearIndependent_iff] at hRed
  ext r
  refine hRed (x - y) ?_ r
  ext c
  simpa [Matrix.vecMul, dotProduct] using congrFun h0 c

/-- Necessary condition `k ≥ d + 1` (`main.tex:235, 368`) whenever `p ≥ 1` and the rows of
`Q̄ = reducedMomentsMatrix p vel` are linearly independent in `ℝ^{kp}`. -/
theorem add_one_le_of_linearIndependent_reducedMomentsMatrix {d k p : ℕ} (hp : 0 < p)
    {vel : Fin d → Fin k → ℝ} (hInd : LinearIndependent ℝ (reducedMomentsMatrix p vel).row) :
    d + 1 ≤ k := by
  let V := Fin k × Fin p → ℝ
  let W : Submodule ℝ V := Submodule.span ℝ (Set.range (reducedMomentsMatrix p vel).row)
  have hCardW : Module.finrank ℝ W = (1 + d) * p := by
    rw [finrank_span_eq_card hInd, Fintype.card_sum, Fintype.card_fin, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
    ring
  have hCardV : Module.finrank ℝ V = k * p := by
    simp [V, Module.finrank_fintype_fun_eq_card]
  have hle : (1 + d) * p ≤ k * p := by
    rw [← hCardW, ← hCardV]
    exact Submodule.finrank_le W
  have hk := Nat.le_of_mul_le_mul_right hle hp
  omega

/-- Footnote 2 (, `main.tex:368-370`): any reduced moments matrix `Q̄` with
linearly independent rows extends to an invertible full moments matrix `Q = [Q̄; H]`. -/
theorem exists_invertible_momentsMatrix {d h k p : ℕ} (hk : 1 + d + h = k)
    {vel : Fin d → Fin k → ℝ}
    (hInd : LinearIndependent ℝ (reducedMomentsMatrix p vel).row) :
    ∃ H : Matrix (Fin h × Fin p) (Fin k × Fin p) ℝ,
      IsInvertibleMomentsMatrix hk (momentsMatrix vel H) := by
  let V := Fin k × Fin p → ℝ
  let W : Submodule ℝ V := Submodule.span ℝ (Set.range (reducedMomentsMatrix p vel).row)
  obtain ⟨S, hWS⟩ := Submodule.exists_isCompl W
  have hCardW : Module.finrank ℝ W = (1 + d) * p := by
    rw [finrank_span_eq_card hInd, Fintype.card_sum, Fintype.card_fin, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
    ring
  have hCardV : Module.finrank ℝ V = k * p := by
    simp [V, Module.finrank_fintype_fun_eq_card]
  have hSumDim : Module.finrank ℝ W + Module.finrank ℝ S = Module.finrank ℝ V := by
    have h := (Submodule.finrank_sup_add_finrank_inf_eq W S).symm
    rwa [hWS.sup_eq_top, hWS.inf_eq_bot, finrank_top, finrank_bot, add_zero] at h
  have hCardS : Module.finrank ℝ S = Fintype.card (Fin h × Fin p) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have hmul : k * p = (1 + d) * p + h * p := by
      calc
        k * p = (1 + d + h) * p := by rw [hk]
        _ = (1 + d) * p + h * p := by ring
    omega
  let eS : Fin h × Fin p ≃ Fin (Module.finrank ℝ S) := Fintype.equivFinOfCardEq hCardS.symm
  let bS := (Module.finBasis ℝ S).reindex eS.symm
  let H : Matrix (Fin h × Fin p) (Fin k × Fin p) ℝ := fun idx ↦ (bS idx : V)
  refine ⟨H, ?_⟩
  have hRows : LinearIndependent ℝ (momentsMatrix vel H).row := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let u₁ : V := ∑ r : ReducedMomentRow d p, g (Sum.inl r) • (reducedMomentsMatrix p vel).row r
    let u₂ : V := ∑ r : Fin h × Fin p, g (Sum.inr r) • H.row r
    have hu1 : u₁ ∈ W :=
      Submodule.sum_mem W fun r _ ↦ Submodule.smul_mem W _ (Submodule.subset_span ⟨r, rfl⟩)
    have hu2 : u₂ ∈ S := by
      change (∑ r : Fin h × Fin p, g (Sum.inr r) • (bS r : V)) ∈ S
      exact Submodule.sum_mem S fun r _ ↦ Submodule.smul_mem S _ (bS r).2
    have hrow1 : ∀ r : ReducedMomentRow d p,
        (momentsMatrix vel H).row (Sum.inl r) = (reducedMomentsMatrix p vel).row r := by
      intro r; ext c; simp [momentsMatrix_def]
    have hrow2 : ∀ r : Fin h × Fin p, (momentsMatrix vel H).row (Sum.inr r) = H.row r := by
      intro r; ext c; simp [momentsMatrix_def]
    have hsum : u₁ + u₂ = 0 := by
      rw [Fintype.sum_sum_type] at hg
      simpa only [u₁, u₂, hrow1, hrow2] using hg
    have hu1_eq : u₁ = -u₂ := eq_neg_of_add_eq_zero_left hsum
    have hu1_in_S : u₁ ∈ S := by rw [hu1_eq]; exact S.neg_mem hu2
    have hu1_zero : u₁ = 0 := by
      have : u₁ ∈ W ⊓ S := ⟨hu1, hu1_in_S⟩
      rwa [hWS.inf_eq_bot, Submodule.mem_bot] at this
    have hu2_zero : u₂ = 0 := by
      simpa [hu1_zero] using hsum
    have hg1 : ∀ r : ReducedMomentRow d p, g (Sum.inl r) = 0 :=
      (Fintype.linearIndependent_iff.mp hInd) (fun r ↦ g (Sum.inl r)) hu1_zero
    have hg2_sub : (∑ r : Fin h × Fin p, g (Sum.inr r) • bS r) = 0 := by
      ext c
      have hc := congrFun hu2_zero c
      simpa [u₂, H, Matrix.row] using hc
    have hg2 : ∀ r : Fin h × Fin p, g (Sum.inr r) = 0 :=
      (Fintype.linearIndependent_iff.mp bS.linearIndependent) (fun r ↦ g (Sum.inr r)) hg2_sub
    intro idx
    rcases idx with r | r
    · exact hg1 r
    · exact hg2 r
  rw [isInvertibleMomentsMatrix_def, ← Matrix.linearIndependent_row_iff_isUnit]
  have hcomp : (momentsMatrixSq hk (momentsMatrix vel H)).row =
      (momentsMatrix vel H).row ∘ (momentRowEquiv hk).symm := by
    ext r c; simp [momentsMatrixSq_def]
  rw [hcomp]
  exact hRows.comp _ (momentRowEquiv hk).symm.injective

end ComplementarySpace

/-! ### 3. Proposition 1 (`prop:HMzero`): Ensuring `ℍ M(u) = 0` -/

section PropositionHMZero

/-- High-order moment block `L_i = L_i^* - μ_{i0} ℙ - ∑_j μ_{ij} ℙ Λ_j` constructed in the
proof of Proposition 1 (`main.tex:448`). -/
def highMomentZeroMatrix {d h k p : ℕ} (vel : Fin d → Fin k → ℝ)
    (Hstar : Matrix (Fin h × Fin p) (Fin k × Fin p) ℝ)
    (μ₀ : Fin h → ℝ) (μ : Fin h → Fin d → ℝ) :
    Matrix (Fin h × Fin p) (Fin k × Fin p) ℝ :=
  Matrix.of fun ⟨l, r⟩ c ↦
    Hstar (l, r) c - μ₀ l * kineticProjector k p r c -
      ∑ j : Fin d, μ l j * (kineticProjector k p * kineticVelMatrix p (vel j)) r c

lemma highMomentZeroMatrix_def {d h k p : ℕ} (vel : Fin d → Fin k → ℝ)
    (Hstar : Matrix (Fin h × Fin p) (Fin k × Fin p) ℝ)
    (μ₀ : Fin h → ℝ) (μ : Fin h → Fin d → ℝ) :
    highMomentZeroMatrix vel Hstar μ₀ μ =
      Matrix.of fun ⟨l, r⟩ c ↦
        Hstar (l, r) c - μ₀ l * kineticProjector k p r c -
          ∑ j : Fin d, μ l j * (kineticProjector k p * kineticVelMatrix p (vel j)) r c := by rfl

@[simp, grind =]
lemma highMomentZeroMatrix_apply {d h k p : ℕ} (vel : Fin d → Fin k → ℝ)
    (Hstar : Matrix (Fin h × Fin p) (Fin k × Fin p) ℝ)
    (μ₀ : Fin h → ℝ) (μ : Fin h → Fin d → ℝ)
    (l : Fin h) (r : Fin p) (c : Fin k × Fin p) :
    highMomentZeroMatrix vel Hstar μ₀ μ (l, r) c =
      Hstar (l, r) c - μ₀ l * kineticProjector k p r c -
        ∑ j : Fin d, μ l j * (kineticProjector k p * kineticVelMatrix p (vel j)) r c := by rfl

private def rowElimOffDiag (d h p : ℕ) (μ₀ : Fin h → ℝ) (μ : Fin h → Fin d → ℝ) :
    Matrix (Fin h × Fin p) (ReducedMomentRow d p) ℝ :=
  Matrix.of fun ⟨l, r⟩ col ↦ match col with
    | Sum.inl c => if r = c then -(μ₀ l) else 0
    | Sum.inr (j, c) => if r = c then -(μ l j) else 0

private def rowElimMatrix (d h p : ℕ) (μ₀ : Fin h → ℝ) (μ : Fin h → Fin d → ℝ) :
    Matrix (MomentRow d h p) (MomentRow d h p) ℝ :=
  Matrix.fromBlocks 1 0 (rowElimOffDiag d h p μ₀ μ) 1

private theorem rowElimMatrix_mul_momentsMatrix {d h k p : ℕ} (vel : Fin d → Fin k → ℝ)
    (Hstar : Matrix (Fin h × Fin p) (Fin k × Fin p) ℝ)
    (μ₀ : Fin h → ℝ) (μ : Fin h → Fin d → ℝ) :
    rowElimMatrix d h p μ₀ μ * momentsMatrix vel Hstar =
      momentsMatrix vel (highMomentZeroMatrix vel Hstar μ₀ μ) := by
  ext row col
  rcases row with r | ⟨l, r⟩
  · simp [rowElimMatrix, momentsMatrix_def, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.one_apply]
  · simp only [rowElimMatrix, momentsMatrix_def, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromRows_apply_inl,
      Matrix.fromRows_apply_inr, rowElimOffDiag, Matrix.of_apply, Matrix.one_apply,
      reducedMomentsMatrix_def, firstOrderBlock_def, highMomentZeroMatrix_apply]
    have h0 : (∑ c : Fin p, (if r = c then -μ₀ l else 0) * kineticProjector k p c col) =
        -(μ₀ l * kineticProjector k p r col) := by
      rw [Finset.sum_eq_single r]
      · simp
      · intro c _ hc; simp [hc.symm]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    have h1 : (∑ x : Fin d × Fin p,
        (if r = x.2 then -μ l x.1 else 0) *
          (kineticProjector k p * kineticVelMatrix p (vel x.1)) x.2 col) =
        -∑ j : Fin d, μ l j * (kineticProjector k p * kineticVelMatrix p (vel j)) r col := by
      rw [Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single r]
      · simp
      · intro c _ hc; simp [hc.symm]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    have h2 : (∑ x : Fin h × Fin p, (if (l, r) = x then (1 : ℝ) else 0) * Hstar x col) =
        Hstar (l, r) col := by
      rw [Finset.sum_eq_single (l, r)]
      · simp
      · intro x _ hx; simp [hx.symm]
      · intro hx; exact absurd (Finset.mem_univ (l, r)) hx
    simp only [Matrix.mul_apply] at h1 ⊢
    rw [h0, h1, h2]
    ring

private theorem det_rowElimMatrix {d h k p : ℕ} (hk : 1 + d + h = k)
    (μ₀ : Fin h → ℝ) (μ : Fin h → Fin d → ℝ) :
    ((rowElimMatrix d h p μ₀ μ).reindex (momentRowEquiv hk) (momentRowEquiv hk)).det = 1 := by
  rw [Matrix.det_reindex_self, rowElimMatrix, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one,
    Matrix.det_one, mul_one]

/-- Invariance of `momentsDet` under the linear row-elimination of Proposition 1
(`main.tex:450`). -/
theorem momentsDet_highMomentZero {d h k p : ℕ} (hk : 1 + d + h = k)
    (vel : Fin d → Fin k → ℝ) (Hstar : Matrix (Fin h × Fin p) (Fin k × Fin p) ℝ)
    (μ₀ : Fin h → ℝ) (μ : Fin h → Fin d → ℝ) :
    momentsDet hk (momentsMatrix vel (highMomentZeroMatrix vel Hstar μ₀ μ)) =
      momentsDet hk (momentsMatrix vel Hstar) := by
  rw [momentsDet_def, momentsMatrixSq_def, ← rowElimMatrix_mul_momentsMatrix]
  have hmul :
      (rowElimMatrix d h p μ₀ μ * momentsMatrix vel Hstar).reindex
          (momentRowEquiv hk) (Equiv.refl _) =
        ((rowElimMatrix d h p μ₀ μ).reindex (momentRowEquiv hk) (momentRowEquiv hk)) *
          ((momentsMatrix vel Hstar).reindex (momentRowEquiv hk) (Equiv.refl _)) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact (Equiv.sum_comp (momentRowEquiv hk).symm fun x ↦
      rowElimMatrix d h p μ₀ μ ((momentRowEquiv hk).symm i) x * momentsMatrix vel Hstar x j).symm
  rw [hmul, Matrix.det_mul, det_rowElimMatrix hk μ₀ μ, one_mul, momentsDet_def,
    momentsMatrixSq_def]

/-- `highMomentZeroMatrix` annihilates every Maxwellian linear in `(u, f₁(u), ..., f_d(u))`
(`main.tex:449`). -/
theorem highMomentZeroMatrix_mulVec_maxwellian {d h k p : ℕ}
    {vel : Fin d → Fin k → ℝ} {flux : Fin d → (Fin p → ℝ) → (Fin p → ℝ)}
    {M : (Fin p → ℝ) → (Fin k × Fin p → ℝ)} (hM : IsValidMaxwellian vel flux M)
    {Hstar : Matrix (Fin h × Fin p) (Fin k × Fin p) ℝ}
    {μ₀ : Fin h → ℝ} {μ : Fin h → Fin d → ℝ}
    (hLin : ∀ u l r,
      (Hstar *ᵥ M u) (l, r) = μ₀ l * u r + ∑ j : Fin d, μ l j * flux j u r)
    (u : Fin p → ℝ) :
    highMomentZeroMatrix vel Hstar μ₀ μ *ᵥ M u = 0 := by
  ext ⟨l, r⟩
  simp only [Matrix.mulVec, dotProduct, highMomentZeroMatrix_apply, Pi.zero_apply]
  have h0 : (∑ c : Fin k × Fin p, kineticProjector k p r c * M u c) = u r := by
    simpa [Matrix.mulVec, dotProduct] using congrFun ((isValidMaxwellian_iff.mp hM).1 u) r
  have hj : ∀ j : Fin d,
      (∑ c : Fin k × Fin p,
        (kineticProjector k p * kineticVelMatrix p (vel j)) r c * M u c) = flux j u r := by
    intro j
    have h1 : (kineticProjector k p * kineticVelMatrix p (vel j)) *ᵥ M u = flux j u := by
      rw [← Matrix.mulVec_mulVec]; exact (isValidMaxwellian_iff.mp hM).2 u j
    simpa [Matrix.mulVec, dotProduct] using congrFun h1 r
  have hexpand :
      (∑ x : Fin k × Fin p,
        (Hstar (l, r) x - μ₀ l * kineticProjector k p r x -
          ∑ j : Fin d, μ l j * (kineticProjector k p * kineticVelMatrix p (vel j)) r x) *
        M u x) =
      (Hstar *ᵥ M u) (l, r) - μ₀ l * (∑ x, kineticProjector k p r x * M u x) -
        ∑ j : Fin d, μ l j *
          (∑ x, (kineticProjector k p * kineticVelMatrix p (vel j)) r x * M u x) := by
    simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, mul_assoc, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
  rw [hexpand, hLin u l r, h0]
  simp_rw [hj]
  ring

/-- Proposition 1 (, `main.tex:423-451`): if the reduced moments matrix `Q̄`
has linearly independent rows (so an initial invertible moments matrix `Q_*` exists by Footnote 2)
and `M(u)` is a linear function of `(u, f₁(u), ..., f_d(u))`, then there exists `H` giving an
invertible moments matrix `Q = momentsMatrix vel H` with `H M(ℙ F) = 0`. -/
theorem proposition_HMzero {d h k p : ℕ} (hk : 1 + d + h = k)
    {vel : Fin d → Fin k → ℝ} {flux : Fin d → (Fin p → ℝ) → (Fin p → ℝ)}
    {M : (Fin p → ℝ) → (Fin k × Fin p → ℝ)} (hM : IsValidMaxwellian vel flux M)
    (hInd : LinearIndependent ℝ (reducedMomentsMatrix p vel).row)
    (B₀ : Matrix (Fin k × Fin p) (Fin p) ℝ)
    (B : Fin d → Matrix (Fin k × Fin p) (Fin p) ℝ)
    (hLin : ∀ u : Fin p → ℝ, M u = B₀ *ᵥ u + ∑ j : Fin d, B j *ᵥ flux j u) :
    ∃ H : Matrix (Fin h × Fin p) (Fin k × Fin p) ℝ,
      IsInvertibleMomentsMatrix hk (momentsMatrix vel H) ∧
        (∀ F : Fin k × Fin p → ℝ, H *ᵥ M (kineticProjector k p *ᵥ F) = 0) := by
  obtain ⟨Hstar, hQstar⟩ := exists_invertible_momentsMatrix hk hInd
  let L : Matrix (Fin h × Fin p) (ReducedMomentRow d p) ℝ :=
    Matrix.of fun lr col ↦ match col with
      | Sum.inl c => -(Hstar * B₀) lr c
      | Sum.inr (j, c) => -(Hstar * B j) lr c
  let H : Matrix (Fin h × Fin p) (Fin k × Fin p) ℝ :=
    Hstar + L * reducedMomentsMatrix p vel
  refine ⟨H, ?_, ?_⟩
  · have hmulBlock :
        Matrix.fromBlocks (1 : Matrix (ReducedMomentRow d p) (ReducedMomentRow d p) ℝ) 0 L
          (1 : Matrix (Fin h × Fin p) (Fin h × Fin p) ℝ) * momentsMatrix vel Hstar =
        momentsMatrix vel H := by
      ext row col
      rcases row with r | lr
      · simp [momentsMatrix_def, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
      · simp only [momentsMatrix_def, Matrix.mul_apply, Fintype.sum_sum_type,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromRows_apply_inl,
          Matrix.fromRows_apply_inr, Matrix.one_apply, H, Matrix.add_apply]
        have h1 : (∑ x : Fin h × Fin p, (if lr = x then (1 : ℝ) else 0) * Hstar x col) =
            Hstar lr col := by
          rw [Finset.sum_eq_single lr]
          · simp
          · intro x _ hx; simp [hx.symm]
          · intro hx; exact absurd (Finset.mem_univ lr) hx
        rw [h1, add_comm]
    have hdetL :
        ((Matrix.fromBlocks (1 : Matrix (ReducedMomentRow d p) (ReducedMomentRow d p) ℝ) 0 L
          (1 : Matrix (Fin h × Fin p) (Fin h × Fin p) ℝ)).reindex
          (momentRowEquiv hk) (momentRowEquiv hk)).det = 1 := by
      rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one,
        mul_one]
    have hdetEq :
        momentsDet hk (momentsMatrix vel H) = momentsDet hk (momentsMatrix vel Hstar) := by
      rw [momentsDet_def, momentsMatrixSq_def, ← hmulBlock]
      have hre :
          (Matrix.fromBlocks (1 : Matrix (ReducedMomentRow d p) (ReducedMomentRow d p) ℝ) 0 L
              (1 : Matrix (Fin h × Fin p) (Fin h × Fin p) ℝ) *
            momentsMatrix vel Hstar).reindex (momentRowEquiv hk) (Equiv.refl _) =
          ((Matrix.fromBlocks (1 : Matrix (ReducedMomentRow d p) (ReducedMomentRow d p) ℝ) 0 L
              (1 : Matrix (Fin h × Fin p) (Fin h × Fin p) ℝ)).reindex
            (momentRowEquiv hk) (momentRowEquiv hk)) *
          ((momentsMatrix vel Hstar).reindex (momentRowEquiv hk) (Equiv.refl _)) := by
        ext i j
        simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
        exact (Equiv.sum_comp (momentRowEquiv hk).symm fun x ↦
          Matrix.fromBlocks (1 : Matrix (ReducedMomentRow d p) (ReducedMomentRow d p) ℝ) 0 L
            (1 : Matrix (Fin h × Fin p) (Fin h × Fin p) ℝ) ((momentRowEquiv hk).symm i) x *
          momentsMatrix vel Hstar x j).symm
      rw [hre, Matrix.det_mul, hdetL, one_mul, momentsDet_def, momentsMatrixSq_def]
    rw [isInvertibleMomentsMatrix_iff_det_ne_zero, hdetEq]
    rwa [← isInvertibleMomentsMatrix_iff_det_ne_zero]
  · intro F
    set u : Fin p → ℝ := kineticProjector k p *ᵥ F
    have hRed : reducedMomentsMatrix p vel *ᵥ M u =
        Sum.elim u (fun jc : Fin d × Fin p ↦ flux jc.1 u jc.2) := by
      ext row
      rcases row with r | ⟨j, r⟩
      · simpa [reducedMomentsMatrix_def, Matrix.mulVec, dotProduct] using
          congrFun ((isValidMaxwellian_iff.mp hM).1 u) r
      · have hj : (kineticProjector k p * kineticVelMatrix p (vel j)) *ᵥ M u = flux j u := by
          rw [← Matrix.mulVec_mulVec]; exact (isValidMaxwellian_iff.mp hM).2 u j
        simpa [reducedMomentsMatrix_def, firstOrderBlock_def, Matrix.mulVec, dotProduct] using
          congrFun hj r
    have hLmul : L *ᵥ (reducedMomentsMatrix p vel *ᵥ M u) = -(Hstar *ᵥ M u) := by
      rw [hRed]
      ext lr
      simp only [L, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.of_apply,
        Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib,
        Fintype.sum_prod_type]
      have hB : Hstar *ᵥ M u = (Hstar * B₀) *ᵥ u + ∑ j : Fin d, (Hstar * B j) *ᵥ flux j u := by
        rw [hLin u, Matrix.mulVec_add, Matrix.mulVec_sum, Matrix.mulVec_mulVec]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Matrix.mulVec_mulVec]
      have hBr := congrFun hB lr
      simp only [Pi.add_apply, Finset.sum_apply, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type] at hBr
      rw [hBr]
      ring
    change (Hstar + L * reducedMomentsMatrix p vel) *ᵥ M u = 0
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hLmul, add_neg_cancel]

end PropositionHMZero

/-! ### 4. Collision Conservation and First-Order Permutation Identities -/

section ConservationAndPermutation

/-- Block conservation identity `ℙ Ω = α ℙ` (`main.tex:618`). -/
theorem kineticProjector_mul_collisionMatrix {d h k p : ℕ} (hk : 1 + d + h = k)
    {vel : Fin d → Fin k → ℝ} {H : Matrix (Fin h × Fin p) (Fin k × Fin p) ℝ}
    (hQ : IsInvertibleMomentsMatrix hk (momentsMatrix vel H))
    (α : ℝ) (C_tilde : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ) :
    kineticProjector k p *
        collisionMatrix hk (momentsMatrix vel H) (momentCollisionBlock d h p α C_tilde) =
      α • kineticProjector k p := by
  rw [collisionMatrix_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    kineticProjector_mul_momentsInv hk hQ]
  have hsel : momentSelector0 d h p * momentCollisionBlock d h p α C_tilde =
      α • momentSelector0 d h p := by
    ext r idx
    rcases idx with (c | ⟨j, c⟩) | ⟨l, c⟩
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, momentCollisionBlock_def, momentSelector0_def,
        Matrix.one_apply]
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, momentCollisionBlock_def, momentSelector0_def]
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, momentCollisionBlock_def, momentSelector0_def]
  rw [hsel, Matrix.smul_mul, ← kineticProjector_eq_momentSelector0_mul_momentsMatrix vel H]

/-- Collision invariants: `ℙ Ω (M(ℙ F) - F) = 0` (`main.tex:364, 620`). -/
theorem kineticProjector_mulVec_collisionMatrix_sub_eq_zero {d h k p : ℕ}
    (hk : 1 + d + h = k) {vel : Fin d → Fin k → ℝ}
    {flux : Fin d → (Fin p → ℝ) → (Fin p → ℝ)}
    {M : (Fin p → ℝ) → (Fin k × Fin p → ℝ)} (hM : IsValidMaxwellian vel flux M)
    {H : Matrix (Fin h × Fin p) (Fin k × Fin p) ℝ}
    (hQ : IsInvertibleMomentsMatrix hk (momentsMatrix vel H))
    (α : ℝ) (C_tilde : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ)
    (F : Fin k × Fin p → ℝ) :
    kineticProjector k p *ᵥ
        (collisionMatrix hk (momentsMatrix vel H) (momentCollisionBlock d h p α C_tilde) *ᵥ
          (M (kineticProjector k p *ᵥ F) - F)) = 0 := by
  rw [Matrix.mulVec_mulVec, kineticProjector_mul_collisionMatrix hk hQ α C_tilde,
    Matrix.smul_mulVec, Matrix.mulVec_sub, (isValidMaxwellian_iff.mp hM).1, sub_self, smul_zero]

/-- Macroscopic conservation Eq. (, `main.tex:622-624`):
left-multiplying the kinetic system with collision matrix `Ω` by `ℙ` eliminates the collision
term, yielding conservation `ℙ F_t + ∑_i ℙ (Λ_i F_{x_i}) = 0`. -/
theorem macroscopic_conservation_of_kinetic {d h k p : ℕ} (hk : 1 + d + h = k)
    {vel : Fin d → Fin k → ℝ} {flux : Fin d → (Fin p → ℝ) → (Fin p → ℝ)}
    {M : (Fin p → ℝ) → (Fin k × Fin p → ℝ)} (hM : IsValidMaxwellian vel flux M)
    {H : Matrix (Fin h × Fin p) (Fin k × Fin p) ℝ}
    (hQ : IsInvertibleMomentsMatrix hk (momentsMatrix vel H))
    (α c : ℝ) (C_tilde : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ)
    {F F_t : Fin k × Fin p → ℝ} {F_x : Fin d → Fin k × Fin p → ℝ}
    (hKin : F_t + ∑ i : Fin d, kineticVelMatrix p (vel i) *ᵥ F_x i =
      c • (collisionMatrix hk (momentsMatrix vel H) (momentCollisionBlock d h p α C_tilde) *ᵥ
        (M (kineticProjector k p *ᵥ F) - F))) :
    kineticProjector k p *ᵥ F_t +
      ∑ i : Fin d, kineticProjector k p *ᵥ (kineticVelMatrix p (vel i) *ᵥ F_x i) = 0 := by
  have hL := congrArg (kineticProjector k p *ᵥ ·) hKin
  rw [Matrix.mulVec_add, Matrix.mulVec_sum, Matrix.mulVec_smul,
    kineticProjector_mulVec_collisionMatrix_sub_eq_zero hk hM hQ α C_tilde F, smul_zero] at hL
  exact hL

/-- Differentiable spacetime field form of macroscopic conservation (`main.tex:622-624`):
for a distribution field `F : ℝ × (Fin d → ℝ) → (Fin k × Fin p → ℝ)` solving the kinetic PDE
at `(t, x)`, the macroscopic density `u(t, x) = ℙ F(t, x)` satisfies
`∂_t u + ∑_i ∂_{x_i} (ℙ Λ_i F) = 0`. -/
theorem macroscopic_conservation_hasFDerivAt {d h k p : ℕ} (hk : 1 + d + h = k)
    {vel : Fin d → Fin k → ℝ} {flux : Fin d → (Fin p → ℝ) → (Fin p → ℝ)}
    {M : (Fin p → ℝ) → (Fin k × Fin p → ℝ)} (hM : IsValidMaxwellian vel flux M)
    {H : Matrix (Fin h × Fin p) (Fin k × Fin p) ℝ}
    (hQ : IsInvertibleMomentsMatrix hk (momentsMatrix vel H))
    (α c : ℝ) (C_tilde : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ)
    {F : ℝ × (Fin d → ℝ) → Fin k × Fin p → ℝ} {t : ℝ} {x : Fin d → ℝ}
    {DF : ℝ × (Fin d → ℝ) →L[ℝ] (Fin k × Fin p → ℝ)}
    (hDF : HasFDerivAt F DF (t, x))
    (hPDE : DF (1, 0) + ∑ i : Fin d, kineticVelMatrix p (vel i) *ᵥ DF (0, Pi.single i 1) =
      c • (collisionMatrix hk (momentsMatrix vel H) (momentCollisionBlock d h p α C_tilde) *ᵥ
        (M (kineticProjector k p *ᵥ F (t, x)) - F (t, x)))) :
    let PMap : (Fin k × Fin p → ℝ) →L[ℝ] (Fin p → ℝ) :=
      (kineticProjector k p).toLin'.toContinuousLinearMap
    let JMap : Fin d → (Fin k × Fin p → ℝ) →L[ℝ] (Fin p → ℝ) := fun i ↦
      (kineticProjector k p * kineticVelMatrix p (vel i)).toLin'.toContinuousLinearMap
    HasFDerivAt (fun tx ↦ kineticProjector k p *ᵥ F tx) (PMap.comp DF) (t, x) ∧
      (∀ i : Fin d, HasFDerivAt
        (fun tx ↦ kineticProjector k p *ᵥ (kineticVelMatrix p (vel i) *ᵥ F tx))
        ((JMap i).comp DF) (t, x)) ∧
      (PMap.comp DF) (1, 0) + ∑ i : Fin d, ((JMap i).comp DF) (0, Pi.single i 1) = 0 := by
  intro PMap JMap
  refine ⟨?_, ?_, ?_⟩
  · convert (ContinuousLinearMap.hasFDerivAt PMap).comp (t, x) hDF
    ext tx
    simp [PMap, Matrix.toLin'_apply']
  · intro i
    convert (ContinuousLinearMap.hasFDerivAt (JMap i)).comp (t, x) hDF
    ext tx
    simp [JMap, Matrix.toLin'_apply']
  · have hcons := macroscopic_conservation_of_kinetic hk hM hQ α c C_tilde hPDE
    simpa [PMap, JMap, Matrix.mulVec_mulVec] using hcons

/-- Eq. (, `main.tex:845`):
`[ℙ Λ₁; ...; ℙ Λ_d] Ω = C̃ [ℙ Λ₁; ...; ℙ Λ_d]`. -/
theorem firstOrderBlock_mul_collisionMatrix {d h k p : ℕ} (hk : 1 + d + h = k)
    {vel : Fin d → Fin k → ℝ} {H : Matrix (Fin h × Fin p) (Fin k × Fin p) ℝ}
    (hQ : IsInvertibleMomentsMatrix hk (momentsMatrix vel H))
    (α : ℝ) (C_tilde : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ) :
    firstOrderBlock p vel *
        collisionMatrix hk (momentsMatrix vel H) (momentCollisionBlock d h p α C_tilde) =
      C_tilde * firstOrderBlock p vel := by
  rw [collisionMatrix_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    firstOrderBlock_mul_momentsInv hk hQ]
  have hsel : momentSelector1 d h p * momentCollisionBlock d h p α C_tilde =
      C_tilde * momentSelector1 d h p := by
    ext ir idx
    rcases idx with (c | jc) | lc
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, momentCollisionBlock_def, momentSelector1_def]
    · simp only [Matrix.mul_apply, Fintype.sum_sum_type, momentSelector1_apply_inl_inl, zero_mul,
        Finset.sum_const_zero, momentSelector1_apply_inl_inr, momentCollisionBlock_def,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₁₂,
        momentSelector1_apply_inr, add_zero]
      have hL : (∑ x : Fin d × Fin p,
          (if ir = x then (1 : ℝ) else 0) * C_tilde x jc) = C_tilde ir jc := by
        rw [Finset.sum_eq_single ir]
        · simp
        · intro x _ hx; simp [hx.symm]
        · intro hir; exact absurd (Finset.mem_univ ir) hir
      have hR : (∑ x : Fin d × Fin p,
          C_tilde ir x * if x = jc then (1 : ℝ) else 0) = C_tilde ir jc := by
        rw [Finset.sum_eq_single jc]
        · simp
        · intro x _ hx; simp [hx]
        · intro hjc; exact absurd (Finset.mem_univ jc) hjc
      rw [hL, hR, zero_add]
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, momentCollisionBlock_def, momentSelector1_def]
  rw [hsel, Matrix.mul_assoc, ← firstOrderBlock_eq_momentSelector1_mul_momentsMatrix vel H]

/-- Eq. (, `main.tex:656-670`):
`[ℙ Λ₁; ...; ℙ Λ_d] Ω⁻¹ = C̃⁻¹ [ℙ Λ₁; ...; ℙ Λ_d]` for regularized `Ω⁻¹`. -/
theorem firstOrderBlock_mul_regCollisionInv {d h k p : ℕ} (hk : 1 + d + h = k)
    {vel : Fin d → Fin k → ℝ} {H : Matrix (Fin h × Fin p) (Fin k × Fin p) ℝ}
    (hQ : IsInvertibleMomentsMatrix hk (momentsMatrix vel H))
    (C_tilde_inv : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ) :
    firstOrderBlock p vel * regCollisionInv hk (momentsMatrix vel H) C_tilde_inv =
      C_tilde_inv * firstOrderBlock p vel := by
  rw [regCollisionInv_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    firstOrderBlock_mul_momentsInv hk hQ]
  have hsel : momentSelector1 d h p * regCollisionInvBlock d h p C_tilde_inv =
      C_tilde_inv * momentSelector1 d h p := by
    ext ir idx
    rcases idx with (c | jc) | lc
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, regCollisionInvBlock_def, momentSelector1_def]
    · simp only [Matrix.mul_apply, Fintype.sum_sum_type, momentSelector1_apply_inl_inl, zero_mul,
        Finset.sum_const_zero, momentSelector1_apply_inl_inr, regCollisionInvBlock_def,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₁₂,
        momentSelector1_apply_inr, add_zero]
      have hL : (∑ x : Fin d × Fin p,
          (if ir = x then (1 : ℝ) else 0) * C_tilde_inv x jc) = C_tilde_inv ir jc := by
        rw [Finset.sum_eq_single ir]
        · simp
        · intro x _ hx; simp [hx.symm]
        · intro hir; exact absurd (Finset.mem_univ ir) hir
      have hR : (∑ x : Fin d × Fin p,
          C_tilde_inv ir x * if x = jc then (1 : ℝ) else 0) = C_tilde_inv ir jc := by
        rw [Finset.sum_eq_single jc]
        · simp
        · intro x _ hx; simp [hx]
        · intro hjc; exact absurd (Finset.mem_univ jc) hjc
      rw [hL, hR, zero_add]
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, regCollisionInvBlock_def, momentSelector1_def]
  rw [hsel, Matrix.mul_assoc, ← firstOrderBlock_eq_momentSelector1_mul_momentsMatrix vel H]

/-- Exact right-inverse identity `Ω * Ω⁻¹ = I` for `Ω = Q⁻¹ diag(α I_p, C̃, α I_{hp}) Q` when
`α ≠ 0` and `IsUnit C̃`. -/
theorem collisionMatrix_mul_inv {d h k p : ℕ} (hk : 1 + d + h = k)
    {vel : Fin d → Fin k → ℝ} {H : Matrix (Fin h × Fin p) (Fin k × Fin p) ℝ}
    (hQ : IsInvertibleMomentsMatrix hk (momentsMatrix vel H))
    {α : ℝ} (hα : α ≠ 0) {C_tilde : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ}
    (hC : IsUnit C_tilde) :
    collisionMatrix hk (momentsMatrix vel H) (momentCollisionBlock d h p α C_tilde) *
        collisionMatrix hk (momentsMatrix vel H) (momentCollisionBlock d h p α⁻¹ C_tilde⁻¹) =
      1 := by
  let Q := momentsMatrix vel H
  have hCCinv :
      momentCollisionBlock d h p α C_tilde * momentCollisionBlock d h p α⁻¹ C_tilde⁻¹ = 1 := by
    rw [momentCollisionBlock_def, momentCollisionBlock_def, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    have h11 :
        Matrix.fromBlocks (α • (1 : Matrix (Fin p) (Fin p) ℝ)) 0 0 C_tilde *
          Matrix.fromBlocks (α⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ)) 0 0 C_tilde⁻¹ = 1 := by
      rw [Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, smul_zero, inv_mul_cancel₀ hα, one_smul, Matrix.one_mul,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det C_tilde).mp hC),
        Matrix.fromBlocks_one]
    have h22 :
        (α • (1 : Matrix (Fin h × Fin p) (Fin h × Fin p) ℝ)) *
          (α⁻¹ • (1 : Matrix (Fin h × Fin p) (Fin h × Fin p) ℝ)) = 1 := by
      simp [smul_smul, inv_mul_cancel₀ hα]
    rw [h11, h22, Matrix.fromBlocks_one]
  calc
    collisionMatrix hk Q (momentCollisionBlock d h p α C_tilde) *
        collisionMatrix hk Q (momentCollisionBlock d h p α⁻¹ C_tilde⁻¹)
      = momentsInv hk Q * (momentCollisionBlock d h p α C_tilde * (Q * momentsInv hk Q) *
          momentCollisionBlock d h p α⁻¹ C_tilde⁻¹) * Q := by
        simp only [collisionMatrix_def, Matrix.mul_assoc]
    _ = momentsInv hk Q * (momentCollisionBlock d h p α C_tilde *
          momentCollisionBlock d h p α⁻¹ C_tilde⁻¹) * Q := by
        rw [momentsMatrix_mul_inv hk hQ, Matrix.mul_one]
    _ = momentsInv hk Q * Q := by rw [hCCinv, Matrix.mul_one]
    _ = 1 := inv_mul_momentsMatrix hk hQ

/-- Exact left-inverse identity `Ω⁻¹ * Ω = I` for `Ω = Q⁻¹ diag(α I_p, C̃, α I_{hp}) Q` when
`α ≠ 0` and `IsUnit C̃`. -/
theorem inv_mul_collisionMatrix {d h k p : ℕ} (hk : 1 + d + h = k)
    {vel : Fin d → Fin k → ℝ} {H : Matrix (Fin h × Fin p) (Fin k × Fin p) ℝ}
    (hQ : IsInvertibleMomentsMatrix hk (momentsMatrix vel H))
    {α : ℝ} (hα : α ≠ 0) {C_tilde : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ}
    (hC : IsUnit C_tilde) :
    collisionMatrix hk (momentsMatrix vel H) (momentCollisionBlock d h p α⁻¹ C_tilde⁻¹) *
        collisionMatrix hk (momentsMatrix vel H) (momentCollisionBlock d h p α C_tilde) =
      1 := by
  have hCdet : IsUnit C_tilde.det := (Matrix.isUnit_iff_isUnit_det C_tilde).mp hC
  have hCinv : IsUnit C_tilde⁻¹ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_nonsing_inv]
    exact hCdet.ringInverse
  have h := collisionMatrix_mul_inv hk hQ (inv_ne_zero hα) hCinv
  simpa [inv_inv, Matrix.nonsing_inv_nonsing_inv C_tilde hCdet] using h

/-- Invertible Eq. (, `main.tex:656-670`):
`[ℙ Λ₁; ...; ℙ Λ_d] Ω⁻¹ = C̃⁻¹ [ℙ Λ₁; ...; ℙ Λ_d]` for
`Ω⁻¹ = Q⁻¹ diag(α⁻¹ I_p, C̃⁻¹, α⁻¹ I_{hp}) Q`. -/
theorem firstOrderBlock_mul_collisionInv {d h k p : ℕ} (hk : 1 + d + h = k)
    {vel : Fin d → Fin k → ℝ} {H : Matrix (Fin h × Fin p) (Fin k × Fin p) ℝ}
    (hQ : IsInvertibleMomentsMatrix hk (momentsMatrix vel H))
    (α : ℝ) (C_tilde : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ) :
    firstOrderBlock p vel *
        collisionMatrix hk (momentsMatrix vel H) (momentCollisionBlock d h p α⁻¹ C_tilde⁻¹) =
      C_tilde⁻¹ * firstOrderBlock p vel :=
  firstOrderBlock_mul_collisionMatrix hk hQ α⁻¹ C_tilde⁻¹

/-- High-order moment action of `Ω`: `ℍ Ω = α ℍ` (`main.tex:767`). -/
theorem highMoment_mul_collisionMatrix {d h k p : ℕ} (hk : 1 + d + h = k)
    {vel : Fin d → Fin k → ℝ} {H : Matrix (Fin h × Fin p) (Fin k × Fin p) ℝ}
    (hQ : IsInvertibleMomentsMatrix hk (momentsMatrix vel H))
    (α : ℝ) (C_tilde : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ) :
    H * collisionMatrix hk (momentsMatrix vel H) (momentCollisionBlock d h p α C_tilde) =
      α • H := by
  rw [collisionMatrix_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc, highMoment_mul_momentsInv hk hQ]
  have hsel : momentSelector2 d h p * momentCollisionBlock d h p α C_tilde =
      α • momentSelector2 d h p := by
    ext lr idx
    rcases idx with c | lc
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, momentCollisionBlock_def, momentSelector2_def]
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, momentCollisionBlock_def, momentSelector2_def,
        Matrix.one_apply]
  rw [hsel, Matrix.smul_mul, ← highMoment_eq_momentSelector2_mul_momentsMatrix vel H]

/-- Regularized inverse annihilates high-order moments: `ℍ Ω⁻¹ = 0` (`main.tex:786`). -/
theorem highMoment_mul_regCollisionInv {d h k p : ℕ} (hk : 1 + d + h = k)
    {vel : Fin d → Fin k → ℝ} {H : Matrix (Fin h × Fin p) (Fin k × Fin p) ℝ}
    (hQ : IsInvertibleMomentsMatrix hk (momentsMatrix vel H))
    (C_tilde_inv : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ) :
    H * regCollisionInv hk (momentsMatrix vel H) C_tilde_inv = 0 := by
  rw [regCollisionInv_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc, highMoment_mul_momentsInv hk hQ]
  have hsel : momentSelector2 d h p * regCollisionInvBlock d h p C_tilde_inv = 0 := by
    ext lr idx
    rcases idx with c | lc <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, regCollisionInvBlock_def, momentSelector2_def]
  rw [hsel, Matrix.zero_mul]

end ConservationAndPermutation

/-! ### 5. Proposition 2 (`prop:1`): Regularized Models as Jin--Xin Methods -/

section JinXinEquivalence

/-- Right-inverse pseudo-inverse `Q̄⁺ = Q⁻¹ [I_{(d+1)p}; 0]` from Proposition 2
(`main.tex:879-885`). -/
noncomputable def reducedMomentsPinv {d h k p : ℕ} (hk : 1 + d + h = k)
    (Q : Matrix (MomentRow d h p) (Fin k × Fin p) ℝ) :
    Matrix (Fin k × Fin p) (ReducedMomentRow d p) ℝ :=
  momentsInv hk Q * reducedMomentInclusion d h p

lemma reducedMomentsPinv_def {d h k p : ℕ} (hk : 1 + d + h = k)
    (Q : Matrix (MomentRow d h p) (Fin k × Fin p) ℝ) :
    reducedMomentsPinv hk Q = momentsInv hk Q * reducedMomentInclusion d h p := by rfl

/-- `Q̄ Q̄⁺ = I_{(d+1)p}` (`main.tex:894`). -/
theorem reducedMomentsMatrix_mul_reducedMomentsPinv {d h k p : ℕ} (hk : 1 + d + h = k)
    {vel : Fin d → Fin k → ℝ} {H : Matrix (Fin h × Fin p) (Fin k × Fin p) ℝ}
    (hQ : IsInvertibleMomentsMatrix hk (momentsMatrix vel H)) :
    reducedMomentsMatrix p vel * reducedMomentsPinv hk (momentsMatrix vel H) = 1 := by
  rw [reducedMomentsPinv_def, ← Matrix.mul_assoc, reducedMomentsMatrix_mul_momentsInv hk hQ,
    momentSelector01_mul_reducedMomentInclusion]

/-- `Q̄⁺` is a `{1,2}`-reflexive inverse of `Q̄` (`main.tex:823, 894`). -/
theorem isReflexiveInverse_reducedMomentsPinv {d h k p : ℕ} (hk : 1 + d + h = k)
    {vel : Fin d → Fin k → ℝ} {H : Matrix (Fin h × Fin p) (Fin k × Fin p) ℝ}
    (hQ : IsInvertibleMomentsMatrix hk (momentsMatrix vel H)) :
    Matrix.IsReflexiveInverse (reducedMomentsMatrix p vel)
      (reducedMomentsPinv hk (momentsMatrix vel H)) := by
  rw [Matrix.isReflexiveInverse_iff]
  have h1 := reducedMomentsMatrix_mul_reducedMomentsPinv hk hQ
  exact ⟨by rw [h1, Matrix.one_mul], by rw [Matrix.mul_assoc, h1, Matrix.mul_one]⟩

/-- `ℍ Q̄⁺ = 0`: reconstructing from Jin--Xin variables yields zero high-order moments. -/
theorem highMoment_mul_reducedMomentsPinv {d h k p : ℕ} (hk : 1 + d + h = k)
    {vel : Fin d → Fin k → ℝ} {H : Matrix (Fin h × Fin p) (Fin k × Fin p) ℝ}
    (hQ : IsInvertibleMomentsMatrix hk (momentsMatrix vel H)) :
    H * reducedMomentsPinv hk (momentsMatrix vel H) = 0 := by
  rw [reducedMomentsPinv_def, ← Matrix.mul_assoc, highMoment_mul_momentsInv hk hQ,
    momentSelector2_mul_reducedMomentInclusion]

/-- Reconstructing `F = Q̄⁺ (Q̄ F)` whenever `ℍ F = 0` (`main.tex:858-863`). -/
theorem dist_eq_reducedMomentsPinv_mulVec {d h k p : ℕ} (hk : 1 + d + h = k)
    {vel : Fin d → Fin k → ℝ} {H : Matrix (Fin h × Fin p) (Fin k × Fin p) ℝ}
    (hQ : IsInvertibleMomentsMatrix hk (momentsMatrix vel H))
    {F : Fin k × Fin p → ℝ} (hF : H *ᵥ F = 0) :
    F = reducedMomentsPinv hk (momentsMatrix vel H) *ᵥ (reducedMomentsMatrix p vel *ᵥ F) := by
  have hLeft := inv_mul_momentsMatrix hk hQ
  have hId : F = momentsInv hk (momentsMatrix vel H) *ᵥ (momentsMatrix vel H *ᵥ F) := by
    rw [Matrix.mulVec_mulVec, hLeft, Matrix.one_mulVec]
  have hBlk : momentsMatrix vel H *ᵥ F =
      reducedMomentInclusion d h p *ᵥ (reducedMomentsMatrix p vel *ᵥ F) := by
    ext idx
    rcases idx with r | lr
    · have hL : (momentsMatrix vel H *ᵥ F) (Sum.inl r) = (reducedMomentsMatrix p vel *ᵥ F) r := by
        simp [momentsMatrix_def, Matrix.mulVec, dotProduct]
      have hR : (reducedMomentInclusion d h p *ᵥ (reducedMomentsMatrix p vel *ᵥ F))
          (Sum.inl r) = (reducedMomentsMatrix p vel *ᵥ F) r := by
        rw [Matrix.mulVec, dotProduct]
        simp only [reducedMomentInclusion_apply_inl]
        rw [Finset.sum_eq_single r]
        · simp
        · intro c _ hc; simp [hc]
        · intro hr; exact absurd (Finset.mem_univ r) hr
      rw [hL, hR]
    · have h0 : (H *ᵥ F) lr = 0 := congrFun hF lr
      simpa [momentsMatrix_def, Matrix.mulVec, dotProduct, reducedMomentInclusion_def,
        momentSelector01_def, Fintype.sum_sum_type] using h0
  rw [reducedMomentsPinv_def, ← Matrix.mulVec_mulVec, ← hBlk, ← hId]

/-- Jin--Xin transport matrix `A_i = Q̄ Λ_i Q̄⁺` (`main.tex:816`). -/
def jinXinAdvMatrix {d k : ℕ} (p : ℕ) (vel : Fin d → Fin k → ℝ)
    (Qbar_plus : Matrix (Fin k × Fin p) (ReducedMomentRow d p) ℝ) (i : Fin d) :
    Matrix (ReducedMomentRow d p) (ReducedMomentRow d p) ℝ :=
  reducedMomentsMatrix p vel * kineticVelMatrix p (vel i) * Qbar_plus

lemma jinXinAdvMatrix_def {d k : ℕ} (p : ℕ) (vel : Fin d → Fin k → ℝ)
    (Qbar_plus : Matrix (Fin k × Fin p) (ReducedMomentRow d p) ℝ) (i : Fin d) :
    jinXinAdvMatrix p vel Qbar_plus i =
      reducedMomentsMatrix p vel * kineticVelMatrix p (vel i) * Qbar_plus := by rfl

/-- Right-hand-side relaxation vector `[0; (‖Λ‖ / ℓ) (C̃ / ε) (f(u) - v)]` of the Jin--Xin
system (`main.tex:805-813`). -/
def jinXinRelaxRHS {d p : ℕ} (flux : Fin d → (Fin p → ℝ) → (Fin p → ℝ))
    (C_tilde : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ) (scale : ℝ)
    (U : ReducedMomentRow d p → ℝ) : ReducedMomentRow d p → ℝ :=
  Sum.elim (fun _ ↦ 0)
    (scale • (C_tilde *ᵥ fun x : Fin d × Fin p ↦ flux x.1 (U ∘ Sum.inl) x.2 - U (Sum.inr x)))

lemma jinXinRelaxRHS_def {d p : ℕ} (flux : Fin d → (Fin p → ℝ) → (Fin p → ℝ))
    (C_tilde : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ) (scale : ℝ)
    (U : ReducedMomentRow d p → ℝ) :
    jinXinRelaxRHS flux C_tilde scale U =
      Sum.elim (fun _ ↦ 0) (scale •
        (C_tilde *ᵥ fun x : Fin d × Fin p ↦ flux x.1 (U ∘ Sum.inl) x.2 - U (Sum.inr x))) := by rfl

@[simp, grind =]
lemma jinXinRelaxRHS_apply_inl {d p : ℕ} (flux : Fin d → (Fin p → ℝ) → (Fin p → ℝ))
    (C_tilde : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ) (scale : ℝ)
    (U : ReducedMomentRow d p → ℝ) (r : Fin p) :
    jinXinRelaxRHS flux C_tilde scale U (Sum.inl r) = 0 := by rfl

@[simp, grind =]
lemma jinXinRelaxRHS_apply_inr {d p : ℕ} (flux : Fin d → (Fin p → ℝ) → (Fin p → ℝ))
    (C_tilde : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ) (scale : ℝ)
    (U : ReducedMomentRow d p → ℝ) (ir : Fin d × Fin p) :
    jinXinRelaxRHS flux C_tilde scale U (Sum.inr ir) =
      scale *
        (C_tilde *ᵥ fun x : Fin d × Fin p ↦ flux x.1 (U ∘ Sum.inl) x.2 - U (Sum.inr x)) ir := by
  rfl

private theorem reducedMomentsMatrix_mulVec_collision_eq_jinXinRelaxRHS {d h k p : ℕ}
    (hk : 1 + d + h = k) {vel : Fin d → Fin k → ℝ}
    {flux : Fin d → (Fin p → ℝ) → (Fin p → ℝ)}
    {M : (Fin p → ℝ) → (Fin k × Fin p → ℝ)} (hM : IsValidMaxwellian vel flux M)
    {H : Matrix (Fin h × Fin p) (Fin k × Fin p) ℝ}
    (hQ : IsInvertibleMomentsMatrix hk (momentsMatrix vel H))
    (α scale : ℝ) (C_tilde : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ)
    (F : Fin k × Fin p → ℝ) :
    reducedMomentsMatrix p vel *ᵥ
        (scale • (collisionMatrix hk (momentsMatrix vel H) (momentCollisionBlock d h p α C_tilde) *ᵥ
          (M (kineticProjector k p *ᵥ F) - F))) =
      jinXinRelaxRHS flux C_tilde scale (reducedMomentsMatrix p vel *ᵥ F) := by
  ext row
  rcases row with r | ir
  · have hc := congrFun
      (kineticProjector_mulVec_collisionMatrix_sub_eq_zero hk hM hQ α C_tilde F) r
    have hL :
        (reducedMomentsMatrix p vel *ᵥ
          (scale • (collisionMatrix hk (momentsMatrix vel H)
            (momentCollisionBlock d h p α C_tilde) *ᵥ (M (kineticProjector k p *ᵥ F) - F))))
          (Sum.inl r) =
          scale *
            (kineticProjector k p *ᵥ
              (collisionMatrix hk (momentsMatrix vel H) (momentCollisionBlock d h p α C_tilde) *ᵥ
                (M (kineticProjector k p *ᵥ F) - F))) r := by
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      simp [reducedMomentsMatrix_def, Matrix.mulVec, dotProduct]
    rw [hL, hc, Pi.zero_apply, mul_zero, jinXinRelaxRHS_apply_inl]
  · have hperm := firstOrderBlock_mul_collisionMatrix hk hQ α C_tilde
    have hdiff : firstOrderBlock p vel *ᵥ (M (kineticProjector k p *ᵥ F) - F) =
        fun x : Fin d × Fin p ↦
          flux x.1 ((reducedMomentsMatrix p vel *ᵥ F) ∘ Sum.inl) x.2 -
            (reducedMomentsMatrix p vel *ᵥ F) (Sum.inr x) := by
      ext ⟨i, r⟩
      have hMi := congrFun ((isValidMaxwellian_iff.mp hM).2 (kineticProjector k p *ᵥ F) i) r
      have hu : (reducedMomentsMatrix p vel *ᵥ F) ∘ Sum.inl = kineticProjector k p *ᵥ F := by
        ext c; simp [reducedMomentsMatrix_def, Matrix.mulVec, dotProduct]
      have hv : (reducedMomentsMatrix p vel *ᵥ F) (Sum.inr (i, r)) =
          (firstOrderBlock p vel *ᵥ F) (i, r) := by
        simp [reducedMomentsMatrix_def, Matrix.mulVec, dotProduct]
      rw [Matrix.mulVec_sub, Pi.sub_apply, firstOrderBlock_mulVec, hMi, hu, hv]
    have hrow :
        (reducedMomentsMatrix p vel *ᵥ
          (collisionMatrix hk (momentsMatrix vel H) (momentCollisionBlock d h p α C_tilde) *ᵥ
            (M (kineticProjector k p *ᵥ F) - F))) (Sum.inr ir) =
        (C_tilde *ᵥ (firstOrderBlock p vel *ᵥ (M (kineticProjector k p *ᵥ F) - F))) ir := by
      have hsub : (reducedMomentsMatrix p vel *ᵥ
          (collisionMatrix hk (momentsMatrix vel H) (momentCollisionBlock d h p α C_tilde) *ᵥ
            (M (kineticProjector k p *ᵥ F) - F))) (Sum.inr ir) =
          ((firstOrderBlock p vel *
              collisionMatrix hk (momentsMatrix vel H) (momentCollisionBlock d h p α C_tilde)) *ᵥ
            (M (kineticProjector k p *ᵥ F) - F)) ir := by
        rw [Matrix.mulVec_mulVec]
        simp [reducedMomentsMatrix_def, Matrix.mulVec, dotProduct]
      rw [hsub, hperm, Matrix.mulVec_mulVec]
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hrow, hdiff, jinXinRelaxRHS_apply_inr]

/-- Proposition 2 (, `main.tex:793-895`): when `∀ i, ℍ F_{x_i} = 0` with
`U = Q̄ F`, `U_t = Q̄ F_t`, `U_x i = Q̄ F_x i`, the `Q̄`-projected kinetic equation equals the
Jin--Xin system `U_t + ∑_i A_i U_{x_i} = [0; scale * C̃ (f(u) - v)]`. -/
theorem proposition_regularized_jinXin_iff {d h k p : ℕ} (hk : 1 + d + h = k)
    {vel : Fin d → Fin k → ℝ} {flux : Fin d → (Fin p → ℝ) → (Fin p → ℝ)}
    {M : (Fin p → ℝ) → (Fin k × Fin p → ℝ)} (hM : IsValidMaxwellian vel flux M)
    {H : Matrix (Fin h × Fin p) (Fin k × Fin p) ℝ}
    (hQ : IsInvertibleMomentsMatrix hk (momentsMatrix vel H))
    (α scale : ℝ) (C_tilde : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ)
    {F F_t : Fin k × Fin p → ℝ} {F_x : Fin d → Fin k × Fin p → ℝ}
    (hRegFx : ∀ i : Fin d, H *ᵥ F_x i = 0) :
    let Q := momentsMatrix vel H
    let Qbar := reducedMomentsMatrix p vel
    let QbarPlus := reducedMomentsPinv hk Q
    let A := jinXinAdvMatrix p vel QbarPlus
    let U := Qbar *ᵥ F
    let U_t := Qbar *ᵥ F_t
    let U_x : Fin d → ReducedMomentRow d p → ℝ := fun i ↦ Qbar *ᵥ F_x i
    (Qbar *ᵥ (F_t + ∑ i : Fin d, kineticVelMatrix p (vel i) *ᵥ F_x i) =
      Qbar *ᵥ (scale • (collisionMatrix hk Q (momentCollisionBlock d h p α C_tilde) *ᵥ
        (M (kineticProjector k p *ᵥ F) - F)))) ↔
    (U_t + ∑ i : Fin d, A i *ᵥ U_x i = jinXinRelaxRHS flux C_tilde scale U) := by
  intro Q Qbar QbarPlus A U U_t U_x
  have hLHS :
      Qbar *ᵥ (F_t + ∑ i : Fin d, kineticVelMatrix p (vel i) *ᵥ F_x i) =
        U_t + ∑ i : Fin d, A i *ᵥ U_x i := by
    rw [Matrix.mulVec_add, Matrix.mulVec_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hFxi : F_x i = QbarPlus *ᵥ U_x i := dist_eq_reducedMomentsPinv_mulVec hk hQ (hRegFx i)
    nth_rw 1 [hFxi]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rfl
  have hRHS := reducedMomentsMatrix_mulVec_collision_eq_jinXinRelaxRHS
    hk hM hQ α scale C_tilde F
  rw [hLHS, hRHS]

/-- Forward direction of Proposition 2 (`main.tex:827-876`): any regularized solution
`F` (`ℍ F = 0`, `∀ i, ℍ F_{x_i} = 0`) of the kinetic equation satisfies the Jin--Xin system for
`U = Q̄ F`, with `F = Q̄⁺ U`, `ℙ F = u`, and `ℙ Λ_i F = v_i`. -/
theorem proposition_regularized_jinXin_of_kinetic {d h k p : ℕ} (hk : 1 + d + h = k)
    {vel : Fin d → Fin k → ℝ} {flux : Fin d → (Fin p → ℝ) → (Fin p → ℝ)}
    {M : (Fin p → ℝ) → (Fin k × Fin p → ℝ)} (hM : IsValidMaxwellian vel flux M)
    {H : Matrix (Fin h × Fin p) (Fin k × Fin p) ℝ}
    (hQ : IsInvertibleMomentsMatrix hk (momentsMatrix vel H))
    (α scale : ℝ) (C_tilde : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ)
    {F F_t : Fin k × Fin p → ℝ} {F_x : Fin d → Fin k × Fin p → ℝ}
    (hRegF : H *ᵥ F = 0) (hRegFx : ∀ i : Fin d, H *ᵥ F_x i = 0)
    (hKin : F_t + ∑ i : Fin d, kineticVelMatrix p (vel i) *ᵥ F_x i =
      scale • (collisionMatrix hk (momentsMatrix vel H) (momentCollisionBlock d h p α C_tilde) *ᵥ
        (M (kineticProjector k p *ᵥ F) - F))) :
    let Q := momentsMatrix vel H
    let Qbar := reducedMomentsMatrix p vel
    let QbarPlus := reducedMomentsPinv hk Q
    let A := jinXinAdvMatrix p vel QbarPlus
    let U := Qbar *ᵥ F
    F = QbarPlus *ᵥ U ∧
      Qbar *ᵥ F_t + ∑ i : Fin d, A i *ᵥ (Qbar *ᵥ F_x i) = jinXinRelaxRHS flux C_tilde scale U := by
  refine ⟨dist_eq_reducedMomentsPinv_mulVec hk hQ hRegF, ?_⟩
  exact (proposition_regularized_jinXin_iff hk hM hQ α scale C_tilde hRegFx).mp
    (congrArg (reducedMomentsMatrix p vel *ᵥ ·) hKin)

/-- Converse direction of Proposition 2: any Jin--Xin solution `(U, U_t, U_x)` lifts via
`F = Q̄⁺ U`, `F_t = Q̄⁺ U_t`, `F_x = Q̄⁺ U_x` to a regularized distribution (`ℍ F = 0`) satisfying
`Q̄ F = U` and the projected kinetic system. -/
theorem proposition_regularized_jinXin_to_kinetic {d h k p : ℕ} (hk : 1 + d + h = k)
    {vel : Fin d → Fin k → ℝ} {flux : Fin d → (Fin p → ℝ) → (Fin p → ℝ)}
    {M : (Fin p → ℝ) → (Fin k × Fin p → ℝ)} (hM : IsValidMaxwellian vel flux M)
    {H : Matrix (Fin h × Fin p) (Fin k × Fin p) ℝ}
    (hQ : IsInvertibleMomentsMatrix hk (momentsMatrix vel H))
    (α scale : ℝ) (C_tilde : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ)
    {U U_t : ReducedMomentRow d p → ℝ} {U_x : Fin d → ReducedMomentRow d p → ℝ}
    (hJX : U_t + ∑ i : Fin d,
      jinXinAdvMatrix p vel (reducedMomentsPinv hk (momentsMatrix vel H)) i *ᵥ U_x i =
        jinXinRelaxRHS flux C_tilde scale U) :
    let Q := momentsMatrix vel H
    let Qbar := reducedMomentsMatrix p vel
    let QbarPlus := reducedMomentsPinv hk Q
    let F := QbarPlus *ᵥ U
    let F_t := QbarPlus *ᵥ U_t
    let F_x := fun i ↦ QbarPlus *ᵥ U_x i
    H *ᵥ F = 0 ∧ Qbar *ᵥ F = U ∧
      Qbar *ᵥ (F_t + ∑ i : Fin d, kineticVelMatrix p (vel i) *ᵥ F_x i) =
        Qbar *ᵥ (scale • (collisionMatrix hk Q (momentCollisionBlock d h p α C_tilde) *ᵥ
          (M (kineticProjector k p *ᵥ F) - F))) := by
  intro Q Qbar QbarPlus F F_t F_x
  have hRegF : H *ᵥ F = 0 := by
    rw [Matrix.mulVec_mulVec, highMoment_mul_reducedMomentsPinv hk hQ, Matrix.zero_mulVec]
  have hRegFx : ∀ i : Fin d, H *ᵥ F_x i = 0 := fun i ↦ by
    rw [Matrix.mulVec_mulVec, highMoment_mul_reducedMomentsPinv hk hQ, Matrix.zero_mulVec]
  have hQF : Qbar *ᵥ F = U := by
    rw [Matrix.mulVec_mulVec, reducedMomentsMatrix_mul_reducedMomentsPinv hk hQ, Matrix.one_mulVec]
  have hQFt : Qbar *ᵥ F_t = U_t := by
    rw [Matrix.mulVec_mulVec, reducedMomentsMatrix_mul_reducedMomentsPinv hk hQ, Matrix.one_mulVec]
  have hQFx : ∀ i : Fin d, Qbar *ᵥ F_x i = U_x i := fun i ↦ by
    rw [Matrix.mulVec_mulVec, reducedMomentsMatrix_mul_reducedMomentsPinv hk hQ, Matrix.one_mulVec]
  refine ⟨hRegF, hQF, ?_⟩
  exact (proposition_regularized_jinXin_iff hk hM hQ α scale C_tilde hRegFx).mpr (by
    change Qbar *ᵥ F_t + ∑ i : Fin d, jinXinAdvMatrix p vel QbarPlus i *ᵥ (Qbar *ᵥ F_x i) =
      jinXinRelaxRHS flux C_tilde scale (Qbar *ᵥ F)
    rw [hQFt, hQF]
    simp_rw [hQFx]
    exact hJX)

/-- Joint non-vacuity witness for `MomentsAndJinXin`: the 2D four-wave (`d=2, k=4, p=1, h=1`)
velocities `±1`, zero-flux Maxwellian `M(u) = (u/4, u/4, u/4, u/4)`, and `H = [1, 1, -1, -1]`
satisfy invertibility, `IsValidMaxwellian`, `H M(u) = 0`, and `IsReflexiveInverse Q̄ Q̄⁺`. -/
theorem momentsAndJinXin_nonvacuous :
    let vel : Fin 2 → Fin 4 → ℝ := fun i ↦ match i.val with
      | 0 => ![-1, 1, 0, 0]
      | _ => ![0, 0, -1, 1]
    let flux : Fin 2 → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ _ _ ↦ 0
    let M : (Fin 1 → ℝ) → (Fin 4 × Fin 1 → ℝ) := fun u ⟨_, _⟩ ↦ u 0 / 4
    ∃ H : Matrix (Fin 1 × Fin 1) (Fin 4 × Fin 1) ℝ,
      IsInvertibleMomentsMatrix (by omega : 1 + 2 + 1 = 4) (momentsMatrix vel H) ∧
        IsValidMaxwellian vel flux M ∧
        (∀ F, H *ᵥ M (kineticProjector 4 1 *ᵥ F) = 0) ∧
        Matrix.IsReflexiveInverse (reducedMomentsMatrix 1 vel)
          (reducedMomentsPinv (by omega : 1 + 2 + 1 = 4) (momentsMatrix vel H)) := by
  intro vel flux M
  let Hstar : Matrix (Fin 1 × Fin 1) (Fin 4 × Fin 1) ℝ :=
    Matrix.of fun _ ⟨w, _⟩ ↦ if w.val < 2 then 2 else 0
  have hM : IsValidMaxwellian vel flux M := by
    rw [isValidMaxwellian_iff]
    constructor
    · intro u; ext r; fin_cases r
      simp [M]
      ring
    · intro u i; ext r; fin_cases r; fin_cases i
      · simp [vel, flux, M, Fin.sum_univ_four]
      · simp [vel, flux, M, Fin.sum_univ_four]
  have hQstar : IsInvertibleMomentsMatrix (by omega : 1 + 2 + 1 = 4)
      (momentsMatrix vel Hstar) := by
    rw [isInvertibleMomentsMatrix_iff_det_ne_zero, momentsDet_def]
    let e4 : Fin 4 × Fin 1 ≃ Fin 4 :=
      { toFun := Prod.fst
        invFun := fun i ↦ (i, 0)
        left_inv := fun ⟨i, j⟩ ↦ by fin_cases j; rfl
        right_inv := fun _ ↦ rfl }
    let MZ : Matrix (Fin 4) (Fin 4) ℤ :=
      Matrix.of ![![1, 1, 1, 1], ![-1, 1, 0, 0], ![0, 0, -1, 1], ![2, 2, 0, 0]]
    have h1 : (momentsMatrixSq (by omega : 1 + 2 + 1 = 4) (momentsMatrix vel Hstar)).reindex e4 e4 =
        (Int.castRingHom ℝ).mapMatrix MZ := by
      have hrow0 : (momentRowEquiv (by omega : 1 + 2 + 1 = 4)).symm ((0 : Fin 4), (0 : Fin 1)) =
          (Sum.inl (Sum.inl 0) : MomentRow 2 1 1) :=
        momentRowEquiv_symm_zero (by omega) 0
      have hrow1 : (momentRowEquiv (by omega : 1 + 2 + 1 = 4)).symm ((1 : Fin 4), (0 : Fin 1)) =
          (Sum.inl (Sum.inr (0, 0)) : MomentRow 2 1 1) :=
        momentRowEquiv_symm_first (by omega) 0 0
      have hrow2 : (momentRowEquiv (by omega : 1 + 2 + 1 = 4)).symm ((2 : Fin 4), (0 : Fin 1)) =
          (Sum.inl (Sum.inr (1, 0)) : MomentRow 2 1 1) :=
        momentRowEquiv_symm_first (by omega) 1 0
      have hrow3 : (momentRowEquiv (by omega : 1 + 2 + 1 = 4)).symm ((3 : Fin 4), (0 : Fin 1)) =
          (Sum.inr (0, 0) : MomentRow 2 1 1) :=
        momentRowEquiv_symm_high (by omega) 0 0
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [momentsMatrixSq_def, momentsMatrix_def, reducedMomentsMatrix_def,
          firstOrderBlock_def, hrow0, hrow1, hrow2, hrow3, vel, Hstar, MZ, e4,
          Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_four]
    have hdetZ : MZ.det = 8 := by decide
    have hdet : (momentsMatrixSq (by omega : 1 + 2 + 1 = 4) (momentsMatrix vel Hstar)).det = 8 := by
      rw [← Matrix.det_reindex_self e4 (momentsMatrixSq (by omega : 1 + 2 + 1 = 4) _), h1,
        ← RingHom.map_det, hdetZ]
      norm_num
    rw [hdet]
    norm_num
  have hInd : LinearIndependent ℝ (reducedMomentsMatrix 1 vel).row := by
    have hDetNe :
        (momentsMatrixSq (by omega : 1 + 2 + 1 = 4) (momentsMatrix vel Hstar)).det ≠ 0 := by
      rw [← momentsDet_def]
      exact (isInvertibleMomentsMatrix_iff_det_ne_zero _ _).mp hQstar
    have hFullUnit :
        IsUnit (momentsMatrixSq (by omega : 1 + 2 + 1 = 4) (momentsMatrix vel Hstar)) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hDetNe)
    have hRowsInd : LinearIndependent ℝ
        (momentsMatrixSq (by omega : 1 + 2 + 1 = 4) (momentsMatrix vel Hstar)).row := by
      rw [Matrix.linearIndependent_row_iff_isUnit]
      exact hFullUnit
    have hComp := hRowsInd.comp
      (fun r : ReducedMomentRow 2 1 ↦ momentRowEquiv (by omega : 1 + 2 + 1 = 4) (Sum.inl r))
      (fun r₁ r₂ h ↦ Sum.inl.inj ((momentRowEquiv (by omega : 1 + 2 + 1 = 4)).injective h))
    convert hComp using 1
    ext r col
    simp [momentsMatrixSq_def, momentsMatrix_def, Matrix.row_apply]
  let B₀ : Matrix (Fin 4 × Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ) / 4
  let B : Fin 2 → Matrix (Fin 4 × Fin 1) (Fin 1) ℝ := fun _ ↦ 0
  have hLin : ∀ u : Fin 1 → ℝ, M u = B₀ *ᵥ u + ∑ j : Fin 2, B j *ᵥ flux j u := by
    intro u
    ext ⟨w, r⟩
    fin_cases r
    simp [M, B₀, B, Matrix.mulVec, dotProduct]
    ring
  obtain ⟨H, hQ, hHM⟩ := proposition_HMzero (by omega : 1 + 2 + 1 = 4) hM hInd B₀ B hLin
  exact ⟨H, hQ, hM, hHM, isReflexiveInverse_reducedMomentsPinv (by omega : 1 + 2 + 1 = 4) hQ⟩

end JinXinEquivalence

end Papers.arxiv_2312_16323
