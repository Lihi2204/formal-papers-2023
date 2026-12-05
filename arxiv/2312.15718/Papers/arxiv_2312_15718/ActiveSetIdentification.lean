module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuqia Wu, Shaohua Pan, Xiaoqi Yang, "An
   Inexact Projected Regularized Newton Method for Fused Zero-norms Regularization Problems",
   arXiv:2312.15718v1, https://arxiv.org/abs/2312.15718. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_15718.SupportIdentification
public import PaperLib.Optimization.TrustRegion.PolyhedralFace
public import PaperLib.Optimization.TrustRegion.Stationarity

import PaperLib.Optimization.TrustRegion.FaceIdentification
import PaperLib.Optimization.TrustRegion.ProjectedGradient
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Polyhedral Presentation of `Π_*`, Non-Degeneracy, and Active-Set Identification

Formalizes the active-set identification portion of Section 5 of Wu–Pan–Yang
(`arXiv:2312.15718v1`), under standard Lean axioms:

- **Box active-set map** (`activeBoxSet`, `\mathcal{A}(x)` at `main.tex:859`): `Sum.inl i`
  records `x_i = l_i` and `Sum.inr i` records `x_i = u_i`.
- **Polyhedral presentation** (`piPolyhedralRep`, `\eqref{def-pistar}`): finite half-space
  presentation cutting out `stablePi B l u T S`, proving `(piPolyhedralRep ...).carrier =
  stablePi B l u T S`, equivalence between `activeBoxSet` equality and `activeConstraints`
  equality on `stablePi B l u T S`, and normal-cone invariance
  (`normalCone_stablePi_eq_of_activeBoxSet_eq`).
- **Non-degeneracy assumption** (`NonDegenerateClusterAssm`, Assumption `\ref{ass-ri}`):
  every cluster point `x* ∈ Optimization.clusterSet x` is a non-degenerate critical point of
  `(stablePi B l u T S, gradMap f x*)`.
- **Active-set stabilization** (`tendsto_projectedGradient_stablePi_zero`,
  `tendsto_infDist_subdiff_stablePi_zero`, `actset_stable`, and Hessian-approximation corollaries
  `actset_stable_hessApprox1`, `actset_stable_hessApprox2`, `actset_stable_hessApprox3`):
  Claim 1 and Claim 2 of Lemma `\ref{actset-stable}`.

## Source correspondence

Formalizes `\eqref{def-pistar}`, the active-set map `\mathcal{A}(x)` (`main.tex:858-859`),
Assumption `\ref{ass-ri}`, and Lemma `\ref{actset-stable}` from `main.tex` (L854–885).

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2312_15718

/-! ### Box Active Set and Polyhedral Presentation of `Π_*` -/

section PolyhedralBoxActiveSet

/-- Active box-bound index set at `x` with respect to bounds `l, u : EuclideanSpace ℝ (Fin n)`:
`Sum.inl i` records lower-bound activity `x i = l i`, and `Sum.inr i` records upper-bound
activity `x i = u i`. -/
noncomputable def activeBoxSet {n : ℕ} (l u x : EuclideanSpace ℝ (Fin n)) :
    Finset (Fin n ⊕ Fin n) :=
  @Finset.filter (Fin n ⊕ Fin n) (Sum.elim (fun i ↦ x i = l i) (fun i ↦ x i = u i))
    (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `activeBoxSet`. -/
theorem activeBoxSet_def {n : ℕ} (l u x : EuclideanSpace ℝ (Fin n)) :
    activeBoxSet l u x =
      @Finset.filter (Fin n ⊕ Fin n) (Sum.elim (fun i ↦ x i = l i) (fun i ↦ x i = u i))
        (Classical.decPred _) Finset.univ := by rfl

/-- Membership characterization for `activeBoxSet`. -/
@[simp]
theorem mem_activeBoxSet_iff {n : ℕ} {l u x : EuclideanSpace ℝ (Fin n)} {p : Fin n ⊕ Fin n} :
    p ∈ activeBoxSet l u x ↔ Sum.elim (fun i ↦ x i = l i) (fun i ↦ x i = u i) p := by
  simp [activeBoxSet_def]

/-- Lower-bound coordinate membership in `activeBoxSet`. -/
theorem mem_activeBoxSet_inl_iff {n : ℕ} {l u x : EuclideanSpace ℝ (Fin n)} {i : Fin n} :
    Sum.inl i ∈ activeBoxSet l u x ↔ x i = l i := by simp

/-- Upper-bound coordinate membership in `activeBoxSet`. -/
theorem mem_activeBoxSet_inr_iff {n : ℕ} {l u x : EuclideanSpace ℝ (Fin n)} {i : Fin n} :
    Sum.inr i ∈ activeBoxSet l u x ↔ x i = u i := by simp

/-- Finite half-space polyhedral presentation of the support-stabilized feasible set
`stablePi B l u T S`, collecting box inequalities `l ≤ x ≤ u`, coordinate-zero equations on `Sᶜ`,
and matrix-row equations on `Tᶜ`. -/
noncomputable def piPolyhedralRep {p n : ℕ} (B : Matrix (Fin p) (Fin n) ℝ)
    (l u : EuclideanSpace ℝ (Fin n)) (T : Finset (Fin p)) (S : Finset (Fin n)) :
    Optimization.PolyhedralRep (EuclideanSpace ℝ (Fin n)) where
  constraints := by
    classical
    exact
      (Finset.univ.image fun i : Fin n ↦ (-EuclideanSpace.single i (1 : ℝ), -l i)) ∪
      (Finset.univ.image fun i : Fin n ↦ (EuclideanSpace.single i (1 : ℝ), u i)) ∪
      (Sᶜ.image fun i : Fin n ↦ (EuclideanSpace.single i (1 : ℝ), (0 : ℝ))) ∪
      (Sᶜ.image fun i : Fin n ↦ (-EuclideanSpace.single i (1 : ℝ), (0 : ℝ))) ∪
      (Tᶜ.image fun j : Fin p ↦ (WithLp.toLp 2 (B j), (0 : ℝ))) ∪
      (Tᶜ.image fun j : Fin p ↦ (-WithLp.toLp 2 (B j), (0 : ℝ)))

/-- Definitional unfolding of `(piPolyhedralRep B l u T S).constraints`. -/
theorem piPolyhedralRep_def {p n : ℕ} (B : Matrix (Fin p) (Fin n) ℝ)
    (l u : EuclideanSpace ℝ (Fin n)) (T : Finset (Fin p)) (S : Finset (Fin n)) :
    (piPolyhedralRep B l u T S).constraints = (by
      classical
      exact
        (Finset.univ.image fun i : Fin n ↦ (-EuclideanSpace.single i (1 : ℝ), -l i)) ∪
        (Finset.univ.image fun i : Fin n ↦ (EuclideanSpace.single i (1 : ℝ), u i)) ∪
        (Sᶜ.image fun i : Fin n ↦ (EuclideanSpace.single i (1 : ℝ), (0 : ℝ))) ∪
        (Sᶜ.image fun i : Fin n ↦ (-EuclideanSpace.single i (1 : ℝ), (0 : ℝ))) ∪
        (Tᶜ.image fun j : Fin p ↦ (WithLp.toLp 2 (B j), (0 : ℝ))) ∪
        (Tᶜ.image fun j : Fin p ↦ (-WithLp.toLp 2 (B j), (0 : ℝ)))) := by rfl

/-- Membership characterization for `(piPolyhedralRep B l u T S).constraints`. -/
theorem mem_constraints_piPolyhedralRep_iff {p n : ℕ} {B : Matrix (Fin p) (Fin n) ℝ}
    {l u : EuclideanSpace ℝ (Fin n)} {T : Finset (Fin p)} {S : Finset (Fin n)}
    {c : EuclideanSpace ℝ (Fin n) × ℝ} :
    c ∈ (piPolyhedralRep B l u T S).constraints ↔
      (∃ i : Fin n, c = (-EuclideanSpace.single i (1 : ℝ), -l i)) ∨
      (∃ i : Fin n, c = (EuclideanSpace.single i (1 : ℝ), u i)) ∨
      (∃ i ∈ Sᶜ, c = (EuclideanSpace.single i (1 : ℝ), (0 : ℝ))) ∨
      (∃ i ∈ Sᶜ, c = (-EuclideanSpace.single i (1 : ℝ), (0 : ℝ))) ∨
      (∃ j ∈ Tᶜ, c = (WithLp.toLp 2 (B j), (0 : ℝ))) ∨
      (∃ j ∈ Tᶜ, c = (-WithLp.toLp 2 (B j), (0 : ℝ))) := by
  classical
  simp only [piPolyhedralRep_def, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    or_assoc]
  simp only [eq_comm]

private theorem inner_single_one_left {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪EuclideanSpace.single i (1 : ℝ), x⟫_ℝ = x i := by
  rw [EuclideanSpace.inner_single_left, map_one, one_mul]

private theorem inner_neg_single_one_left {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪-EuclideanSpace.single i (1 : ℝ), x⟫_ℝ = -x i := by
  rw [inner_neg_left, inner_single_one_left]

private theorem inner_toLp_row_left {p n : ℕ} (B : Matrix (Fin p) (Fin n) ℝ)
    (j : Fin p) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪WithLp.toLp 2 (B j), x⟫_ℝ = (matMulLin B x) j := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, WithLp.ofLp_toLp,
    dotProduct, matMulLin_apply_coord]

private theorem inner_neg_toLp_row_left {p n : ℕ} (B : Matrix (Fin p) (Fin n) ℝ)
    (j : Fin p) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪-WithLp.toLp 2 (B j), x⟫_ℝ = -(matMulLin B x) j := by
  rw [inner_neg_left, inner_toLp_row_left]

private theorem mem_stablePi_coord_zero {p n : ℕ} {B : Matrix (Fin p) (Fin n) ℝ}
    {l u x : EuclideanSpace ℝ (Fin n)} {T : Finset (Fin p)} {S : Finset (Fin n)}
    (hx : x ∈ stablePi B l u T S) :
    (∀ i ∈ Sᶜ, x i = 0) ∧ (∀ j ∈ Tᶜ, (matMulLin B x) j = 0) := by
  rw [mem_stablePi_iff] at hx
  refine ⟨fun i hi ↦ by_contra fun hne ↦ Finset.mem_compl.mp hi (hx.2.1
    (mem_suppFinset_iff.mpr hne)), fun j hj ↦ by_contra fun hne ↦ Finset.mem_compl.mp hj (hx.2.2
    (mem_suppFinset_iff.mpr hne))⟩

/-- The carrier of `piPolyhedralRep B l u T S` coincides with `stablePi B l u T S`. -/
theorem carrier_piPolyhedralRep {p n : ℕ} (B : Matrix (Fin p) (Fin n) ℝ)
    (l u : EuclideanSpace ℝ (Fin n)) (T : Finset (Fin p)) (S : Finset (Fin n)) :
    (piPolyhedralRep B l u T S).carrier = stablePi B l u T S := by
  ext x
  rw [Optimization.PolyhedralRep.mem_carrier_iff, mem_stablePi_iff, mem_boxSet_iff]
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, fun i hi ↦ ?_, fun j hj ↦ ?_⟩
    · have h1 := h (-EuclideanSpace.single i (1 : ℝ), -l i)
        ((mem_constraints_piPolyhedralRep_iff).mpr (Or.inl ⟨i, rfl⟩))
      have h2 := h (EuclideanSpace.single i (1 : ℝ), u i)
        ((mem_constraints_piPolyhedralRep_iff).mpr (Or.inr (Or.inl ⟨i, rfl⟩)))
      dsimp only at h1 h2
      rw [inner_neg_single_one_left] at h1
      rw [inner_single_one_left] at h2
      exact ⟨by linarith, h2⟩
    · by_contra hiS
      have h1 := h (EuclideanSpace.single i (1 : ℝ), (0 : ℝ))
        ((mem_constraints_piPolyhedralRep_iff).mpr (Or.inr (Or.inr (Or.inl
          ⟨i, Finset.mem_compl.mpr hiS, rfl⟩))))
      have h2 := h (-EuclideanSpace.single i (1 : ℝ), (0 : ℝ))
        ((mem_constraints_piPolyhedralRep_iff).mpr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨i, Finset.mem_compl.mpr hiS, rfl⟩)))))
      dsimp only at h1 h2
      rw [inner_single_one_left] at h1
      rw [inner_neg_single_one_left] at h2
      exact mem_suppFinset_iff.mp hi (by linarith)
    · by_contra hjT
      have h1 := h (WithLp.toLp 2 (B j), (0 : ℝ))
        ((mem_constraints_piPolyhedralRep_iff).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨j, Finset.mem_compl.mpr hjT, rfl⟩))))))
      have h2 := h (-WithLp.toLp 2 (B j), (0 : ℝ))
        ((mem_constraints_piPolyhedralRep_iff).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨j, Finset.mem_compl.mpr hjT, rfl⟩))))))
      dsimp only at h1 h2
      rw [inner_toLp_row_left] at h1
      rw [inner_neg_toLp_row_left] at h2
      exact mem_suppFinset_iff.mp hj (by linarith)
  · intro ⟨hbox, hS, hT⟩ c hc
    have hzero := mem_stablePi_coord_zero
      (mem_stablePi_iff.mpr ⟨mem_boxSet_iff.mpr hbox, hS, hT⟩)
    rcases (mem_constraints_piPolyhedralRep_iff).mp hc with
      ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
    · dsimp only; rw [inner_neg_single_one_left]; linarith [(hbox i).1]
    · dsimp only; rw [inner_single_one_left]; exact (hbox i).2
    · dsimp only; rw [inner_single_one_left, hzero.1 i hi]
    · dsimp only; rw [inner_neg_single_one_left, hzero.1 i hi, neg_zero]
    · dsimp only; rw [inner_toLp_row_left, hzero.2 j hj]
    · dsimp only; rw [inner_neg_toLp_row_left, hzero.2 j hj, neg_zero]

/-- On `stablePi B l u T S`, equality of box active sets `activeBoxSet l u x = activeBoxSet l u y`
is equivalent to equality of the active polyhedral constraint sets
`(piPolyhedralRep B l u T S).activeConstraints`. -/
theorem activeBoxSet_eq_iff_activeConstraints_eq {p n : ℕ}
    (B : Matrix (Fin p) (Fin n) ℝ) (l u : EuclideanSpace ℝ (Fin n))
    (T : Finset (Fin p)) (S : Finset (Fin n)) {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ stablePi B l u T S) (hy : y ∈ stablePi B l u T S) :
    activeBoxSet l u x = activeBoxSet l u y ↔
      (piPolyhedralRep B l u T S).activeConstraints x =
        (piPolyhedralRep B l u T S).activeConstraints y := by
  have hx0 := mem_stablePi_coord_zero hx
  have hy0 := mem_stablePi_coord_zero hy
  constructor
  · intro hact
    ext c
    simp only [Optimization.PolyhedralRep.mem_activeConstraints_iff]
    refine and_congr_right fun hc ↦ ?_
    rcases (mem_constraints_piPolyhedralRep_iff).mp hc with
      ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
    · dsimp only
      rw [inner_neg_single_one_left, inner_neg_single_one_left, neg_inj, neg_inj,
        ← mem_activeBoxSet_inl_iff, hact, mem_activeBoxSet_inl_iff]
    · dsimp only
      rw [inner_single_one_left, inner_single_one_left,
        ← mem_activeBoxSet_inr_iff, hact, mem_activeBoxSet_inr_iff]
    · dsimp only
      rw [inner_single_one_left, inner_single_one_left, hx0.1 i hi, hy0.1 i hi]
    · dsimp only
      rw [inner_neg_single_one_left, inner_neg_single_one_left, hx0.1 i hi, hy0.1 i hi]
    · dsimp only
      rw [inner_toLp_row_left, inner_toLp_row_left, hx0.2 j hj, hy0.2 j hj]
    · dsimp only
      rw [inner_neg_toLp_row_left, inner_neg_toLp_row_left, hx0.2 j hj, hy0.2 j hj]
  · intro hact
    ext q
    rcases q with i | i
    · rw [mem_activeBoxSet_inl_iff, mem_activeBoxSet_inl_iff]
      have hc : (-EuclideanSpace.single i (1 : ℝ), -l i) ∈
          (piPolyhedralRep B l u T S).constraints :=
        (mem_constraints_piPolyhedralRep_iff).mpr (Or.inl ⟨i, rfl⟩)
      have heqv := Finset.ext_iff.mp hact (-EuclideanSpace.single i (1 : ℝ), -l i)
      simp only [Optimization.PolyhedralRep.mem_activeConstraints_iff, hc, true_and,
        inner_neg_single_one_left, neg_inj] at heqv
      exact heqv
    · rw [mem_activeBoxSet_inr_iff, mem_activeBoxSet_inr_iff]
      have hc : (EuclideanSpace.single i (1 : ℝ), u i) ∈
          (piPolyhedralRep B l u T S).constraints :=
        (mem_constraints_piPolyhedralRep_iff).mpr (Or.inr (Or.inl ⟨i, rfl⟩))
      have heqv := Finset.ext_iff.mp hact (EuclideanSpace.single i (1 : ℝ), u i)
      simp only [Optimization.PolyhedralRep.mem_activeConstraints_iff, hc, true_and,
        inner_single_one_left] at heqv
      exact heqv

/-- Normal-cone invariance under equal box active sets on `stablePi B l u T S`. -/
theorem normalCone_stablePi_eq_of_activeBoxSet_eq {p n : ℕ}
    (B : Matrix (Fin p) (Fin n) ℝ) (l u : EuclideanSpace ℝ (Fin n))
    (T : Finset (Fin p)) (S : Finset (Fin n)) {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ stablePi B l u T S) (hy : y ∈ stablePi B l u T S)
    (hact : activeBoxSet l u x = activeBoxSet l u y) :
    Optimization.normalCone (stablePi B l u T S) x =
      Optimization.normalCone (stablePi B l u T S) y := by
  let R := piPolyhedralRep B l u T S
  have hcar : R.carrier = stablePi B l u T S := carrier_piPolyhedralRep B l u T S
  rw [← hcar]
  exact R.normalCone_eq_of_activeConstraints_eq (hcar ▸ hx) (hcar ▸ hy)
    ((activeBoxSet_eq_iff_activeConstraints_eq B l u T S hx hy).mp hact)

end PolyhedralBoxActiveSet

/-! ### Non-Degeneracy Assumption on Cluster Points -/

section NonDegenerateCluster

/-- Non-degeneracy condition along cluster points: every cluster point
`x* ∈ Optimization.clusterSet x` is a non-degenerate critical point of `(PiStar, gradMap f x*)`. -/
def NonDegenerateClusterAssm {p n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (_B : Matrix (Fin p) (Fin n) ℝ) (_l _u : EuclideanSpace ℝ (Fin n))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (PiStar : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ xStar ∈ Optimization.clusterSet x,
    Optimization.IsNonDegenerateCriticalPoint PiStar (gradMap f xStar) xStar

/-- Definitional unfolding of `NonDegenerateClusterAssm`. -/
theorem nonDegenerateClusterAssm_def {p n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (B : Matrix (Fin p) (Fin n) ℝ) (l u : EuclideanSpace ℝ (Fin n))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (PiStar : Set (EuclideanSpace ℝ (Fin n))) :
    NonDegenerateClusterAssm f B l u x PiStar =
      (∀ xStar ∈ Optimization.clusterSet x,
        Optimization.IsNonDegenerateCriticalPoint PiStar (gradMap f xStar) xStar) := by rfl

/-- Characterization of `NonDegenerateClusterAssm`. -/
@[simp]
theorem nonDegenerateClusterAssm_iff {p n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {B : Matrix (Fin p) (Fin n) ℝ} {l u : EuclideanSpace ℝ (Fin n)}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {PiStar : Set (EuclideanSpace ℝ (Fin n))} :
    NonDegenerateClusterAssm f B l u x PiStar ↔
      ∀ xStar ∈ Optimization.clusterSet x,
        Optimization.IsNonDegenerateCriticalPoint PiStar (gradMap f xStar) xStar := by
  rw [nonDegenerateClusterAssm_def]

/-- Bridge from intrinsic-interior normal-cone inclusion and feasibility to
`Optimization.IsNonDegenerateCriticalPoint`. -/
theorem isNonDegenerateCriticalPoint_of_neg_gradMap_mem_intrinsicInterior {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {PiStar : Set (EuclideanSpace ℝ (Fin n))}
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hri : -gradMap f xStar ∈ intrinsicInterior ℝ (Optimization.normalCone PiStar xStar))
    (hxStar : xStar ∈ PiStar) :
    Optimization.IsNonDegenerateCriticalPoint PiStar (gradMap f xStar) xStar :=
  Optimization.isNonDegenerateCriticalPoint_iff.mpr ⟨hxStar, hri⟩

/-- Sum-inclusion equivalence `0 ∈ ∇f(x*) + ri(N_{Π_*}(x*)) ↔ -∇f(x*) ∈ ri(N_{Π_*}(x*))`. -/
theorem zero_mem_gradMap_add_intrinsicInterior_iff {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {PiStar : Set (EuclideanSpace ℝ (Fin n))}
    {xStar : EuclideanSpace ℝ (Fin n)} :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ (fun v ↦ gradMap f xStar + v) ''
        intrinsicInterior ℝ (Optimization.normalCone PiStar xStar) ↔
      -gradMap f xStar ∈ intrinsicInterior ℝ (Optimization.normalCone PiStar xStar) := by
  refine ⟨fun ⟨v, hv, h0⟩ ↦ ?_, fun hneg ↦ ⟨-gradMap f xStar, hneg, add_neg_cancel _⟩⟩
  rwa [show -gradMap f xStar = v from neg_eq_iff_add_eq_zero.mpr h0]

/-- Under eventual membership `x k ∈ PiStar` in a closed set `PiStar`, pointwise inclusion
`-gradMap f xStar ∈ intrinsicInterior ℝ (Optimization.normalCone PiStar xStar)` on
`Optimization.clusterSet x` implies `NonDegenerateClusterAssm f B l u x PiStar`. -/
theorem nonDegenerateClusterAssm_of_forall_mem_intrinsicInterior {p n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (B : Matrix (Fin p) (Fin n) ℝ)
    (l u : EuclideanSpace ℝ (Fin n)) {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {PiStar : Set (EuclideanSpace ℝ (Fin n))} (hclosed : IsClosed PiStar)
    (hx_mem : ∀ᶠ k in atTop, x k ∈ PiStar)
    (hri : ∀ xStar ∈ Optimization.clusterSet x,
      -gradMap f xStar ∈ intrinsicInterior ℝ (Optimization.normalCone PiStar xStar)) :
    NonDegenerateClusterAssm f B l u x PiStar := by
  rw [nonDegenerateClusterAssm_iff]
  intro xStar hxStar
  exact isNonDegenerateCriticalPoint_of_neg_gradMap_mem_intrinsicInterior (hri xStar hxStar)
    (Optimization.clusterSet_subset_of_eventually_mem hclosed hx_mem hxStar)

end NonDegenerateCluster

/-! ### Vanishing Projected Gradient and Active-Set Stabilization -/

section ActiveSetStability

private theorem norm_projectedGradient_le_of_add_mem_normalCone {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Ω : Set H} (hconv : Convex ℝ Ω) {x g w : H}
    (hw : -g + w ∈ Optimization.normalCone Ω x) :
    ‖Optimization.projectedGradient Ω g x‖ ≤ ‖w‖ := by
  have hx : x ∈ Ω := (Optimization.mem_normalCone_iff.mp hw).1
  let K := Optimization.bouligandTangentCone Ω x
  let N := Optimization.normalCone Ω x
  have hK_ne : K.Nonempty := ⟨0, Optimization.zero_mem_bouligandTangentCone hx⟩
  have hK_cl : IsClosed K := Optimization.isClosed_bouligandTangentCone Ω x
  have hK_conv : Convex ℝ K := Optimization.convex_bouligandTangentCone hconv hx
  have hK_cone : ∀ c : ℝ, 0 ≤ c → ∀ u ∈ K, c • u ∈ K := fun _ hc _ hu ↦
    Optimization.smul_mem_bouligandTangentCone hconv hx hc hu
  have hpol : Optimization.polarCone K = N :=
    Optimization.polarCone_bouligandTangentCone_eq_normalCone hconv hx
  have hmoreau := Optimization.add_polarCone_metricProj_eq_self hK_ne hK_cl hK_conv hK_cone (-g)
  rw [hpol] at hmoreau
  have hpg_eq : Optimization.projectedGradient Ω g x = -g - Optimization.metricProj N (-g) := by
    rw [Optimization.projectedGradient_def]; exact eq_sub_of_add_eq hmoreau
  have hN_ne : N.Nonempty := ⟨0, Optimization.zero_mem_normalCone hx⟩
  have hvi : ⟪-g - Optimization.metricProj N (-g),
      (-g + w) - Optimization.metricProj N (-g)⟫_ℝ ≤ 0 :=
    Optimization.inner_sub_metricProj_le_zero hN_ne (Optimization.isClosed_normalCone Ω x)
      (Optimization.convex_normalCone Ω x) (-g) hw
  have hsq : ‖-g - Optimization.metricProj N (-g)‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    have hid : (-g - Optimization.metricProj N (-g)) - ((-g + w) - Optimization.metricProj N (-g)) =
        -w := by abel
    have hnorm := norm_sub_sq_real (-g - Optimization.metricProj N (-g))
      ((-g + w) - Optimization.metricProj N (-g))
    rw [hid, norm_neg] at hnorm
    have hnn : 0 ≤ ‖(-g + w) - Optimization.metricProj N (-g)‖ ^ 2 := sq_nonneg _
    linarith
  rw [hpg_eq]
  exact le_of_sq_le_sq hsq (norm_nonneg w)

/-- Distance identity `dist(0, g + N_Ω(x)) = ‖proj_{T_Ω(x)}(-g)‖` when `Ω` is convex and
`x ∈ Ω`. -/
theorem infDist_zero_add_normalCone_eq_norm_projectedGradient {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Ω : Set H} (hconv : Convex ℝ Ω) {x : H} (hx : x ∈ Ω) (g : H) :
    Metric.infDist 0 ((fun v ↦ g + v) '' Optimization.normalCone Ω x) =
      ‖Optimization.projectedGradient Ω g x‖ := by
  let K := Optimization.bouligandTangentCone Ω x
  let N := Optimization.normalCone Ω x
  let S : Set H := (fun v ↦ g + v) '' N
  have hS_ne : S.Nonempty := ⟨g + 0, 0, Optimization.zero_mem_normalCone hx, rfl⟩
  have hK_ne : K.Nonempty := ⟨0, Optimization.zero_mem_bouligandTangentCone hx⟩
  have hK_cl : IsClosed K := Optimization.isClosed_bouligandTangentCone Ω x
  have hK_conv : Convex ℝ K := Optimization.convex_bouligandTangentCone hconv hx
  have hK_cone : ∀ c : ℝ, 0 ≤ c → ∀ u ∈ K, c • u ∈ K := fun _ hc _ hu ↦
    Optimization.smul_mem_bouligandTangentCone hconv hx hc hu
  have hpol : Optimization.polarCone K = N :=
    Optimization.polarCone_bouligandTangentCone_eq_normalCone hconv hx
  have hmoreau := Optimization.add_polarCone_metricProj_eq_self hK_ne hK_cl hK_conv hK_cone (-g)
  rw [hpol] at hmoreau
  have hpg_eq : Optimization.projectedGradient Ω g x = -g - Optimization.metricProj N (-g) := by
    rw [Optimization.projectedGradient_def]; exact eq_sub_of_add_eq hmoreau
  have hN_ne : N.Nonempty := ⟨0, Optimization.zero_mem_normalCone hx⟩
  have hq_mem : Optimization.metricProj N (-g) ∈ N :=
    Optimization.metricProj_mem hN_ne (Optimization.isClosed_normalCone Ω x)
      (Optimization.convex_normalCone Ω x) (-g)
  refine le_antisymm ?_ ((Metric.le_infDist hS_ne).mpr fun y hy ↦ ?_)
  · have hmemS : g + Optimization.metricProj N (-g) ∈ S := ⟨_, hq_mem, rfl⟩
    calc Metric.infDist 0 S
        ≤ dist 0 (g + Optimization.metricProj N (-g)) := Metric.infDist_le_dist_of_mem hmemS
      _ = ‖-g - Optimization.metricProj N (-g)‖ := by
          rw [dist_zero_left, show g + Optimization.metricProj N (-g) =
            -(-g - Optimization.metricProj N (-g)) by abel, norm_neg]
      _ = ‖Optimization.projectedGradient Ω g x‖ := by rw [hpg_eq]
  · rcases hy with ⟨v, hv, rfl⟩
    have hv' : -g + (g + v) ∈ Optimization.normalCone Ω x := by
      rw [neg_add_cancel_left]; exact hv
    have hle := norm_projectedGradient_le_of_add_mem_normalCone hconv hv'
    simpa [dist_zero_left] using hle

/-- Along any `IsPGiPNSeq` under `ContDiff ℝ 2 f`, `0 < lam1`, `0 < lam2`, `l ≤ 0 ≤ u`, uniform
bound `‖G k‖ ≤ cBar`, `MatrixGe (G k) (hessMat f (x k))` eventually on Newton steps,
`HessianLipAssm f x`, and limit support polyhedron `stablePi B l u T S`, the projected gradient on
`stablePi B l u T S` converges to `0`. -/
theorem tendsto_projectedGradient_stablePi_zero {p n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (B : Matrix (Fin p) (Fin n) ℝ) {lam1 lam2 : ℝ}
    (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) {l u : EuclideanSpace ℝ (Fin n)}
    (hl : ∀ i, l i ≤ 0) (hu : ∀ i, 0 ≤ u i) {μMin μMax τ α b₁ b₂ ϱ σ ς β : ℝ}
    {x xBar y d : ℕ → EuclideanSpace ℝ (Fin n)} {μ μBar αSeq : ℕ → ℝ} {m t : ℕ → ℕ}
    {G : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hseq : IsPGiPNSeq f B lam1 lam2 l u μMin μMax τ α b₁ b₂ ϱ σ ς β
      x xBar y d μ μBar αSeq m t G)
    (hcBar : ∃ cBar > (0 : ℝ), ∀ k : ℕ, SwitchCond B (x k) (xBar k) → ‖G k‖ ≤ cBar)
    (hG_hess : ∀ᶠ k in atTop, SwitchCond B (x k) (xBar k) → MatrixGe (G k) (hessMat f (x k)))
    (hLipAssm : HessianLipAssm f x) {T : Finset (Fin p)} {S : Finset (Fin n)}
    (hPi : ∀ᶠ k in atTop, PiMap B l u (x k) = stablePi B l u T S) :
    Tendsto
      (fun k ↦ Optimization.projectedGradient (stablePi B l u T S) (gradMap f (x k)) (x k))
      atTop (𝓝 0) := by
  have hbox := hseq.mem_boxSet hlam1.le hlam2.le
  obtain ⟨L₁, _, hgrad_lip, _, hμBar_mem⟩ := isPGiPNSeq_bounds hf B hlam1.le hlam2.le hseq
  obtain ⟨cBar, hcBar_pos, hG_bd⟩ := hcBar
  obtain ⟨_, _, kBar, hstab, _⟩ := prop_supp hf B hlam1 hlam2 hl hu hseq ⟨cBar, hcBar_pos, hG_bd⟩
  obtain ⟨hx_diff_lim, hd_lim⟩ := lemma_Fxk_ii hf B hlam1.le hlam2.le hseq ⟨cBar, hcBar_pos, hG_bd⟩
  have hunit := unit_step hf B hlam1 hlam2 hl hu hseq ⟨cBar, hcBar_pos, hG_bd⟩ hG_hess hLipAssm
  have hsw_ev : ∀ᶠ k in atTop, SwitchCond B (x k) (xBar k) :=
    eventually_atTop.mpr ⟨kBar + 1, fun k hk ↦ (hstab k hk).2.2.2.2.1⟩
  have hd_full_lim : Tendsto (fun k ↦ ‖d k‖) atTop (𝓝 0) := by
    rw [← inf_eq_left.mpr (Filter.le_principal_iff.mpr hsw_ev)]
    exact hd_lim
  have hseq' := hseq
  rw [isPGiPNSeq_def] at hseq'
  rcases hseq' with ⟨hparam, _, hstep⟩
  rcases PGiPNParam_iff.mp hparam with ⟨_, hμMin, _⟩
  let μTil : ℝ := max μMax (τ * (L₁ + α))
  let bound : ℕ → ℝ := fun k ↦ (L₁ + cBar) * ‖d k‖ + (μTil / 2) * ‖x k - xBar k‖
  have hbound_lim : Tendsto bound atTop (𝓝 0) := by
    simpa [bound] using (tendsto_const_nhds.mul hd_full_lim).add
      (tendsto_const_nhds.mul hx_diff_lim)
  have hnorm_le : ∀ᶠ k in atTop,
      ‖Optimization.projectedGradient (stablePi B l u T S)
        (gradMap f (x (k + 1))) (x (k + 1))‖ ≤ bound k := by
    filter_upwards [eventually_gt_atTop kBar, hPi, hunit] with k hk_gt hk_Pi ⟨_, _, hx_next⟩
    have hsw : SwitchCond B (x k) (xBar k) := (hstab k hk_gt).2.2.2.2.1
    obtain ⟨hnewt, hnt, _, _⟩ := (hstep k).2.2.2.1 hsw
    have hdk_eq : d k = y k - x k := ((isNewtonLineSearchStep_def _ _ _ _ _ _ _).mp hnt).1
    rw [isInexactNewtonCond_def] at hnewt
    rcases hnewt with ⟨hGk_sc, _, ζ, hζ_mem, hζ_bd⟩
    have hζ_nc := mem_normalCone_of_mem_innerLimitingSubdiff_thetaFun f B l u (x k) hGk_sc.isSymm
      hζ_mem
    rw [hk_Pi, ← hdk_eq, ← hx_next] at hζ_nc
    let w : EuclideanSpace ℝ (Fin n) :=
      gradMap f (x (k + 1)) - gradMap f (x k) - (Matrix.toEuclideanLin (G k)) (d k) + ζ
    have hw_nc : -gradMap f (x (k + 1)) + w ∈
        Optimization.normalCone (stablePi B l u T S) (x (k + 1)) := by
      simpa [w, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hζ_nc
    have hpg_le := norm_projectedGradient_le_of_add_mem_normalCone (convex_stablePi B l u T S) hw_nc
    have hgrad_le : ‖gradMap f (x (k + 1)) - gradMap f (x k)‖ ≤ L₁ * ‖d k‖ := by
      calc ‖gradMap f (x (k + 1)) - gradMap f (x k)‖
          ≤ L₁ * ‖x (k + 1) - x k‖ := hgrad_lip (x (k + 1)) (hbox (k + 1)) (x k) (hbox k)
        _ = L₁ * ‖d k‖ := by rw [hx_next, ← hdk_eq]
    have hGd_le : ‖(Matrix.toEuclideanLin (G k)) (d k)‖ ≤ cBar * ‖d k‖ :=
      (norm_toEuclideanLin_le_opNorm (G k) (d k)).trans
        (mul_le_mul_of_nonneg_right (hG_bd k hsw) (norm_nonneg _))
    have hμBar_pos : 0 < μBar k := lt_of_lt_of_le hμMin (hμBar_mem k).1
    have hζ_le : ‖ζ‖ ≤ (μTil / 2) * ‖x k - xBar k‖ := by
      have h1 : ‖ζ‖ ≤ (1 / 2 : ℝ) * ‖μBar k • (x k - xBar k)‖ :=
        hζ_bd.trans (mul_le_mul (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
          (min_le_left _ _) (le_min (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))
          (by norm_num))
      rw [norm_smul, Real.norm_of_nonneg hμBar_pos.le] at h1
      have h2 : (1 / 2 : ℝ) * (μBar k * ‖x k - xBar k‖) ≤ (1 / 2 : ℝ) * (μTil * ‖x k - xBar k‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hμBar_mem k).2 (norm_nonneg _))
          (by norm_num)
      linarith
    calc ‖Optimization.projectedGradient (stablePi B l u T S)
            (gradMap f (x (k + 1))) (x (k + 1))‖
        ≤ ‖w‖ := hpg_le
      _ ≤ ‖gradMap f (x (k + 1)) - gradMap f (x k) - (Matrix.toEuclideanLin (G k)) (d k)‖ + ‖ζ‖ :=
          norm_add_le _ _
      _ ≤ (‖gradMap f (x (k + 1)) - gradMap f (x k)‖ + ‖(Matrix.toEuclideanLin (G k)) (d k)‖) +
            ‖ζ‖ := add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ bound k := by dsimp [bound]; linarith
  have hshift : Tendsto
      (fun k ↦ Optimization.projectedGradient (stablePi B l u T S)
        (gradMap f (x (k + 1))) (x (k + 1))) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_lim
        (Eventually.of_forall fun _ ↦ norm_nonneg _) hnorm_le)
  exact (tendsto_add_atTop_iff_nat 1).mp hshift

/-- Subdifferential-distance formulation of the projected-gradient vanishing claim:
`Metric.infDist 0 (∇f(x^k) + N_{Π_*}(x^k)) → 0` as `k → ∞`. -/
theorem tendsto_infDist_subdiff_stablePi_zero {p n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (B : Matrix (Fin p) (Fin n) ℝ) {lam1 lam2 : ℝ}
    (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) {l u : EuclideanSpace ℝ (Fin n)}
    (hl : ∀ i, l i ≤ 0) (hu : ∀ i, 0 ≤ u i) {μMin μMax τ α b₁ b₂ ϱ σ ς β : ℝ}
    {x xBar y d : ℕ → EuclideanSpace ℝ (Fin n)} {μ μBar αSeq : ℕ → ℝ} {m t : ℕ → ℕ}
    {G : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hseq : IsPGiPNSeq f B lam1 lam2 l u μMin μMax τ α b₁ b₂ ϱ σ ς β
      x xBar y d μ μBar αSeq m t G)
    (hcBar : ∃ cBar > (0 : ℝ), ∀ k : ℕ, SwitchCond B (x k) (xBar k) → ‖G k‖ ≤ cBar)
    (hG_hess : ∀ᶠ k in atTop, SwitchCond B (x k) (xBar k) → MatrixGe (G k) (hessMat f (x k)))
    (hLipAssm : HessianLipAssm f x) {T : Finset (Fin p)} {S : Finset (Fin n)}
    (hPi : ∀ᶠ k in atTop, PiMap B l u (x k) = stablePi B l u T S) :
    Tendsto
      (fun k ↦ Metric.infDist (0 : EuclideanSpace ℝ (Fin n))
        ((fun v ↦ gradMap f (x k) + v) ''
          Optimization.normalCone (stablePi B l u T S) (x k)))
      atTop (𝓝 0) := by
  have hbox := hseq.mem_boxSet hlam1.le hlam2.le
  have hpg := tendsto_projectedGradient_stablePi_zero hf B hlam1 hlam2 hl hu hseq hcBar hG_hess
    hLipAssm hPi
  have hpg_norm : Tendsto
      (fun k ↦ ‖Optimization.projectedGradient (stablePi B l u T S) (gradMap f (x k)) (x k)‖)
      atTop (𝓝 0) := by
    simpa only [norm_zero] using hpg.norm
  refine hpg_norm.congr' (hPi.mono fun k hk_Pi ↦ ?_)
  have hxk : x k ∈ stablePi B l u T S := by
    rw [← hk_Pi]
    exact self_mem_PiMap (hbox k)
  exact (infDist_zero_add_normalCone_eq_norm_projectedGradient (convex_stablePi B l u T S)
    hxk (gradMap f (x k))).symm

/-- Active-set and normal-cone stabilization: under `IsPGiPNSeq`, `ContDiff ℝ 2 f`, `0 < lam1`,
`0 < lam2`, `l ≤ 0 ≤ u`, uniform bound `‖G k‖ ≤ cBar`, `MatrixGe (G k) (hessMat f (x k))`
eventually on Newton steps, `HessianLipAssm f x`, limit support polyhedron `stablePi B l u T S`,
and non-degeneracy on `clusterSet x`, there exist a limiting active box set `AStar` and a closed
convex normal cone `NStar` such that `activeBoxSet l u (x k) = AStar` and
`Optimization.normalCone (stablePi B l u T S) (x k) = NStar` for all sufficiently large `k`. -/
theorem actset_stable {p n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (B : Matrix (Fin p) (Fin n) ℝ) {lam1 lam2 : ℝ}
    (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) {l u : EuclideanSpace ℝ (Fin n)}
    (hl : ∀ i, l i ≤ 0) (hu : ∀ i, 0 ≤ u i) {μMin μMax τ α b₁ b₂ ϱ σ ς β : ℝ}
    {x xBar y d : ℕ → EuclideanSpace ℝ (Fin n)} {μ μBar αSeq : ℕ → ℝ} {m t : ℕ → ℕ}
    {G : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hseq : IsPGiPNSeq f B lam1 lam2 l u μMin μMax τ α b₁ b₂ ϱ σ ς β
      x xBar y d μ μBar αSeq m t G)
    (hcBar : ∃ cBar > (0 : ℝ), ∀ k : ℕ, SwitchCond B (x k) (xBar k) → ‖G k‖ ≤ cBar)
    (hG_hess : ∀ᶠ k in atTop, SwitchCond B (x k) (xBar k) → MatrixGe (G k) (hessMat f (x k)))
    (hLipAssm : HessianLipAssm f x) {T : Finset (Fin p)} {S : Finset (Fin n)}
    (hPi : ∀ᶠ k in atTop, PiMap B l u (x k) = stablePi B l u T S)
    (hND : NonDegenerateClusterAssm f B l u x (stablePi B l u T S)) :
    ∃ (AStar : Finset (Fin n ⊕ Fin n)) (NStar : Set (EuclideanSpace ℝ (Fin n))),
      IsClosed NStar ∧ Convex ℝ NStar ∧ (∀ c : ℝ, 0 ≤ c → ∀ v ∈ NStar, c • v ∈ NStar) ∧
      ∀ᶠ k in atTop, activeBoxSet l u (x k) = AStar ∧
        Optimization.normalCone (stablePi B l u T S) (x k) = NStar := by
  let R := piPolyhedralRep B l u T S
  have hcar : R.carrier = stablePi B l u T S := carrier_piPolyhedralRep B l u T S
  have hbox := hseq.mem_boxSet hlam1.le hlam2.le
  have hx_Pi : ∀ᶠ k in atTop, x k ∈ stablePi B l u T S := hPi.mono fun k hk ↦ by
    rw [← hk]
    exact self_mem_PiMap (hbox k)
  have hpg := tendsto_projectedGradient_stablePi_zero hf B hlam1 hlam2 hl hu hseq hcBar hG_hess
    hLipAssm hPi
  obtain ⟨_, _, kBar, hstab, _⟩ := prop_supp hf B hlam1 hlam2 hl hu hseq hcBar
  obtain ⟨_, hd_lim⟩ := lemma_Fxk_ii hf B hlam1.le hlam2.le hseq hcBar
  have hsw_ev : ∀ᶠ k in atTop, SwitchCond B (x k) (xBar k) :=
    eventually_atTop.mpr ⟨kBar + 1, fun k hk ↦ (hstab k hk).2.2.2.2.1⟩
  have hd_full_lim : Tendsto (fun k ↦ ‖d k‖) atTop (𝓝 0) := by
    rw [← inf_eq_left.mpr (Filter.le_principal_iff.mpr hsw_ev)]
    exact hd_lim
  have hseq' := hseq
  rw [isPGiPNSeq_def] at hseq'
  rcases hseq' with ⟨hparam, _, hstep⟩
  rcases PGiPNParam_iff.mp hparam with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hβ0, hβ1⟩
  have hstep_norm_le : ∀ᶠ k in atTop, ‖x (k + 1) - x k‖ ≤ ‖d k‖ := by
    refine hsw_ev.mono fun k hsw ↦ ?_
    obtain ⟨_, _, hα_eq, hx_next⟩ := (hstep k).2.2.2.1 hsw
    have hα_pos : 0 < αSeq k := by rw [hα_eq]; exact pow_pos hβ0 (t k)
    have hα_le1 : αSeq k ≤ 1 := by rw [hα_eq]; exact pow_le_one₀ hβ0.le hβ1.le
    rw [hx_next, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hα_pos.le]
    exact mul_le_of_le_one_left (norm_nonneg _) hα_le1
  have hstep_lim : Tendsto (fun k ↦ x (k + 1) - x k) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hd_full_lim
        (Eventually.of_forall fun _ ↦ norm_nonneg _) hstep_norm_le)
  have hmono_ev : ∀ᶠ k in atTop, activeBoxSet l u (x k) ⊆ activeBoxSet l u (x (k + 1)) := by
    by_contra hnot
    obtain ⟨φ, hφ_mono, hφ_not⟩ :=
      Filter.extraction_of_frequently_atTop (Filter.not_eventually.mp hnot)
    obtain ⟨xStar, _, ψ, hψ_mono, hψ_lim⟩ :=
      (isCompact_boxSet l u).tendsto_subseq (fun m ↦ hbox (φ m))
    let idx : ℕ → ℕ := φ ∘ ψ
    have hidx_mono : StrictMono idx := hφ_mono.comp hψ_mono
    have hxStar_cl : xStar ∈ Optimization.clusterSet x := by
      rw [Optimization.mem_clusterSet_iff, MapClusterPt]
      have h1 : ClusterPt xStar (Filter.map (x ∘ idx) atTop) := hψ_lim.mapClusterPt
      exact h1.mono (by rw [← Filter.map_map]; exact Filter.map_mono hidx_mono.tendsto_atTop)
    have hnd_R : Optimization.IsNonDegenerateCriticalPoint R.carrier (gradMap f xStar) xStar := by
      rw [hcar]; exact (nonDegenerateClusterAssm_iff.mp hND) xStar hxStar_cl
    have hx_sub_lim : Tendsto (fun m ↦ x (idx m)) atTop (𝓝 xStar) := hψ_lim
    have hx1_sub_lim : Tendsto (fun m ↦ x (idx m + 1)) atTop (𝓝 xStar) := by
      have heq : (fun m ↦ x (idx m + 1)) = fun m ↦ x (idx m) + (x (idx m + 1) - x (idx m)) :=
        funext fun m ↦ by abel
      rw [heq]
      simpa using hx_sub_lim.add (hstep_lim.comp hidx_mono.tendsto_atTop)
    have hgrad_cont : Continuous (gradMap f) := continuous_gradMap (hf.of_le (by decide))
    have hidx1_tend : Tendsto (fun m ↦ idx m + 1) atTop atTop :=
      (tendsto_add_atTop_nat 1).comp hidx_mono.tendsto_atTop
    have hmem0 : ∀ᶠ m in atTop, x (idx m) ∈ R.carrier := by
      rw [hcar]; exact hidx_mono.tendsto_atTop.eventually hx_Pi
    have hmem1 : ∀ᶠ m in atTop, x (idx m + 1) ∈ R.carrier := by
      rw [hcar]; exact hidx1_tend.eventually hx_Pi
    have hact0 := Optimization.eventually_activeConstraints_eq_of_tendsto_projectedGradient R hnd_R
      hmem0 hx_sub_lim (hgrad_cont.continuousAt.tendsto.comp hx_sub_lim)
      (by rw [hcar]; exact hpg.comp hidx_mono.tendsto_atTop)
    have hact1 := Optimization.eventually_activeConstraints_eq_of_tendsto_projectedGradient R hnd_R
      hmem1 hx1_sub_lim (hgrad_cont.continuousAt.tendsto.comp hx1_sub_lim)
      (by rw [hcar]; exact hpg.comp hidx1_tend)
    have hxStar_Pi : xStar ∈ stablePi B l u T S := hcar ▸ hnd_R.mem
    obtain ⟨m₀, hm0_mem, hm1_mem, hm0_eq, hm1_eq⟩ :=
      (hmem0.and (hmem1.and (hact0.and hact1))).exists
    have hm0_Pi : x (idx m₀) ∈ stablePi B l u T S := hcar ▸ hm0_mem
    have hm1_Pi : x (idx m₀ + 1) ∈ stablePi B l u T S := hcar ▸ hm1_mem
    have heq0 := (activeBoxSet_eq_iff_activeConstraints_eq B l u T S hm0_Pi hxStar_Pi).mpr hm0_eq
    have heq1 := (activeBoxSet_eq_iff_activeConstraints_eq B l u T S hm1_Pi hxStar_Pi).mpr hm1_eq
    exact hφ_not (ψ m₀) (heq0.trans heq1.symm).subset
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hmono_ev
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp hx_Pi
  let K : ℕ := max K₀ K₁
  have hsub_chain : ∀ a b : ℕ, K ≤ a → a ≤ b →
      activeBoxSet l u (x a) ⊆ activeBoxSet l u (x b) := by
    intro a b ha hab
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction r with
    | zero => exact Finset.Subset.rfl
    | succ r ih =>
      exact ih (by omega) |>.trans (hK₀ (a + r) (by omega))
  let cards : Set ℕ := Set.range fun m : ℕ ↦ (activeBoxSet l u (x (K + m))).card
  have hcards_ne : cards.Nonempty := ⟨_, 0, rfl⟩
  have hcards_bdd : BddAbove cards :=
    ⟨Fintype.card (Fin n ⊕ Fin n), by rintro _ ⟨m, rfl⟩; exact Finset.card_le_univ _⟩
  obtain ⟨m₀, hm₀⟩ := Nat.sSup_mem hcards_ne hcards_bdd
  let KStar : ℕ := K + m₀
  let AStar : Finset (Fin n ⊕ Fin n) := activeBoxSet l u (x KStar)
  let NStar : Set (EuclideanSpace ℝ (Fin n)) :=
    Optimization.normalCone (stablePi B l u T S) (x KStar)
  refine ⟨AStar, NStar, Optimization.isClosed_normalCone _ _,
    Optimization.convex_normalCone _ _, fun c hc v hv ↦ Optimization.smul_mem_normalCone hc hv,
    eventually_atTop.mpr ⟨KStar, fun k hk ↦ ?_⟩⟩
  have hA_sub : AStar ⊆ activeBoxSet l u (x k) := hsub_chain KStar k (Nat.le_add_right K m₀) hk
  have hcard_le : (activeBoxSet l u (x k)).card ≤ AStar.card := by
    rw [show k = K + (k - K) by omega, show AStar.card = sSup cards from hm₀]
    exact le_csSup hcards_bdd ⟨k - K, rfl⟩
  have hA_eq : activeBoxSet l u (x k) = AStar :=
    (Finset.eq_of_subset_of_card_le hA_sub hcard_le).symm
  have hKStar_Pi : x KStar ∈ stablePi B l u T S :=
    hK₁ KStar (le_trans (le_max_right K₀ K₁) (Nat.le_add_right _ _))
  have hk_Pi : x k ∈ stablePi B l u T S := hK₁ k (by omega)
  exact ⟨hA_eq, normalCone_stablePi_eq_of_activeBoxSet_eq B l u T S hk_Pi hKStar_Pi hA_eq⟩

/-- Active-set and normal-cone stabilization specialized to
`G k = hessApprox1 h A b f b₁ b₂ σ (μBar k) (x k) (xBar k)`. -/
theorem actset_stable_hessApprox1 {m p n : ℕ} [NeZero m]
    {h : EuclideanSpace ℝ (Fin m) → ℝ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_eq : f = fun x ↦ h (matMulLin A x - b)) (hf : ContDiff ℝ 2 f) (hh : ContDiff ℝ 2 h)
    (B : Matrix (Fin p) (Fin n) ℝ) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    {l u : EuclideanSpace ℝ (Fin n)} (hl : ∀ i, l i ≤ 0) (hu : ∀ i, 0 ≤ u i)
    {μMin μMax τ α b₁ b₂ ϱ σ ς β : ℝ} {x xBar y d : ℕ → EuclideanSpace ℝ (Fin n)}
    {μ μBar αSeq : ℕ → ℝ} {mSeq t : ℕ → ℕ} {G : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hseq : IsPGiPNSeq f B lam1 lam2 l u μMin μMax τ α b₁ b₂ ϱ σ ς β
      x xBar y d μ μBar αSeq mSeq t G)
    (hG : ∀ k, G k = hessApprox1 h A b f b₁ b₂ σ (μBar k) (x k) (xBar k))
    (hLipAssm : HessianLipAssm f x) {T : Finset (Fin p)} {S : Finset (Fin n)}
    (hPi : ∀ᶠ k in atTop, PiMap B l u (x k) = stablePi B l u T S)
    (hND : NonDegenerateClusterAssm f B l u x (stablePi B l u T S)) :
    ∃ (AStar : Finset (Fin n ⊕ Fin n)) (NStar : Set (EuclideanSpace ℝ (Fin n))),
      IsClosed NStar ∧ Convex ℝ NStar ∧ (∀ c : ℝ, 0 ≤ c → ∀ v ∈ NStar, c • v ∈ NStar) ∧
      ∀ᶠ k in atTop, activeBoxSet l u (x k) = AStar ∧
        Optimization.normalCone (stablePi B l u T S) (x k) = NStar := by
  have hcBar := exists_hessApprox1_norm_bound_of_seq A b hf_eq hf hh B hlam1.le hlam2.le hseq hG
  have hseq' := hseq; rw [isPGiPNSeq_def] at hseq'
  rcases PGiPNParam_iff.mp hseq'.1 with ⟨_, _, _, _, _, hb₁, hb₂, _⟩
  exact actset_stable hf B hlam1 hlam2 hl hu hseq
    ⟨hcBar.choose, hcBar.choose_spec.1, fun k _ ↦ hcBar.choose_spec.2 k⟩
    (Eventually.of_forall fun k _ ↦ by
      rw [hG k]; exact (hessApprox1_cond A b hf_eq hh hb₁.le hb₂ σ (μBar k) (x k) (xBar k)).2)
    hLipAssm hPi hND

/-- Active-set and normal-cone stabilization specialized to
`G k = hessApprox2 h A b b₁ σ (μBar k) (x k) (xBar k)`. -/
theorem actset_stable_hessApprox2 {m p n : ℕ}
    {h : EuclideanSpace ℝ (Fin m) → ℝ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_eq : f = fun x ↦ h (matMulLin A x - b)) (hf : ContDiff ℝ 2 f) (hh : ContDiff ℝ 2 h)
    (B : Matrix (Fin p) (Fin n) ℝ) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    {l u : EuclideanSpace ℝ (Fin n)} (hl : ∀ i, l i ≤ 0) (hu : ∀ i, 0 ≤ u i)
    {μMin μMax τ α b₁ b₂ ϱ σ ς β : ℝ} {x xBar y d : ℕ → EuclideanSpace ℝ (Fin n)}
    {μ μBar αSeq : ℕ → ℝ} {mSeq t : ℕ → ℕ} {G : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hseq : IsPGiPNSeq f B lam1 lam2 l u μMin μMax τ α b₁ b₂ ϱ σ ς β
      x xBar y d μ μBar αSeq mSeq t G)
    (hG : ∀ k, G k = hessApprox2 h A b b₁ σ (μBar k) (x k) (xBar k))
    (hLipAssm : HessianLipAssm f x) {T : Finset (Fin p)} {S : Finset (Fin n)}
    (hPi : ∀ᶠ k in atTop, PiMap B l u (x k) = stablePi B l u T S)
    (hND : NonDegenerateClusterAssm f B l u x (stablePi B l u T S)) :
    ∃ (AStar : Finset (Fin n ⊕ Fin n)) (NStar : Set (EuclideanSpace ℝ (Fin n))),
      IsClosed NStar ∧ Convex ℝ NStar ∧ (∀ c : ℝ, 0 ≤ c → ∀ v ∈ NStar, c • v ∈ NStar) ∧
      ∀ᶠ k in atTop, activeBoxSet l u (x k) = AStar ∧
        Optimization.normalCone (stablePi B l u T S) (x k) = NStar := by
  have hcBar := exists_hessApprox2_norm_bound_of_seq A b hf_eq hf hh B hlam1.le hlam2.le hseq hG
  have hseq' := hseq; rw [isPGiPNSeq_def] at hseq'
  rcases PGiPNParam_iff.mp hseq'.1 with ⟨_, _, _, _, _, hb₁, _⟩
  exact actset_stable hf B hlam1 hlam2 hl hu hseq
    ⟨hcBar.choose, hcBar.choose_spec.1, fun k _ ↦ hcBar.choose_spec.2 k⟩
    (Eventually.of_forall fun k _ ↦ by
      rw [hG k]; exact (hessApprox2_cond A b hf_eq hh hb₁.le σ (μBar k) (x k) (xBar k)).2)
    hLipAssm hPi hND

/-- Active-set and normal-cone stabilization specialized to
`G k = hessApprox3 f b₁ b₂ σ (μBar k) (x k) (xBar k)`. -/
theorem actset_stable_hessApprox3 {p n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    (B : Matrix (Fin p) (Fin n) ℝ) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    {l u : EuclideanSpace ℝ (Fin n)} (hl : ∀ i, l i ≤ 0) (hu : ∀ i, 0 ≤ u i)
    {μMin μMax τ α b₁ b₂ ϱ σ ς β : ℝ} {x xBar y d : ℕ → EuclideanSpace ℝ (Fin n)}
    {μ μBar αSeq : ℕ → ℝ} {mSeq t : ℕ → ℕ} {G : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hseq : IsPGiPNSeq f B lam1 lam2 l u μMin μMax τ α b₁ b₂ ϱ σ ς β
      x xBar y d μ μBar αSeq mSeq t G)
    (hG : ∀ k, G k = hessApprox3 f b₁ b₂ σ (μBar k) (x k) (xBar k))
    (hLipAssm : HessianLipAssm f x) {T : Finset (Fin p)} {S : Finset (Fin n)}
    (hPi : ∀ᶠ k in atTop, PiMap B l u (x k) = stablePi B l u T S)
    (hND : NonDegenerateClusterAssm f B l u x (stablePi B l u T S)) :
    ∃ (AStar : Finset (Fin n ⊕ Fin n)) (NStar : Set (EuclideanSpace ℝ (Fin n))),
      IsClosed NStar ∧ Convex ℝ NStar ∧ (∀ c : ℝ, 0 ≤ c → ∀ v ∈ NStar, c • v ∈ NStar) ∧
      ∀ᶠ k in atTop, activeBoxSet l u (x k) = AStar ∧
        Optimization.normalCone (stablePi B l u T S) (x k) = NStar := by
  have hcBar := exists_hessApprox3_norm_bound_of_seq hf B hlam1.le hlam2.le hseq hG
  have hseq' := hseq; rw [isPGiPNSeq_def] at hseq'
  rcases PGiPNParam_iff.mp hseq'.1 with ⟨_, _, _, _, _, hb₁, hb₂, _⟩
  exact actset_stable hf B hlam1 hlam2 hl hu hseq
    ⟨hcBar.choose, hcBar.choose_spec.1, fun k _ ↦ hcBar.choose_spec.2 k⟩
    (Eventually.of_forall fun k _ ↦ by
      rw [hG k]; exact (hessApprox3_cond hf hb₁.le hb₂ σ (μBar k) (x k) (xBar k)).2)
    hLipAssm hPi hND

end ActiveSetStability

end Papers.arxiv_2312_15718
