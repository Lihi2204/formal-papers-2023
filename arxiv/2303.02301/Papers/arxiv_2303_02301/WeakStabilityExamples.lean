module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alec Fox, Isaac Goldbring, Bradd Hart,
   "Locally universal C*-algebras with computable presentations", arXiv:2303.02301,
   https://arxiv.org/abs/2303.02301, DOI: https://doi.org/10.1016/j.jfa.2024.110652. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2303_02301.DirectSumStability
public import Papers.arxiv_2303_02301.MatrixStability

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.RingTheory.SimpleRing.Congr
import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Examples of Computably Weakly Stable Presentations and Section 2 Non-Vacuity

This module proves computable weak stability (and weak stability) for all five benchmark families
in Section 2 of Fox, Goldbring, and Hart (`arXiv:2303.02301`, `main.tex:273–283, 462–475`):
`C*(𝔽_n)`, `ℂ` and `FreeProjectionsCStarAlgebra n`, `M_n(ℂ)` and `⊕_j M_{n_j}(ℂ)`, `𝒪_n`, and `𝒯`,
together with a non-degenerate joint non-vacuity witness.
-/

public section

namespace Papers.arxiv_2303_02301

open Filter Topology Matrix PaperLib PaperLib.CStarAlgebra

section StandardExamples

-- Example (1): `C*(𝔽_n)` (`main.tex:278, 467`)
/-- Defining unitary `⋆`-polynomial relations `u_i* u_i - 1` and `u_i u_i* - 1` for `C*(𝔽_n)`. -/
def freeGroupRelsList (n : ℕ) : List (RatStarPoly (Fin n)) :=
  (List.finRange n).flatMap fun i ↦
    [RatStarPoly.sub (RatStarPoly.mul (RatStarPoly.starVar i) (RatStarPoly.var i))
       (RatStarPoly.one _),
     RatStarPoly.sub (RatStarPoly.mul (RatStarPoly.var i) (RatStarPoly.starVar i))
       (RatStarPoly.one _)]

/-- Standard finitely c.e. presentation of `C*(𝔽_n)` (`main.tex:278, 467`). -/
def freeGroupFiniteCEPresentation (n : ℕ) :
    FiniteCEPresentation n (freeGroupRelsList n).length where
  rels idx := (freeGroupRelsList n)[idx]
  bounds _ := ⟨1, 0⟩

/-- Canonical `⋆`-isomorphism `(freeGroupFiniteCEPresentation n).Algebra ≃⋆ₐ[ℂ]
FreeGroupCStarAlgebra n`. -/
noncomputable def equivFreeGroupCStarAlgebra (n : ℕ) :
    (freeGroupFiniteCEPresentation n).Algebra ≃⋆ₐ[ℂ] FreeGroupCStarAlgebra n := by
  let P := freeGroupFiniteCEPresentation n
  let toFG : P.Algebra →⋆ₐ[ℂ] FreeGroupCStarAlgebra n :=
    P.lift (FreeGroupCStarAlgebra.gen n)
      (fun i ↦ by
        obtain ⟨h1, _⟩ := Unitary.mem_iff.mp (FreeGroupCStarAlgebra.gen_mem_unitary n i)
        have hsq : ‖FreeGroupCStarAlgebra.gen n i‖ ^ 2 ≤ 1 := by
          rw [sq, ← CStarRing.norm_star_mul_self, h1]
          exact norm_isStarProjection_le_one_local ⟨IsIdempotentElem.one, IsSelfAdjoint.one _⟩
        dsimp [P, freeGroupFiniteCEPresentation]
        rw [DyadicRat.mk_toReal]
        nlinarith [norm_nonneg (FreeGroupCStarAlgebra.gen n i)])
      (fun idx ↦ by
        change ((freeGroupRelsList n)[idx]).eval (FreeGroupCStarAlgebra.gen n) = 0
        have hmem : (freeGroupRelsList n)[idx] ∈ freeGroupRelsList n := List.getElem_mem idx.isLt
        generalize (freeGroupRelsList n)[idx] = rel at hmem ⊢
        dsimp [freeGroupRelsList] at hmem
        obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl
        · obtain ⟨h1, _⟩ := Unitary.mem_iff.mp (FreeGroupCStarAlgebra.gen_mem_unitary n i)
          simp [h1]
        · obtain ⟨_, h2⟩ := Unitary.mem_iff.mp (FreeGroupCStarAlgebra.gen_mem_unitary n i)
          simp [h2])
  let fromFG : FreeGroupCStarAlgebra n →⋆ₐ[ℂ] P.Algebra :=
    FreeGroupCStarAlgebra.lift P.gen fun i ↦ by
      rw [Unitary.mem_iff]
      have h1_mem :
          RatStarPoly.sub (RatStarPoly.mul (RatStarPoly.starVar i) (RatStarPoly.var i))
            (RatStarPoly.one _) ∈ freeGroupRelsList n :=
        List.mem_flatMap.mpr ⟨i, List.mem_finRange i, by simp⟩
      have h2_mem :
          RatStarPoly.sub (RatStarPoly.mul (RatStarPoly.var i) (RatStarPoly.starVar i))
            (RatStarPoly.one _) ∈ freeGroupRelsList n :=
        List.mem_flatMap.mpr ⟨i, List.mem_finRange i, by simp⟩
      obtain ⟨idx₁, h₁, heq₁⟩ := List.mem_iff_getElem.mp h1_mem
      obtain ⟨idx₂, h₂, heq₂⟩ := List.mem_iff_getElem.mp h2_mem
      have hr₁ := P.eval_rels_gen ⟨idx₁, h₁⟩
      have hr₂ := P.eval_rels_gen ⟨idx₂, h₂⟩
      change ((freeGroupRelsList n)[idx₁]).eval P.gen = 0 at hr₁
      change ((freeGroupRelsList n)[idx₂]).eval P.gen = 0 at hr₂
      rw [heq₁] at hr₁; rw [heq₂] at hr₂
      exact ⟨sub_eq_zero.mp (by simpa using hr₁), sub_eq_zero.mp (by simpa using hr₂)⟩
  have hleft : fromFG.comp toFG = StarAlgHom.id ℂ P.Algebra := by
    apply UniversalCStarAlgebra.hom_ext
    intro i; change fromFG (toFG (P.gen i)) = P.gen i
    simp [toFG, fromFG]
  have hright : toFG.comp fromFG = StarAlgHom.id ℂ (FreeGroupCStarAlgebra n) := by
    apply UniversalCStarAlgebra.hom_ext
    intro i; change toFG (fromFG (FreeGroupCStarAlgebra.gen n i)) = FreeGroupCStarAlgebra.gen n i
    simp [toFG, fromFG]
  exact
    { toFG with
      invFun := fromFG
      left_inv := fun x ↦ DFunLike.congr_fun hleft x
      right_inv := fun y ↦ DFunLike.congr_fun hright y
      map_smul' := map_smul toFG }

/-- Example (1) (`main.tex:278, 467`): the standard presentation of `C*(𝔽_n)` is computably weakly
stable (and hence weakly stable). -/
theorem isComputablyWeaklyStable_freeGroup (n : ℕ) :
    IsComputablyWeaklyStable (freeGroupFiniteCEPresentation n) := by
  let P := freeGroupFiniteCEPresentation n
  refine ⟨fun k ↦ k + 2, (Primrec.succ.comp Primrec.succ).to_comp, fun k {B} _ z hrels _ ↦ ?_⟩
  let δ : ℝ := (2 : ℝ) ^ (-((k + 2 : ℕ) : ℤ))
  let ε : ℝ := (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))
  have hδ0 : 0 < δ := by positivity
  have hδε : δ < ε := zpow_lt_zpow_right₀ (by norm_num) (by omega)
  have hε1 : ε < 1 := zpow_lt_one_of_neg₀ (by norm_num) (by omega)
  have hex_u : ∀ i : Fin n, ∃ u ∈ unitary B, ‖z i - u‖ < ε := by
    intro i
    have h1_mem :
        RatStarPoly.sub (RatStarPoly.mul (RatStarPoly.starVar i) (RatStarPoly.var i))
          (RatStarPoly.one _) ∈ freeGroupRelsList n :=
      List.mem_flatMap.mpr ⟨i, List.mem_finRange i, by simp⟩
    have h2_mem :
        RatStarPoly.sub (RatStarPoly.mul (RatStarPoly.var i) (RatStarPoly.starVar i))
          (RatStarPoly.one _) ∈ freeGroupRelsList n :=
      List.mem_flatMap.mpr ⟨i, List.mem_finRange i, by simp⟩
    obtain ⟨idx₁, h₁, heq₁⟩ := List.mem_iff_getElem.mp h1_mem
    obtain ⟨idx₂, h₂, heq₂⟩ := List.mem_iff_getElem.mp h2_mem
    have hr₁ := hrels ⟨idx₁, h₁⟩
    have hr₂ := hrels ⟨idx₂, h₂⟩
    dsimp [P, freeGroupFiniteCEPresentation] at hr₁ hr₂
    rw [heq₁, RatStarPoly.eval_sub, RatStarPoly.eval_mul, RatStarPoly.eval_starVar,
      RatStarPoly.eval_var, RatStarPoly.eval_one] at hr₁
    rw [heq₂, RatStarPoly.eval_sub, RatStarPoly.eval_mul, RatStarPoly.eval_var,
      RatStarPoly.eval_starVar, RatStarPoly.eval_one] at hr₂
    exact lemma_aunu hδ0 hδε hε1 (z i) hr₁ hr₂
  let u (i : Fin n) : B := (hex_u i).choose
  let φ : P.Algebra →⋆ₐ[ℂ] B :=
    (FreeGroupCStarAlgebra.lift u fun i ↦ (hex_u i).choose_spec.1).comp
      (equivFreeGroupCStarAlgebra n).toStarAlgHom
  refine ⟨φ, fun i ↦ ?_⟩
  have hφ_gen : φ (P.gen i) = u i := by
    change FreeGroupCStarAlgebra.lift u _ (equivFreeGroupCStarAlgebra n (P.gen i)) = u i
    have he : equivFreeGroupCStarAlgebra n (P.gen i) = FreeGroupCStarAlgebra.gen n i := by
      unfold equivFreeGroupCStarAlgebra
      exact P.lift_gen _ _ _ i
    rw [he, FreeGroupCStarAlgebra.lift_gen]
  rw [hφ_gen, norm_sub_rev]
  exact ((hex_u i).choose_spec.2).trans (zpow_lt_zpow_right₀ (by norm_num) (by omega))

theorem isWeaklyStable_freeGroup (n : ℕ) :
    IsWeaklyStable (freeGroupFiniteCEPresentation n).toFinitePresentation :=
  (isComputablyWeaklyStable_freeGroup n).isWeaklyStable

-- Example (2): `ℂ` and `FreeProjectionsCStarAlgebra n` (`main.tex:468`)
/-- Standard `0`-generator finitely c.e. presentation of `ℂ`. -/
def complexFiniteCEPresentation : FiniteCEPresentation 0 0 where
  rels i := Fin.elim0 i
  bounds k := Fin.elim0 k

/-- Standard finitely c.e. presentation of the universal unital C*-algebra generated by `n` star
projections (`main.tex:468`). -/
def freeProjectionsRelsList (n : ℕ) : List (RatStarPoly (Fin n)) :=
  (List.finRange n).flatMap fun i ↦
    [RatStarPoly.sub (RatStarPoly.var i) (RatStarPoly.starVar i),
     RatStarPoly.sub (RatStarPoly.var i) (RatStarPoly.mul (RatStarPoly.var i) (RatStarPoly.var i))]

/-- Standard finitely c.e. presentation of `FreeProjectionsCStarAlgebra n` (`main.tex:468`). -/
def freeProjectionsFiniteCEPresentation (n : ℕ) :
    FiniteCEPresentation n (freeProjectionsRelsList n).length where
  rels idx := (freeProjectionsRelsList n)[idx]
  bounds _ := ⟨1, 0⟩

/-- Canonical `⋆`-isomorphism `(freeProjectionsFiniteCEPresentation n).Algebra ≃⋆ₐ[ℂ]
FreeProjectionsCStarAlgebra n`. -/
noncomputable def equivFreeProjectionsCStarAlgebra (n : ℕ) :
    (freeProjectionsFiniteCEPresentation n).Algebra ≃⋆ₐ[ℂ] FreeProjectionsCStarAlgebra n := by
  let P := freeProjectionsFiniteCEPresentation n
  let toFP : P.Algebra →⋆ₐ[ℂ] FreeProjectionsCStarAlgebra n :=
    P.lift (FreeProjectionsCStarAlgebra.gen n)
      (fun i ↦ by
        dsimp [P, freeProjectionsFiniteCEPresentation]
        simpa using
          norm_isStarProjection_le_one_local (FreeProjectionsCStarAlgebra.isStarProjection_gen n i))
      (fun idx ↦ by
        change ((freeProjectionsRelsList n)[idx]).eval (FreeProjectionsCStarAlgebra.gen n) = 0
        have hmem : (freeProjectionsRelsList n)[idx] ∈ freeProjectionsRelsList n :=
          List.getElem_mem idx.isLt
        generalize (freeProjectionsRelsList n)[idx] = rel at hmem ⊢
        dsimp [freeProjectionsRelsList] at hmem
        obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl
        · simp [(FreeProjectionsCStarAlgebra.isStarProjection_gen n i).isSelfAdjoint.star_eq]
        · simp [(FreeProjectionsCStarAlgebra.isStarProjection_gen n i).isIdempotentElem.eq])
  let fromFP : FreeProjectionsCStarAlgebra n →⋆ₐ[ℂ] P.Algebra :=
    FreeProjectionsCStarAlgebra.lift P.gen fun i ↦ by
      have h1_mem : RatStarPoly.sub (RatStarPoly.var i) (RatStarPoly.starVar i) ∈
          freeProjectionsRelsList n :=
        List.mem_flatMap.mpr ⟨i, List.mem_finRange i, by simp⟩
      have h2_mem : RatStarPoly.sub (RatStarPoly.var i)
          (RatStarPoly.mul (RatStarPoly.var i) (RatStarPoly.var i)) ∈
          freeProjectionsRelsList n :=
        List.mem_flatMap.mpr ⟨i, List.mem_finRange i, by simp⟩
      obtain ⟨idx₁, h₁, heq₁⟩ := List.mem_iff_getElem.mp h1_mem
      obtain ⟨idx₂, h₂, heq₂⟩ := List.mem_iff_getElem.mp h2_mem
      have hr₁ := P.eval_rels_gen ⟨idx₁, h₁⟩
      have hr₂ := P.eval_rels_gen ⟨idx₂, h₂⟩
      change ((freeProjectionsRelsList n)[idx₁]).eval P.gen = 0 at hr₁
      change ((freeProjectionsRelsList n)[idx₂]).eval P.gen = 0 at hr₂
      rw [heq₁] at hr₁; rw [heq₂] at hr₂
      exact ⟨(sub_eq_zero.mp (by simpa using hr₂)).symm,
        (sub_eq_zero.mp (by simpa using hr₁)).symm⟩
  have hleft : fromFP.comp toFP = StarAlgHom.id ℂ P.Algebra := by
    apply UniversalCStarAlgebra.hom_ext
    intro i; change fromFP (toFP (P.gen i)) = P.gen i
    simp [toFP, fromFP]
  have hright : toFP.comp fromFP = StarAlgHom.id ℂ (FreeProjectionsCStarAlgebra n) := by
    apply UniversalCStarAlgebra.hom_ext
    intro i; change toFP (fromFP (FreeProjectionsCStarAlgebra.gen n i)) =
      FreeProjectionsCStarAlgebra.gen n i
    simp [toFP, fromFP]
  exact
    { toFP with
      invFun := fromFP
      left_inv := fun x ↦ DFunLike.congr_fun hleft x
      right_inv := fun y ↦ DFunLike.congr_fun hright y
      map_smul' := map_smul toFP }

/-- Example (2) (`main.tex:468`): `freeProjectionsFiniteCEPresentation n` (including `ℂ` at `n = 0`)
is computably weakly stable. -/
theorem isComputablyWeaklyStable_freeProjections (n : ℕ) :
    IsComputablyWeaklyStable (freeProjectionsFiniteCEPresentation n) := by
  let P := freeProjectionsFiniteCEPresentation n
  let modFP (k : ℕ) : ℕ := 2 * (k + 1) + 5
  have hcomp : _root_.Computable modFP :=
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.succ)
      (Primrec.const 5)).to_comp
  refine ⟨modFP, hcomp, fun k {B} _ z hrels hbounds ↦ ?_⟩
  let δ : ℝ := (2 : ℝ) ^ (-(modFP k : ℤ))
  let ε : ℝ := (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))
  have hε0 : 0 < ε := by positivity
  have hε1 : ε < 1 := zpow_lt_one_of_neg₀ (by norm_num) (by omega)
  have hδ0 : 0 < δ := by positivity
  have hδ_lt : δ < ε ^ 2 / 8 := by
    dsimp only [δ, ε, modFP]
    have hsq : ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) ^ 2 / 8 =
        (2 : ℝ) ^ (-((2 * (k + 1) + 3 : ℕ) : ℤ)) := by
      have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℤ) := by norm_num
      rw [sq, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), h8,
        ← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
      apply congrArg ((2 : ℝ) ^ ·); push_cast; omega
    rw [hsq]
    exact zpow_lt_zpow_right₀ (by norm_num) (by omega)
  have hex_p : ∀ i : Fin n, ∃ p : B, IsStarProjection p ∧ ‖z i - p‖ < ε := by
    intro i
    have hz_le2 : ‖z i‖ ≤ 2 := by
      have hb := hbounds i
      have hbd1 : (P.bounds i).toReal = 1 := by
        simp [P, freeProjectionsFiniteCEPresentation]
      rw [hbd1] at hb
      have hδ1 : δ ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
      linarith
    have h1_mem : RatStarPoly.sub (RatStarPoly.var i) (RatStarPoly.starVar i) ∈
        freeProjectionsRelsList n :=
      List.mem_flatMap.mpr ⟨i, List.mem_finRange i, by simp⟩
    have h2_mem : RatStarPoly.sub (RatStarPoly.var i)
        (RatStarPoly.mul (RatStarPoly.var i) (RatStarPoly.var i)) ∈
        freeProjectionsRelsList n :=
      List.mem_flatMap.mpr ⟨i, List.mem_finRange i, by simp⟩
    obtain ⟨idx₁, h₁, heq₁⟩ := List.mem_iff_getElem.mp h1_mem
    obtain ⟨idx₂, h₂, heq₂⟩ := List.mem_iff_getElem.mp h2_mem
    have hr₁ := hrels ⟨idx₁, h₁⟩
    have hr₂ := hrels ⟨idx₂, h₂⟩
    dsimp [P, freeProjectionsFiniteCEPresentation] at hr₁ hr₂
    rw [heq₁] at hr₁; rw [heq₂] at hr₂
    exact lemma_apnp hε0 hε1 hδ0 hδ_lt (z i) hz_le2 (by simpa [δ] using hr₁)
      (by simpa [δ, sq] using hr₂)
  let p (i : Fin n) : B := (hex_p i).choose
  let φ : P.Algebra →⋆ₐ[ℂ] B :=
    (FreeProjectionsCStarAlgebra.lift p fun i ↦ (hex_p i).choose_spec.1).comp
      (equivFreeProjectionsCStarAlgebra n).toStarAlgHom
  refine ⟨φ, fun i ↦ ?_⟩
  have hφ_gen : φ (P.gen i) = p i := by
    change FreeProjectionsCStarAlgebra.lift p _
      (equivFreeProjectionsCStarAlgebra n (P.gen i)) = p i
    have he : equivFreeProjectionsCStarAlgebra n (P.gen i) =
        FreeProjectionsCStarAlgebra.gen n i := by
      unfold equivFreeProjectionsCStarAlgebra
      exact P.lift_gen _ _ _ i
    rw [he, FreeProjectionsCStarAlgebra.lift_gen]
  rw [hφ_gen, norm_sub_rev]
  exact ((hex_p i).choose_spec.2).trans (zpow_lt_zpow_right₀ (by norm_num) (by omega))

theorem isComputablyWeaklyStable_complex :
    IsComputablyWeaklyStable complexFiniteCEPresentation :=
  ⟨fun _ ↦ 0, _root_.Computable.const 0, fun _ {B} _ _ _ _ ↦
    ⟨Complex.ofReal |> fun _ ↦ Algebra.ofId ℂ B |> fun _ ↦
      complexFiniteCEPresentation.toFinitePresentation.lift Fin.elim0
        (fun k ↦ Fin.elim0 k) (fun i ↦ Fin.elim0 i),
      fun k ↦ Fin.elim0 k⟩⟩

-- Example (3): `M_n(ℂ)` and finite direct sums `⊕_j M_{n_j}(ℂ)` (`main.tex:279, 469`)
/-- Standard finitely c.e. presentation of `M_n(ℂ)` (`main.tex:279, 469`). -/
def matrixComplexFiniteCEPresentation (n : ℕ) :
    FiniteCEPresentation (matrixGenCount n 0) (matrixRelCount n complexFiniteCEPresentation) :=
  matrixFiniteCEPresentation n complexFiniteCEPresentation

theorem isComputablyWeaklyStable_matrixComplex (n : ℕ) :
    IsComputablyWeaklyStable (matrixComplexFiniteCEPresentation n) :=
  isComputablyWeaklyStable_matrix n isComputablyWeaklyStable_complex

theorem isWeaklyStable_matrixComplex (n : ℕ) :
    IsWeaklyStable (matrixComplexFiniteCEPresentation n).toFinitePresentation :=
  (isComputablyWeaklyStable_matrixComplex n).isWeaklyStable

/-- Generator and relation counts for `⊕_{d ∈ dims} M_d(ℂ)`. -/
def finiteDimPresentationBundle :
    List ℕ → Σ l m : ℕ, FiniteCEPresentation l m
  | [] => ⟨1, 1, matrixComplexFiniteCEPresentation 0⟩
  | [d] => ⟨_, _, matrixComplexFiniteCEPresentation d⟩
  | d :: d' :: tl =>
    let rest := finiteDimPresentationBundle (d' :: tl)
    ⟨_, _, directSumFiniteCEPresentation (matrixComplexFiniteCEPresentation d) rest.2.2⟩

/-- Standard finitely c.e. presentation of any finite-dimensional C*-algebra `⊕_{d ∈ dims} M_d(ℂ)`
(`main.tex:279, 469`). -/
def finiteDimFiniteCEPresentation (dims : List ℕ) :
    FiniteCEPresentation (finiteDimPresentationBundle dims).1
      (finiteDimPresentationBundle dims).2.1 :=
  (finiteDimPresentationBundle dims).2.2

theorem isComputablyWeaklyStable_finiteDim :
    ∀ dims : List ℕ, IsComputablyWeaklyStable (finiteDimFiniteCEPresentation dims)
  | [] => isComputablyWeaklyStable_matrixComplex 0
  | [d] => isComputablyWeaklyStable_matrixComplex d
  | d :: d' :: tl =>
    isComputablyWeaklyStable_directSum (isComputablyWeaklyStable_matrixComplex d)
      (isComputablyWeaklyStable_finiteDim (d' :: tl))

theorem isWeaklyStable_finiteDim (dims : List ℕ) :
    IsWeaklyStable (finiteDimFiniteCEPresentation dims).toFinitePresentation :=
  (isComputablyWeaklyStable_finiteDim dims).isWeaklyStable

-- Example (4): Cuntz algebras `𝒪_n` (`main.tex:280, 470`)
/-- Example (4) (`main.tex:280, 470, 475`): the standard finitely c.e. presentation
`cuntzFiniteCEPresentation n` of `𝒪_n` is computably weakly stable (and hence weakly stable). -/
theorem isComputablyWeaklyStable_cuntz :
    ∀ n : ℕ, IsComputablyWeaklyStable (cuntzFiniteCEPresentation n)
  | 0 => by
    refine ⟨fun _ ↦ 1, _root_.Computable.const 1, fun k {B} _ z hrels _ ↦ ?_⟩
    have h1_half : ‖(1 : B)‖ ≤ (1 / 2 : ℝ) := by
      have h := hrels ⟨0, by decide⟩
      rw [cuntzFiniteCEPresentation_rels_not_lt _ (by decide)] at h
      have hnil : (List.finRange 0).foldr (fun i acc ↦
          RatStarPoly.add (RatStarPoly.mul (RatStarPoly.var i) (RatStarPoly.starVar i)) acc) [] =
          [] := rfl
      rw [RatStarPoly.eval_sub, hnil, RatStarPoly.eval_nil, RatStarPoly.eval_one, zero_sub,
        norm_neg] at h
      norm_num at h
      exact h
    have h1_0 : (1 : B) = 0 := by
      by_contra hne
      have h0 : ‖(1 : B)‖ ≠ 0 := norm_ne_zero_iff.mpr hne
      have hsq : ‖(1 : B)‖ * ‖(1 : B)‖ = ‖(1 : B)‖ := by
        rw [← CStarRing.norm_star_mul_self]; simp
      have h1 : ‖(1 : B)‖ = 1 := mul_left_cancel₀ h0 (hsq.trans (mul_one _).symm)
      linarith
    have : Subsingleton B := subsingleton_of_zero_eq_one h1_0.symm
    exact ⟨{ toFun := fun _ ↦ 0
             map_one' := Subsingleton.elim _ _
             map_mul' := fun _ _ ↦ Subsingleton.elim _ _
             map_zero' := rfl
             map_add' := fun _ _ ↦ Subsingleton.elim _ _
             commutes' := fun _ ↦ Subsingleton.elim _ _
             map_star' := fun _ ↦ Subsingleton.elim _ _ },
      fun i ↦ Fin.elim0 i⟩
  | r + 1 => by
    let P := cuntzFiniteCEPresentation (r + 1)
    let ePI (k : ℕ) : ℕ := k + 1
    let qProj (k : ℕ) : ℕ := 8 * ePI k + 20
    let modCuntz (k : ℕ) : ℕ := orthProjExp r (qProj k) + qProj k + 6
    have hcomp : _root_.Computable modCuntz := by
      have hqP : Primrec qProj :=
        Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 8) Primrec.succ)
          (Primrec.const 20)
      exact (Primrec.nat_add.comp
        (Primrec.nat_add.comp ((primrec_orthProjExp r).comp hqP) hqP)
        (Primrec.const 6)).to_comp
    refine ⟨modCuntz, hcomp, fun k {B} _ z hrels hbounds ↦ ?_⟩
    let δ : ℝ := (2 : ℝ) ^ (-(modCuntz k : ℤ))
    have hδ0 : 0 < δ := by positivity
    have hδ_quarter : δ ≤ 1 / 4 := by
      have h2 : (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℤ) := by norm_num
      rw [h2]
      exact zpow_le_zpow_right₀ (by norm_num) (by dsimp [modCuntz]; omega)
    have hz_norm : ∀ i : Fin (r + 1), ‖z i‖ ≤ 5 / 4 := by
      intro i
      have hb := hbounds i
      have hbd1 : (P.bounds i).toReal = 1 := by
        simp [P]
      rw [hbd1] at hb
      linarith
    have hz_star_mul : ∀ i j : Fin (r + 1),
        ‖star (z i) * z j - (if i = j then 1 else 0)‖ ≤ δ := by
      intro i j
      have hlt : i.val * (r + 1) + j.val < (r + 1) * (r + 1) := by
        have hi := i.isLt; have hj := j.isLt; nlinarith
      let idx : Fin ((r + 1) * (r + 1) + 1) := ⟨i.val * (r + 1) + j.val, Nat.lt_succ_of_lt hlt⟩
      have h := hrels idx
      rw [cuntzFiniteCEPresentation_rels_lt idx hlt] at h
      dsimp [idx] at h
      have hdiv : (i.val * (r + 1) + j.val) / (r + 1) = i.val := by
        rw [Nat.mul_comm i.val (r + 1), Nat.mul_add_div (Nat.succ_pos r),
          Nat.div_eq_zero_iff.mpr (Or.inr j.isLt), add_zero]
      have hmod : (i.val * (r + 1) + j.val) % (r + 1) = j.val := by
        rw [Nat.mul_comm i.val (r + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
      have hi_eq : (⟨(i.val * (r + 1) + j.val) / (r + 1), Nat.div_lt_of_lt_mul hlt⟩ :
          Fin (r + 1)) = i := Fin.ext hdiv
      have hj_eq : (⟨(i.val * (r + 1) + j.val) % (r + 1), Nat.mod_lt _ (Nat.succ_pos r)⟩ :
          Fin (r + 1)) = j := Fin.ext hmod
      rw [hi_eq, hj_eq, RatStarPoly.eval_sub, RatStarPoly.eval_mul, RatStarPoly.eval_starVar,
        RatStarPoly.eval_var] at h
      by_cases hij : i = j
      · rw [ite_eq_left hij, RatStarPoly.eval_one] at h
        rwa [ite_eq_left hij]
      · rw [ite_eq_right hij, RatStarPoly.eval_zero] at h
        rwa [ite_eq_right hij]
    have hz_sum_mul : ‖(∑ i : Fin (r + 1), z i * star (z i)) - 1‖ ≤ δ := by
      let idx : Fin ((r + 1) * (r + 1) + 1) := ⟨(r + 1) * (r + 1), Nat.lt_succ_self _⟩
      have h := hrels idx
      rw [cuntzFiniteCEPresentation_rels_not_lt idx (lt_irrefl _)] at h
      have hfold_eq :
          (((List.finRange (r + 1)).foldr (fun i acc ↦
            RatStarPoly.add (RatStarPoly.mul (RatStarPoly.var i) (RatStarPoly.starVar i)) acc)
            []).eval z) = ∑ i : Fin (r + 1), z i * star (z i) := by
        rw [Fin.sum_univ_def]
        generalize List.finRange (r + 1) = L
        induction L with
        | nil => simp
        | cons i tl ih =>
          rw [List.foldr_cons, RatStarPoly.eval_add, RatStarPoly.eval_mul, RatStarPoly.eval_var,
            RatStarPoly.eval_starVar, ih, List.map_cons, List.sum_cons]
      rwa [RatStarPoly.eval_sub, hfold_eq, RatStarPoly.eval_one] at h
    -- Perturb `a i := z i * star (z i)` (`i : Fin (r + 1)`) via
    -- `exists_orthogonal_projections_sum_one_near`:
    let a (i : Fin (r + 1)) : B := z i * star (z i)
    have h4δ_le : 4 * δ ≤ (2 : ℝ) ^ (-(orthProjExp r (qProj k) : ℤ)) := by
      have h4 : 4 * δ = (2 : ℝ) ^ (-((modCuntz k - 2 : ℕ) : ℤ)) := by
        dsimp [δ]
        have h4_eq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) := by norm_num
        rw [h4_eq, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        apply congrArg ((2 : ℝ) ^ ·); dsimp [modCuntz]; push_cast; omega
      rw [h4]
      exact twoPow_neg_sub_le _ _ (by dsimp [modCuntz]; omega)
    obtain ⟨p, hp_proj, hp_orth, hp_sum, hp_dist⟩ :=
      exists_orthogonal_projections_sum_one_near r (qProj k) a
        (fun i ↦ by
          dsimp [a]
          rw [CStarRing.norm_self_mul_star]
          nlinarith [hz_norm i, norm_nonneg (z i)])
        (fun i ↦ by dsimp [a]; rw [star_mul, star_star, sub_self, norm_zero]; positivity)
        (fun i ↦ by
          have heq : a i - (a i) ^ 2 = z i * (1 - star (z i) * z i) * star (z i) := by
            dsimp [a]; noncomm_ring
          rw [heq]
          calc
            ‖z i * (1 - star (z i) * z i) * star (z i)‖
                ≤ ‖z i‖ * ‖star (z i) * z i - 1‖ * ‖z i‖ := by
                  rw [norm_sub_rev (star (z i) * z i), ← norm_star (z i)]
                  conv_rhs => arg 1; arg 1; rw [norm_star]
                  exact (norm_mul_le _ _).trans
                    (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
            _ ≤ (5 / 4) * δ * (5 / 4) :=
              mul_le_mul
                (mul_le_mul (hz_norm i) (by have h := hz_star_mul i i; rwa [ite_eq_left rfl] at h)
                  (norm_nonneg _) (by norm_num))
                (hz_norm i) (norm_nonneg _) (by positivity)
            _ ≤ 4 * δ := by linarith
            _ ≤ (2 : ℝ) ^ (-(orthProjExp r (qProj k) : ℤ)) := h4δ_le)
        (fun i j hij ↦ by
          have heq : a i * a j = z i * (star (z i) * z j) * star (z j) := by
            dsimp [a]; simp [mul_assoc]
          rw [heq]
          calc
            ‖z i * (star (z i) * z j) * star (z j)‖
                ≤ ‖z i‖ * ‖star (z i) * z j‖ * ‖z j‖ := by
                  rw [← norm_star (z j)]
                  exact (norm_mul_le _ _).trans
                    (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
            _ ≤ (5 / 4) * δ * (5 / 4) :=
              mul_le_mul
                (mul_le_mul (hz_norm i)
                  (by have h := hz_star_mul i j; rwa [ite_eq_right hij, sub_zero] at h)
                  (norm_nonneg _) (by norm_num))
                (hz_norm j) (norm_nonneg _) (by positivity)
            _ ≤ 4 * δ := by linarith
            _ ≤ (2 : ℝ) ^ (-(orthProjExp r (qProj k) : ℤ)) := h4δ_le)
        (hz_sum_mul.trans (by linarith))
    -- Apply `lemma_apinpi` to each `z i` with `p₁ = 1` and `p₂ = p i`:
    let ε : ℝ := (2 : ℝ) ^ (-(ePI k : ℤ))
    have hε0 : 0 < ε := by positivity
    have hε1 : ε < 1 := zpow_lt_one_of_neg₀ (by norm_num) (by dsimp [ePI]; omega)
    let δPI : ℝ := (2 : ℝ) ^ (-(qProj k : ℤ))
    have hδPI_0 : 0 < δPI := by positivity
    have hδPI_lt : δPI < (2 : ℝ) ^ (-16 : ℤ) * ε ^ 8 := by
      dsimp only [δPI, ε, qProj]
      rw [← zpow_natCast ((2 : ℝ) ^ (-(ePI k : ℤ))) 8, ← _root_.zpow_mul,
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      exact zpow_lt_zpow_right₀ (by norm_num) (by push_cast; omega)
    have hδ_le_δPI : δ ≤ δPI := twoPow_neg_sub_le _ _ (by dsimp [modCuntz]; omega)
    have hex_s : ∀ i : Fin (r + 1),
        ∃ s : B, TauCeti.IsPartialIsometry s ∧ ‖z i - s‖ < ε ∧
          star s * s = 1 ∧ s * star s = p i := fun i ↦ by
      have hz_ii : ‖star (z i) * z i - 1‖ ≤ δ := by
        have h := hz_star_mul i i; rwa [ite_eq_left rfl] at h
      exact lemma_apinpi hε0 hε1 hδPI_0 hδPI_lt (z i) 1 (p i)
        ⟨IsIdempotentElem.one, IsSelfAdjoint.one _⟩ (hp_proj i)
        (hz_ii.trans hδ_le_δPI) (hp_dist i).le
    let s (i : Fin (r + 1)) : B := (hex_s i).choose
    let φ : P.Algebra →⋆ₐ[ℂ] B :=
      (CuntzAlgebra.lift s
        (fun i j ↦ by
          by_cases hij : i = j
          · subst hij; rw [ite_eq_left rfl]; exact (hex_s i).choose_spec.2.2.1
          · rw [ite_eq_right hij]
            have hpi : p i * s i = s i := by
              rw [← (hex_s i).choose_spec.2.2.2]
              exact TauCeti.isPartialIsometry_iff.mp (hex_s i).choose_spec.1
            have hpj : p j * s j = s j := by
              rw [← (hex_s j).choose_spec.2.2.2]
              exact TauCeti.isPartialIsometry_iff.mp (hex_s j).choose_spec.1
            have hsi : star (s i) = star (s i) * p i := by
              calc
                star (s i) = star (p i * s i) := by rw [hpi]
                _ = star (s i) * p i := by rw [star_mul, (hp_proj i).isSelfAdjoint.star_eq]
            rw [hsi, ← hpj, mul_assoc, ← mul_assoc (p i) (p j), hp_orth i j hij,
              zero_mul, mul_zero])
        (by
          have hss : ∀ i : Fin (r + 1), s i * star (s i) = p i :=
            fun i ↦ (hex_s i).choose_spec.2.2.2
          simp_rw [hss]; exact hp_sum)).comp
        (equivCuntzAlgebra (r + 1)).toStarAlgHom
    refine ⟨φ, fun i ↦ ?_⟩
    have hφ_gen : φ (P.gen i) = s i := by
      change CuntzAlgebra.lift s _ _ (equivCuntzAlgebra (r + 1) (P.gen i)) = s i
      have he : equivCuntzAlgebra (r + 1) (P.gen i) = CuntzAlgebra.gen (r + 1) i :=
        equivCuntzAlgebra_gen (r + 1) i
      rw [he, CuntzAlgebra.lift_gen]
    rw [hφ_gen, norm_sub_rev]
    exact ((hex_s i).choose_spec.2.1).trans
      (zpow_lt_zpow_right₀ (by norm_num) (by dsimp [ePI]; omega))

theorem isWeaklyStable_cuntz (n : ℕ) :
    IsWeaklyStable (cuntzFiniteCEPresentation n).toFinitePresentation :=
  (isComputablyWeaklyStable_cuntz n).isWeaklyStable

-- Example (5): Toeplitz algebra `𝒯` (`main.tex:281, 471`)
/-- Standard finitely c.e. presentation of the Toeplitz algebra `𝒯` (`main.tex:281, 471`). -/
def toeplitzFiniteCEPresentation : FiniteCEPresentation 1 1 where
  rels _ := RatStarPoly.sub (RatStarPoly.mul (RatStarPoly.starVar 0) (RatStarPoly.var 0))
    (RatStarPoly.one _)
  bounds _ := ⟨1, 0⟩

/-- Canonical `⋆`-isomorphism `toeplitzFiniteCEPresentation.Algebra ≃⋆ₐ[ℂ]
ToeplitzCStarAlgebra`. -/
noncomputable def equivToeplitzCStarAlgebra :
    toeplitzFiniteCEPresentation.Algebra ≃⋆ₐ[ℂ] ToeplitzCStarAlgebra := by
  let P := toeplitzFiniteCEPresentation
  let toT : P.Algebra →⋆ₐ[ℂ] ToeplitzCStarAlgebra :=
    P.lift (fun _ ↦ ToeplitzCStarAlgebra.gen)
      (fun _ ↦ by
        have hsq : ‖ToeplitzCStarAlgebra.gen‖ ^ 2 ≤ 1 := by
          rw [sq, ← CStarRing.norm_star_mul_self, ToeplitzCStarAlgebra.star_gen_mul_gen]
          exact norm_isStarProjection_le_one_local ⟨IsIdempotentElem.one, IsSelfAdjoint.one _⟩
        dsimp [P, toeplitzFiniteCEPresentation]
        rw [DyadicRat.mk_toReal]
        nlinarith [norm_nonneg ToeplitzCStarAlgebra.gen])
      (fun _ ↦ by
        change (P.rels _).eval (fun _ ↦ ToeplitzCStarAlgebra.gen) = 0
        simp [P, toeplitzFiniteCEPresentation, ToeplitzCStarAlgebra.star_gen_mul_gen])
  let fromT : ToeplitzCStarAlgebra →⋆ₐ[ℂ] P.Algebra :=
    ToeplitzCStarAlgebra.lift (P.gen 0) <| by
      have h := P.eval_rels_gen 0
      have hrel0 : P.rels 0 =
          RatStarPoly.sub (RatStarPoly.mul (RatStarPoly.starVar 0) (RatStarPoly.var 0))
            (RatStarPoly.one _) := rfl
      rw [hrel0, RatStarPoly.eval_sub, RatStarPoly.eval_mul, RatStarPoly.eval_starVar,
        RatStarPoly.eval_var, RatStarPoly.eval_one] at h
      exact sub_eq_zero.mp h
  have hleft : fromT.comp toT = StarAlgHom.id ℂ P.Algebra := by
    apply UniversalCStarAlgebra.hom_ext
    intro i; have hi0 : i = 0 := Subsingleton.elim i 0; subst hi0
    change fromT (toT (P.gen 0)) = P.gen 0
    simp [toT, fromT]
  have hright : toT.comp fromT = StarAlgHom.id ℂ ToeplitzCStarAlgebra := by
    apply UniversalCStarAlgebra.hom_ext
    intro u; cases u
    change toT (fromT ToeplitzCStarAlgebra.gen) = ToeplitzCStarAlgebra.gen
    simp [toT, fromT]
  exact
    { toT with
      invFun := fromT
      left_inv := fun x ↦ DFunLike.congr_fun hleft x
      right_inv := fun y ↦ DFunLike.congr_fun hright y
      map_smul' := map_smul toT }

/-- Example (5) (`main.tex:281, 471`): `toeplitzFiniteCEPresentation` is computably weakly stable
(and hence weakly stable). -/
theorem isComputablyWeaklyStable_toeplitz :
    IsComputablyWeaklyStable toeplitzFiniteCEPresentation := by
  let P := toeplitzFiniteCEPresentation
  refine ⟨fun k ↦ k + 2, (Primrec.succ.comp Primrec.succ).to_comp, fun k {B} _ z hrels _ ↦ ?_⟩
  let δ : ℝ := (2 : ℝ) ^ (-((k + 2 : ℕ) : ℤ))
  let ε : ℝ := (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))
  have hrel0 : ‖star (z 0) * z 0 - 1‖ ≤ δ := by
    have h := hrels 0
    have hr0 : P.rels 0 =
        RatStarPoly.sub (RatStarPoly.mul (RatStarPoly.starVar 0) (RatStarPoly.var 0))
          (RatStarPoly.one _) := rfl
    rwa [hr0, RatStarPoly.eval_sub, RatStarPoly.eval_mul, RatStarPoly.eval_starVar,
      RatStarPoly.eval_var, RatStarPoly.eval_one] at h
  obtain ⟨v, hv_iso, hv_dist⟩ :=
    exists_isometry_near_of_almost_isometry (ε := ε) (by positivity)
      (zpow_lt_zpow_right₀ (by norm_num) (by omega))
      (zpow_lt_one_of_neg₀ (by norm_num) (by omega)) (z 0) hrel0
  let φ : P.Algebra →⋆ₐ[ℂ] B :=
    (ToeplitzCStarAlgebra.lift v hv_iso).comp equivToeplitzCStarAlgebra.toStarAlgHom
  refine ⟨φ, fun i ↦ ?_⟩
  have hi0 : i = 0 := Subsingleton.elim i 0; subst hi0
  have hφ_gen : φ (P.gen 0) = v := by
    change ToeplitzCStarAlgebra.lift v hv_iso (equivToeplitzCStarAlgebra (P.gen 0)) = v
    have he : equivToeplitzCStarAlgebra (P.gen 0) = ToeplitzCStarAlgebra.gen := by
      unfold equivToeplitzCStarAlgebra
      exact P.lift_gen _ _ _ 0
    rw [he, ToeplitzCStarAlgebra.lift_gen]
  rw [hφ_gen, norm_sub_rev]
  exact hv_dist.trans (zpow_lt_zpow_right₀ (by norm_num) (by omega))

theorem isWeaklyStable_toeplitz :
    IsWeaklyStable toeplitzFiniteCEPresentation.toFinitePresentation :=
  isComputablyWeaklyStable_toeplitz.isWeaklyStable

end StandardExamples

section NonVacuityWitnesses

/-- Non-degenerate joint non-vacuity witness for Section 2: `(cuntzFiniteCEPresentation 2)` is a
nontrivial, simple, computably weakly stable finitely c.e. presentation with a computable
presentation and computable `⋆`-isomorphism to `cuntzStandardPresentation 2`,
`(freeGroupFiniteCEPresentation 2)` is a nontrivial non-commutative computably weakly stable
finitely c.e. presentation, and `B(ℓ²(ℕ))` is locally universal. -/
theorem section2_joint_nonvacuity_witness :
    Nontrivial (cuntzFiniteCEPresentation 2).Algebra ∧
    IsSimpleCStarAlgebra (cuntzFiniteCEPresentation 2).Algebra ∧
    IsComputablyWeaklyStable (cuntzFiniteCEPresentation 2) ∧
    IsComputablePresentation (cuntzFiniteCEPresentation 2).toPresentation ∧
    IsComputableIso (cuntzFiniteCEPresentation 2).toPresentation
      (cuntzStandardPresentation 2) (equivCuntzAlgebra 2) ∧
    Nontrivial (freeGroupFiniteCEPresentation 2).Algebra ∧
    IsComputablyWeaklyStable (freeGroupFiniteCEPresentation 2) ∧
    IsLocallyUniversal (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) := by
  have : Nontrivial (CuntzAlgebra 2) := CuntzAlgebra.nontrivial_of_pos (by decide)
  have hnt_O2 : Nontrivial (cuntzFiniteCEPresentation 2).Algebra :=
    (equivCuntzAlgebra 2).symm.injective.nontrivial
  have hsimple_O2 : IsSimpleCStarAlgebra (cuntzFiniteCEPresentation 2).Algebra := by
    rw [isSimpleCStarAlgebra_iff_isSimpleRing]
    exact IsSimpleRing.of_ringEquiv (equivCuntzAlgebra 2).symm.toRingEquiv
      ((isSimpleCStarAlgebra_iff_isSimpleRing (CuntzAlgebra 2)).mp
        (CuntzAlgebra.isSimpleCStarAlgebra (by decide)))
  have hcomp_O2 : IsComputablePresentation (cuntzFiniteCEPresentation 2).toPresentation :=
    (cuntzFiniteCEPresentation 2).isComputablePresentation_of_isSimpleCStarAlgebra hsimple_O2
  -- `FreeGroupCStarAlgebra 2` surjects onto `ℂ` via `u_i ↦ 1`, so it is nontrivial:
  have hnt_F2 : Nontrivial (freeGroupFiniteCEPresentation 2).Algebra := by
    let π : (freeGroupFiniteCEPresentation 2).Algebra →⋆ₐ[ℂ] ℂ :=
      (FreeGroupCStarAlgebra.lift (fun _ ↦ (1 : ℂ)) fun _ ↦ by simp).comp
        (equivFreeGroupCStarAlgebra 2).toStarAlgHom
    refine ⟨1, 0, fun h ↦ ?_⟩
    have := congrArg π h
    simp at this
  exact ⟨hnt_O2, hsimple_O2, isComputablyWeaklyStable_cuntz 2, hcomp_O2,
    isComputableIso_equivCuntzAlgebra 2, hnt_F2, isComputablyWeaklyStable_freeGroup 2,
    isLocallyUniversal_boundedLinearMap_l2⟩

end NonVacuityWitnesses

end Papers.arxiv_2303_02301
