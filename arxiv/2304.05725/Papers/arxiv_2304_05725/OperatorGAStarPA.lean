module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giorgia Bellomonte, Camillo Trapani,
   "Topological aspects of quasi *-algebras with sufficiently many *-representations",
   arXiv:2304.05725, https://arxiv.org/abs/2304.05725. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.LocallyConvex.Barrelled
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Topology.Baire.CompleteMetrizable
public import Papers.arxiv_2304_05725.OperatorGAStar

/-!
# Section 6, Example 6.3: Paper's Actual Family `PA` on `D = ⊤` and `LDb` Non-Density Erratum

This module complements [`OperatorGAStar.lean`](OperatorGAStar.lean) for Example 6.3
(`main.tex:943-950`) of Bellomonte and Trapani (`arXiv:2304.05725`):

1. Even though on an infinite-dimensional Hilbert space `H` the family `ℳ = PA` of all jointly
   `t^u_*`-continuous ips-forms on `(ℒ†(⊤, H)_u[t^u_*], ℒ†(⊤)_b)` strictly contains `ℳ_vec`
   (`erratum_ex_6_3_finite_sum_counterexample`), all conclusions of Example 6.3 remain true for
   `ℳ = PA` on `D = ⊤`:
   - `LDHu.unifStrongStarOpTopology_top_eq_tauFormStar_PA`: `t^u_* = τ^𝔉_*(PA)` via Baire
     category / barrelledness of `H →L[ℂ] H`;
   - `LDHu.isMBounded_PA_top`, `LDHu.mBoundNorm_PA_top_eq`: every `A ∈ ℒ†(⊤, H)_u` is
     `PA`-bounded with `‖A‖^{PA}_b = ‖toCLMTop A‖`, via C\*-positivity
     `‖T‖² · 1 - T* T = S* S` (`CStarAlgebra.nonneg_iff_eq_star_mul_self`);
   - `LDHu.conditionC_PA_top`, `LDHu.isStronglyWellBehaved_PA_top`,
     `LDHu.isLocallyConvexQuasiGAStarAlgebra_PA_top`, `LDHu.bddsTopPAStarAlgEquivCLM`,
     `LDHu.norm_bddsTopPAStarAlgEquivCLM`;
   - `LDHu.isLocallyConvexQuasiGAStarAlgebra_PA_nonvacuous`: unconditional non-vacuity witness on
     `H = ℓ²(ℕ)` (`∃ ψ ∈ PA \ MVec`).
2. **General-`D` boundary & erratum witnesses (Example 6.3, `main.tex:943-950`)**: on `H = ℓ²(ℕ)`:
   - `erratum_ex_6_3_LDb_not_dense`: with dense domain `D = D(T)` of `T e_n = (n + 1) e_n`,
     `ℒ†(D)_b` is *not* `t^u_*`-dense in `ℒ†(D, H)` (`T ∈ ℒ†(D, H) \ ℒ†(D, H)_u`), showing why
     "`t^u_*`-density of `ℒ†(D)_b` in `ℒ†(D, H)`" (`main.tex:944`) must read `ℒ†(D, H)_u`.
   - `erratum_ex_6_3_unitBall_not_graphBounded`: on `D = D(T)`, the `H`-unit ball
     `{ξ ∈ D : ‖ξ‖ ≤ 1}` is not `t_†`-bounded.
   - `erratum_ex_6_3_clm_not_in_LDHu`: on the even/odd weighted domain `eoDomain`, the bounded
     swap operator `swapCLM` satisfies `ofCLM D swapCLM ∈ ℒ†(D, H)_b \ ℒ†(D, H)_u`, showing
     `B(H) ⊄ ℒ†(D, H)_u` and hence `A^ℳ_b` cannot in general be identified with `B(H)`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2304_05725

open scoped ComplexOrder Topology Uniformity NNReal ENNReal InnerProductSpace

universe u

namespace LDH

namespace LDHu

section TopDomainPA

/-- The family `𝒫^{t^u_*}` of jointly `t^u_*`-continuous ips-forms on
`(ℒ†(⊤, H)_u[t^u_*], ℒ†(⊤)_b)`. -/
noncomputable abbrev PATop (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : Set (SesquilinearForm (LDHu (⊤ : Submodule ℂ H))) :=
  @PA (LDHu (⊤ : Submodule ℂ H)) _ _ _ _ (LDbInLDHu (⊤ : Submodule ℂ H))
    (LDHu.unitalQuasiStarAlgebra (dense_top_submodule (H := H))).toQuasiStarAlgebra
    (LDHu.unifStrongStarOpTopology (⊤ : Submodule ℂ H))

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private noncomputable def ofCLMTopLDHu : (H →L[ℂ] H) →ₗ[ℂ] LDHu (⊤ : Submodule ℂ H) where
  toFun T := ⟨ofCLMTop T, LDb_le_LDHu _ (mem_LDb_top (ofCLMTop T))⟩
  map_add' T₁ T₂ := Subtype.ext (ext_of_dense (dense_top_submodule (H := H)) fun ξ ↦ by
    simp [ofCLMTop_apply])
  map_smul' c T := Subtype.ext (ext_of_dense (dense_top_submodule (H := H)) fun ξ ↦ by
    simp [ofCLMTop_apply])

private theorem ofCLMTopLDHu_apply (T : H →L[ℂ] H) :
    (ofCLMTopLDHu T : LDH (⊤ : Submodule ℂ H)) = ofCLMTop T := rfl

private theorem ofCLMTopLDHu_toCLMTop (A : LDHu (⊤ : Submodule ℂ H)) :
    ofCLMTopLDHu (toCLMTop A.1) = A :=
  Subtype.ext (ofCLMTop_toCLMTop A.1)

private theorem toCLMTop_ofCLMTopLDHu (T : H →L[ℂ] H) :
    toCLMTop (ofCLMTopLDHu T : LDHu (⊤ : Submodule ℂ H)).1 = T :=
  toCLMTop_ofCLMTop T

private theorem ofCLMTop_adj_apply (T : H →L[ℂ] H) (ξ : (⊤ : Submodule ℂ H)) :
    (ofCLMTop T).adj ξ = ContinuousLinearMap.adjoint T (ξ : H) := by
  refine ext_inner_left ℂ fun u ↦ ?_
  have h1 := (ofCLMTop T).inner_apply ⟨u, Submodule.mem_top⟩ ξ
  rw [ofCLMTop_apply] at h1
  rw [← h1, ContinuousLinearMap.adjoint_inner_right]

private theorem toCLMTop_star (X : LDH (⊤ : Submodule ℂ H)) :
    toCLMTop (star X) = star (toCLMTop X) := by
  apply ContinuousLinearMap.ext
  intro u
  refine ext_inner_right ℂ fun v ↦ ?_
  rw [toCLMTop_apply, star_apply, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left, toCLMTop_apply]
  have h1 := X.inner_apply ⟨v, Submodule.mem_top⟩ ⟨u, Submodule.mem_top⟩
  have h2 := congrArg (starRingEnd ℂ) h1
  simpa [inner_conj_symm] using h2.symm

private theorem norm_toCLMTop_star (X : LDH (⊤ : Submodule ℂ H)) :
    ‖toCLMTop (star X)‖ = ‖toCLMTop X‖ := by
  rw [toCLMTop_star, norm_star]

private theorem opNorm_toCLMTop_eq_domainOpNorm (X : LDH (⊤ : Submodule ℂ H)) :
    ‖toCLMTop X‖ = domainOpNorm X := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (domainOpNorm_nonneg X) fun u ↦ ?_
    rw [toCLMTop_apply]
    exact norm_apply_le_domainOpNorm (isBoundedOnDomain_top X) ⟨u, Submodule.mem_top⟩
  · refine domainOpNorm_le_of_bound (norm_nonneg _) fun ξ ↦ ?_
    rw [← toCLMTop_apply X (ξ : H)]
    exact (toCLMTop X).le_opNorm (ξ : H)

private theorem domainOpNorm_star_top (X : LDH (⊤ : Submodule ℂ H)) :
    domainOpNorm (star X) = domainOpNorm X := by
  rw [← opNorm_toCLMTop_eq_domainOpNorm (star X), ← opNorm_toCLMTop_eq_domainOpNorm X]
  exact norm_toCLMTop_star X

private theorem seminormFamily_unitBall_top_eq (A : LDHu (⊤ : Submodule ℂ H)) :
    LDHu.seminormFamily (⊤ : Submodule ℂ H)
      ⟨{ξ : (⊤ : Submodule ℂ H) | ‖(ξ : H)‖ ≤ 1}, isGraphBounded_unitBall_top⟩ A =
      ‖toCLMTop A.1‖ := by
  rw [LDHu.seminormFamily_apply, unifStrongStarOpSeminorm_def,
    unifStrongOpSeminorm_unitBall_top, unifStrongOpSeminorm_unitBall_top,
    domainOpNorm_star_top, max_self, ← opNorm_toCLMTop_eq_domainOpNorm A.1]

private theorem continuous_ofCLMTopLDHu :
    @Continuous (H →L[ℂ] H) (LDHu (⊤ : Submodule ℂ H)) _
      (LDHu.unifStrongStarOpTopology (⊤ : Submodule ℂ H)) (ofCLMTopLDHu (H := H)) := by
  refine WithSeminorms.continuous_of_isBounded (norm_withSeminorms ℂ (H →L[ℂ] H))
    (LDHu.withSeminorms_unifStrongStarOp (⊤ : Submodule ℂ H)) (ofCLMTopLDHu (H := H)) fun B ↦ ?_
  let C : ℝ := max (sSup (Set.image (fun ξ : (⊤ : Submodule ℂ H) ↦ ‖(ξ : H)‖) B.1)) 0
  have hC0 : 0 ≤ C := le_max_right _ _
  let Cnn : ℝ≥0 := ⟨C, hC0⟩
  refine ⟨{()}, Cnn, fun T ↦ ?_⟩
  simp only [Finset.sup_singleton, Seminorm.comp_apply, _root_.smul_apply, NNReal.smul_def,
    smul_eq_mul, coe_normSeminorm, LDHu.seminormFamily_apply, unifStrongStarOpSeminorm_def]
  change max (unifStrongOpSeminorm B.1 (ofCLMTop T))
    (unifStrongOpSeminorm B.1 (star (ofCLMTop T))) ≤ C * ‖T‖
  have hξ_le : ∀ ξ ∈ B.1, ‖(ξ : H)‖ ≤ C := fun ξ hξ ↦
    (le_csSup B.2.1 ⟨ξ, hξ, rfl⟩).trans (le_max_left _ _)
  have h1 : unifStrongOpSeminorm B.1 (ofCLMTop T) ≤ C * ‖T‖ := by
    rw [unifStrongOpSeminorm_def]
    refine Real.sSup_le ?_ (mul_nonneg hC0 (norm_nonneg T))
    rintro _ ⟨ξ, hξ, rfl⟩
    change ‖ofCLMTop T ξ‖ ≤ C * ‖T‖
    rw [ofCLMTop_apply]
    exact (T.le_opNorm (ξ : H)).trans
      ((mul_le_mul_of_nonneg_left (hξ_le ξ hξ) (norm_nonneg T)).trans_eq (mul_comm _ _))
  have h2 : unifStrongOpSeminorm B.1 (star (ofCLMTop T)) ≤ C * ‖T‖ := by
    rw [unifStrongOpSeminorm_def]
    refine Real.sSup_le ?_ (mul_nonneg hC0 (norm_nonneg T))
    rintro _ ⟨ξ, hξ, rfl⟩
    change ‖(star (ofCLMTop T) : LDH (⊤ : Submodule ℂ H)) ξ‖ ≤ C * ‖T‖
    rw [star_apply, ofCLMTop_adj_apply, ← ContinuousLinearMap.star_eq_adjoint]
    exact ((star T).le_opNorm (ξ : H)).trans (by
      rw [norm_star]
      exact (mul_le_mul_of_nonneg_left (hξ_le ξ hξ) (norm_nonneg T)).trans_eq (mul_comm _ _))
  exact max_le h1 h2

theorem PA_top_subset_QA :
    PATop H ⊆ @QA (LDHu (⊤ : Submodule ℂ H)) _ _ _ _ (LDbInLDHu (⊤ : Submodule ℂ H))
      (LDHu.unitalQuasiStarAlgebra (dense_top_submodule (H := H))).toQuasiStarAlgebra :=
  fun _ h ↦ h.1

/-- On `D = ⊤`, the paper's family `ℳ = PA` is sufficient (`(wb1)` of Definition 6.1,
`main.tex:944-948`). -/
theorem isSufficient_PA_top :
    @IsSufficient (LDHu (⊤ : Submodule ℂ H)) _ _ _ _ (LDbInLDHu (⊤ : Submodule ℂ H))
      (LDHu.unitalQuasiStarAlgebra (dense_top_submodule (H := H))).toQuasiStarAlgebra
      (@PA (LDHu (⊤ : Submodule ℂ H)) _ _ _ _ (LDbInLDHu (⊤ : Submodule ℂ H))
        (LDHu.unitalQuasiStarAlgebra (dense_top_submodule (H := H))).toQuasiStarAlgebra
        (LDHu.unifStrongStarOpTopology (⊤ : Submodule ℂ H))) := by
  let hD := dense_top_submodule (H := H)
  let _ := LDHu.unitalQuasiStarAlgebra hD
  let _ := LDHu.unifStrongStarOpTopology (⊤ : Submodule ℂ H)
  have hlc := LDHu.isLocallyConvexQuasiStarAlgebra hD
  refine ⟨isBalanced_PA hlc, fun A hA ↦ ?_⟩
  rcases (LDHu.isSufficient_MVec hD).2 A hA with ⟨φ, hφ, hpos⟩
  exact ⟨φ, LDHu.MVec_subset_PA hD hφ, hpos⟩

/-- On `D = ⊤`, the uniform strong\* topology `t^u_*` on `ℒ†(⊤, H)_u` equals `τ^𝔉_*` for the
paper's full family `ℳ = PA` (`main.tex:944`). -/
theorem unifStrongStarOpTopology_top_eq_tauFormStar_PA :
    LDHu.unifStrongStarOpTopology (⊤ : Submodule ℂ H) =
      @tauFormStarTopology (LDHu (⊤ : Submodule ℂ H)) _ _ _ _ (LDbInLDHu (⊤ : Submodule ℂ H))
        (LDHu.unitalQuasiStarAlgebra (dense_top_submodule (H := H))).toQuasiStarAlgebra
        (@PA (LDHu (⊤ : Submodule ℂ H)) _ _ _ _ (LDbInLDHu (⊤ : Submodule ℂ H))
          (LDHu.unitalQuasiStarAlgebra (dense_top_submodule (H := H))).toQuasiStarAlgebra
          (LDHu.unifStrongStarOpTopology (⊤ : Submodule ℂ H)))
        (PA_top_subset_QA (H := H)) := by
  let hD := dense_top_submodule (H := H)
  let _ := LDHu.unitalQuasiStarAlgebra hD
  refine le_antisymm ?_ ?_
  · rw [← continuous_id_iff_le]
    refine WithSeminorms.continuous_of_isBounded
      (LDHu.withSeminorms_unifStrongStarOp (⊤ : Submodule ℂ H))
      (withSeminorms_tauFormStar (A₀ := LDbInLDHu (⊤ : Submodule ℂ H))
        (PATop H) (PA_top_subset_QA (H := H)))
      (LinearMap.id : LDHu (⊤ : Submodule ℂ H) →ₗ[ℂ] LDHu (⊤ : Submodule ℂ H)) fun F ↦ ?_
    let q : F.1 → Seminorm ℂ (H →L[ℂ] H) :=
      fun φ ↦ (formSeminorm φ.1 (PA_top_subset_QA (F.2.1 φ.2))).comp ofCLMTopLDHu
    have hq_cont : ∀ φ : F.1, Continuous (q φ) := fun φ ↦ by
      let _ := LDHu.unifStrongStarOpTopology (⊤ : Submodule ℂ H)
      have hφPA := F.2.1 φ.2
      rcases hφPA.2 with ⟨p, hp_cont, hp_bnd⟩
      have hle : q φ ≤ p.comp ofCLMTopLDHu := fun T ↦ by
        simp only [q, Seminorm.comp_apply, formSeminorm_apply]
        have h1 : (φ.1 (ofCLMTopLDHu T) (ofCLMTopLDHu T)).re ≤
            ‖φ.1 (ofCLMTopLDHu T) (ofCLMTopLDHu T)‖ := Complex.re_le_norm _
        have h2 : ‖φ.1 (ofCLMTopLDHu T) (ofCLMTopLDHu T)‖ ≤ p (ofCLMTopLDHu T) ^ 2 := by
          simpa [sq] using hp_bnd (ofCLMTopLDHu T) (ofCLMTopLDHu T)
        exact (Real.sqrt_le_sqrt (h1.trans h2)).trans_eq (Real.sqrt_sq (apply_nonneg p _))
      exact Seminorm.continuous_of_le (hp_cont.comp (continuous_ofCLMTopLDHu (H := H))) hle
    have hq_bdd : BddAbove (Set.range q) := by
      rw [Seminorm.bddAbove_range_iff]
      intro T
      obtain ⟨M, hM⟩ := bddAbove_sqrt_image_of_isBoundedFormSet F.2 (ofCLMTopLDHu T)
      refine ⟨M, ?_⟩
      rintro _ ⟨φ, rfl⟩
      simp only [q, Seminorm.comp_apply, formSeminorm_apply]
      exact hM ⟨φ.1, φ.2, rfl⟩
    have hsup_cont : Continuous (⇑(⨆ φ : F.1, q φ)) := by
      rw [Seminorm.coe_iSup_eq hq_bdd]
      exact Seminorm.continuous_iSup q hq_cont hq_bdd
    obtain ⟨C, hCpos, hC⟩ :=
      Seminorm.bound_of_continuous_normedSpace (⨆ φ : F.1, q φ) hsup_cont
    let B₁ : {B : Set (⊤ : Submodule ℂ H) // IsGraphBounded B} :=
      ⟨{ξ : (⊤ : Submodule ℂ H) | ‖(ξ : H)‖ ≤ 1}, isGraphBounded_unitBall_top⟩
    refine ⟨{B₁}, ⟨C, hCpos.le⟩, fun A ↦ ?_⟩
    simp only [Finset.sup_singleton, Seminorm.comp_apply, LinearMap.id_apply,
      tauFormStarSeminorms_apply, pStarSeminorm_apply, pStarVal_def]
    have hupper : ∀ Z : LDHu (⊤ : Submodule ℂ H), pUpperVal F.1 Z ≤ C * ‖toCLMTop Z.1‖ := fun Z ↦ by
      refine pUpperVal_le (mul_nonneg hCpos.le (norm_nonneg _)) fun φ hφ ↦ ?_
      have h1 : Real.sqrt (φ Z Z).re = q ⟨φ, hφ⟩ (toCLMTop Z.1) := by
        simp only [q, Seminorm.comp_apply, formSeminorm_apply]
        rw [ofCLMTopLDHu_toCLMTop]
      rw [h1]
      have hle_iSup : q ⟨φ, hφ⟩ (toCLMTop Z.1) ≤ (⨆ ψ : F.1, q ψ) (toCLMTop Z.1) := by
        rw [Seminorm.iSup_apply hq_bdd]
        exact le_ciSup (Seminorm.bddAbove_range_iff.mp hq_bdd (toCLMTop Z.1)) ⟨φ, hφ⟩
      exact hle_iSup.trans (hC (toCLMTop Z.1))
    have hA1 := (hupper A).trans_eq (congrArg (C * ·) (seminormFamily_unitBall_top_eq A).symm)
    have hA2 := (hupper (star A)).trans_eq (by
      rw [coe_star_LDHu, norm_toCLMTop_star, ← seminormFamily_unitBall_top_eq A])
    exact max_le hA1 hA2
  · refine le_trans ?_ (LDHu.tauFormStarTopology_MVec_le_unifStrongStarOp hD)
    rw [← continuous_id_iff_le]
    refine WithSeminorms.continuous_of_isBounded
      (withSeminorms_tauFormStar (A₀ := LDbInLDHu (⊤ : Submodule ℂ H))
        (PATop H) (PA_top_subset_QA (H := H)))
      (withSeminorms_tauFormStar (A₀ := LDbInLDHu (⊤ : Submodule ℂ H))
        (LDHu.MVec (⊤ : Submodule ℂ H)) (LDHu.MVec_subset_QA hD))
      (LinearMap.id : LDHu (⊤ : Submodule ℂ H) →ₗ[ℂ] LDHu (⊤ : Submodule ℂ H)) fun F ↦ ?_
    have hF_PA : IsBoundedFormSet (PATop H) F.1 :=
      ⟨F.2.1.trans (LDHu.MVec_subset_PA hD), F.2.2⟩
    refine ⟨{⟨F.1, hF_PA⟩}, 1, fun A ↦ ?_⟩
    simp

/-- On `D = ⊤`, the `t^u_*` and `τ^𝔉_*(PA)` uniformities coincide on `ℒ†(⊤, H)_u`. -/
theorem unifStrongStarOpUniformSpace_top_eq_tauFormStar_PA :
    LDHu.unifStrongStarOpUniformSpace (⊤ : Submodule ℂ H) =
      @tauFormStarUniformSpace (LDHu (⊤ : Submodule ℂ H)) _ _ _ _ (LDbInLDHu (⊤ : Submodule ℂ H))
        (LDHu.unitalQuasiStarAlgebra (dense_top_submodule (H := H))).toQuasiStarAlgebra
        (PATop H) (PA_top_subset_QA (H := H)) := by
  let hD := dense_top_submodule (H := H)
  let _ := LDHu.unitalQuasiStarAlgebra hD
  have hMVec : LDHu.unifStrongStarOpUniformSpace (⊤ : Submodule ℂ H) =
      @tauFormStarUniformSpace (LDHu (⊤ : Submodule ℂ H)) _ _ _ _ (LDbInLDHu (⊤ : Submodule ℂ H))
        (LDHu.unitalQuasiStarAlgebra hD).toQuasiStarAlgebra
        (LDHu.MVec (⊤ : Submodule ℂ H)) (LDHu.MVec_subset_QA hD) :=
    LDHu.unifStrongStarOpUniformSpace_eq_tauFormStar hD
      (LDHu.unifStrongStarOpTopology_top_eq_tauFormStar (H := H))
  rw [hMVec]
  apply UniformSpace.ext
  rw [uniformity_tauFormStarUniformSpace, uniformity_tauFormStarUniformSpace,
    ← LDHu.unifStrongStarOpTopology_top_eq_tauFormStar,
    ← unifStrongStarOpTopology_top_eq_tauFormStar_PA]

private theorem toCLMTop_qrmul_top (A : LDHu (⊤ : Submodule ℂ H))
    (X : LDbInLDHu (⊤ : Submodule ℂ H)) :
    let _ := LDHu.unitalQuasiStarAlgebra (dense_top_submodule (H := H))
    toCLMTop (qrmul A X).1 = toCLMTop A.1 * toCLMTop X.1.1 := by
  intro _
  apply ContinuousLinearMap.ext
  intro u
  rw [toCLMTop_apply, LDHu.coe_qrmul, qrmulOp_apply]
  change A.1 ⟨X.1.1 ⟨u, Submodule.mem_top⟩, Submodule.mem_top⟩ =
    (toCLMTop A.1) ((toCLMTop X.1.1) u)
  rw [toCLMTop_apply, toCLMTop_apply]

private theorem norm_form_qrmul_le_opNorm_of_mem_QA
    {φ : SesquilinearForm (LDHu (⊤ : Submodule ℂ H))}
    (hφ : φ ∈ @QA (LDHu (⊤ : Submodule ℂ H)) _ _ _ _ (LDbInLDHu (⊤ : Submodule ℂ H))
      (LDHu.unitalQuasiStarAlgebra (dense_top_submodule (H := H))).toQuasiStarAlgebra)
    (A : LDHu (⊤ : Submodule ℂ H)) (X Y : LDbInLDHu (⊤ : Submodule ℂ H)) :
    let _ := LDHu.unitalQuasiStarAlgebra (dense_top_submodule (H := H))
    ‖φ (qrmul A X) (Y : LDHu (⊤ : Submodule ℂ H))‖ ≤
      ‖toCLMTop A.1‖ *
        Real.sqrt (φ (X : LDHu (⊤ : Submodule ℂ H)) (X : LDHu (⊤ : Submodule ℂ H))).re *
        Real.sqrt (φ (Y : LDHu (⊤ : Submodule ℂ H)) (Y : LDHu (⊤ : Submodule ℂ H))).re := by
  intro _
  let T : H →L[ℂ] H := toCLMTop A.1
  have hnonneg : 0 ≤ algebraMap ℝ (H →L[ℂ] H) (‖T‖ ^ 2) - star T * T :=
    sub_nonneg.mpr (CStarAlgebra.star_mul_le_algebraMap_norm_sq T)
  obtain ⟨S, hS⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hnonneg
  have hsum_op : star T * T + star S * S = algebraMap ℝ (H →L[ℂ] H) (‖T‖ ^ 2) := by
    rw [← hS]; abel
  let A₀ : LDbInLDHu (⊤ : Submodule ℂ H) := ⟨A, mem_LDbInLDHu_iff.mpr (mem_LDb_top A.1)⟩
  let B₀ : LDbInLDHu (⊤ : Submodule ℂ H) :=
    ⟨ofCLMTopLDHu S, mem_LDbInLDHu_iff.mpr (mem_LDb_top _)⟩
  have hsub_A : qrmul (star A) (subMul A₀ X) + qrmul (star B₀.1) (subMul B₀ X) =
      ((‖T‖ ^ 2 : ℝ) : ℂ) • (X : LDHu (⊤ : Submodule ℂ H)) := by
    apply Subtype.ext
    apply ext_of_dense (dense_top_submodule (H := H))
    intro ξ
    have h1 := congrArg (fun R : H →L[ℂ] H ↦ R (ξ : H))
      (congrArg (· * toCLMTop X.1.1) hsum_op)
    simp only [add_mul, _root_.add_apply, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul, _root_.smul_apply] at h1
    have hA_lhs : (qrmul (star A) (subMul A₀ X) : LDHu (⊤ : Submodule ℂ H)).1 ξ =
        (star T * T * toCLMTop X.1.1) (ξ : H) := by
      rw [← toCLMTop_apply (qrmul (star A) (subMul A₀ X)).1, toCLMTop_qrmul_top,
        coe_subMul, toCLMTop_qrmul_top, coe_star_LDHu, toCLMTop_star]
      change (star T * (T * toCLMTop X.1.1)) (ξ : H) = _
      rw [mul_assoc]
    have hB_lhs : (qrmul (star B₀.1) (subMul B₀ X) : LDHu (⊤ : Submodule ℂ H)).1 ξ =
        (star S * S * toCLMTop X.1.1) (ξ : H) := by
      rw [← toCLMTop_apply (qrmul (star B₀.1) (subMul B₀ X)).1, toCLMTop_qrmul_top,
        coe_subMul, toCLMTop_qrmul_top, coe_star_LDHu, toCLMTop_star]
      have hBS : toCLMTop B₀.1.1 = S := toCLMTop_ofCLMTopLDHu S
      change (star (toCLMTop B₀.1.1) * (toCLMTop B₀.1.1 * toCLMTop X.1.1)) (ξ : H) = _
      rw [hBS, mul_assoc]
    change (qrmul (star A) (subMul A₀ X) : LDHu (⊤ : Submodule ℂ H)).1 ξ +
        (qrmul (star B₀.1) (subMul B₀ X) : LDHu (⊤ : Submodule ℂ H)).1 ξ =
      ((‖T‖ ^ 2 : ℝ) : ℂ) • (X : LDHu (⊤ : Submodule ℂ H)).1 ξ
    rw [hA_lhs, hB_lhs, h1, toCLMTop_apply, ← algebraMap_smul ℂ (‖T‖ ^ 2)]
    rfl
  have hform_A : φ (qrmul A X) (qrmul A X) =
      φ (qrmul (star A) (subMul A₀ X)) (X : LDHu (⊤ : Submodule ℂ H)) := by
    have hsub_eq : ((subMul (A₀ := LDbInLDHu (⊤ : Submodule ℂ H)) A₀ X :
        LDbInLDHu (⊤ : Submodule ℂ H)) : LDHu (⊤ : Submodule ℂ H)) = qrmul A X :=
      coe_subMul (A₀ := LDbInLDHu (⊤ : Submodule ℂ H)) A₀ X
    calc
      φ (qrmul A X) (qrmul A X)
          = φ ((subMul (A₀ := LDbInLDHu (⊤ : Submodule ℂ H)) A₀ X :
              LDbInLDHu (⊤ : Submodule ℂ H)) : LDHu (⊤ : Submodule ℂ H)) (qrmul A X) := by
            rw [hsub_eq]
      _ = φ (qrmul (star A) (subMul A₀ X)) (X : LDHu (⊤ : Submodule ℂ H)) := by
          have h := (hφ.2 (star A) (subMul (A₀ := LDbInLDHu (⊤ : Submodule ℂ H)) A₀ X) X).symm
          rwa [star_star] at h
  have hform_B : φ (qrmul B₀.1 X) (qrmul B₀.1 X) =
      φ (qrmul (star B₀.1) (subMul B₀ X)) (X : LDHu (⊤ : Submodule ℂ H)) := by
    have hsub_eq : ((subMul (A₀ := LDbInLDHu (⊤ : Submodule ℂ H)) B₀ X :
        LDbInLDHu (⊤ : Submodule ℂ H)) : LDHu (⊤ : Submodule ℂ H)) = qrmul B₀.1 X :=
      coe_subMul (A₀ := LDbInLDHu (⊤ : Submodule ℂ H)) B₀ X
    calc
      φ (qrmul B₀.1 X) (qrmul B₀.1 X)
          = φ ((subMul (A₀ := LDbInLDHu (⊤ : Submodule ℂ H)) B₀ X :
              LDbInLDHu (⊤ : Submodule ℂ H)) : LDHu (⊤ : Submodule ℂ H)) (qrmul B₀.1 X) := by
            rw [hsub_eq]
      _ = φ (qrmul (star B₀.1) (subMul B₀ X)) (X : LDHu (⊤ : Submodule ℂ H)) := by
          have h := (hφ.2 (star B₀.1) (subMul (A₀ := LDbInLDHu (⊤ : Submodule ℂ H)) B₀ X) X).symm
          rwa [star_star] at h
  have hid : (φ (qrmul A X) (qrmul A X)).re + (φ (qrmul B₀.1 X) (qrmul B₀.1 X)).re =
      ‖T‖ ^ 2 * (φ (X : LDHu (⊤ : Submodule ℂ H)) (X : LDHu (⊤ : Submodule ℂ H))).re := by
    rw [hform_A, hform_B, ← Complex.add_re, ← LinearMap.add_apply, ← map_add φ, hsub_A,
      map_smul φ, LinearMap.smul_apply, smul_eq_mul, Complex.re_ofReal_mul]
  have hBnn : 0 ≤ (φ (qrmul B₀.1 X) (qrmul B₀.1 X)).re := QA_apply_self_re_nonneg hφ _
  have hle_sq : (φ (qrmul A X) (qrmul A X)).re ≤
      ‖T‖ ^ 2 * (φ (X : LDHu (⊤ : Submodule ℂ H)) (X : LDHu (⊤ : Submodule ℂ H))).re := by
    linarith
  have hsqrt : Real.sqrt (φ (qrmul A X) (qrmul A X)).re ≤
      ‖T‖ * Real.sqrt (φ (X : LDHu (⊤ : Submodule ℂ H)) (X : LDHu (⊤ : Submodule ℂ H))).re := by
    calc
      Real.sqrt (φ (qrmul A X) (qrmul A X)).re
          ≤ Real.sqrt (‖T‖ ^ 2 *
              (φ (X : LDHu (⊤ : Submodule ℂ H)) (X : LDHu (⊤ : Submodule ℂ H))).re) :=
            Real.sqrt_le_sqrt hle_sq
      _ = ‖T‖ * Real.sqrt (φ (X : LDHu (⊤ : Submodule ℂ H)) (X : LDHu (⊤ : Submodule ℂ H))).re := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg T)]
  exact (QA_cauchy_schwarz hφ (qrmul A X) (Y : LDHu (⊤ : Submodule ℂ H))).trans
    (mul_le_mul_of_nonneg_right hsqrt (Real.sqrt_nonneg _))

/-- On `D = ⊤`, every element of `ℒ†(⊤, H)_u` is `PA`-bounded (`bdds(PA) = B(H)`,
`main.tex:945`). -/
theorem isMBounded_PA_top (A : LDHu (⊤ : Submodule ℂ H)) :
    @IsMBounded (LDHu (⊤ : Submodule ℂ H)) _ _ _ _ (LDbInLDHu (⊤ : Submodule ℂ H))
      (LDHu.unitalQuasiStarAlgebra (dense_top_submodule (H := H))).toQuasiStarAlgebra
      (@PA (LDHu (⊤ : Submodule ℂ H)) _ _ _ _ (LDbInLDHu (⊤ : Submodule ℂ H))
        (LDHu.unitalQuasiStarAlgebra (dense_top_submodule (H := H))).toQuasiStarAlgebra
        (LDHu.unifStrongStarOpTopology (⊤ : Submodule ℂ H))) A := by
  let hD := dense_top_submodule (H := H)
  let _ := LDHu.unitalQuasiStarAlgebra hD
  refine ⟨‖toCLMTop A.1‖ + 1, by linarith [norm_nonneg (toCLMTop A.1)], fun φ hφ X Y ↦ ?_⟩
  have h1 := norm_form_qrmul_le_opNorm_of_mem_QA hφ.1 A X Y
  have h2 := mul_nonneg
    (Real.sqrt_nonneg (φ (X : LDHu (⊤ : Submodule ℂ H)) (X : LDHu (⊤ : Submodule ℂ H))).re)
    (Real.sqrt_nonneg (φ (Y : LDHu (⊤ : Submodule ℂ H)) (Y : LDHu (⊤ : Submodule ℂ H))).re)
  nlinarith

/-- On `D = ⊤`, `bdds(PA) = Set.univ` (`main.tex:945`). -/
theorem bdds_PA_top_eq_univ :
    @bdds (LDHu (⊤ : Submodule ℂ H)) _ _ _ _ (LDbInLDHu (⊤ : Submodule ℂ H))
      (LDHu.unitalQuasiStarAlgebra (dense_top_submodule (H := H))).toQuasiStarAlgebra
      (PATop H) = Set.univ :=
  Set.eq_univ_iff_forall.mpr isMBounded_PA_top

/-- On `D = ⊤`, the submodule `A^{PA}_b` is all of `ℒ†(⊤, H)_u` (`main.tex:945`). -/
theorem bddsSubmodule_PA_top_eq_top :
    @bddsSubmodule (LDHu (⊤ : Submodule ℂ H)) _ _ _ _ (LDbInLDHu (⊤ : Submodule ℂ H))
      (LDHu.unitalQuasiStarAlgebra (dense_top_submodule (H := H))).toQuasiStarAlgebra
      (PATop H) = ⊤ := by
  let _ := LDHu.unitalQuasiStarAlgebra (dense_top_submodule (H := H))
  exact eq_top_iff.mpr fun A _ ↦ mem_bddsSubmodule_iff.mpr (isMBounded_PA_top A)

/-- On `D = ⊤`, the `PA`-bounded norm equals the operator norm `‖toCLMTop A‖ = domainOpNorm A`
(`main.tex:945`). -/
theorem mBoundNorm_PA_top_eq (A : LDHu (⊤ : Submodule ℂ H)) :
    @mBoundNorm (LDHu (⊤ : Submodule ℂ H)) _ _ _ _ (LDbInLDHu (⊤ : Submodule ℂ H))
      (LDHu.unitalQuasiStarAlgebra (dense_top_submodule (H := H))).toQuasiStarAlgebra
      (PATop H) A = ‖toCLMTop A.1‖ := by
  let hD := dense_top_submodule (H := H)
  let _ := LDHu.unitalQuasiStarAlgebra hD
  refine le_antisymm ?_ ?_
  · exact mBoundNorm_le_of_bound (norm_nonneg (toCLMTop A.1))
      fun φ hφ X Y ↦ norm_form_qrmul_le_opNorm_of_mem_QA hφ.1 A X Y
  · rw [opNorm_toCLMTop_eq_domainOpNorm A.1,
      ← LDHu.mBoundNorm_MVec_eq_domainOpNorm hD (isBoundedOnDomain_top A.1)]
    exact mBoundNorm_le_of_bound (mBoundNorm_nonneg _ _) fun φ hφ X Y ↦
      norm_form_qrmul_le_mBoundNorm (isMBounded_PA_top A) (LDHu.MVec_subset_PA hD hφ) X Y

/-- On `D = ⊤`, Condition `(C)` holds for the paper's family `ℳ = PA` (`main.tex:947`). -/
theorem conditionC_PA_top :
    @ConditionC (LDHu (⊤ : Submodule ℂ H)) _ _ _ _ (LDbInLDHu (⊤ : Submodule ℂ H))
      (LDHu.unitalQuasiStarAlgebra (dense_top_submodule (H := H))).toQuasiStarAlgebra
      (@PA (LDHu (⊤ : Submodule ℂ H)) _ _ _ _ (LDbInLDHu (⊤ : Submodule ℂ H))
        (LDHu.unitalQuasiStarAlgebra (dense_top_submodule (H := H))).toQuasiStarAlgebra
        (LDHu.unifStrongStarOpTopology (⊤ : Submodule ℂ H))) := by
  let hD := dense_top_submodule (H := H)
  let _ := LDHu.unitalQuasiStarAlgebra hD
  intro A _ B _
  let A₀ : LDbInLDHu (⊤ : Submodule ℂ H) := ⟨A, mem_LDbInLDHu_iff.mpr (mem_LDb_top A.1)⟩
  have hW : IsWeakMul (A₀ := LDbInLDHu (⊤ : Submodule ℂ H)) (PATop H) A B (qlmul A₀ B) :=
    isWeakMul_qlmul (PA_top_subset_QA (H := H)) A₀ B
  exact ⟨qlmul A₀ B, hW, fun _ hC ↦ isWeakMul_unique isSufficient_PA_top hC hW⟩

/-- Example 6.3 (`main.tex:944-948`, `D = ⊤`): the paper's family `ℳ = PA` is strongly
well-behaved on `(ℒ†(⊤, H)_u[t^u_*], ℒ†(⊤)_b)`. -/
theorem isStronglyWellBehaved_PA_top :
    let _ := LDHu.unitalQuasiStarAlgebra (dense_top_submodule (H := H))
    IsStronglyWellBehaved (A₀ := LDbInLDHu (⊤ : Submodule ℂ H))
      (@PA (LDHu (⊤ : Submodule ℂ H)) _ _ _ _ (LDbInLDHu (⊤ : Submodule ℂ H))
        (LDHu.unitalQuasiStarAlgebra (dense_top_submodule (H := H))).toQuasiStarAlgebra
        (LDHu.unifStrongStarOpTopology (⊤ : Submodule ℂ H))) := by
  let _ := LDHu.unitalQuasiStarAlgebra (dense_top_submodule (H := H))
  exact
    { sufficient := isSufficient_PA_top
      subalgebra_mBounded := fun Y ↦ isMBounded_PA_top Y.1
      conditionC := conditionC_PA_top
      complete := (unifStrongStarOpUniformSpace_top_eq_tauFormStar_PA (H := H)) ▸
        LDHu.completeSpace (⊤ : Submodule ℂ H) }

/-- Example 6.3 (`main.tex:943-950`, `D = ⊤`): `(ℒ†(⊤, H)_u[t^u_*], ℒ†(⊤)_b)` is a locally
convex quasi GA\*-algebra witnessed directly by the paper's family `ℳ = PA`. -/
theorem isLocallyConvexQuasiGAStarAlgebra_PA_top :
    let _ := LDHu.unitalQuasiStarAlgebra (dense_top_submodule (H := H))
    let _ := LDHu.unifStrongStarOpTopology (⊤ : Submodule ℂ H)
    IsLocallyConvexQuasiGAStarAlgebra
      (LDHu (⊤ : Submodule ℂ H)) (LDbInLDHu (⊤ : Submodule ℂ H)) := by
  let _ := LDHu.unitalQuasiStarAlgebra (dense_top_submodule (H := H))
  let _ := LDHu.unifStrongStarOpTopology (⊤ : Submodule ℂ H)
  exact
    { locallyConvex := LDHu.isLocallyConvexQuasiStarAlgebra (dense_top_submodule (H := H))
      exists_wellBehaved := ⟨PATop H, isStronglyWellBehaved_PA_top,
        unifStrongStarOpTopology_top_eq_tauFormStar_PA⟩ }

/-- Example 6.3 (`main.tex:945`, `D = ⊤`): canonical \*-algebra isomorphism
`A^{PA}_b ≃⋆ₐ[ℂ] (H →L[ℂ] H)` for the paper's family `ℳ = PA`. -/
noncomputable def bddsTopPAStarAlgEquivCLM :
    let _ := LDHu.unitalQuasiStarAlgebra (dense_top_submodule (H := H))
    let _ := thm_6_6_c_cstarAlgebra (isStronglyWellBehaved_PA_top (H := H))
    BoundedElem (A₀ := LDbInLDHu (⊤ : Submodule ℂ H)) (PATop H) ≃⋆ₐ[ℂ] (H →L[ℂ] H) := by
  let hD := dense_top_submodule (H := H)
  let _ := LDHu.unitalQuasiStarAlgebra hD
  let _ := LDHu.unifStrongStarOpTopology (⊤ : Submodule ℂ H)
  let hWB := isStronglyWellBehaved_PA_top (H := H)
  let _ := thm_6_6_c_cstarAlgebra hWB
  exact
    { toFun := fun a ↦ toCLMTop a.val.1.1
      invFun := fun T ↦ ⟨⟨ofCLMTopLDHu T, mem_bddsSubmodule_iff.mpr (isMBounded_PA_top _)⟩⟩
      left_inv := fun a ↦ BoundedElem.ext (Subtype.ext (ofCLMTopLDHu_toCLMTop a.val.1))
      right_inv := fun T ↦ toCLMTop_ofCLMTopLDHu T
      map_mul' := fun a b ↦ by
        have hW := isWeakMul_bddsWeakMul (PA_subset_IA (LDHu.isLocallyConvexQuasiStarAlgebra hD))
          conditionC_PA_top a.val b.val
        let a₀ : LDbInLDHu (⊤ : Submodule ℂ H) :=
          ⟨a.val.1, mem_LDbInLDHu_iff.mpr (mem_LDb_top a.val.1.1)⟩
        let b₀ : LDbInLDHu (⊤ : Submodule ℂ H) :=
          ⟨b.val.1, mem_LDbInLDHu_iff.mpr (mem_LDb_top b.val.1.1)⟩
        have hC : IsWeakMul (A₀ := LDbInLDHu (⊤ : Submodule ℂ H)) (PATop H)
            a.val.1 b.val.1 (qrmul a.val.1 b₀) := by
          rw [← qlmul_coe_eq_qrmul a₀ b₀]
          exact isWeakMul_qlmul (PA_top_subset_QA (H := H)) a₀ b.val.1
        have heq : (a * b).val.1 = qrmul a.val.1 b₀ :=
          (congrArg Subtype.val (thm_6_6_c_mul hWB a b)).trans
            (isWeakMul_unique isSufficient_PA_top hW hC)
        rw [heq]
        exact toCLMTop_qrmul_top a.val.1 b₀
      map_add' := fun a b ↦ ContinuousLinearMap.ext fun u ↦ by
        change toCLMTop (a + b).val.1.1 u = toCLMTop a.val.1.1 u + toCLMTop b.val.1.1 u
        rw [toCLMTop_apply, toCLMTop_apply, toCLMTop_apply,
          congrArg (fun X : bddsSubmodule (A₀ := LDbInLDHu (⊤ : Submodule ℂ H)) (PATop H) ↦
            X.1.1 ⟨u, Submodule.mem_top⟩) (thm_6_6_c_add hWB a b)]
        rfl
      map_smul' := fun c a ↦ ContinuousLinearMap.ext fun u ↦ by
        change toCLMTop (c • a).val.1.1 u = c • toCLMTop a.val.1.1 u
        rw [toCLMTop_apply, toCLMTop_apply,
          congrArg (fun X : bddsSubmodule (A₀ := LDbInLDHu (⊤ : Submodule ℂ H)) (PATop H) ↦
            X.1.1 ⟨u, Submodule.mem_top⟩) (thm_6_6_c_smul hWB c a)]
        rfl
      map_star' := fun a ↦ by
        change toCLMTop (star a).val.1.1 = star (toCLMTop a.val.1.1)
        rw [← toCLMTop_star]
        congr 1
        have hst := congrArg (fun X : bddsSubmodule (A₀ :=
          LDbInLDHu (⊤ : Submodule ℂ H)) (PATop H) ↦
          X.1.1) (thm_6_6_c_star hWB a)
        rw [coe_bddsStar, coe_star_LDHu] at hst
        exact hst }

/-- `LDHu.bddsTopPAStarAlgEquivCLM` is an isometry (`‖e a‖ = ‖a‖`). -/
theorem norm_bddsTopPAStarAlgEquivCLM
    (a : @BoundedElem (LDHu (⊤ : Submodule ℂ H)) _ _ _ _ (LDbInLDHu (⊤ : Submodule ℂ H))
      (LDHu.unitalQuasiStarAlgebra (dense_top_submodule (H := H))).toQuasiStarAlgebra
      (PATop H)) :
    let _ := LDHu.unitalQuasiStarAlgebra (dense_top_submodule (H := H))
    let _ := thm_6_6_c_cstarAlgebra (isStronglyWellBehaved_PA_top (H := H))
    ‖bddsTopPAStarAlgEquivCLM a‖ = ‖a‖ := by
  let _ := LDHu.unitalQuasiStarAlgebra (dense_top_submodule (H := H))
  let hWB := isStronglyWellBehaved_PA_top (H := H)
  let _ := thm_6_6_c_cstarAlgebra hWB
  dsimp only
  rw [thm_6_6_c_norm hWB a, bddsNorm_coe, mBoundNorm_PA_top_eq]
  rfl

/-- Unconditional non-vacuity witness for Example 6.3 (`main.tex:943-950`) on `H = ℓ²(ℕ)`, `D = ⊤`:
`(ℒ†(⊤, ℓ²(ℕ))_u[t^u_*], ℒ†(⊤)_b)` is a locally convex quasi GA\*-algebra with `ℳ = PA`,
its C\*-algebra `A^{PA}_b` is non-trivial (`1 ≠ 0`), and `PA` strictly contains `MVec ⊤`. -/
theorem isLocallyConvexQuasiGAStarAlgebra_PA_nonvacuous :
    let H := lp (fun _ : ℕ ↦ ℂ) 2
    let hD := dense_top_submodule (H := H)
    let _ := LDHu.unitalQuasiStarAlgebra hD
    let _ := LDHu.unifStrongStarOpTopology (⊤ : Submodule ℂ H)
    let hWB := isStronglyWellBehaved_PA_top (H := H)
    let _ := thm_6_6_c_cstarAlgebra hWB
    IsLocallyConvexQuasiGAStarAlgebra (LDHu (⊤ : Submodule ℂ H))
      (LDbInLDHu (⊤ : Submodule ℂ H)) ∧
    LDHu.unifStrongStarOpTopology (⊤ : Submodule ℂ H) =
      tauFormStarTopology (A₀ := LDbInLDHu (⊤ : Submodule ℂ H)) (PATop H)
        (PA_top_subset_QA (H := H)) ∧
    (1 : BoundedElem (A₀ := LDbInLDHu (⊤ : Submodule ℂ H)) (PATop H)) ≠ 0 ∧
    ∃ ψ ∈ PATop H, ψ ∉ LDHu.MVec (⊤ : Submodule ℂ H) := by
  let H := lp (fun _ : ℕ ↦ ℂ) 2
  let hD := dense_top_submodule (H := H)
  let _ := LDHu.unitalQuasiStarAlgebra hD
  let _ := LDHu.unifStrongStarOpTopology (⊤ : Submodule ℂ H)
  let hWB := isStronglyWellBehaved_PA_top (H := H)
  let _ := thm_6_6_c_cstarAlgebra hWB
  have h1_ne : (1 : BoundedElem (A₀ := LDbInLDHu (⊤ : Submodule ℂ H)) (PATop H)) ≠ 0 := by
    intro h0
    have h10 : (1 : H →L[ℂ] H) = 0 := by
      simpa using congrArg (bddsTopPAStarAlgEquivCLM (H := H)) h0
    have hv := congrArg
      (fun T : H →L[ℂ] H ↦ T (lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ)) 0) h10
    simp [lp.single_apply] at hv
  rcases erratum_ex_6_3_finite_sum_counterexample with ⟨_, ψ, hψ_PA, _, hψ_not_fin⟩
  have hψ_PA' : ψ ∈ PATop H := hψ_PA
  have hψ_not_MVec : ψ ∉ LDHu.MVec (⊤ : Submodule ℂ H) := by
    intro hmem
    rcases LDHu.mem_MVec_iff.mp hmem with ⟨n, ξ, rfl⟩
    exact hψ_not_fin ⟨n, ξ, fun A B ↦ by rw [LDHu.finiteVecForm_apply]⟩
  exact ⟨isLocallyConvexQuasiGAStarAlgebra_PA_top,
    unifStrongStarOpTopology_top_eq_tauFormStar_PA, h1_ne, ψ, hψ_PA', hψ_not_MVec⟩

end TopDomainPA

end LDHu

end LDH

/-! ## Section 6 (Erratum Witness: `ℒ†(D)_b` is Not `t^u_*`-Dense in `ℒ†(D, H)`, `main.tex:944`) -/

section ErratumEx63LDbNotDense

private noncomputable abbrev L2SeqPA := lp (fun _ : ℕ ↦ ℂ) 2

private lemma eq_of_inner_dense_local {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} (hD : Dense (D : Set H)) {u v : H}
    (h : ∀ ζ : D, ⟪(ζ : H), u⟫_ℂ = ⟪(ζ : H), v⟫_ℂ) : u = v := by
  have horth : ∀ ζ : D, ⟪(ζ : H), u - v⟫_ℂ = 0 := fun ζ ↦ by
    rw [inner_sub_right, h ζ, sub_self]
  have hcl : ∀ w ∈ closure (D : Set H), ⟪w, u - v⟫_ℂ = 0 := fun w hw ↦ by
    rcases mem_closure_iff_seq_limit.mp hw with ⟨s, hsD, hs⟩
    have hlim : Filter.Tendsto (fun n ↦ ⟪s n, u - v⟫_ℂ) Filter.atTop (nhds ⟪w, u - v⟫_ℂ) :=
      ((Continuous.inner continuous_id continuous_const).tendsto w).comp hs
    have hzero : (fun n ↦ ⟪s n, u - v⟫_ℂ) = fun _ ↦ 0 := funext fun n ↦ horth ⟨s n, hsD n⟩
    rw [hzero] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (hcl _ (hD _)))

private def diagDomain : Submodule ℂ L2SeqPA where
  carrier := {ξ : L2SeqPA | Memℓp (fun n : ℕ ↦ ((n + 1 : ℝ) : ℂ) * ξ n) 2}
  add_mem' {ξ η} hξ hη := by
    change Memℓp (fun n : ℕ ↦ ((n + 1 : ℝ) : ℂ) * (ξ + η) n) 2
    have heq : (fun n : ℕ ↦ ((n + 1 : ℝ) : ℂ) * (ξ + η) n) =
        (fun n : ℕ ↦ ((n + 1 : ℝ) : ℂ) * ξ n) + (fun n : ℕ ↦ ((n + 1 : ℝ) : ℂ) * η n) := by
      ext n; simp [mul_add]
    rw [heq]
    exact hξ.add hη
  zero_mem' := by
    change Memℓp (fun n : ℕ ↦ ((n + 1 : ℝ) : ℂ) * (0 : L2SeqPA) n) 2
    simpa using zero_mem_ℓp' (α := ℕ) (E := fun _ : ℕ ↦ ℂ) (p := 2)
  smul_mem' c {ξ} hξ := by
    change Memℓp (fun n : ℕ ↦ ((n + 1 : ℝ) : ℂ) * (c • ξ) n) 2
    have heq : (fun n : ℕ ↦ ((n + 1 : ℝ) : ℂ) * (c • ξ) n) =
        c • (fun n : ℕ ↦ ((n + 1 : ℝ) : ℂ) * ξ n) := by
      ext n; simp [smul_eq_mul, mul_left_comm]
    rw [heq]
    exact hξ.const_smul c

private lemma single_mem_diagDomain (n : ℕ) (c : ℂ) :
    lp.single (E := fun _ : ℕ ↦ ℂ) 2 n c ∈ diagDomain := by
  change Memℓp (fun k : ℕ ↦ ((k + 1 : ℝ) : ℂ) * lp.single (E := fun _ : ℕ ↦ ℂ) 2 n c k) 2
  have heq : (fun k : ℕ ↦ ((k + 1 : ℝ) : ℂ) * lp.single (E := fun _ : ℕ ↦ ℂ) 2 n c k) =
      ⇑(lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (((n + 1 : ℝ) : ℂ) * c)) := by
    ext k
    simp only [lp.coeFn_single, Pi.single_apply]
    split_ifs with h
    · subst h; rfl
    · simp
  rw [heq]
  exact lp.memℓp _

private theorem dense_diagDomain : Dense (diagDomain : Set L2SeqPA) := by
  intro f
  refine mem_closure_of_tendsto (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) f) ?_
  exact Filter.Eventually.of_forall fun s ↦
    diagDomain.sum_mem fun i _ ↦ single_mem_diagDomain i (f i)

private noncomputable def diagOpLin : diagDomain →ₗ[ℂ] L2SeqPA where
  toFun ξ := ⟨fun n ↦ ((n + 1 : ℝ) : ℂ) * (ξ : L2SeqPA) n, ξ.2⟩
  map_add' ξ η := by
    ext n
    change ((n + 1 : ℝ) : ℂ) * (ξ + η : L2SeqPA) n = _
    rw [lp.coeFn_add, Pi.add_apply, mul_add]
    rfl
  map_smul' c ξ := by
    ext n
    change ((n + 1 : ℝ) : ℂ) * (c • (ξ : L2SeqPA)) n = _
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm]
    rfl

private noncomputable def diagOp : LDH diagDomain where
  toLinearMap := diagOpLin
  adj := diagOpLin
  inner_apply ξ η := by
    change ⟪diagOpLin ξ, (η : L2SeqPA)⟫_ℂ = ⟪(ξ : L2SeqPA), diagOpLin η⟫_ℂ
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    congr 1; ext n
    simp only [diagOpLin, LinearMap.coe_mk, AddHom.coe_mk, RCLike.inner_apply, map_mul,
      Complex.conj_ofReal]
    ring

private noncomputable def invDiagFun (w : L2SeqPA) (n : ℕ) : ℂ :=
  (((n + 1 : ℝ)⁻¹ : ℝ) : ℂ) * w n

private lemma invDiag_memℓp (w : L2SeqPA) : Memℓp (invDiagFun w) 2 := by
  refine Memℓp.mono (lp.memℓp w).norm fun n ↦ ?_
  rw [invDiagFun, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.succ_pos n
  exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ h1)

private noncomputable def invDiagCLM : L2SeqPA →L[ℂ] L2SeqPA :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ ⟨invDiagFun w, invDiag_memℓp w⟩
      map_add' := fun u v ↦ by
        ext n
        change invDiagFun (u + v) n = invDiagFun u n + invDiagFun v n
        simp [invDiagFun, mul_add]
      map_smul' := fun c u ↦ by
        ext n
        change invDiagFun (c • u) n = c * invDiagFun u n
        simp [invDiagFun, smul_eq_mul, mul_left_comm] }
    1 fun w ↦ by
      rw [one_mul]
      refine lp.norm_le_of_forall_sum_le (by norm_num) (norm_nonneg w) fun s ↦ ?_
      have hle : ∀ n ∈ s, ‖(⟨invDiagFun w, invDiag_memℓp w⟩ : L2SeqPA) n‖ ^ (2 : ℝ≥0∞).toReal ≤
          ‖w n‖ ^ (2 : ℝ≥0∞).toReal := fun n _ ↦ by
        have h1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.succ_pos n
        have hn : ‖invDiagFun w n‖ ≤ ‖w n‖ := by
          rw [invDiagFun, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ h1)
        exact Real.rpow_le_rpow (norm_nonneg _) hn (by norm_num)
      exact (Finset.sum_le_sum hle).trans (lp.sum_rpow_le_norm_rpow (by norm_num) w s)

private lemma invDiagCLM_mem_diagDomain (w : L2SeqPA) : invDiagCLM w ∈ diagDomain := by
  change Memℓp (fun n : ℕ ↦ ((n + 1 : ℝ) : ℂ) * (invDiagCLM w) n) 2
  have heq : (fun n : ℕ ↦ ((n + 1 : ℝ) : ℂ) * (invDiagCLM w) n) = ⇑w := by
    ext n
    change ((n + 1 : ℝ) : ℂ) * ((((n + 1 : ℝ)⁻¹ : ℝ) : ℂ) * w n) = w n
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (by positivity), Complex.ofReal_one,
      one_mul]
  rw [heq]
  exact lp.memℓp w

private noncomputable def invDiagToDomain : L2SeqPA →ₗ[ℂ] diagDomain where
  toFun w := ⟨invDiagCLM w, invDiagCLM_mem_diagDomain w⟩
  map_add' u v := Subtype.ext (invDiagCLM.map_add u v)
  map_smul' c u := Subtype.ext (invDiagCLM.map_smul c u)

private lemma diagOp_invDiagToDomain (w : L2SeqPA) : diagOp (invDiagToDomain w) = w := by
  ext n
  change ((n + 1 : ℝ) : ℂ) * ((((n + 1 : ℝ)⁻¹ : ℝ) : ℂ) * w n) = w n
  rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (by positivity), Complex.ofReal_one,
    one_mul]

private noncomputable def etaSeq (n : ℕ) : diagDomain :=
  invDiagToDomain (lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ))

private lemma etaSeq_norm_eq (n : ℕ) : ‖(etaSeq n : L2SeqPA)‖ = (n + 1 : ℝ)⁻¹ := by
  have heq : (etaSeq n : L2SeqPA) =
      (((n + 1 : ℝ)⁻¹ : ℝ) : ℂ) • lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ) := by
    ext k
    change ((((k + 1 : ℝ)⁻¹ : ℝ) : ℂ) * lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ) k) =
      (((n + 1 : ℝ)⁻¹ : ℝ) : ℂ) * lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ) k
    simp only [lp.coeFn_single, Pi.single_apply]
    split_ifs with h
    · subst h; rfl
    · simp
  rw [heq, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    lp.norm_single (p := 2) (by norm_num), norm_one, mul_one]

private theorem isGraphBounded_range_etaSeq : LDH.IsGraphBounded (Set.range etaSeq) := by
  refine ⟨⟨1, ?_⟩, fun X ↦ ?_⟩
  · rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    dsimp only
    rw [etaSeq_norm_eq]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos n)
  · let U : L2SeqPA →ₗ[ℂ] L2SeqPA := X.toLinearMap.comp invDiagToDomain
    have hclosed : IsClosed (U.graph : Set (L2SeqPA × L2SeqPA)) := by
      rw [show (U.graph : Set (L2SeqPA × L2SeqPA)) =
          ⋂ ζ : diagDomain, {p : L2SeqPA × L2SeqPA |
            ⟪(ζ : L2SeqPA), p.2⟫_ℂ = ⟪X.adj ζ, invDiagCLM p.1⟫_ℂ} from by
        ext ⟨w, v⟩
        simp only [SetLike.mem_coe, LinearMap.mem_graph_iff, Set.mem_iInter, Set.mem_ofPred_eq]
        refine ⟨?_, fun h ↦ eq_of_inner_dense_local dense_diagDomain fun ζ ↦ ?_⟩
        · rintro rfl ζ
          have h1 := congrArg (starRingEnd ℂ) (X.inner_apply (invDiagToDomain w) ζ)
          simp only [inner_conj_symm] at h1
          exact show ⟪(ζ : L2SeqPA), U w⟫_ℂ = ⟪X.adj ζ, invDiagCLM w⟫_ℂ from h1
        · have h1 := congrArg (starRingEnd ℂ) (X.inner_apply (invDiagToDomain w) ζ)
          simp only [inner_conj_symm] at h1
          have h2 : ⟪X.adj ζ, invDiagCLM w⟫_ℂ = ⟪(ζ : L2SeqPA), U w⟫_ℂ := h1.symm
          exact (h ζ).trans h2]
      exact isClosed_iInter fun _ ↦ isClosed_eq (continuous_const.inner continuous_snd)
        (continuous_const.inner (invDiagCLM.continuous.comp continuous_fst))
    let Uclm : L2SeqPA →L[ℂ] L2SeqPA := ContinuousLinearMap.ofIsClosedGraph hclosed
    refine ⟨‖Uclm‖, ?_⟩
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    change ‖Uclm (lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ))‖ ≤ ‖Uclm‖
    refine (Uclm.le_opNorm _).trans_eq ?_
    rw [lp.norm_single (p := 2) (by norm_num), norm_one, mul_one]

private theorem diagOp_not_mem_LDHu : diagOp ∉ LDH.LDHu diagDomain := by
  intro hmem
  let _ := LDH.unifStrongStarOpTopology diagDomain
  have hW := LDH.withSeminorms_unifStrongStarOpTopology diagDomain
  let B : {B : Set diagDomain // LDH.IsGraphBounded B} :=
    ⟨Set.range etaSeq, isGraphBounded_range_etaSeq⟩
  have hball : {Z : LDH diagDomain | LDH.unifStrongStarOpSeminorm B.1 (Z - diagOp) < 1 / 2} ∈
      𝓝 diagOp :=
    (hW.hasBasis_ball (x := diagOp)).mem_iff.mpr
      ⟨({B}, 1 / 2), by norm_num, fun Z hZ ↦ by simpa using hZ⟩
  rcases mem_closure_iff_nhds.mp (LDH.mem_LDHu_iff.mp hmem) _ hball with ⟨Y, hYball, hY_LDb⟩
  rcases (LDH.mem_LDb_iff.mp hY_LDb).2.1 with ⟨C, _, hC⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * C)
  have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hYn : ‖Y (etaSeq n)‖ < 1 / 2 := by
    calc ‖Y (etaSeq n)‖ ≤ C * ‖(etaSeq n : L2SeqPA)‖ := hC (etaSeq n)
      _ = C * (n + 1 : ℝ)⁻¹ := by rw [etaSeq_norm_eq]
      _ < 1 / 2 := by
          rw [← div_eq_mul_inv, div_lt_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 2)]
          linarith
  have hTn : ‖diagOp (etaSeq n)‖ = 1 := by
    rw [etaSeq, diagOp_invDiagToDomain, lp.norm_single (p := 2) (by norm_num), norm_one]
  have hdiff_gt : 1 / 2 < ‖(Y - diagOp) (etaSeq n)‖ := by
    have htri : ‖diagOp (etaSeq n)‖ ≤ ‖Y (etaSeq n)‖ + ‖(Y - diagOp) (etaSeq n)‖ := by
      simpa [LDH.sub_apply, sub_sub_cancel] using
        norm_sub_le (Y (etaSeq n)) ((Y - diagOp) (etaSeq n))
    linarith
  have hle_seminorm : ‖(Y - diagOp) (etaSeq n)‖ ≤ LDH.unifStrongStarOpSeminorm B.1 (Y - diagOp) :=
    (by rw [LDH.unifStrongOpSeminorm_def]
        exact le_csSup (B.2.2 (Y - diagOp)) ⟨etaSeq n, Set.mem_range_self n, rfl⟩ :
      ‖(Y - diagOp) (etaSeq n)‖ ≤ LDH.unifStrongOpSeminorm B.1 (Y - diagOp)).trans
      (LDH.unifStrongOpSeminorm_le_unifStrongStar B.1 (Y - diagOp))
  exact absurd (lt_of_lt_of_le hdiff_gt hle_seminorm) (not_lt_of_ge hYball.le)

/-- Erratum witness for Example 6.3 (`main.tex:944`): on `H = ℓ²(ℕ)` with the dense domain
`D = D(T)` of the diagonal multiplication operator `T e_n = (n + 1) e_n`, the bounded subalgebra
`ℒ†(D)_b` is *not* `t^u_*`-dense in `ℒ†(D, H)` (`T ∈ ℒ†(D, H) \ ℒ†(D, H)_u`). Thus the phrase
"`t^u_*`-density of `ℒ†(D)_b` in `ℒ†(D, H)`" at `main.tex:944` must read `ℒ†(D, H)_u`. -/
theorem erratum_ex_6_3_LDb_not_dense :
    ∃ (D : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) (T : LDH D),
      Dense (D : Set (lp (fun _ : ℕ ↦ ℂ) 2)) ∧
      star T = T ∧
      (∀ n : ℕ, ∃ hn : lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ) ∈ D,
        T ⟨lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ), hn⟩ =
          ((n + 1 : ℝ) : ℂ) • lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ)) ∧
      T ∉ LDH.LDHu D ∧
      ¬ @Dense (LDH D) (LDH.unifStrongStarOpTopology D) (LDH.LDb D : Set (LDH D)) := by
  refine ⟨diagDomain, diagOp, dense_diagDomain, rfl, fun n ↦ ?_, diagOp_not_mem_LDHu, ?_⟩
  · refine ⟨single_mem_diagDomain n 1, ?_⟩
    ext k
    simp only [diagOp, diagOpLin, LinearMap.coe_mk, AddHom.coe_mk, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, lp.coeFn_single, Pi.single_apply]
    split_ifs with h
    · subst h; rfl
    · simp
  · intro hdense
    exact diagOp_not_mem_LDHu (LDH.mem_LDHu_iff.mpr (hdense diagOp))

/-- Counterexample for general dense domains `D ≤ H` in Example 6.3 (`main.tex:943-950`): on
`H = ℓ²(ℕ)` with the dense domain `D = D(T)` of `T e_n = (n + 1) e_n`, the `H`-unit ball
`{ξ ∈ D : ‖ξ‖ ≤ 1}` is not `t_†`-bounded in `D`. -/
theorem erratum_ex_6_3_unitBall_not_graphBounded :
    ∃ (D : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2)),
      Dense (D : Set (lp (fun _ : ℕ ↦ ℂ) 2)) ∧
      ¬ LDH.IsGraphBounded {ξ : D | ‖(ξ : lp (fun _ : ℕ ↦ ℂ) 2)‖ ≤ 1} := by
  refine ⟨diagDomain, dense_diagDomain, fun hB ↦ ?_⟩
  rcases hB.2 diagOp with ⟨C, hC⟩
  obtain ⟨n, hn⟩ := exists_nat_gt C
  let ξ : diagDomain :=
    ⟨lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ), single_mem_diagDomain n 1⟩
  have hξ_mem : ξ ∈ {η : diagDomain | ‖(η : L2SeqPA)‖ ≤ 1} := by
    change ‖lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ)‖ ≤ 1
    rw [lp.norm_single (p := 2) (by norm_num), norm_one]
  have hle : ‖diagOp ξ‖ ≤ C := hC ⟨ξ, hξ_mem, rfl⟩
  have hval : diagOp ξ = ((n + 1 : ℝ) : ℂ) • lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ) := by
    ext k
    simp only [diagOp, diagOpLin, LinearMap.coe_mk, AddHom.coe_mk, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, lp.coeFn_single, Pi.single_apply, ξ]
    split_ifs with h
    · subst h; rfl
    · simp
  have hnorm : ‖diagOp ξ‖ = (n + 1 : ℝ) := by
    rw [hval, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      lp.norm_single (p := 2) (by norm_num), norm_one, mul_one]
  linarith

private def eoWeight (k : ℕ) : ℝ :=
  if k % 2 = 0 then 1 else ((k / 2 + 1 : ℕ) : ℝ)

private lemma eoWeight_even (n : ℕ) : eoWeight (2 * n) = 1 := by
  rw [eoWeight]
  split_ifs with h
  · rfl
  · omega

private lemma eoWeight_odd (n : ℕ) : eoWeight (2 * n + 1) = (n + 1 : ℝ) := by
  rw [eoWeight]
  split_ifs with h
  · omega
  · have hdiv : (2 * n + 1) / 2 = n := by omega
    rw [hdiv]
    push_cast
    rfl

private def eoDomain : Submodule ℂ L2SeqPA where
  carrier := {ξ : L2SeqPA | Memℓp (fun k : ℕ ↦ (eoWeight k : ℂ) * ξ k) 2}
  add_mem' {ξ η} hξ hη := by
    change Memℓp (fun k : ℕ ↦ (eoWeight k : ℂ) * (ξ + η) k) 2
    have heq : (fun k : ℕ ↦ (eoWeight k : ℂ) * (ξ + η) k) =
        (fun k : ℕ ↦ (eoWeight k : ℂ) * ξ k) + (fun k : ℕ ↦ (eoWeight k : ℂ) * η k) := by
      ext k; simp [mul_add]
    rw [heq]
    exact hξ.add hη
  zero_mem' := by
    change Memℓp (fun k : ℕ ↦ (eoWeight k : ℂ) * (0 : L2SeqPA) k) 2
    simpa using zero_mem_ℓp' (α := ℕ) (E := fun _ : ℕ ↦ ℂ) (p := 2)
  smul_mem' c {ξ} hξ := by
    change Memℓp (fun k : ℕ ↦ (eoWeight k : ℂ) * (c • ξ) k) 2
    have heq : (fun k : ℕ ↦ (eoWeight k : ℂ) * (c • ξ) k) =
        c • (fun k : ℕ ↦ (eoWeight k : ℂ) * ξ k) := by
      ext k; simp [smul_eq_mul, mul_left_comm]
    rw [heq]
    exact hξ.const_smul c

private lemma single_mem_eoDomain (n : ℕ) (c : ℂ) :
    lp.single (E := fun _ : ℕ ↦ ℂ) 2 n c ∈ eoDomain := by
  change Memℓp (fun k : ℕ ↦ (eoWeight k : ℂ) * lp.single (E := fun _ : ℕ ↦ ℂ) 2 n c k) 2
  have heq : (fun k : ℕ ↦ (eoWeight k : ℂ) * lp.single (E := fun _ : ℕ ↦ ℂ) 2 n c k) =
      ⇑(lp.single (E := fun _ : ℕ ↦ ℂ) 2 n ((eoWeight n : ℂ) * c)) := by
    ext k
    simp only [lp.coeFn_single, Pi.single_apply]
    split_ifs with h
    · subst h; rfl
    · simp
  rw [heq]
  exact lp.memℓp _

private theorem dense_eoDomain : Dense (eoDomain : Set L2SeqPA) := by
  intro f
  refine mem_closure_of_tendsto (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) f) ?_
  exact Filter.Eventually.of_forall fun s ↦
    eoDomain.sum_mem fun i _ ↦ single_mem_eoDomain i (f i)

private def eoGraphSub : Submodule ℂ (L2SeqPA × L2SeqPA) where
  carrier := {p : L2SeqPA × L2SeqPA | ∀ k : ℕ, p.2 k = (eoWeight k : ℂ) * p.1 k}
  add_mem' {p q} hp hq k := by
    change (p + q).2 k = (eoWeight k : ℂ) * (p + q).1 k
    simp only [Prod.snd_add, Prod.fst_add, lp.coeFn_add, Pi.add_apply, hp k, hq k, mul_add]
  zero_mem' k := by
    change (0 : L2SeqPA) k = (eoWeight k : ℂ) * (0 : L2SeqPA) k
    simp
  smul_mem' c {p} hp k := by
    change (c • p).2 k = (eoWeight k : ℂ) * (c • p).1 k
    simp only [Prod.smul_snd, Prod.smul_fst, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hp k]
    ring

private lemma isClosed_eoGraphSub : IsClosed (eoGraphSub : Set (L2SeqPA × L2SeqPA)) := by
  have heq : (eoGraphSub : Set (L2SeqPA × L2SeqPA)) =
      ⋂ k : ℕ, {p : L2SeqPA × L2SeqPA | p.2 k = (eoWeight k : ℂ) * p.1 k} := by
    ext p
    simp [eoGraphSub]
  rw [heq]
  refine isClosed_iInter fun k ↦ isClosed_eq ?_ ?_
  · exact (lp.lipschitzWith_one_eval (E := fun _ : ℕ ↦ ℂ) 2 k).continuous.comp continuous_snd
  · exact continuous_const.mul
      ((lp.lipschitzWith_one_eval (E := fun _ : ℕ ↦ ℂ) 2 k).continuous.comp continuous_fst)

private lemma eoGraphSub_fst_mem (p : eoGraphSub) : p.1.1 ∈ eoDomain := by
  change Memℓp (fun k : ℕ ↦ (eoWeight k : ℂ) * p.1.1 k) 2
  have heq : (fun k : ℕ ↦ (eoWeight k : ℂ) * p.1.1 k) = ⇑p.1.2 := by
    ext k
    exact (p.2 k).symm
  rw [heq]
  exact lp.memℓp p.1.2

private noncomputable def eoGraphToDomain : eoGraphSub →ₗ[ℂ] eoDomain where
  toFun p := ⟨p.1.1, eoGraphSub_fst_mem p⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def swapIdx (k : ℕ) : ℕ :=
  if k % 2 = 0 then k + 1 else k - 1

private lemma swapIdx_involutive : Function.Involutive swapIdx := fun k ↦ by
  dsimp [swapIdx]
  split_ifs with h1 h2 <;> omega

private def swapEquiv : Equiv.Perm ℕ :=
  swapIdx_involutive.toPerm swapIdx

private lemma swapFun_sum_le (ξ : L2SeqPA) (s : Finset ℕ) :
    ∑ k ∈ s, ‖ξ (swapEquiv k)‖ ^ (2 : ℝ≥0∞).toReal ≤ ‖ξ‖ ^ (2 : ℝ≥0∞).toReal := by
  have hsum :
      ∑ k ∈ s, ‖ξ (swapEquiv k)‖ ^ (2 : ℝ≥0∞).toReal =
        ∑ j ∈ s.image swapEquiv, ‖ξ j‖ ^ (2 : ℝ≥0∞).toReal := by
    rw [Finset.sum_image (f := fun j ↦ ‖ξ j‖ ^ (2 : ℝ≥0∞).toReal)
      (fun a _ b _ hab ↦ swapEquiv.injective hab)]
  rw [hsum]
  exact lp.sum_rpow_le_norm_rpow (by norm_num) ξ (s.image swapEquiv)

private lemma swapFun_memℓp (ξ : L2SeqPA) : Memℓp (fun k : ℕ ↦ ξ (swapEquiv k)) 2 :=
  memℓp_gen' (C := ‖ξ‖ ^ (2 : ℝ≥0∞).toReal) (swapFun_sum_le ξ)

private noncomputable def swapCLM : L2SeqPA →L[ℂ] L2SeqPA :=
  LinearMap.mkContinuous
    { toFun := fun ξ ↦ ⟨fun k ↦ ξ (swapEquiv k), swapFun_memℓp ξ⟩
      map_add' := fun ξ η ↦ by
        ext k
        change (ξ + η) (swapEquiv k) = ξ (swapEquiv k) + η (swapEquiv k)
        rw [lp.coeFn_add, Pi.add_apply]
      map_smul' := fun c ξ ↦ by
        ext k
        change (c • ξ) (swapEquiv k) = c * ξ (swapEquiv k)
        rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] }
    1 fun ξ ↦ by
      rw [one_mul]
      exact lp.norm_le_of_forall_sum_le (by norm_num) (norm_nonneg ξ) (swapFun_sum_le ξ)

private lemma swapCLM_single_even (n : ℕ) :
    (swapCLM (lp.single (E := fun _ : ℕ ↦ ℂ) 2 (2 * n) (1 : ℂ))) (2 * n + 1) = 1 := by
  change (lp.single (E := fun _ : ℕ ↦ ℂ) 2 (2 * n) (1 : ℂ)) (swapEquiv (2 * n + 1)) = 1
  have hidx : swapEquiv (2 * n + 1) = 2 * n := by
    change swapIdx (2 * n + 1) = 2 * n
    rw [swapIdx]
    split_ifs with h <;> omega
  rw [hidx, lp.coeFn_single, Pi.single_eq_same]

private noncomputable def eoBasisGraph (n : ℕ) : eoGraphSub :=
  ⟨(lp.single (E := fun _ : ℕ ↦ ℂ) 2 (2 * n) (1 : ℂ),
    lp.single (E := fun _ : ℕ ↦ ℂ) 2 (2 * n) (1 : ℂ)), fun k ↦ by
    simp only [lp.coeFn_single, Pi.single_apply]
    split_ifs with h
    · subst h
      rw [eoWeight_even, Complex.ofReal_one, one_mul]
    · rw [mul_zero]⟩

private lemma norm_eoBasisGraph (n : ℕ) : ‖eoBasisGraph n‖ = 1 := by
  change ‖(lp.single (E := fun _ : ℕ ↦ ℂ) 2 (2 * n) (1 : ℂ),
    lp.single (E := fun _ : ℕ ↦ ℂ) 2 (2 * n) (1 : ℂ))‖ = 1
  rw [Prod.norm_mk, max_self, lp.norm_single (p := 2) (by norm_num), norm_one]

private noncomputable def eoBasisVec (n : ℕ) : eoDomain :=
  eoGraphToDomain (eoBasisGraph n)

private lemma norm_eoBasisVec (n : ℕ) : ‖(eoBasisVec n : L2SeqPA)‖ = 1 := by
  change ‖lp.single (E := fun _ : ℕ ↦ ℂ) 2 (2 * n) (1 : ℂ)‖ = 1
  rw [lp.norm_single (p := 2) (by norm_num), norm_one]

private theorem isGraphBounded_range_eoBasisVec :
    LDH.IsGraphBounded (Set.range eoBasisVec) := by
  have _ : CompleteSpace eoGraphSub := isClosed_eoGraphSub.completeSpace_coe
  refine ⟨⟨1, ?_⟩, fun X ↦ ?_⟩
  · rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    dsimp only
    rw [norm_eoBasisVec]
  · let U : eoGraphSub →ₗ[ℂ] L2SeqPA := X.toLinearMap.comp eoGraphToDomain
    have hclosed : IsClosed (U.graph : Set (eoGraphSub × L2SeqPA)) := by
      rw [show (U.graph : Set (eoGraphSub × L2SeqPA)) =
          ⋂ ζ : eoDomain, {q : eoGraphSub × L2SeqPA |
            ⟪(ζ : L2SeqPA), q.2⟫_ℂ = ⟪X.adj ζ, q.1.1.1⟫_ℂ} from by
        ext ⟨p, v⟩
        simp only [SetLike.mem_coe, LinearMap.mem_graph_iff, Set.mem_iInter, Set.mem_ofPred_eq]
        refine ⟨?_, fun h ↦ eq_of_inner_dense_local dense_eoDomain fun ζ ↦ ?_⟩
        · rintro rfl ζ
          have h1 := congrArg (starRingEnd ℂ) (X.inner_apply (eoGraphToDomain p) ζ)
          simp only [inner_conj_symm] at h1
          exact show ⟪(ζ : L2SeqPA), U p⟫_ℂ = ⟪X.adj ζ, p.1.1⟫_ℂ from h1
        · have h1 := congrArg (starRingEnd ℂ) (X.inner_apply (eoGraphToDomain p) ζ)
          simp only [inner_conj_symm] at h1
          exact (h ζ).trans h1.symm]
      exact isClosed_iInter fun _ ↦ isClosed_eq (continuous_const.inner continuous_snd)
        (continuous_const.inner (continuous_fst.comp (continuous_subtype_val.comp continuous_fst)))
    let Uclm : eoGraphSub →L[ℂ] L2SeqPA := ContinuousLinearMap.ofIsClosedGraph hclosed
    refine ⟨‖Uclm‖, ?_⟩
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    change ‖Uclm (eoBasisGraph n)‖ ≤ ‖Uclm‖
    refine (Uclm.le_opNorm _).trans_eq ?_
    rw [norm_eoBasisGraph, mul_one]

/-- Erratum witness for Example 6.3 (`main.tex:945`, `arXiv:2304.05725`): on general dense domains
`D ≤ H`, `B(H) ⊄ ℒ†(D, H)_u` and hence `A^ℳ_b` cannot be identified with `B(H)`. Explicitly, on
`H = ℓ²(ℕ)` with dense domain `D = {ξ ∈ ℓ²(ℕ) : ((w_k ξ_k))_k ∈ ℓ²(ℕ)}` where `w_{2n} = 1` and
`w_{2n+1} = n + 1`, the bounded involution `swapCLM` swapping `2n ↔ 2n + 1` satisfies
`ofCLM D swapCLM ∈ ℒ†(D, H)_b \ ℒ†(D, H)_u`. -/
theorem erratum_ex_6_3_clm_not_in_LDHu :
    ∃ (D : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2))
      (_ : Dense (D : Set (lp (fun _ : ℕ ↦ ℂ) 2)))
      (T : (lp (fun _ : ℕ ↦ ℂ) 2) →L[ℂ] (lp (fun _ : ℕ ↦ ℂ) 2)),
      LDH.IsBoundedOnDomain (LDH.ofCLM D T) ∧
      LDH.IsBoundedOnDomain (star (LDH.ofCLM D T)) ∧
      LDH.ofCLM D T ∉ LDH.LDHu D := by
  refine ⟨eoDomain, dense_eoDomain, swapCLM, LDH.ofCLM_isBoundedOnDomain eoDomain swapCLM,
    LDH.isBoundedOnDomain_star_of_isBoundedOnDomain dense_eoDomain
      (LDH.ofCLM_isBoundedOnDomain eoDomain swapCLM), fun hmem ↦ ?_⟩
  let _ : CompleteSpace eoGraphSub := isClosed_eoGraphSub.completeSpace_coe
  let _ := LDH.unifStrongStarOpTopology eoDomain
  have hW := LDH.withSeminorms_unifStrongStarOpTopology eoDomain
  let B₀ : {B : Set eoDomain // LDH.IsGraphBounded B} :=
    ⟨Set.range eoBasisVec, isGraphBounded_range_eoBasisVec⟩
  have hball : {Z : LDH eoDomain |
      LDH.unifStrongStarOpSeminorm B₀.1 (Z - LDH.ofCLM eoDomain swapCLM) < 1 / 2} ∈
      𝓝 (LDH.ofCLM eoDomain swapCLM) :=
    (hW.hasBasis_ball (x := LDH.ofCLM eoDomain swapCLM)).mem_iff.mpr
      ⟨({B₀}, 1 / 2), by norm_num, fun Z hZ ↦ by simpa using hZ⟩
  rcases mem_closure_iff_nhds.mp (LDH.mem_LDHu_iff.mp hmem) _ hball with ⟨Y, hYball, hY_LDb⟩
  have hY_LD : Y ∈ LDH.LD eoDomain := (LDH.mem_LDb_iff.mp hY_LDb).1
  let yOut (ξ : eoDomain) : L2SeqPA :=
    ⟨fun k : ℕ ↦ (eoWeight k : ℂ) * (Y ξ) k, (LDH.mem_LD_iff.mp hY_LD).1 ξ⟩
  let V : eoGraphSub →ₗ[ℂ] eoGraphSub :=
    { toFun := fun p ↦ ⟨(Y (eoGraphToDomain p), yOut (eoGraphToDomain p)), fun _ ↦ rfl⟩
      map_add' := fun p q ↦ Subtype.ext (Prod.ext
        (by
          change Y (eoGraphToDomain (p + q)) = Y (eoGraphToDomain p) + Y (eoGraphToDomain q)
          rw [map_add, Y.toLinearMap.map_add])
        (by
          ext k
          change (eoWeight k : ℂ) * (Y (eoGraphToDomain (p + q))) k =
            (eoWeight k : ℂ) * (Y (eoGraphToDomain p)) k +
            (eoWeight k : ℂ) * (Y (eoGraphToDomain q)) k
          rw [map_add, Y.toLinearMap.map_add, lp.coeFn_add, Pi.add_apply, mul_add]))
      map_smul' := fun c p ↦ Subtype.ext (Prod.ext
        (by
          change Y (eoGraphToDomain (c • p)) = (RingHom.id ℂ c) • Y (eoGraphToDomain p)
          rw [RingHom.id_apply, map_smul, Y.toLinearMap.map_smul])
        (by
          ext k
          change (eoWeight k : ℂ) * (Y (eoGraphToDomain (c • p))) k =
            ((RingHom.id ℂ c) • yOut (eoGraphToDomain p)) k
          rw [RingHom.id_apply, map_smul, Y.toLinearMap.map_smul, lp.coeFn_smul, Pi.smul_apply,
            smul_eq_mul]
          change (eoWeight k : ℂ) * (c * (Y (eoGraphToDomain p)) k) =
            c * ((eoWeight k : ℂ) * (Y (eoGraphToDomain p)) k)
          ring)) }
  have hclosedV : IsClosed (V.graph : Set (eoGraphSub × eoGraphSub)) := by
    rw [show (V.graph : Set (eoGraphSub × eoGraphSub)) =
        ⋂ ζ : eoDomain, {r : eoGraphSub × eoGraphSub |
          ⟪(ζ : L2SeqPA), r.2.1.1⟫_ℂ = ⟪Y.adj ζ, r.1.1.1⟫_ℂ} from by
      ext ⟨p, q⟩
      simp only [SetLike.mem_coe, LinearMap.mem_graph_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      refine ⟨?_, fun h ↦ ?_⟩
      · rintro rfl ζ
        have h1 := congrArg (starRingEnd ℂ) (Y.inner_apply (eoGraphToDomain p) ζ)
        simp only [inner_conj_symm] at h1
        exact show ⟪(ζ : L2SeqPA), Y (eoGraphToDomain p)⟫_ℂ = ⟪Y.adj ζ, p.1.1⟫_ℂ from h1
      · have hfst : q.1.1 = Y (eoGraphToDomain p) :=
          eq_of_inner_dense_local dense_eoDomain fun ζ ↦ by
            have h1 := congrArg (starRingEnd ℂ) (Y.inner_apply (eoGraphToDomain p) ζ)
            simp only [inner_conj_symm] at h1
            exact (h ζ).trans h1.symm
        apply Subtype.ext
        apply Prod.ext hfst
        ext k
        change q.1.2 k = (eoWeight k : ℂ) * (Y (eoGraphToDomain p)) k
        rw [q.2 k, hfst]]
    exact isClosed_iInter fun _ ↦ isClosed_eq
      (continuous_const.inner (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))
      (continuous_const.inner (continuous_fst.comp (continuous_subtype_val.comp continuous_fst)))
  let Vclm : eoGraphSub →L[ℂ] eoGraphSub := ContinuousLinearMap.ofIsClosedGraph hclosedV
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * ‖Vclm‖)
  have hV_norm : ‖(Vclm (eoBasisGraph n)).1.2‖ ≤ ‖Vclm‖ := by
    have h1 : ‖(Vclm (eoBasisGraph n)).1.2‖ ≤ ‖(Vclm (eoBasisGraph n)).1‖ :=
      le_max_right _ _
    have h2 : ‖Vclm (eoBasisGraph n)‖ ≤ ‖Vclm‖ := by
      refine (Vclm.le_opNorm _).trans_eq ?_
      rw [norm_eoBasisGraph, mul_one]
    exact h1.trans h2
  have hcoord_bnd : (n + 1 : ℝ) * ‖(Y (eoBasisVec n)) (2 * n + 1)‖ ≤ ‖Vclm‖ := by
    have hpt := (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (Vclm (eoBasisGraph n)).1.2 (2 * n + 1)).trans hV_norm
    have hval : (Vclm (eoBasisGraph n)).1.2 (2 * n + 1) =
        ((n + 1 : ℝ) : ℂ) * (Y (eoBasisVec n)) (2 * n + 1) := by
      change (eoWeight (2 * n + 1) : ℂ) * (Y (eoBasisVec n)) (2 * n + 1) = _
      rw [eoWeight_odd]
    rw [hval, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hpt
    exact hpt
  have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hYn : ‖(Y (eoBasisVec n)) (2 * n + 1)‖ < 1 / 2 := by
    have hmul : (n + 1 : ℝ) * ‖(Y (eoBasisVec n)) (2 * n + 1)‖ < (n + 1 : ℝ) * (1 / 2) := by
      linarith
    exact lt_of_mul_lt_mul_left hmul hn_pos.le
  have hdiff_coord :
      ‖((Y - LDH.ofCLM eoDomain swapCLM) (eoBasisVec n)) (2 * n + 1)‖ =
        ‖(Y (eoBasisVec n)) (2 * n + 1) - 1‖ := by
    rw [LDH.sub_apply, lp.coeFn_sub, Pi.sub_apply, LDH.ofCLM_apply]
    change ‖(Y (eoBasisVec n)) (2 * n + 1) -
      (swapCLM (lp.single (E := fun _ : ℕ ↦ ℂ) 2 (2 * n) (1 : ℂ))) (2 * n + 1)‖ = _
    rw [swapCLM_single_even]
  have hdiff_gt : 1 / 2 < ‖(Y - LDH.ofCLM eoDomain swapCLM) (eoBasisVec n)‖ := by
    have htri : (1 : ℝ) ≤ ‖(Y (eoBasisVec n)) (2 * n + 1)‖ +
        ‖(Y (eoBasisVec n)) (2 * n + 1) - 1‖ := by
      simpa using norm_sub_le ((Y (eoBasisVec n)) (2 * n + 1)) ((Y (eoBasisVec n)) (2 * n + 1) - 1)
    have hpt : ‖((Y - LDH.ofCLM eoDomain swapCLM) (eoBasisVec n)) (2 * n + 1)‖ ≤
        ‖(Y - LDH.ofCLM eoDomain swapCLM) (eoBasisVec n)‖ :=
      lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) _ _
    linarith
  have hle_seminorm : ‖(Y - LDH.ofCLM eoDomain swapCLM) (eoBasisVec n)‖ ≤
      LDH.unifStrongStarOpSeminorm B₀.1 (Y - LDH.ofCLM eoDomain swapCLM) :=
    (by
      rw [LDH.unifStrongOpSeminorm_def]
      exact le_csSup (B₀.2.2 (Y - LDH.ofCLM eoDomain swapCLM))
        ⟨eoBasisVec n, Set.mem_range_self n, rfl⟩ :
      ‖(Y - LDH.ofCLM eoDomain swapCLM) (eoBasisVec n)‖ ≤
        LDH.unifStrongOpSeminorm B₀.1 (Y - LDH.ofCLM eoDomain swapCLM)).trans
      (LDH.unifStrongOpSeminorm_le_unifStrongStar B₀.1 (Y - LDH.ofCLM eoDomain swapCLM))
  exact absurd (lt_of_lt_of_le hdiff_gt hle_seminorm) (not_lt_of_ge hYball.le)

end ErratumEx63LDbNotDense

end Papers.arxiv_2304_05725
