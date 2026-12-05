module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Berger, Tom Drescher, Tim Netzer,
   "Classifying linear matrix inequalities via abstract operator systems", arXiv:2301.11054v1,
   https://arxiv.org/abs/2301.11054, DOI: https://doi.org/10.1016/j.laa.2023.10.027. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorSystem.Basic
public import PaperLib.Analysis.OperatorSystem.Defs
public import PaperLib.Optimization.Conic.ProperCone
public import Papers.arxiv_2301_11054.CircularConeGeometry

import PaperLib.Analysis.OperatorSystem.FreeDuality
import PaperLib.Analysis.OperatorSystem.PolyhedralSystem
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Block
import Papers.arxiv_2301_11054.CircularConeDeriv

/-!
# Hierarchy of Free Spectrahedra over the Circular Cone

This module formalizes interior approximation, the explicit non-spectrahedral level-2 point,
absence of finite maximal families of free spectrahedra, and an infinite weaker sequence of LMIs
for the circular cone $D \subseteq \mathbb{R}^3$ (`arXiv:2301.11054v1`).

All theorems are proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2301.11054».interior_largestOver_circularCone_subset_iUnion_freeSpectrahedron`
- `Papers.«arxiv-2301.11054».smallestOver_circularCone_eq_iInter_freeNumericalRange`
- `Papers.«arxiv-2301.11054».nonSpecCircularPoint`
- `Papers.«arxiv-2301.11054».nonSpecCircularPoint_mem_largestOver`
- `Papers.«arxiv-2301.11054».nonSpecCircularPoint_not_mem_freeSpectrahedron`
- `Papers.«arxiv-2301.11054».not_exists_finite_maximal_freeSpectrahedra_circularCone`
- `Papers.«arxiv-2301.11054».exists_weaker_lmi_sequence_circularCone`

## Source correspondence

- `OSaNRfinal.tex:283-288` (Theorem 3.8): interior coverage of $\mathcal{C}(D)^{\mathrm{lrg}}$
  by free spectrahedra and dual intersection of $\mathcal{C}(D)^{\mathrm{sml}}$ by free numerical
  ranges (`(i)`), explicit non-spectrahedral level-2 point (`(ii)`), and nonexistence of a finite
  maximal family (`(iii)`).
- `OSaNRfinal.tex:301-302` (Corollary 3.9, Section 3.1 `OSaNRfinal.tex:166`): infinite weaker-LMI
  sequence for $D$ (see `CircularConeAntichain.lean` for the pairwise-incomparable strengthening).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_11054

open scoped ComplexConjugate ComplexOrder InnerProductSpace Kronecker Matrix MatrixOrder
  OperatorSystemOrder Topology

open OperatorSystemOrder

/-! ### Private Matrix and Continuity Helpers -/

private lemma isHermitian_kronecker_h {m n : Type*} {A : Matrix m m ℂ} {B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : (A ⊗ₖ B).IsHermitian := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul]
  rw [mul_comm]
  have ha : star (A i₂ i₁) = A i₁ i₂ := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA i₁) i₂
  have hb : star (B j₂ j₁) = B j₁ j₂ := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hB j₁) j₂
  rw [ha, hb]

private lemma isHermitian_sum_kronecker_h {ι m n : Type*} [Fintype ι]
    {A : ι → Matrix m m ℂ} (hA : ∀ i, (A i).IsHermitian)
    {B : ι → Matrix n n ℂ} (hB : ∀ i, (B i).IsHermitian) :
    (∑ i, A i ⊗ₖ B i).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (isHermitian_kronecker_h (hA i) (hB i)).eq

private lemma continuous_re_quad (s : ℕ) (H : Matrix (Fin s) (Fin s) ℂ) :
    Continuous fun v : EuclideanSpace ℂ (Fin s) ↦ (star v.ofLp ⬝ᵥ (H *ᵥ v.ofLp)).re := by
  have hdot : Continuous fun v : EuclideanSpace ℂ (Fin s) ↦ star v.ofLp ⬝ᵥ (H *ᵥ v.ofLp) := by
    simp only [dotProduct, Matrix.mulVec]
    have hc (i : Fin s) : Continuous fun v : EuclideanSpace ℂ (Fin s) ↦ v.ofLp i :=
      PiLp.continuous_apply 2 _ i
    fun_prop
  exact Complex.continuous_re.comp hdot

/-! ### Interior Coverage by Free Spectrahedra and Dual Intersection -/

/-- For every matrix level `s`, the union of all free spectrahedra over `circularCone` covers the
interior of `(largestOver circularCone _).cone s`. -/
theorem interior_largestOver_circularCone_subset_iUnion_freeSpectrahedron (s : ℕ) :
    interior ((largestOver circularCone isRegular_circularCone).cone s :
        Set (selfAdjoint (Matrix (Fin s) (Fin s) (EuclideanSpace ℂ (Fin 3))))) ⊆
      ⋃ S ∈ {S : OperatorSystemOrder (EuclideanSpace ℂ (Fin 3)) |
          S.IsFreeSpectrahedron ∧
          S.levelOneCone.comap (euclideanSelfAdjointEquiv 3).symm.toContinuousLinearMap =
            circularCone},
        (S.cone s : Set _) := by
  intro A hA
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · let S₀ := freeSpectrahedron circularPauliTuple isHermitian_circularPauliTuple
      isRegular_spectrahedralCone_circularPauliTuple
    refine Set.mem_iUnion₂.mpr ⟨S₀, ⟨isFreeSpectrahedron_freeSpectrahedron _ _ _, ?_⟩, ?_⟩
    · rw [levelOne_freeSpectrahedron, spectrahedralCone_circularPauliTuple]
    · rw [Subsingleton.elim A 0]; exact (S₀.cone 0).zero_mem
  · let A₀ : Matrix (Fin s) (Fin s) ℂ := (coordHermMatrixEquiv 3 s A 0 : Matrix (Fin s) (Fin s) ℂ)
    let A₁ : Matrix (Fin s) (Fin s) ℂ := (coordHermMatrixEquiv 3 s A 1 : Matrix (Fin s) (Fin s) ℂ)
    let A₂ : Matrix (Fin s) (Fin s) ℂ := (coordHermMatrixEquiv 3 s A 2 : Matrix (Fin s) (Fin s) ℂ)
    let E₀ : selfAdjoint (Matrix (Fin s) (Fin s) (EuclideanSpace ℂ (Fin 3))) :=
      (coordHermMatrixEquiv 3 s).symm fun i ↦
        if i = 0 then ⟨1, by rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose]; simp⟩
        else 0
    have hE₀_coord (i : Fin 3) :
        (coordHermMatrixEquiv 3 s E₀ i : Matrix (Fin s) (Fin s) ℂ) = if i = 0 then 1 else 0 := by
      simp only [E₀, ContinuousLinearEquiv.apply_symm_apply]
      split_ifs <;> rfl
    have hcont_ray : Continuous (fun η : ℝ ↦ A - η • E₀) :=
      continuous_const.sub (continuous_id.smul continuous_const)
    have h0_mem : (0 : ℝ) ∈ (fun η : ℝ ↦ A - η • E₀) ⁻¹'
        interior ((largestOver circularCone isRegular_circularCone).cone s : Set _) := by
      simpa using hA
    have hopen_ray : IsOpen ((fun η : ℝ ↦ A - η • E₀) ⁻¹'
        interior ((largestOver circularCone isRegular_circularCone).cone s : Set _)) :=
      isOpen_interior.preimage hcont_ray
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen_ray 0 h0_mem
    let η : ℝ := δ / 2
    have hη_pos : 0 < η := half_pos hδ_pos
    have hmem_sub : A - η • E₀ ∈ (largestOver circularCone isRegular_circularCone).cone s := by
      have hmem_int : A - η • E₀ ∈ interior
          ((largestOver circularCone isRegular_circularCone).cone s : Set _) :=
        hball (by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hη_pos]
          dsimp only [η]; linarith)
      exact interior_subset hmem_int
    rw [mem_largestOver_cone_iff] at hmem_sub
    have hquad_sub (v : Fin s → ℂ) :
        η * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (A₀ *ᵥ v)).re ∧
        (star v ⬝ᵥ (A₁ *ᵥ v)).re ^ 2 + (star v ⬝ᵥ (A₂ *ᵥ v)).re ^ 2 ≤
          ((star v ⬝ᵥ (A₀ *ᵥ v)).re - η * (star v ⬝ᵥ v).re) ^ 2 := by
      have hv := mem_circularCone_iff.mp (hmem_sub v)
      have hc0 : (coordHermMatrixEquiv 3 s (A - η • E₀) 0 : Matrix (Fin s) (Fin s) ℂ) =
          A₀ - (η : ℂ) • 1 := by
        simp [map_sub, map_smul, hE₀_coord, A₀]
      have hc1 : (coordHermMatrixEquiv 3 s (A - η • E₀) 1 : Matrix (Fin s) (Fin s) ℂ) = A₁ := by
        simp [map_sub, map_smul, hE₀_coord, A₁]
      have hc2 : (coordHermMatrixEquiv 3 s (A - η • E₀) 2 : Matrix (Fin s) (Fin s) ℂ) = A₂ := by
        simp [map_sub, map_smul, hE₀_coord, A₂]
      have h0 : (star v ⬝ᵥ ((A₀ - (η : ℂ) • 1) *ᵥ v)).re =
          (star v ⬝ᵥ (A₀ *ᵥ v)).re - η * (star v ⬝ᵥ v).re := by
        simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
          dotProduct_smul, smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
      simp only [hc0, hc1, hc2, h0] at hv
      exact ⟨by linarith [hv.1], hv.2⟩
    let sph : Set (EuclideanSpace ℂ (Fin s)) := Metric.sphere 0 1
    have hsph_ne : sph.Nonempty :=
      ⟨EuclideanSpace.single ⟨0, hs_pos⟩ 1, by simp [sph, PiLp.norm_single]⟩
    let q0 : EuclideanSpace ℂ (Fin s) → ℝ := fun v ↦ (star v.ofLp ⬝ᵥ (A₀ *ᵥ v.ofLp)).re
    obtain ⟨v_max, _, hv_max⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℂ (Fin s)) 1).exists_isMaxOn hsph_ne
        (continuous_re_quad s A₀).continuousOn
    let M : ℝ := max (q0 v_max) η
    have hM_pos : 0 < M := lt_of_lt_of_le hη_pos (le_max_right _ _)
    have hε_pos : 0 < η / M := div_pos hη_pos hM_pos
    obtain ⟨r, hr3, hodd, hscale⟩ := exists_odd_regPolyScale_le hε_pos
    have hA_Pr : A ∈ (largestOver (regPolyCone r) (isRegular_regPolyCone hr3)).cone s := by
      rw [mem_largestOver_cone_iff]
      intro v
      refine mem_regPolyCone_of_scale_mul_sqrt_le hr3 ?_
      change regPolyScale r * Real.sqrt
          ((star v ⬝ᵥ (A₁ *ᵥ v)).re ^ 2 + (star v ⬝ᵥ (A₂ *ᵥ v)).re ^ 2) ≤
        (star v ⬝ᵥ (A₀ *ᵥ v)).re
      by_cases hv0 : v = 0
      · subst hv0; simp
      · let ve : EuclideanSpace ℂ (Fin s) := WithLp.toLp 2 v
        have hve_pos : 0 < ‖ve‖ := norm_pos_iff.mpr fun h0 ↦ hv0 (congrArg WithLp.ofLp h0)
        let w : EuclideanSpace ℂ (Fin s) := (‖ve‖⁻¹ : ℝ) • ve
        have hw_sph : w ∈ sph := by simp [sph, w, norm_smul, inv_mul_cancel₀ hve_pos.ne']
        have hvv_eq : (star v ⬝ᵥ v).re = ‖ve‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
          simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum, ve]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
        have hA0_le : (star v ⬝ᵥ (A₀ *ᵥ v)).re ≤ M * (star v ⬝ᵥ v).re := by
          have hv_eq : v = ((‖ve‖ : ℝ) : ℂ) • w.ofLp := by
            ext i; simp only [w, ve, Pi.smul_apply, Complex.real_smul, WithLp.ofLp_smul,
              smul_eq_mul, ← mul_assoc]
            rw [show ((‖ve‖ : ℝ) : ℂ) * ((‖ve‖⁻¹ : ℝ) : ℂ) = 1 from
              by exact_mod_cast mul_inv_cancel₀ hve_pos.ne', one_mul]
          have hscale0 : (star v ⬝ᵥ (A₀ *ᵥ v)).re = ‖ve‖ ^ 2 * q0 w := by
            conv_lhs => rw [hv_eq]
            rw [Matrix.mulVec_smul, dotProduct_smul, star_smul, smul_dotProduct, smul_eq_mul,
              smul_eq_mul, RCLike.star_def, Complex.conj_ofReal, ← mul_assoc,
              show ((‖ve‖ : ℝ) : ℂ) * ((‖ve‖ : ℝ) : ℂ) = ((‖ve‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
              Complex.re_ofReal_mul]
          rw [hscale0, hvv_eq]
          have hqw : q0 w ≤ M := le_trans (hv_max hw_sph) (le_max_left _ _)
          nlinarith [sq_nonneg ‖ve‖]
        obtain ⟨h1, h2⟩ := hquad_sub v
        have hsqrt_le : Real.sqrt
            ((star v ⬝ᵥ (A₁ *ᵥ v)).re ^ 2 + (star v ⬝ᵥ (A₂ *ᵥ v)).re ^ 2) ≤
            (star v ⬝ᵥ (A₀ *ᵥ v)).re - η * (star v ⬝ᵥ v).re :=
          Real.sqrt_le_iff.mpr ⟨by linarith, h2⟩
        have hvv_nonneg : 0 ≤ (star v ⬝ᵥ v).re := by rw [hvv_eq]; positivity
        have h1_mul : regPolyScale r *
            ((star v ⬝ᵥ (A₀ *ᵥ v)).re - η * (star v ⬝ᵥ v).re) ≤ (star v ⬝ᵥ (A₀ *ᵥ v)).re := by
          have hkey : (1 + η / M) * ((star v ⬝ᵥ (A₀ *ᵥ v)).re - η * (star v ⬝ᵥ v).re) ≤
              (star v ⬝ᵥ (A₀ *ᵥ v)).re := by
            have hdiff : (star v ⬝ᵥ (A₀ *ᵥ v)).re -
                (1 + η / M) * ((star v ⬝ᵥ (A₀ *ᵥ v)).re - η * (star v ⬝ᵥ v).re) =
                (η / M) * (M * (star v ⬝ᵥ v).re - (star v ⬝ᵥ (A₀ *ᵥ v)).re) +
                  (η ^ 2 / M) * (star v ⬝ᵥ v).re := by
              field_simp [hM_pos.ne']; ring
            have hnn1 : 0 ≤ (η / M) * (M * (star v ⬝ᵥ v).re - (star v ⬝ᵥ (A₀ *ᵥ v)).re) :=
              mul_nonneg hε_pos.le (by linarith)
            have hnn2 : 0 ≤ (η ^ 2 / M) * (star v ⬝ᵥ v).re := by positivity
            linarith
          have hmul2 := mul_le_mul_of_nonneg_right hscale (by linarith :
            0 ≤ (star v ⬝ᵥ (A₀ *ᵥ v)).re - η * (star v ⬝ᵥ v).re)
          exact le_trans hmul2 hkey
        exact le_trans (mul_le_mul_of_nonneg_left hsqrt_le (regPolyScale_pos hr3).le) h1_mul
    let Sr := freeSpectrahedron (sanyalLmi r (by omega)) (isHermitian_sanyalLmi (by omega))
      ((spectrahedralCone_sanyalLmi hr3 hodd).symm ▸ isRegular_circularCone)
    refine Set.mem_iUnion₂.mpr ⟨Sr, ⟨isFreeSpectrahedron_freeSpectrahedron _ _ _, ?_⟩, ?_⟩
    · rw [levelOne_freeSpectrahedron, spectrahedralCone_sanyalLmi hr3 hodd]
    · exact largestOver_regPolyCone_le_freeSpectrahedron_sanyalLmi hr3 hodd s hA_Pr

/-- `smallestOver circularCone` is the levelwise intersection of all free numerical ranges over
`circularCone`. -/
theorem smallestOver_circularCone_eq_iInter_freeNumericalRange (s : ℕ) :
    ((smallestOver circularCone isRegular_circularCone).cone s :
        Set (selfAdjoint (Matrix (Fin s) (Fin s) (EuclideanSpace ℂ (Fin 3))))) =
      ⋂ W ∈ {W : OperatorSystemOrder (EuclideanSpace ℂ (Fin 3)) |
          W.IsFreeNumericalRange ∧
          W.levelOneCone.comap (euclideanSelfAdjointEquiv 3).symm.toContinuousLinearMap =
            circularCone},
        (W.cone s : Set _) := by
  ext B
  simp only [SetLike.mem_coe, Set.mem_iInter]
  constructor
  · intro hB W ⟨_, hW_lv⟩
    exact ((smallestOver_le_iff circularCone isRegular_circularCone W).mpr (le_of_eq hW_lv.symm)) s
      hB
  · intro hB
    have hdual_eq : (largestOver circularCone isRegular_circularCone).freeDual =
        smallestOver circularCone isRegular_circularCone := by
      rw [freeDual_largestOver]
      ext t X
      simp only [mem_smallestOver_cone_iff, mem_smallestOverSet_iff, innerDual_circularCone]
    rw [← hdual_eq, mem_freeDual_cone_iff, mem_freeDualSet_iff]
    intro t A hA
    let Lt := (largestOver circularCone isRegular_circularCone).cone t
    have hcl : closure (interior (Lt :
        Set (selfAdjoint (Matrix (Fin t) (Fin t) (EuclideanSpace ℂ (Fin 3)))))) =
        (Lt : Set _) :=
      (Lt.convex.closure_interior_eq_closure_of_nonempty_interior
        ((largestOver circularCone isRegular_circularCone).isSolid t)).trans
        Lt.isClosed.closure_eq
    have hpsd_int : ∀ X ∈ interior ((largestOver circularCone isRegular_circularCone).cone t :
        Set _),
        (∑ i : Fin 3, (coordHermMatrixEquiv 3 t X i : Matrix (Fin t) (Fin t) ℂ) ⊗ₖ
          (coordHermMatrixEquiv 3 s B i : Matrix (Fin s) (Fin s) ℂ)).PosSemidef := by
      intro X hX
      have hmem := interior_largestOver_circularCone_subset_iUnion_freeSpectrahedron t hX
      rcases Set.mem_iUnion₂.mp hmem with ⟨S, ⟨hS_fs, hS_lv⟩, hXS⟩
      obtain ⟨r, M, hM, hReg, _, _, _, rfl⟩ :=
        exists_eq_freeSpectrahedron_of_isFreeSpectrahedron hS_fs
      have hS_dual_nr : (freeSpectrahedron M hM hReg).freeDual.IsFreeNumericalRange := by
        rw [freeDual_freeSpectrahedron]
        exact isFreeNumericalRange_freeNumericalRange M hM hReg
      have hS_dual_lv : (freeSpectrahedron M hM hReg).freeDual.levelOneCone.comap
          (euclideanSelfAdjointEquiv 3).symm.toContinuousLinearMap = circularCone := by
        rw [levelOne_freeDual, hS_lv, innerDual_circularCone]
      have hB_dual := hB (freeSpectrahedron M hM hReg).freeDual ⟨hS_dual_nr, hS_dual_lv⟩
      rw [mem_freeDual_cone_iff, mem_freeDualSet_iff] at hB_dual
      exact hB_dual t X hXS
    let f : selfAdjoint (Matrix (Fin t) (Fin t) (EuclideanSpace ℂ (Fin 3))) →
        Matrix (Fin t × Fin s) (Fin t × Fin s) ℂ := fun X ↦
      ∑ i : Fin 3, (coordHermMatrixEquiv 3 t X i : Matrix (Fin t) (Fin t) ℂ) ⊗ₖ
        (coordHermMatrixEquiv 3 s B i : Matrix (Fin s) (Fin s) ℂ)
    have hf_cont : Continuous f := by
      refine continuous_finsetSum Finset.univ fun i _ ↦ continuous_matrix fun p q ↦ ?_
      change Continuous fun X : selfAdjoint (Matrix (Fin t) (Fin t) (EuclideanSpace ℂ (Fin 3))) ↦
        ((coordHermMatrixEquiv 3 t X i : Matrix (Fin t) (Fin t) ℂ) p.1 q.1) *
          (coordHermMatrixEquiv 3 s B i : Matrix (Fin s) (Fin s) ℂ) p.2 q.2
      have hcoord_eq (X : selfAdjoint (Matrix (Fin t) (Fin t) (EuclideanSpace ℂ (Fin 3)))) :
          (coordHermMatrixEquiv 3 t X i : Matrix (Fin t) (Fin t) ℂ) p.1 q.1 =
            (X.1 p.1 q.1).ofLp i := rfl
      simp_rw [hcoord_eq]
      have hc : Continuous fun X : selfAdjoint (Matrix (Fin t) (Fin t) (EuclideanSpace ℂ (Fin 3))) ↦
          (X.1 p.1 q.1).ofLp i :=
        (PiLp.continuous_apply 2 _ i).comp
          ((continuous_apply q.1).comp ((continuous_apply p.1).comp continuous_subtype_val))
      exact hc.mul continuous_const
    have hf_herm (X) : (f X).IsHermitian := isHermitian_sum_kronecker_h
      (fun i ↦ Matrix.isHermitian_iff_isSelfAdjoint.mpr (coordHermMatrixEquiv 3 t X i).prop)
      (fun i ↦ Matrix.isHermitian_iff_isSelfAdjoint.mpr (coordHermMatrixEquiv 3 s B i).prop)
    rw [isHermitian_posSemidef_iff_re_nonneg (hf_herm A)]
    intro v
    have hclosed : IsClosed {X : selfAdjoint (Matrix (Fin t) (Fin t) (EuclideanSpace ℂ (Fin 3))) |
        0 ≤ (star v ⬝ᵥ (f X *ᵥ v)).re} := by
      have hq : Continuous fun X ↦ (star v ⬝ᵥ (f X *ᵥ v)).re := by
        refine Complex.continuous_re.comp ?_
        simp only [dotProduct, Matrix.mulVec]
        refine continuous_finsetSum Finset.univ fun p _ ↦ continuous_const.mul <|
          continuous_finsetSum Finset.univ fun q _ ↦ ?_
        exact (((continuous_apply q).comp ((continuous_apply p).comp hf_cont)).mul continuous_const)
      exact isClosed_le continuous_const hq
    have hsub : closure (interior ((largestOver circularCone isRegular_circularCone).cone t :
        Set _)) ⊆ {X | 0 ≤ (star v ⬝ᵥ (f X *ᵥ v)).re} :=
      closure_minimal (fun X hX ↦ (hpsd_int X hX).re_dotProduct_nonneg v) hclosed
    have hA_cl : A ∈ closure (interior ((largestOver circularCone isRegular_circularCone).cone t :
        Set _)) := by
      rw [hcl]; exact hA
    exact hsub hA_cl

/-! ### Explicit Non-Spectrahedral Point in $\mathcal{C}(D)_2^{\mathrm{lrg}}$ -/

/-- The explicit level-2 Hermitian matrix triple
$(I_2, \mathrm{diag}(0, 1), \begin{pmatrix} 0 & 1/\sqrt{2} \\ 1/\sqrt{2} & 0 \end{pmatrix})$. -/
def nonSpecCircularPoint : selfAdjoint (Matrix (Fin 2) (Fin 2) (EuclideanSpace ℂ (Fin 3))) :=
  (coordHermMatrixEquiv 3 2).symm fun i ↦
    if i = 0 then ⟨1, by rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose]; simp⟩
    else if i = 1 then
      ⟨Matrix.of fun p q ↦ if p = 1 ∧ q = 1 then 1 else 0, by
        rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose]
        ext p q; fin_cases p <;> fin_cases q <;> simp⟩
    else
      ⟨Matrix.of fun p q ↦ if p ≠ q then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0, by
        rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose]
        ext p q; fin_cases p <;> fin_cases q <;> simp⟩

/-- Coordinate `0` of `nonSpecCircularPoint` is the identity matrix $I_2$. -/
lemma nonSpecCircularPoint_coord_zero :
    (coordHermMatrixEquiv 3 2 nonSpecCircularPoint 0 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  simp [nonSpecCircularPoint]

/-- Coordinate `1` of `nonSpecCircularPoint` is $\mathrm{diag}(0, 1)$. -/
lemma nonSpecCircularPoint_coord_one :
    (coordHermMatrixEquiv 3 2 nonSpecCircularPoint 1 : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.of fun p q ↦ if p = 1 ∧ q = 1 then 1 else 0 := by
  simp [nonSpecCircularPoint]

/-- Coordinate `2` of `nonSpecCircularPoint` is the off-diagonal matrix with entry $1/\sqrt{2}$. -/
lemma nonSpecCircularPoint_coord_two :
    (coordHermMatrixEquiv 3 2 nonSpecCircularPoint 2 : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.of fun p q ↦ if p ≠ q then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0 := by
  simp [nonSpecCircularPoint]

/-- `nonSpecCircularPoint` belongs to `(largestOver circularCone _).cone 2`. -/
theorem nonSpecCircularPoint_mem_largestOver :
    nonSpecCircularPoint ∈
      (largestOver circularCone isRegular_circularCone).cone 2 := by
  rw [mem_largestOver_cone_iff]
  intro v
  rw [mem_circularCone_iff]
  change 0 ≤ (star v ⬝ᵥ ((coordHermMatrixEquiv 3 2 nonSpecCircularPoint 0 :
        Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v)).re ∧
    (star v ⬝ᵥ ((coordHermMatrixEquiv 3 2 nonSpecCircularPoint 1 :
        Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v)).re ^ 2 +
      (star v ⬝ᵥ ((coordHermMatrixEquiv 3 2 nonSpecCircularPoint 2 :
        Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v)).re ^ 2 ≤
    (star v ⬝ᵥ ((coordHermMatrixEquiv 3 2 nonSpecCircularPoint 0 :
        Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v)).re ^ 2
  rw [nonSpecCircularPoint_coord_zero, nonSpecCircularPoint_coord_one,
    nonSpecCircularPoint_coord_two]
  have h0 : (star v ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v)).re =
      Complex.normSq (v 0) + Complex.normSq (v 1) := by
    simp only [Matrix.one_mulVec, dotProduct, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def,
      Complex.add_re, Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have h1 : (star v ⬝ᵥ ((Matrix.of fun p q : Fin 2 ↦
      if p = 1 ∧ q = 1 then (1 : ℂ) else 0) *ᵥ v)).re = Complex.normSq (v 1) := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply, Pi.star_apply,
      RCLike.star_def, (by decide : ¬((0 : Fin 2) = 1)), false_and, ↓reduceIte, true_and,
      zero_mul, one_mul, add_zero, zero_add, mul_zero, Complex.normSq_apply, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]
    ring
  have h2 : (star v ⬝ᵥ ((Matrix.of fun p q : Fin 2 ↦
      if p ≠ q then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0) *ᵥ v)).re =
      2 * (Real.sqrt 2)⁻¹ * ((v 0).re * (v 1).re + (v 0).im * (v 1).im) := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Complex.mul_re]
    have hsq : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hsq]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  rw [h0, h1, h2]
  refine ⟨add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _), ?_⟩
  have hinv_sq : (2 * (Real.sqrt 2)⁻¹) ^ 2 = 2 := by
    rw [mul_pow, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hcs : ((v 0).re * (v 1).re + (v 0).im * (v 1).im) ^ 2 ≤
      Complex.normSq (v 0) * Complex.normSq (v 1) := by
    simp only [Complex.normSq_apply]
    nlinarith [sq_nonneg ((v 0).re * (v 1).im - (v 0).im * (v 1).re)]
  calc Complex.normSq (v 1) ^ 2 +
        (2 * (Real.sqrt 2)⁻¹ * ((v 0).re * (v 1).re + (v 0).im * (v 1).im)) ^ 2
      = Complex.normSq (v 1) ^ 2 +
        2 * ((v 0).re * (v 1).re + (v 0).im * (v 1).im) ^ 2 := by
        rw [mul_pow, hinv_sq]
    _ ≤ Complex.normSq (v 1) ^ 2 + 2 * (Complex.normSq (v 0) * Complex.normSq (v 1)) := by
        linarith
    _ ≤ (Complex.normSq (v 0) + Complex.normSq (v 1)) ^ 2 := by
        nlinarith [sq_nonneg (Complex.normSq (v 0))]

/-- `nonSpecCircularPoint` is not contained in `S.cone 2` for any free spectrahedron `S` over
`circularCone`. -/
theorem nonSpecCircularPoint_not_mem_freeSpectrahedron
    (S : OperatorSystemOrder (EuclideanSpace ℂ (Fin 3)))
    (hS_fs : S.IsFreeSpectrahedron)
    (hS_lv : S.levelOneCone.comap (euclideanSelfAdjointEquiv 3).symm.toContinuousLinearMap =
      circularCone) :
    nonSpecCircularPoint ∉ S.cone 2 := by
  intro hmem
  obtain ⟨r, M, hM, hReg, _, _, _, rfl⟩ := exists_eq_freeSpectrahedron_of_isFreeSpectrahedron hS_fs
  rw [levelOne_freeSpectrahedron] at hS_lv
  let e₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  have he₀_int : e₀ ∈ interior (ProperCone.spectrahedralCone M hM : Set _) := by
    rw [hS_lv, interior_circularCone]; simp [e₀]
  obtain ⟨n, N, _, _, hN_herm, hN_unital, _, _, hN_cone, hN_free, _⟩ :=
    Matrix.exists_unital_reduction_of_mem_interior_spectrahedralCone hM he₀_int
  have hN0_eq : N 0 = 1 := by
    simpa [e₀, Fin.sum_univ_three] using hN_unital
  have hN_spec : ProperCone.spectrahedralCone N hN_herm = circularCone := by
    apply SetLike.ext'
    rw [ProperCone.coe_spectrahedralCone, hN_cone, ← ProperCone.coe_spectrahedralCone M hM, hS_lv]
  have hmem' : nonSpecCircularPoint ∈ Matrix.freeSpectrahedralSet N 2 := by
    rw [hN_free 2]
    exact mem_freeSpectrahedron_cone_iff.mp hmem
  rw [Matrix.mem_freeSpectrahedralSet_iff, Fin.sum_univ_three, nonSpecCircularPoint_coord_zero,
    nonSpecCircularPoint_coord_one, nonSpecCircularPoint_coord_two, hN0_eq] at hmem'
  -- Diagonalize N 2 via its eigenvector unitary U
  let U : Matrix (Fin n) (Fin n) ℂ := (hN_herm 2).eigenvectorUnitary
  have hU_mem := (hN_herm 2).eigenvectorUnitary.prop
  have hUU : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU_mem
  have hU_mul : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU_mem
  let d : Fin n → ℝ := (hN_herm 2).eigenvalues
  let D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun k : Fin n ↦ (d k : ℂ))
  have hN2_diag : Uᴴ * N 2 * U = D := by
    have hspec := (hN_herm 2).spectral_theorem
    have h1 : N 2 = U * Matrix.diagonal (RCLike.ofReal ∘ d) * Uᴴ := by
      simpa [U, d, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hspec
    calc Uᴴ * N 2 * U
        = (Uᴴ * U) * Matrix.diagonal (RCLike.ofReal ∘ d) * (Uᴴ * U) := by
          rw [h1]; simp only [Matrix.mul_assoc]
      _ = D := by rw [hUU, Matrix.one_mul, Matrix.mul_one]; rfl
  let N1' : Matrix (Fin n) (Fin n) ℂ := Uᴴ * N 1 * U
  have hN1'_herm : N1'.IsHermitian := by
    change (Uᴴ * N 1 * U)ᴴ = Uᴴ * N 1 * U
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      (hN_herm 1).eq, Matrix.mul_assoc]
  have hD_herm : D.IsHermitian := Matrix.isHermitian_diagonal_iff.mpr fun _ ↦ Complex.conj_ofReal _
  -- Schur complement: I + N1' - (1/2) D^2 >= 0
  have hschur : (1 + N1' - ((1 / 2 : ℝ) : ℂ) • (D * D)).PosSemidef := by
    have hherm_s : (1 + N1' - ((1 / 2 : ℝ) : ℂ) • (D * D)).IsHermitian := by
      refine (Matrix.isHermitian_one.add hN1'_herm).sub ?_
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        Matrix.conjTranspose_mul, hD_herm.eq]
    rw [isHermitian_posSemidef_iff_re_nonneg hherm_s]
    intro v
    let c2 : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
    let K := (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) +
      (Matrix.of fun p q : Fin 2 ↦ if p = 1 ∧ q = 1 then (1 : ℂ) else 0) ⊗ₖ N 1 +
      (Matrix.of fun p q : Fin 2 ↦ if p ≠ q then c2 else 0) ⊗ₖ N 2
    let x0 : Fin n → ℂ := (-c2) • ((U * D) *ᵥ v)
    let x1 : Fin n → ℂ := U *ᵥ v
    let w : Fin 2 × Fin n → ℂ := fun p ↦ if p.1 = 0 then x0 p.2 else x1 p.2
    have hw_nonneg : 0 ≤ (star w ⬝ᵥ (K *ᵥ w)).re := hmem'.re_dotProduct_nonneg w
    have hK_quad : star w ⬝ᵥ (K *ᵥ w) =
        star x0 ⬝ᵥ x0 + star x1 ⬝ᵥ ((1 + N 1) *ᵥ x1) +
        c2 * (star x0 ⬝ᵥ (N 2 *ᵥ x1)) + c2 * (star x1 ⬝ᵥ (N 2 *ᵥ x0)) := by
      have h00 : ∑ j : Fin n, star (x0 j) * ∑ k : Fin n, K (0, j) (0, k) * x0 k =
          star x0 ⬝ᵥ x0 := by
        simp only [dotProduct, K, Matrix.add_apply, Matrix.kronecker_apply, Matrix.one_apply,
          Matrix.of_apply, Pi.star_apply, (by decide : ¬((0 : Fin 2) = 1)), false_and, ↓reduceIte,
          ne_eq, not_true_eq_false, zero_mul, one_mul, add_zero, ite_mul, Finset.sum_ite_eq,
          Finset.mem_univ]
      have h01 : ∑ j : Fin n, star (x0 j) * ∑ k : Fin n, K (0, j) (1, k) * x1 k =
          c2 * (star x0 ⬝ᵥ (N 2 *ᵥ x1)) := by
        simp only [dotProduct, Matrix.mulVec, K, Matrix.add_apply, Matrix.kronecker_apply,
          Matrix.one_apply, Matrix.of_apply, Pi.star_apply, (by decide : ¬((0 : Fin 2) = 1)),
          false_and, ↓reduceIte, ne_eq, not_false_eq_true, zero_mul, add_zero, zero_add,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      have h10 : ∑ j : Fin n, star (x1 j) * ∑ k : Fin n, K (1, j) (0, k) * x0 k =
          c2 * (star x1 ⬝ᵥ (N 2 *ᵥ x0)) := by
        simp only [dotProduct, Matrix.mulVec, K, Matrix.add_apply, Matrix.kronecker_apply,
          Matrix.one_apply, Matrix.of_apply, Pi.star_apply, (by decide : ¬((1 : Fin 2) = 0)),
          (by decide : ¬((0 : Fin 2) = 1)), true_and, ↓reduceIte, ne_eq, not_false_eq_true,
          zero_mul, zero_add, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      have h11 : ∑ j : Fin n, star (x1 j) * ∑ k : Fin n, K (1, j) (1, k) * x1 k =
          star x1 ⬝ᵥ ((1 + N 1) *ᵥ x1) := by
        simp only [dotProduct, Matrix.mulVec, K, Matrix.add_apply, Matrix.kronecker_apply,
          Matrix.one_apply, Matrix.of_apply, Pi.star_apply, ↓reduceIte, and_self, ne_eq,
          not_true_eq_false, zero_mul, one_mul, add_zero]
      have hexp : star w ⬝ᵥ (K *ᵥ w) =
          (∑ j : Fin n, star (x0 j) * ∑ k : Fin n, K (0, j) (0, k) * x0 k) +
          (∑ j : Fin n, star (x0 j) * ∑ k : Fin n, K (0, j) (1, k) * x1 k) +
          ((∑ j : Fin n, star (x1 j) * ∑ k : Fin n, K (1, j) (0, k) * x0 k) +
          (∑ j : Fin n, star (x1 j) * ∑ k : Fin n, K (1, j) (1, k) * x1 k)) := by
        simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
          Pi.star_apply, w, ↓reduceIte, (by decide : ¬((1 : Fin 2) = 0)), mul_add,
          Finset.sum_add_distrib]
        ring
      rw [hexp, h00, h01, h10, h11]; ring
    have h1_val : star x1 ⬝ᵥ ((1 + N 1) *ᵥ x1) = star v ⬝ᵥ ((1 + N1') *ᵥ v) := by
      dsimp only [x1, N1']
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hUU,
        Matrix.mul_assoc]
    have hD_vec : N 2 *ᵥ x1 = (U * D) *ᵥ v := by
      dsimp only [x1]
      rw [Matrix.mulVec_mulVec, show N 2 * U = U * D from by
        calc N 2 * U = (U * Uᴴ) * N 2 * U := by rw [hU_mul, Matrix.one_mul]
          _ = U * (Uᴴ * N 2 * U) := by simp only [Matrix.mul_assoc]
          _ = U * D := by rw [hN2_diag]]
    have hUD_norm : star ((U * D) *ᵥ v) ⬝ᵥ ((U * D) *ᵥ v) = star v ⬝ᵥ ((D * D) *ᵥ v) := by
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        Matrix.conjTranspose_mul, hD_herm.eq, Matrix.mul_assoc D, ← Matrix.mul_assoc Uᴴ, hUU,
        Matrix.one_mul]
    have hinv_sq : c2 * c2 = ((1 / 2 : ℝ) : ℂ) := by
      dsimp only [c2]
      have hsq : (Real.sqrt 2 : ℝ)⁻¹ * (Real.sqrt 2 : ℝ)⁻¹ = 1 / 2 := by
        rw [← mul_inv, Real.mul_self_sqrt (by positivity), one_div]
      rw [← Complex.ofReal_mul, hsq]
    have hc2_star : star c2 = c2 := by
      dsimp only [c2]; rw [RCLike.star_def, Complex.conj_ofReal]
    have hx0_dot : star x0 ⬝ᵥ x0 = ((1 / 2 : ℝ) : ℂ) * (star v ⬝ᵥ ((D * D) *ᵥ v)) := by
      dsimp only [x0]
      rw [star_smul, star_neg, hc2_star, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        hUD_norm]
      calc -c2 * (-c2 * (star v ⬝ᵥ ((D * D) *ᵥ v)))
          = (c2 * c2) * (star v ⬝ᵥ ((D * D) *ᵥ v)) := by ring
        _ = ((1 / 2 : ℝ) : ℂ) * (star v ⬝ᵥ ((D * D) *ᵥ v)) := by rw [hinv_sq]
    have hcross1 : c2 * (star x0 ⬝ᵥ (N 2 *ᵥ x1)) =
        -((1 / 2 : ℝ) : ℂ) * (star v ⬝ᵥ ((D * D) *ᵥ v)) := by
      dsimp only [x0]
      rw [hD_vec, star_smul, star_neg, hc2_star, smul_dotProduct, smul_eq_mul, hUD_norm]
      calc c2 * (-c2 * (star v ⬝ᵥ ((D * D) *ᵥ v)))
          = -(c2 * c2) * (star v ⬝ᵥ ((D * D) *ᵥ v)) := by ring
        _ = -((1 / 2 : ℝ) : ℂ) * (star v ⬝ᵥ ((D * D) *ᵥ v)) := by rw [hinv_sq]
    have hcross2 : c2 * (star x1 ⬝ᵥ (N 2 *ᵥ x0)) =
        -((1 / 2 : ℝ) : ℂ) * (star v ⬝ᵥ ((D * D) *ᵥ v)) := by
      have hsym : star x1 ⬝ᵥ (N 2 *ᵥ x0) = star (N 2 *ᵥ x1) ⬝ᵥ x0 := by
        symm
        rw [Matrix.star_mulVec, (hN_herm 2).eq, Matrix.dotProduct_mulVec]
      dsimp only [x0] at hsym ⊢
      rw [hsym, hD_vec, dotProduct_smul, smul_eq_mul, hUD_norm]
      calc c2 * (-c2 * (star v ⬝ᵥ ((D * D) *ᵥ v)))
          = -(c2 * c2) * (star v ⬝ᵥ ((D * D) *ᵥ v)) := by ring
        _ = -((1 / 2 : ℝ) : ℂ) * (star v ⬝ᵥ ((D * D) *ᵥ v)) := by rw [hinv_sq]
    have htot : star w ⬝ᵥ (K *ᵥ w) =
        star v ⬝ᵥ ((1 + N1' - ((1 / 2 : ℝ) : ℂ) • (D * D)) *ᵥ v) := by
      rw [hK_quad, h1_val, hx0_dot, hcross1, hcross2, Matrix.sub_mulVec, Matrix.smul_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul]
      ring
    rwa [htot] at hw_nonneg
  -- Choose small lam > 0 with lam <= |d k| / 2 whenever d k ≠ 0
  let lam : ℝ := 1 / (2 * (∑ k : Fin n, if d k = 0 then (0 : ℝ) else (|d k|)⁻¹) + 2)
  have hsum_nn : 0 ≤ ∑ k : Fin n, (if d k = 0 then (0 : ℝ) else (|d k|)⁻¹) :=
    Finset.sum_nonneg fun k _ ↦ by split_ifs <;> positivity
  have hlam_pos : 0 < lam := by dsimp only [lam]; positivity
  have hdiag_psd : (Matrix.diagonal fun k : Fin n ↦
      (((1 / 2 : ℝ) * d k ^ 2 + lam * d k : ℝ) : ℂ)).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro k
    rw [RCLike.nonneg_iff]
    refine ⟨?_, rfl⟩
    change 0 ≤ (1 / 2 : ℝ) * d k ^ 2 + lam * d k
    rcases eq_or_ne (d k) 0 with hk0 | hk_ne
    · simp [hk0]
    · have hinv_le : (|d k|)⁻¹ ≤ ∑ j : Fin n, (if d j = 0 then (0 : ℝ) else (|d j|)⁻¹) := by
        have hmem := Finset.single_le_sum
          (f := fun j : Fin n ↦ if d j = 0 then (0 : ℝ) else (|d j|)⁻¹)
          (fun j _ ↦ by split_ifs <;> positivity) (Finset.mem_univ k)
        simpa [hk_ne] using hmem
      have hdk_pos : 0 < |d k| := abs_pos.mpr hk_ne
      have hlam_le : lam ≤ |d k| / 2 := by
        dsimp only [lam]
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        have h1 : 1 ≤ |d k| * (∑ j : Fin n, if d j = 0 then (0 : ℝ) else (|d j|)⁻¹) := by
          calc (1 : ℝ) = |d k| * (|d k|)⁻¹ := (mul_inv_cancel₀ hdk_pos.ne').symm
            _ ≤ |d k| * (∑ j : Fin n, if d j = 0 then (0 : ℝ) else (|d j|)⁻¹) :=
                mul_le_mul_of_nonneg_left hinv_le hdk_pos.le
        nlinarith
      have hmul : lam * |d k| ≤ (1 / 2 : ℝ) * d k ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_right hlam_le hdk_pos.le
        have hsq : |d k| * |d k| = d k ^ 2 := by rw [← sq, sq_abs]
        linarith
      have habs := neg_abs_le (d k)
      nlinarith [hlam_pos]
  have hsum_psd : (1 + N1' + (lam : ℂ) • D).PosSemidef := by
    have heq : 1 + N1' + (lam : ℂ) • D =
        (1 + N1' - ((1 / 2 : ℝ) : ℂ) • (D * D)) +
          Matrix.diagonal (fun k : Fin n ↦ (((1 / 2 : ℝ) * d k ^ 2 + lam * d k : ℝ) : ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq,
          Matrix.diagonal_mul_diagonal, D, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul,
          Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_pow]
        ring
      · simp [D, hij]
    rw [heq]
    exact hschur.add hdiag_psd
  -- Transport back via U to conclude (1, 1, lam) ∈ spectrahedralCone N = circularCone
  let xlam : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, lam]
  have hxlam_mem : xlam ∈ ProperCone.spectrahedralCone N hN_herm := by
    rw [ProperCone.mem_spectrahedralCone_iff]
    have hcomb : ∑ i : Fin 3, (xlam.ofLp i : ℂ) • N i = U * (1 + N1' + (lam : ℂ) • D) * Uᴴ := by
      rw [Fin.sum_univ_three]
      change (1 : ℂ) • N 0 + (1 : ℂ) • N 1 + (lam : ℂ) • N 2 = U * (1 + N1' + (lam : ℂ) • D) * Uᴴ
      rw [hN0_eq, one_smul, one_smul, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul,
        Matrix.add_mul, Matrix.mul_one, hU_mul, Matrix.mul_smul, Matrix.smul_mul]
      have hU_N1 : U * N1' * Uᴴ = N 1 := by
        dsimp only [N1']
        calc U * (Uᴴ * N 1 * U) * Uᴴ = (U * Uᴴ) * N 1 * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
          _ = N 1 := by rw [hU_mul, Matrix.one_mul, Matrix.mul_one]
      have hU_D : U * D * Uᴴ = N 2 := by
        rw [← hN2_diag]
        calc U * (Uᴴ * N 2 * U) * Uᴴ = (U * Uᴴ) * N 2 * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
          _ = N 2 := by rw [hU_mul, Matrix.one_mul, Matrix.mul_one]
      rw [hU_N1, hU_D]
    rw [hcomb]
    simpa [Matrix.conjTranspose_conjTranspose] using hsum_psd.conjTranspose_mul_mul_same Uᴴ
  rw [hN_spec, mem_circularCone_iff] at hxlam_mem
  have hsq : (1 : ℝ) ^ 2 + lam ^ 2 ≤ 1 ^ 2 := by simpa [xlam] using hxlam_mem.2
  nlinarith

/-! ### No Finite Maximal Family of Free Spectrahedra over $D$ -/

/-- There do not exist finitely many free spectrahedra over `circularCone` such that every free
spectrahedron over `circularCone` is contained in one of them. -/
theorem not_exists_finite_maximal_freeSpectrahedra_circularCone :
    ¬ ∃ (k : ℕ) (F : Fin k → OperatorSystemOrder (EuclideanSpace ℂ (Fin 3))),
      (∀ j, (F j).IsFreeSpectrahedron) ∧
      (∀ j, (F j).levelOneCone.comap (euclideanSelfAdjointEquiv 3).symm.toContinuousLinearMap =
        circularCone) ∧
      (∀ S : OperatorSystemOrder (EuclideanSpace ℂ (Fin 3)),
        S.IsFreeSpectrahedron →
        S.levelOneCone.comap (euclideanSelfAdjointEquiv 3).symm.toContinuousLinearMap =
          circularCone →
        ∃ j : Fin k, S ≤ F j) := by
  rintro ⟨k, F, hF_fs, hF_lv, hF_max⟩
  let L2 := (largestOver circularCone isRegular_circularCone).cone 2
  have hcov : interior (L2 :
        Set (selfAdjoint (Matrix (Fin 2) (Fin 2) (EuclideanSpace ℂ (Fin 3))))) ⊆
      ⋃ j : Fin k, ((F j).cone 2 :
        Set (selfAdjoint (Matrix (Fin 2) (Fin 2) (EuclideanSpace ℂ (Fin 3))))) := by
    intro A hA
    have hmem := interior_largestOver_circularCone_subset_iUnion_freeSpectrahedron 2 hA
    rcases Set.mem_iUnion₂.mp hmem with ⟨S, ⟨hS_fs, hS_lv⟩, hAS⟩
    obtain ⟨j, hle⟩ := hF_max S hS_fs hS_lv
    exact Set.mem_iUnion.mpr ⟨j, hle 2 hAS⟩
  have hunion_closed : IsClosed (⋃ j : Fin k, ((F j).cone 2 :
      Set (selfAdjoint (Matrix (Fin 2) (Fin 2) (EuclideanSpace ℂ (Fin 3)))))) :=
    isClosed_iUnion_of_finite fun j ↦ ((F j).cone 2).isClosed
  have hcl_eq : closure (interior (L2 :
      Set (selfAdjoint (Matrix (Fin 2) (Fin 2) (EuclideanSpace ℂ (Fin 3)))))) =
      (L2 : Set (selfAdjoint (Matrix (Fin 2) (Fin 2) (EuclideanSpace ℂ (Fin 3))))) :=
    (L2.convex.closure_interior_eq_closure_of_nonempty_interior
      ((largestOver circularCone isRegular_circularCone).isSolid 2)).trans
      L2.isClosed.closure_eq
  have hcl_sub : (L2 :
      Set (selfAdjoint (Matrix (Fin 2) (Fin 2) (EuclideanSpace ℂ (Fin 3))))) ⊆
      ⋃ j : Fin k, ((F j).cone 2 :
        Set (selfAdjoint (Matrix (Fin 2) (Fin 2) (EuclideanSpace ℂ (Fin 3))))) :=
    hcl_eq ▸ closure_minimal hcov hunion_closed
  rcases Set.mem_iUnion.mp (hcl_sub nonSpecCircularPoint_mem_largestOver) with ⟨j, hj⟩
  exact nonSpecCircularPoint_not_mem_freeSpectrahedron (F j) (hF_fs j) (hF_lv j) hj

/-! ### Infinite Sequence of Weaker LMI Definitions of $D$ -/

private structure CircularLmiState where
  size : ℕ
  tuple : Fin 3 → Matrix (Fin size) (Fin size) ℂ
  isHermitian : ∀ i, (tuple i).IsHermitian
  cone_eq : ProperCone.spectrahedralCone tuple isHermitian = circularCone

private lemma exists_noncomp_freeSpectrahedron_of_fin
    (k : ℕ) (S : Fin k → OperatorSystemOrder (EuclideanSpace ℂ (Fin 3)))
    (hS_fs : ∀ j, (S j).IsFreeSpectrahedron)
    (hS_lv : ∀ j, (S j).levelOneCone.comap
      (euclideanSelfAdjointEquiv 3).symm.toContinuousLinearMap = circularCone) :
    ∃ T : OperatorSystemOrder (EuclideanSpace ℂ (Fin 3)),
      T.IsFreeSpectrahedron ∧
      T.levelOneCone.comap (euclideanSelfAdjointEquiv 3).symm.toContinuousLinearMap =
        circularCone ∧
      ∀ j : Fin k, ¬ T ≤ S j := by
  by_contra hnone
  push Not at hnone
  exact not_exists_finite_maximal_freeSpectrahedra_circularCone ⟨k, S, hS_fs, hS_lv, hnone⟩

/-- **Weaker-and-weaker LMI sequence**: there exists an infinite sequence of Hermitian matrix
tuples `(M k)` all defining `circularCone` such that for all `j < k`, `M j` does not arise from
`M k` by sums of matrix compressions (equivalently
`¬ freeSpectrahedron (M k) ≤ freeSpectrahedron (M j)`). -/
theorem exists_weaker_lmi_sequence_circularCone :
    ∃ (r : ℕ → ℕ)
      (M : ∀ k : ℕ, Fin 3 → Matrix (Fin (r k)) (Fin (r k)) ℂ)
      (hM : ∀ k i, (M k i).IsHermitian),
      (∀ k, (ProperCone.spectrahedralCone (M k) (hM k)).IsRegular) ∧
      (∀ k, ProperCone.spectrahedralCone (M k) (hM k) = circularCone) ∧
      (∀ j k : ℕ, j < k →
        ¬ ∃ (m : ℕ) (V : Fin m → Matrix (Fin (r k)) (Fin (r j)) ℂ),
          ∀ i : Fin 3, ∑ l : Fin m, (V l)ᴴ * M k i * V l = M j i) := by
  classical
  let nextFrom (k : ℕ) (prev : Fin k → CircularLmiState) :
      { s : CircularLmiState //
        ∀ j : Fin k,
          ¬ freeSpectrahedron s.tuple s.isHermitian (s.cone_eq.symm ▸ isRegular_circularCone) ≤
            freeSpectrahedron (prev j).tuple (prev j).isHermitian
              ((prev j).cone_eq.symm ▸ isRegular_circularCone) } := by
    have hex := exists_noncomp_freeSpectrahedron_of_fin k
      (fun j ↦ freeSpectrahedron (prev j).tuple (prev j).isHermitian
        ((prev j).cone_eq.symm ▸ isRegular_circularCone))
      (fun j ↦ isFreeSpectrahedron_freeSpectrahedron _ _ _)
      (fun j ↦ by rw [levelOne_freeSpectrahedron, (prev j).cone_eq])
    let T := hex.choose
    have hT_fs : T.IsFreeSpectrahedron := hex.choose_spec.1
    have hT_lv : T.levelOneCone.comap (euclideanSelfAdjointEquiv 3).symm.toContinuousLinearMap =
        circularCone := hex.choose_spec.2.1
    have hT_not : ∀ j : Fin k,
        ¬ T ≤ freeSpectrahedron (prev j).tuple (prev j).isHermitian
          ((prev j).cone_eq.symm ▸ isRegular_circularCone) := hex.choose_spec.2.2
    have hrep := exists_eq_freeSpectrahedron_of_isFreeSpectrahedron hT_fs
    let sz := hrep.choose
    let tup := hrep.choose_spec.choose
    let htup := hrep.choose_spec.choose_spec.choose
    let hreg := hrep.choose_spec.choose_spec.choose_spec.choose
    have hTeq : T = freeSpectrahedron tup htup hreg :=
      hrep.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2
    have hcone : ProperCone.spectrahedralCone tup htup = circularCone := by
      rw [← levelOne_freeSpectrahedron tup htup hreg, ← hTeq, hT_lv]
    refine ⟨⟨sz, tup, htup, hcone⟩, fun j hle ↦ hT_not j ?_⟩
    rw [hTeq]
    exact hle
  let prefixSeq : ∀ n : ℕ, Fin n → CircularLmiState :=
    Nat.rec Fin.elim0 fun n prev i ↦
      if h : i.val < n then prev ⟨i.val, h⟩ else (nextFrom n prev).1
  have hprefix_agree : ∀ (n m : ℕ) (i : Fin n) (h : i.val < m),
      prefixSeq m ⟨i.val, h⟩ = prefixSeq n i := by
    intro n m
    induction m with
    | zero => intro _ h; omega
    | succ m ih =>
      intro i hi
      by_cases hlt : i.val < m
      · simp only [prefixSeq, hlt, ↓reduceDIte]
        exact ih i hlt
      · have hi_eq : i.val = m := by omega
        have hmn : m < n := by omega
        clear ih hlt
        induction n with
        | zero => omega
        | succ n' ihn' =>
          by_cases hlt' : i.val < n'
          · have hstep : prefixSeq (n' + 1) i = prefixSeq n' ⟨i.val, hlt'⟩ := by
              simp only [prefixSeq, hlt', ↓reduceDIte]
            rw [hstep]
            exact ihn' ⟨i.val, hlt'⟩ hi hi_eq (by omega)
          · have hnm' : n' = m := by omega
            subst hnm'
            have heq : (⟨i.val, hi⟩ : Fin (n' + 1)) = i := Fin.ext rfl
            rw [heq]
  let seq : ℕ → CircularLmiState := fun k ↦ prefixSeq (k + 1) ⟨k, Nat.lt_succ_self k⟩
  have hseq_eq (n : ℕ) (j : Fin n) : prefixSeq n j = seq j.val := by
    have h := hprefix_agree (j.val + 1) n ⟨j.val, Nat.lt_succ_self _⟩ j.isLt
    simpa [seq] using h
  refine ⟨fun k ↦ (seq k).size, fun k ↦ (seq k).tuple, fun k ↦ (seq k).isHermitian,
    fun k ↦ (seq k).cone_eq.symm ▸ isRegular_circularCone, fun k ↦ (seq k).cone_eq, ?_⟩
  intro j k hjk hkraus
  have hle : freeSpectrahedron (seq k).tuple (seq k).isHermitian
        ((seq k).cone_eq.symm ▸ isRegular_circularCone) ≤
      freeSpectrahedron (seq j).tuple (seq j).isHermitian
        ((seq j).cone_eq.symm ▸ isRegular_circularCone) :=
    (freeSpectrahedron_le_iff_exists_kraus _ _ _ _ _ _).mpr hkraus
  have hnot := (nextFrom k (prefixSeq k)).2 ⟨j, hjk⟩
  have hsk : seq k = (nextFrom k (prefixSeq k)).1 := by
    dsimp only [seq, prefixSeq]; simp
  have hsj : prefixSeq k ⟨j, hjk⟩ = seq j := hseq_eq k ⟨j, hjk⟩
  rw [hsj, ← hsk] at hnot
  exact hnot hle

end Papers.arxiv_2301_11054

end
