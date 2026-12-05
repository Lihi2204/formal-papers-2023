module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziming Liu, Patrick Obin Sturm, Saketh
   Bharadwaj, Sam Silva, Max Tegmark, "Discovering New Interpretable Conservation Laws as Sparse
   Invariants", arXiv:2305.19525, https://arxiv.org/abs/2305.19525. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_19525.Basic
public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Dynamics.Flow.LotkaVolterra.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# SID: SVD Bridge, Harmonic Oscillator, and 3-Species Lotka–Volterra System

Formalizes the SVD kernel/rank bridge and second-order ODE reduction (Section 2), the 1D
harmonic oscillator example (Section 2.4), and the 3-species Lotka–Volterra system with its
polynomial-degree sweep `n = 1, 2, 3` (Section 3.1 and Appendix A) of `arXiv:2305.19525`,
using standard Lean axioms.

## Main declarations

- `gradProjMatrix_svd_col_mem_ker`, `gradProjMatrix_svd_ker_eq_span`,
  `gradProjMatrix_svd_nullity`, `gradMatrix_svd_pos_count`: SVD bridge via `Matrix.FullSVD`
  and `Matrix.canonicalFullSVD`.
- `secondOrderState`, `secondOrderVectorField`, `secondOrderReduction_isConservedAt`: lifting
  of `y'' = g y` to `EuclideanSpace ℝ (Fin n ⊕ Fin n)`.
- `hoVectorField`, `hoH1`, `hoH2`, `hoH1_isConservedAlong`, `hoH2_isConservedAlong`,
  `hoTheta_dotProduct_zero`, `hoTheta_linearIndependent`, `rank_gradMatrix_ho_le_one`,
  `rank_gradMatrix_ho_eq_one_of_ne_zero`: Section 2.4 harmonic oscillator example.
- `lvParams_r`, `lvInteraction`, `lvField`, `lvField_eq_lotkaVolterraField`, `lvH1`, `lvH2`,
  `lvH1_isConservedAlong`, `lvH2_isConservedAlong`, `lvH1_const_along_trajectory`,
  `lvH2_const_along_trajectory`, `rank_gradMatrix_lv_eq_two`: Section 3.1 3-species
  Lotka–Volterra equations linked to `Dynamics.lotkaVolterraField` and functional rank `2`.
- `lvBasis1`, `lvBasis2`, `lvBasis3`, `lvSample3`, `lvConservedSubspace1_finrank`,
  `lvConservedSubspace2_finrank`, `lvConservedSubspace3_finrank`, `lvH2_not_in_deg1_span`,
  `lvH2_not_in_deg2_span`, `lvCoeff3_linearIndependent`, `rank_gradMatrix_lv4_eq`,
  `rank_gradMatrix_lv4_at_123`: Appendix A sweep (`K = 3, M = 1`; `K = 9, M = 2`; `K = 19, M = 4`).

## Source correspondence

- `poincare_application.tex`, Sections 2.1, 2.2, 2.4 (lines 268, 317, 329–346, Eq. (6) corrected),
  Section 3.1 (lines 384–396, Eq. (8)), and Appendix A (lines 454–466).
-/

public section

namespace Papers.arxiv_2305_19525

open PaperLib
open scoped InnerProductSpace Matrix

section Helpers

private lemma hasGradientAt_of_hasFDerivAt {d : ℕ}
    {H : EuclideanSpace ℝ (Fin d) → ℝ} {L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (g : Fin d → ℝ)
    (hL : HasFDerivAt H L x) (happly : ∀ v, L v = ∑ i : Fin d, g i * v i) :
    HasGradientAt H (WithLp.toLp 2 g) x := by
  refine hasGradientAt_iff_hasFDerivAt.mpr (hL.congr_fderiv ?_)
  ext v
  rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, happly v]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma hasFDerivAt_coord {d : ℕ} (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y i)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i) x := by
  have h := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i).hasFDerivAt (x := x)
  rwa [show ⇑(EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i) =
      fun y : EuclideanSpace ℝ (Fin d) ↦ y i from
    funext fun y ↦ PiLp.proj_apply _ _ i y] at h

private lemma hasGradientAt_pow_fn {d : ℕ} {H : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hH : HasGradientAt H g x) (k : ℕ) :
    HasGradientAt (fun y ↦ H y ^ k) (((k : ℝ) * H x ^ (k - 1)) • g) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_smul]
  simpa [nsmul_eq_mul, smul_smul] using (hasGradientAt_iff_hasFDerivAt.mp hH).pow k

private lemma rank_pos_of_mulVec_ne_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (w : Fin n → ℝ) (hw : A *ᵥ w ≠ 0) : 0 < A.rank := by
  rw [Matrix.rank]
  refine Module.finrank_pos_iff.mpr ⟨⟨⟨A *ᵥ w, ⟨w, rfl⟩⟩, 0, fun h ↦ hw ?_⟩⟩
  simpa using congrArg Subtype.val h

end Helpers

section MethodSVDBridge

variable {d K P M : ℕ}

/-- Every column `k` of `D.V` in a full SVD of `G = gradProjMatrix f b xs` whose singular value
vanishes (either `D.s ⟨k.1, _⟩ = 0` or `k.1 ≥ min P K`) lies in `LinearMap.ker G.mulVecLin`. -/
theorem gradProjMatrix_svd_col_mem_ker
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (b : Fin K → EuclideanSpace ℝ (Fin d) → ℝ)
    (xs : Fin P → EuclideanSpace ℝ (Fin d))
    {D : Matrix.FullSVD P K} (hD : D.IsFullSVD (gradProjMatrix f b xs))
    (k : Fin K) (hk : ∀ hlt : k.1 < min P K, D.s ⟨k.1, hlt⟩ = 0) :
    (fun j ↦ D.V j k) ∈ LinearMap.ker (gradProjMatrix f b xs).mulVecLin := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  have hV : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin K) ℝ).mp hD.2.1
  have hVt_col : D.Vᵀ *ᵥ (fun j ↦ D.V j k) = Pi.single k (1 : ℝ) := by
    ext l
    simpa only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.one_apply, Pi.single_apply, eq_comm] using congrFun (congrFun hV l) k
  have hsig : D.sigmaMatrix *ᵥ Pi.single k (1 : ℝ) = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply,
      Matrix.FullSVD.sigmaMatrix_apply]
    split_ifs with hik
    · have hlt : k.1 < min P K := Nat.lt_min.2 ⟨hik ▸ i.2, k.2⟩
      have heq : (⟨i.1, Nat.lt_min.2 ⟨i.2, hik ▸ k.2⟩⟩ : Fin (min P K)) = ⟨k.1, hlt⟩ :=
        Fin.ext hik
      rw [heq, hk hlt]
    · rfl
  rw [hD.2.2.2.2, Matrix.FullSVD.eval_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    hVt_col, hsig, Matrix.mulVec_zero]

/-- Specialization of `gradProjMatrix_svd_col_mem_ker` to `Matrix.canonicalFullSVD`. -/
theorem gradProjMatrix_canonicalFullSVD_col_mem_ker
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (b : Fin K → EuclideanSpace ℝ (Fin d) → ℝ)
    (xs : Fin P → EuclideanSpace ℝ (Fin d)) (k : Fin K)
    (hk : ∀ hlt : k.1 < min P K,
      (Matrix.canonicalFullSVD (gradProjMatrix f b xs)).s ⟨k.1, hlt⟩ = 0) :
    (fun j ↦ (Matrix.canonicalFullSVD (gradProjMatrix f b xs)).V j k) ∈
      LinearMap.ker (gradProjMatrix f b xs).mulVecLin :=
  gradProjMatrix_svd_col_mem_ker f b xs (Matrix.isFullSVD_canonicalFullSVD _) k hk

/-- Completeness of the SVD null-space basis (Section 2.2): `LinearMap.ker G.mulVecLin` is
spanned by the columns of `D.V` corresponding to vanishing singular values (or `k ≥ min P K`). -/
theorem gradProjMatrix_svd_ker_eq_span
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (b : Fin K → EuclideanSpace ℝ (Fin d) → ℝ)
    (xs : Fin P → EuclideanSpace ℝ (Fin d))
    {D : Matrix.FullSVD P K} (hD : D.IsFullSVD (gradProjMatrix f b xs)) :
    LinearMap.ker (gradProjMatrix f b xs).mulVecLin =
      Submodule.span ℝ {v : Fin K → ℝ | ∃ k : Fin K,
        (∀ hlt : k.1 < min P K, D.s ⟨k.1, hlt⟩ = 0) ∧ v = fun j ↦ D.V j k} := by
  apply le_antisymm
  · intro w hw
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hw
    have hU : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin P) ℝ).mp hD.1
    have hV : D.V * D.Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin K) ℝ).mp hD.2.1
    have hsig_mul : D.sigmaMatrix *ᵥ (D.Vᵀ *ᵥ w) = 0 := by
      have h1 : D.U *ᵥ (D.sigmaMatrix *ᵥ (D.Vᵀ *ᵥ w)) = 0 := by
        rwa [hD.2.2.2.2, Matrix.FullSVD.eval_def, ← Matrix.mulVec_mulVec,
          ← Matrix.mulVec_mulVec] at hw
      have h2 := congrArg (D.Uᵀ *ᵥ ·) h1
      rwa [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec, Matrix.mulVec_zero] at h2
    have hcoeff_zero : ∀ k : Fin K, ∀ hlt : k.1 < min P K, D.s ⟨k.1, hlt⟩ ≠ 0 →
        (D.Vᵀ *ᵥ w) k = 0 := by
      intro k hlt hsk
      let i' : Fin P := ⟨k.1, lt_of_lt_of_le hlt (min_le_left P K)⟩
      have hi := congrFun hsig_mul i'
      rw [Pi.zero_apply, Matrix.mulVec, dotProduct] at hi
      have hsum : (∑ j : Fin K, D.sigmaMatrix i' j * (D.Vᵀ *ᵥ w) j) =
          D.s ⟨k.1, hlt⟩ * (D.Vᵀ *ᵥ w) k := by
        rw [Finset.sum_eq_single k]
        · rw [Matrix.FullSVD.sigmaMatrix_apply]; simp [i']
        · intro j _ hjk
          have hne : i'.1 ≠ j.1 := fun h ↦ hjk (Fin.ext h.symm)
          simp [Matrix.FullSVD.sigmaMatrix_apply, hne]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      rw [hsum] at hi
      exact (mul_eq_zero.mp hi).resolve_left hsk
    have hw_exp : w = ∑ k : Fin K, (D.Vᵀ *ᵥ w) k • (fun j ↦ D.V j k) := by
      ext j
      have hj := congrFun (by rw [Matrix.mulVec_mulVec, hV, Matrix.one_mulVec] :
        D.V *ᵥ (D.Vᵀ *ᵥ w) = w) j
      rw [← hj, Matrix.mulVec, dotProduct]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hw_exp]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    by_cases hk : ∀ hlt : k.1 < min P K, D.s ⟨k.1, hlt⟩ = 0
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, rfl⟩)
    · push Not at hk; rcases hk with ⟨hlt, hsk⟩
      rw [hcoeff_zero k hlt hsk, zero_smul]; exact Submodule.zero_mem _
  · refine Submodule.span_le.mpr ?_
    rintro v ⟨k, hk, rfl⟩
    exact gradProjMatrix_svd_col_mem_ker f b xs hD k hk

/-- Nullity of `G = gradProjMatrix f b xs` equals `K` minus the number of strictly positive
singular values of any full SVD `D` of `G` (Section 2.2). -/
theorem gradProjMatrix_svd_nullity
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (b : Fin K → EuclideanSpace ℝ (Fin d) → ℝ)
    (xs : Fin P → EuclideanSpace ℝ (Fin d))
    {D : Matrix.FullSVD P K} (hD : D.IsFullSVD (gradProjMatrix f b xs)) :
    K - (Finset.univ.filter fun i : Fin (min P K) ↦ 0 < D.s i).card =
      Module.finrank ℝ (LinearMap.ker (gradProjMatrix f b xs).mulVecLin) := by
  have hfilt : (Finset.univ.filter fun i : Fin (min P K) ↦ 0 < D.s i) =
      Finset.univ.filter fun i : Fin (min P K) ↦ 0 < D.toThin.s i := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [Matrix.FullSVD.toThin_s]
  rw [hfilt, hD.toOrderedThinSVD.card_pos_eq_rank]
  have h := finrank_ker_gradProjMatrix_add_rank f b xs
  omega

/-- Specialization of `gradProjMatrix_svd_nullity` to `Matrix.canonicalFullSVD`. -/
theorem gradProjMatrix_canonicalFullSVD_nullity
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (b : Fin K → EuclideanSpace ℝ (Fin d) → ℝ)
    (xs : Fin P → EuclideanSpace ℝ (Fin d)) :
    K - (Finset.univ.filter fun i : Fin (min P K) ↦
        0 < (Matrix.canonicalFullSVD (gradProjMatrix f b xs)).s i).card =
      Module.finrank ℝ (LinearMap.ker (gradProjMatrix f b xs).mulVecLin) :=
  gradProjMatrix_svd_nullity f b xs (Matrix.isFullSVD_canonicalFullSVD _)

/-- The number of strictly positive singular values in `Matrix.canonicalFullSVD (gradMatrix H x)`
equals `(gradMatrix H x).rank` (Section 2.4). -/
theorem gradMatrix_svd_pos_count
    (H : Fin M → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (Finset.univ.filter fun i ↦
      0 < (Matrix.canonicalFullSVD (gradMatrix H x)).s i).card =
      (gradMatrix H x).rank :=
  (Matrix.isFullSVD_canonicalFullSVD (gradMatrix H x)).toOrderedThinSVD.card_pos_eq_rank

end MethodSVDBridge

section SecondOrderODEReduction

variable {n : ℕ}

/-- Lifted phase-space state `(y, y')` in `EuclideanSpace ℝ (Fin n ⊕ Fin n)` for `y'' = g y`. -/
@[expose] def secondOrderState (y v : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
  WithLp.toLp 2 (Sum.elim y.ofLp v.ofLp)

/-- Definitional expansion of `secondOrderState`. -/
theorem secondOrderState_def (y v : EuclideanSpace ℝ (Fin n)) :
    secondOrderState y v = WithLp.toLp 2 (Sum.elim y.ofLp v.ofLp) := rfl

/-- Coordinate evaluation of `secondOrderState`. -/
@[simp]
theorem secondOrderState_apply (y v : EuclideanSpace ℝ (Fin n)) (s : Fin n ⊕ Fin n) :
    secondOrderState y v s = Sum.elim y.ofLp v.ofLp s := rfl

/-- First-order vector field `(y', g y)` on `EuclideanSpace ℝ (Fin n ⊕ Fin n)` for `y'' = g y`. -/
@[expose] def secondOrderVectorField (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n ⊕ Fin n)) : EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
  WithLp.toLp 2 (Sum.elim (fun i ↦ x (Sum.inr i))
    (fun i ↦ g (WithLp.toLp 2 (fun j ↦ x (Sum.inl j))) i))

/-- Definitional expansion of `secondOrderVectorField`. -/
theorem secondOrderVectorField_def (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    secondOrderVectorField g x = WithLp.toLp 2 (Sum.elim (fun i ↦ x (Sum.inr i))
      (fun i ↦ g (WithLp.toLp 2 (fun j ↦ x (Sum.inl j))) i)) := rfl

/-- Coordinate evaluation of `secondOrderVectorField`. -/
@[simp]
theorem secondOrderVectorField_apply (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (s : Fin n ⊕ Fin n) :
    secondOrderVectorField g x s = Sum.elim (fun i ↦ x (Sum.inr i))
      (fun i ↦ g (WithLp.toLp 2 (fun j ↦ x (Sum.inl j))) i) s := rfl

private noncomputable def secondOrderPairCLM (n : ℕ) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ secondOrderState p.1 p.2
      map_add' := fun p q ↦ by ext s; rcases s with i | i <;> simp
      map_smul' := fun c p ↦ by ext s; rcases s with i | i <;> simp }

/-- Lifting `(y, y')` of `y'' = g y` yields a trajectory of `secondOrderVectorField g`. -/
theorem hasDerivAt_secondOrderState
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {y y' : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hy : HasDerivAt y (y' t) t) (hy' : HasDerivAt y' (g (y t)) t) :
    HasDerivAt (fun s ↦ secondOrderState (y s) (y' s))
      (secondOrderVectorField g (secondOrderState (y t) (y' t))) t := by
  refine ((secondOrderPairCLM n).hasFDerivAt.comp_hasDerivAt t (hy.prodMk hy')).congr_deriv ?_
  ext s
  rcases s with i | i <;> simp [secondOrderPairCLM]

/-- Pointwise second-order ODE conservation equivalence (Section 2.1): along a solution `(y, y')`
of `y'' = g y`, `⟪gradient H (y t₀, y' t₀), secondOrderVectorField g (y t₀, y' t₀)⟫ = 0` iff
`t ↦ H (secondOrderState (y t) (y' t))` has derivative `0` at `t₀`. -/
theorem secondOrderReduction_isConservedAt
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ}
    {y y' : ℝ → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    (hH : HasGradientAt H (gradient H (secondOrderState (y t₀) (y' t₀)))
      (secondOrderState (y t₀) (y' t₀)))
    (hy : HasDerivAt y (y' t₀) t₀) (hy' : HasDerivAt y' (g (y t₀)) t₀) :
    inner ℝ (gradient H (secondOrderState (y t₀) (y' t₀)))
        (secondOrderVectorField g (secondOrderState (y t₀) (y' t₀))) = 0 ↔
      HasDerivAt (fun t ↦ H (secondOrderState (y t) (y' t))) 0 t₀ := by
  have hdt : HasDerivAt (fun t ↦ H (secondOrderState (y t) (y' t)))
      (inner ℝ (gradient H (secondOrderState (y t₀) (y' t₀)))
        (secondOrderVectorField g (secondOrderState (y t₀) (y' t₀)))) t₀ := by
    have hf := hasGradientAt_iff_hasFDerivAt.mp hH
    simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
      hf.comp_hasDerivAt t₀ (hasDerivAt_secondOrderState hy hy')
  exact ⟨fun hc ↦ by rwa [hc] at hdt, fun hz ↦ hdt.unique hz⟩

/-- Global constancy along `secondOrderVectorField g` for solutions of `y'' = g y`. -/
theorem secondOrderReduction_conserved_along_trajectory
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ} {y y' : ℝ → EuclideanSpace ℝ (Fin n)}
    (hH : ∀ z, HasGradientAt H (gradient H z) z)
    (hy : ∀ t, HasDerivAt y (y' t) t) (hy' : ∀ t, HasDerivAt y' (g (y t)) t)
    (hcons : ∀ z, inner ℝ (gradient H z) (secondOrderVectorField g z) = 0) (t₁ t₂ : ℝ) :
    H (secondOrderState (y t₁) (y' t₁)) = H (secondOrderState (y t₂) (y' t₂)) := by
  have hderiv : ∀ t, HasDerivAt (fun s ↦ H (secondOrderState (y s) (y' s))) 0 t := fun t ↦
    (secondOrderReduction_isConservedAt (hH (secondOrderState (y t) (y' t))) (hy t) (hy' t)).mp
      (hcons _)
  exact is_const_of_deriv_eq_zero (fun t ↦ (hderiv t).differentiableAt)
    (fun t ↦ (hderiv t).deriv) t₁ t₂

end SecondOrderODEReduction

section HarmonicOscillator

/-- Vector field `(x, p) ↦ (p, -x)` of the 1D harmonic oscillator (Section 2.4). -/
@[expose] def hoVectorField (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 1, -x 0]

/-- Definitional expansion of `hoVectorField`. -/
theorem hoVectorField_def :
    hoVectorField = fun x : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![x 1, -x 0] := rfl

/-- Coordinate evaluation of `hoVectorField`. -/
@[simp]
theorem hoVectorField_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    hoVectorField x i = (![x 1, -x 0] : Fin 2 → ℝ) i := rfl

/-- First conserved quantity `H₁(x, p) = x² + p²` for the 1D harmonic oscillator. -/
@[expose] def hoH1 (x : EuclideanSpace ℝ (Fin 2)) : ℝ := x 0 ^ 2 + x 1 ^ 2

/-- Definitional expansion of `hoH1`. -/
theorem hoH1_def : hoH1 = fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 ^ 2 + x 1 ^ 2 := rfl

/-- Pointwise evaluation of `hoH1`. -/
@[simp]
theorem hoH1_apply (x : EuclideanSpace ℝ (Fin 2)) : hoH1 x = x 0 ^ 2 + x 1 ^ 2 := rfl

/-- Second conserved quantity `H₂(x, p) = (x² + p²)²` for the 1D harmonic oscillator. -/
@[expose] def hoH2 (x : EuclideanSpace ℝ (Fin 2)) : ℝ := (x 0 ^ 2 + x 1 ^ 2) ^ 2

/-- Definitional expansion of `hoH2`. -/
theorem hoH2_def : hoH2 = fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0 ^ 2 + x 1 ^ 2) ^ 2 := rfl

/-- Pointwise evaluation of `hoH2`. -/
@[simp]
theorem hoH2_apply (x : EuclideanSpace ℝ (Fin 2)) : hoH2 x = (x 0 ^ 2 + x 1 ^ 2) ^ 2 := rfl

/-- Functional dependence `H₂ = H₁²` in Section 2.4. -/
theorem hoH2_eq_sq_hoH1 (x : EuclideanSpace ℝ (Fin 2)) : hoH2 x = hoH1 x ^ 2 := rfl

/-- Expanded polynomial form `x⁴ + 2x²p² + p⁴` (corrected Equation (6) of `arXiv:2305.19525`). -/
theorem hoH2_eq_expanded (x : EuclideanSpace ℝ (Fin 2)) :
    hoH2 x = x 0 ^ 4 + 2 * x 0 ^ 2 * x 1 ^ 2 + x 1 ^ 4 := by
  simp only [hoH2_apply]; ring

/-- Gradient of `hoH1` at `x`. -/
theorem hasGradientAt_hoH1 (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt hoH1 (WithLp.toLp 2 ![2 * x 0, 2 * x 1]) x := by
  have h0 := hasFDerivAt_coord (0 : Fin 2) x
  have h1 := hasFDerivAt_coord (1 : Fin 2) x
  refine hasGradientAt_of_hasFDerivAt ![2 * x 0, 2 * x 1]
    (by simpa only [hoH1_def] using (h0.pow 2).fun_add (h1.pow 2)) fun v ↦ ?_
  simp only [add_apply, smul_apply, nsmul_eq_mul, smul_eq_mul, PiLp.proj_apply, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Differentiability of `hoH1`. -/
theorem differentiableAt_hoH1 (x : EuclideanSpace ℝ (Fin 2)) : DifferentiableAt ℝ hoH1 x :=
  (hasGradientAt_hoH1 x).differentiableAt

/-- Explicit formula for `gradient hoH1 x`. -/
theorem gradient_hoH1 (x : EuclideanSpace ℝ (Fin 2)) :
    gradient hoH1 x = WithLp.toLp 2 ![2 * x 0, 2 * x 1] :=
  (hasGradientAt_hoH1 x).gradient

/-- Gradient of `hoH2` at `x`. -/
theorem hasGradientAt_hoH2 (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt hoH2
      (WithLp.toLp 2 ![4 * (x 0 ^ 2 + x 1 ^ 2) * x 0, 4 * (x 0 ^ 2 + x 1 ^ 2) * x 1]) x := by
  have h := hasGradientAt_pow_fn (hasGradientAt_hoH1 x) 2
  have heq : (((2 : ℕ) : ℝ) * hoH1 x ^ (2 - 1)) • WithLp.toLp 2 ![2 * x 0, 2 * x 1] =
      WithLp.toLp 2 ![4 * (x 0 ^ 2 + x 1 ^ 2) * x 0, 4 * (x 0 ^ 2 + x 1 ^ 2) * x 1] := by
    ext i; fin_cases i <;> simp [hoH1_apply] <;> ring
  rw [heq] at h
  exact h

/-- Differentiability of `hoH2`. -/
theorem differentiableAt_hoH2 (x : EuclideanSpace ℝ (Fin 2)) : DifferentiableAt ℝ hoH2 x :=
  (hasGradientAt_hoH2 x).differentiableAt

/-- Explicit formula for `gradient hoH2 x`. -/
theorem gradient_hoH2 (x : EuclideanSpace ℝ (Fin 2)) :
    gradient hoH2 x =
      WithLp.toLp 2 ![4 * (x 0 ^ 2 + x 1 ^ 2) * x 0, 4 * (x 0 ^ 2 + x 1 ^ 2) * x 1] :=
  (hasGradientAt_hoH2 x).gradient

/-- Conservation of `hoH1` along `hoVectorField`. -/
theorem hoH1_isConservedAlong : IsConservedAlong hoVectorField hoH1 := fun x ↦ by
  rw [isConservedAt_def, gradient_hoH1, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, hoVectorField_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]; ring

/-- Conservation of `hoH2` along `hoVectorField`. -/
theorem hoH2_isConservedAlong : IsConservedAlong hoVectorField hoH2 := fun x ↦ by
  rw [isConservedAt_def, gradient_hoH2, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, hoVectorField_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]; ring

/-- Polynomial basis `[x², p², x⁴, x²p², p⁴]` used in Section 2.4 (`K = 5`). -/
@[expose] def hoPolyBasis : Fin 5 → EuclideanSpace ℝ (Fin 2) → ℝ :=
  ![fun x ↦ x 0 ^ 2, fun x ↦ x 1 ^ 2, fun x ↦ x 0 ^ 4, fun x ↦ x 0 ^ 2 * x 1 ^ 2,
    fun x ↦ x 1 ^ 4]

/-- Definitional expansion of `hoPolyBasis`. -/
theorem hoPolyBasis_def :
    hoPolyBasis = ![fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 ^ 2, fun x ↦ x 1 ^ 2,
      fun x ↦ x 0 ^ 4, fun x ↦ x 0 ^ 2 * x 1 ^ 2, fun x ↦ x 1 ^ 4] := rfl

/-- Coefficient vector `θ₁ = (1, 1, 0, 0, 0)` representing `hoH1` in `hoPolyBasis`. -/
@[expose] def hoTheta1 : Fin 5 → ℝ := ![1, 1, 0, 0, 0]

/-- Definitional expansion of `hoTheta1`. -/
theorem hoTheta1_def : hoTheta1 = ![1, 1, 0, 0, 0] := rfl

/-- Coefficient vector `θ₂ = (0, 0, 1, 2, 1)` representing `hoH2` in `hoPolyBasis`. -/
@[expose] def hoTheta2 : Fin 5 → ℝ := ![0, 0, 1, 2, 1]

/-- Definitional expansion of `hoTheta2`. -/
theorem hoTheta2_def : hoTheta2 = ![0, 0, 1, 2, 1] := rfl

/-- `linComb hoPolyBasis hoTheta1` equals `hoH1`. -/
theorem linComb_hoTheta1 : linComb hoPolyBasis hoTheta1 = hoH1 := by
  ext x; simp [linComb_apply, hoPolyBasis_def, hoTheta1_def, Fin.sum_univ_five, hoH1_apply]

/-- `linComb hoPolyBasis hoTheta2` equals `hoH2`. -/
theorem linComb_hoTheta2 : linComb hoPolyBasis hoTheta2 = hoH2 := by
  ext x; rw [linComb_apply, hoH2_eq_expanded]
  simp only [hoPolyBasis_def, hoTheta2_def, Fin.sum_univ_five, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]; ring

/-- Orthogonality of `hoTheta1` and `hoTheta2` in coefficient space `ℝ⁵`. -/
theorem hoTheta_dotProduct_zero : dotProduct hoTheta1 hoTheta2 = 0 := by
  simp [dotProduct, hoTheta1_def, hoTheta2_def, Fin.sum_univ_five]

/-- `hoTheta1` is nonzero. -/
theorem hoTheta1_ne_zero : hoTheta1 ≠ 0 := fun h ↦ by
  have h0 := congrFun h 0; norm_num [hoTheta1_def] at h0

/-- `hoTheta2` is nonzero. -/
theorem hoTheta2_ne_zero : hoTheta2 ≠ 0 := fun h ↦ by
  have h2 := congrFun h 2; norm_num [hoTheta2_def] at h2

/-- Linear independence of `hoTheta1` and `hoTheta2` in `ℝ⁵`. -/
theorem hoTheta_linearIndependent : LinearIndependent ℝ ![hoTheta1, hoTheta2] := by
  rw [Fintype.linearIndependent_iff]; intro g hg i
  have h0 := congrFun hg 0; have h2 := congrFun hg 2
  simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, hoTheta1_def, hoTheta2_def] at h0 h2
  norm_num at h0 h2
  fin_cases i; exacts [h0, h2]

/-- Rank drop due to `hoH2 = hoH1²` (Section 2.4): `(gradMatrix ![hoH1, hoH2] x).rank ≤ 1`. -/
theorem rank_gradMatrix_ho_le_one (x : EuclideanSpace ℝ (Fin 2)) :
    (gradMatrix ![hoH1, hoH2] x).rank ≤ 1 := by
  have hswap : (gradMatrix ![hoH1, hoH2] x).rank =
      (gradMatrix (Fin.cons hoH2 ![hoH1]) x).rank := by
    have hmul : LinearMap.range (gradMatrix ![hoH1, hoH2] x).mulVecLin =
        LinearMap.range (gradMatrix (Fin.cons hoH2 ![hoH1]) x).mulVecLin := by
      ext v; simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
      constructor
      · rintro ⟨w, rfl⟩; refine ⟨![w 1, w 0], ?_⟩; ext i
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      · rintro ⟨w, rfl⟩; refine ⟨![w 1, w 0], ?_⟩; ext i
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    rw [Matrix.rank, Matrix.rank, hmul]
  rw [hswap]
  have hproj : HasFDerivAt (fun u : Fin 1 → ℝ ↦ u 0)
      (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)) ![hoH1 x] := by
    have hp := (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).hasFDerivAt (x := ![hoH1 x])
    rwa [show ⇑(ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)) = fun u : Fin 1 → ℝ ↦ u 0 from
      funext fun u ↦ ContinuousLinearMap.proj_apply 0 u] at hp
  have hdiff :
      DifferentiableAt ℝ (fun u : Fin 1 → ℝ ↦ u 0 ^ 2) (fun j ↦ (![hoH1] : Fin 1 → _) j x) := by
    convert (hproj.pow 2).differentiableAt using 1
    ext j; fin_cases j; rfl
  have hle := rank_gradMatrix_cons_comp_le (H := ![hoH1]) (g := fun u : Fin 1 → ℝ ↦ u 0 ^ 2)
    (x := x) (fun j ↦ by fin_cases j; exact differentiableAt_hoH1 x) hdiff
  have hcons : (fun y ↦ (fun u : Fin 1 → ℝ ↦ u 0 ^ 2) (fun j ↦ (![hoH1] : Fin 1 → _) j y)) =
      hoH2 := by ext y; simp [hoH2_apply]
  rwa [hcons] at hle

/-- Whenever `x ≠ 0`, `gradMatrix ![hoH1, hoH2] x` has rank exactly `1`. -/
theorem rank_gradMatrix_ho_eq_one_of_ne_zero {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    (gradMatrix ![hoH1, hoH2] x).rank = 1 := by
  refine le_antisymm (rank_gradMatrix_ho_le_one x) ?_
  refine rank_pos_of_mulVec_ne_zero (gradMatrix ![hoH1, hoH2] x) ![1, 0] fun h ↦ hx ?_
  ext i
  have hi := congrFun h i
  simp only [Matrix.mulVec, dotProduct, gradMatrix_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_one, mul_zero, add_zero, Pi.zero_apply] at hi
  change gradient hoH1 x i = 0 at hi
  rw [gradient_hoH1] at hi
  fin_cases i <;> simp at hi ⊢ <;> linarith

end HarmonicOscillator

section LotkaVolterraSystem

/-- Intrinsic growth vector `r = 0` for the cyclic 3-species Lotka–Volterra system (Eq. (8)). -/
@[expose] def lvParams_r : Fin 3 → ℝ := 0

/-- Definitional expansion of `lvParams_r`. -/
theorem lvParams_r_def : lvParams_r = (0 : Fin 3 → ℝ) := rfl

/-- Skew-symmetric interaction matrix for the cyclic 3-species Lotka–Volterra system (Eq. (8)). -/
@[expose] def lvInteraction : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 1, -1], ![-1, 0, 1], ![1, -1, 0]]

/-- Definitional expansion of `lvInteraction`. -/
theorem lvInteraction_def :
    lvInteraction = Matrix.of ![![0, 1, -1], ![-1, 0, 1], ![1, -1, 0]] := rfl

/-- Vector field `(x(y - z), y(z - x), z(x - y))` of the 3-species Lotka–Volterra system. -/
@[expose] def lvField (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x 0 * (x 1 - x 2), x 1 * (x 2 - x 0), x 2 * (x 0 - x 1)]

/-- Definitional expansion of `lvField`. -/
theorem lvField_def :
    lvField = fun x : EuclideanSpace ℝ (Fin 3) ↦
      WithLp.toLp 2 ![x 0 * (x 1 - x 2), x 1 * (x 2 - x 0), x 2 * (x 0 - x 1)] := rfl

/-- Coordinate evaluation of `lvField`. -/
@[simp]
theorem lvField_apply (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    lvField x i = (![x 0 * (x 1 - x 2), x 1 * (x 2 - x 0), x 2 * (x 0 - x 1)] : Fin 3 → ℝ) i :=
  rfl

private lemma fin3_forall {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i, P i := by
  intro i; fin_cases i <;> assumption

/-- Canonical carrier bridge: `lvField` equals `Dynamics.lotkaVolterraField 0 lvInteraction`. -/
theorem lvField_eq_lotkaVolterraField (x : EuclideanSpace ℝ (Fin 3)) :
    lvField x = WithLp.toLp 2 (Dynamics.lotkaVolterraField 0 lvInteraction x.ofLp) := by
  ext i
  rw [Dynamics.lotkaVolterraField_def, lvInteraction_def]
  dsimp only [lvField]
  revert i
  refine fin3_forall ?_ ?_ ?_ <;>
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply, zero_add]
      ring

/-- Equivalence between `IsConservedAlong lvField` and conservation along
`Dynamics.lotkaVolterraField 0 lvInteraction`. -/
theorem isConservedAlong_lvField_iff_lotkaVolterraField
    (H : EuclideanSpace ℝ (Fin 3) → ℝ) :
    IsConservedAlong lvField H ↔
      ∀ x, inner ℝ (gradient H x)
        (WithLp.toLp 2 (Dynamics.lotkaVolterraField 0 lvInteraction x.ofLp)) = 0 := by
  simp only [isConservedAlong_def, isConservedAt_def, lvField_eq_lotkaVolterraField]

/-- First Lotka–Volterra conserved quantity `H₁(x, y, z) = x + y + z`. -/
@[expose] def lvH1 (x : EuclideanSpace ℝ (Fin 3)) : ℝ := x 0 + x 1 + x 2

/-- Definitional expansion of `lvH1`. -/
theorem lvH1_def : lvH1 = fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0 + x 1 + x 2 := rfl

/-- Pointwise evaluation of `lvH1`. -/
@[simp]
theorem lvH1_apply (x : EuclideanSpace ℝ (Fin 3)) : lvH1 x = x 0 + x 1 + x 2 := rfl

/-- Second Lotka–Volterra conserved quantity `H₂(x, y, z) = xyz`. -/
@[expose] def lvH2 (x : EuclideanSpace ℝ (Fin 3)) : ℝ := x 0 * x 1 * x 2

/-- Definitional expansion of `lvH2`. -/
theorem lvH2_def : lvH2 = fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0 * x 1 * x 2 := rfl

/-- Pointwise evaluation of `lvH2`. -/
@[simp]
theorem lvH2_apply (x : EuclideanSpace ℝ (Fin 3)) : lvH2 x = x 0 * x 1 * x 2 := rfl

/-- Gradient of `lvH1` at `x`. -/
theorem hasGradientAt_lvH1 (x : EuclideanSpace ℝ (Fin 3)) :
    HasGradientAt lvH1 (WithLp.toLp 2 ![1, 1, 1]) x := by
  have h0 := hasFDerivAt_coord (0 : Fin 3) x
  have h1 := hasFDerivAt_coord (1 : Fin 3) x
  have h2 := hasFDerivAt_coord (2 : Fin 3) x
  refine hasGradientAt_of_hasFDerivAt ![1, 1, 1]
    (by simpa only [lvH1_def] using (h0.fun_add h1).fun_add h2) fun v ↦ ?_
  simp only [add_apply, PiLp.proj_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]; ring

/-- Differentiability of `lvH1`. -/
theorem differentiableAt_lvH1 (x : EuclideanSpace ℝ (Fin 3)) : DifferentiableAt ℝ lvH1 x :=
  (hasGradientAt_lvH1 x).differentiableAt

/-- Explicit formula for `gradient lvH1 x`. -/
theorem gradient_lvH1 (x : EuclideanSpace ℝ (Fin 3)) :
    gradient lvH1 x = WithLp.toLp 2 ![1, 1, 1] := (hasGradientAt_lvH1 x).gradient

/-- Gradient of `lvH2` at `x`. -/
theorem hasGradientAt_lvH2 (x : EuclideanSpace ℝ (Fin 3)) :
    HasGradientAt lvH2 (WithLp.toLp 2 ![x 1 * x 2, x 0 * x 2, x 0 * x 1]) x := by
  have h0 := hasFDerivAt_coord (0 : Fin 3) x
  have h1 := hasFDerivAt_coord (1 : Fin 3) x
  have h2 := hasFDerivAt_coord (2 : Fin 3) x
  refine hasGradientAt_of_hasFDerivAt ![x 1 * x 2, x 0 * x 2, x 0 * x 1]
    (by simpa only [lvH2_def] using (h0.fun_mul h1).fun_mul h2) fun v ↦ ?_
  simp only [add_apply, smul_apply, smul_eq_mul, PiLp.proj_apply, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-- Differentiability of `lvH2`. -/
theorem differentiableAt_lvH2 (x : EuclideanSpace ℝ (Fin 3)) : DifferentiableAt ℝ lvH2 x :=
  (hasGradientAt_lvH2 x).differentiableAt

/-- Explicit formula for `gradient lvH2 x`. -/
theorem gradient_lvH2 (x : EuclideanSpace ℝ (Fin 3)) :
    gradient lvH2 x = WithLp.toLp 2 ![x 1 * x 2, x 0 * x 2, x 0 * x 1] :=
  (hasGradientAt_lvH2 x).gradient

/-- Global conservation of `lvH1` along `lvField`. -/
theorem lvH1_isConservedAlong : IsConservedAlong lvField lvH1 := fun x ↦ by
  rw [isConservedAt_def, gradient_lvH1, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial, lvField_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]; ring

/-- Global conservation of `lvH2` along `lvField`. -/
theorem lvH2_isConservedAlong : IsConservedAlong lvField lvH2 := fun x ↦ by
  rw [isConservedAt_def, gradient_lvH2, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial, lvField_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]; ring

/-- Conservation of `lvH1` along trajectories solving `x' = lvField x`. -/
theorem lvH1_const_along_trajectory {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx : ∀ t, HasDerivAt x (lvField (x t)) t) (t₁ t₂ : ℝ) : lvH1 (x t₁) = lvH1 (x t₂) :=
  conserved_along_trajectory (fun y ↦ by rw [gradient_lvH1]; exact hasGradientAt_lvH1 y)
    hx lvH1_isConservedAlong t₁ t₂

/-- Conservation of `lvH2` along trajectories solving `x' = lvField x`. -/
theorem lvH2_const_along_trajectory {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx : ∀ t, HasDerivAt x (lvField (x t)) t) (t₁ t₂ : ℝ) : lvH2 (x t₁) = lvH2 (x t₂) :=
  conserved_along_trajectory (fun y ↦ by rw [gradient_lvH2]; exact hasGradientAt_lvH2 y)
    hx lvH2_isConservedAlong t₁ t₂

private noncomputable def toLp3CLM : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 v, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private lemma hasDerivAt_toLp_lv {x : ℝ → Fin 3 → ℝ}
    (hx : ∀ t, HasDerivAt x (Dynamics.lotkaVolterraField 0 lvInteraction (x t)) t) (t : ℝ) :
    HasDerivAt (fun s ↦ WithLp.toLp 2 (x s)) (lvField (WithLp.toLp 2 (x t))) t := by
  refine (toLp3CLM.hasFDerivAt.comp_hasDerivAt t (hx t)).congr_deriv ?_
  exact (lvField_eq_lotkaVolterraField (WithLp.toLp 2 (x t))).symm

/-- Conservation of `lvH1` along trajectories of `Dynamics.lotkaVolterraField 0 lvInteraction`. -/
theorem lvH1_const_along_lotkaVolterra_trajectory {x : ℝ → Fin 3 → ℝ}
    (hx : ∀ t, HasDerivAt x (Dynamics.lotkaVolterraField 0 lvInteraction (x t)) t) (t₁ t₂ : ℝ) :
    lvH1 (WithLp.toLp 2 (x t₁)) = lvH1 (WithLp.toLp 2 (x t₂)) :=
  lvH1_const_along_trajectory (hasDerivAt_toLp_lv hx) t₁ t₂

/-- Conservation of `lvH2` along trajectories of `Dynamics.lotkaVolterraField 0 lvInteraction`. -/
theorem lvH2_const_along_lotkaVolterra_trajectory {x : ℝ → Fin 3 → ℝ}
    (hx : ∀ t, HasDerivAt x (Dynamics.lotkaVolterraField 0 lvInteraction (x t)) t) (t₁ t₂ : ℝ) :
    lvH2 (WithLp.toLp 2 (x t₁)) = lvH2 (WithLp.toLp 2 (x t₂)) :=
  lvH2_const_along_trajectory (hasDerivAt_toLp_lv hx) t₁ t₂

/-- Exact functional independence: `gradMatrix ![lvH1, lvH2] x` has rank `2` whenever
`x 0 * x 1 ≠ x 1 * x 2` or `x 1 * x 2 ≠ x 2 * x 0`. -/
theorem rank_gradMatrix_lv_eq_two {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x 0 * x 1 ≠ x 1 * x 2 ∨ x 1 * x 2 ≠ x 2 * x 0) :
    (gradMatrix ![lvH1, lvH2] x).rank = 2 := by
  have hker : LinearMap.ker (gradMatrix ![lvH1, lvH2] x).mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro w hw
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hw
    have hr0 := congrFun hw 0; have hr1 := congrFun hw 1; have hr2 := congrFun hw 2
    simp only [Matrix.mulVec, dotProduct, gradMatrix_apply, Pi.zero_apply, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hr0 hr1 hr2
    change gradient lvH1 x 0 * w 0 + gradient lvH2 x 0 * w 1 = 0 at hr0
    change gradient lvH1 x 1 * w 0 + gradient lvH2 x 1 * w 1 = 0 at hr1
    change gradient lvH1 x 2 * w 0 + gradient lvH2 x 2 * w 1 = 0 at hr2
    rw [gradient_lvH1, gradient_lvH2] at hr0 hr1 hr2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hr0 hr1 hr2
    have hw1 : w 1 = 0 := by
      rcases hx with hne | hne
      · have hdiff : (x 1 * x 2 - x 0 * x 1) * w 1 = 0 := by linarith
        exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne.symm)
      · have hdiff : (x 1 * x 2 - x 0 * x 2) * w 1 = 0 := by linarith
        exact (mul_eq_zero.mp hdiff).resolve_left fun h ↦ hne (by linarith)
    have hw0 : w 0 = 0 := by rw [hw1] at hr0; linarith
    ext j; fin_cases j <;> simp [hw0, hw1]
  have hsum := LinearMap.finrank_range_add_finrank_ker (gradMatrix ![lvH1, lvH2] x).mulVecLin
  rw [hker, finrank_bot, add_zero] at hsum
  simpa [Matrix.rank, Module.finrank_pi] using hsum

/-- Functional rank of `(lvH1, lvH2)` at `(1, 2, 3)` is `2`. -/
theorem rank_gradMatrix_lv_at_123 :
    (gradMatrix ![lvH1, lvH2] (WithLp.toLp 2 ![1, 2, 3])).rank = 2 :=
  rank_gradMatrix_lv_eq_two (Or.inl (by norm_num))

end LotkaVolterraSystem

section LotkaVolterraPolynomialSweep

/-- Trivariate monomial `x₀^e.1 * x₁^e.2.1 * x₂^e.2.2` on `EuclideanSpace ℝ (Fin 3)`. -/
@[expose] def lvMonomial (e : ℕ × ℕ × ℕ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  x 0 ^ e.1 * x 1 ^ e.2.1 * x 2 ^ e.2.2

/-- Definitional expansion of `lvMonomial`. -/
theorem lvMonomial_def (e : ℕ × ℕ × ℕ) :
    lvMonomial e = fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0 ^ e.1 * x 1 ^ e.2.1 * x 2 ^ e.2.2 := rfl

/-- Pointwise evaluation of `lvMonomial`. -/
@[simp]
theorem lvMonomial_apply (e : ℕ × ℕ × ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    lvMonomial e x = x 0 ^ e.1 * x 1 ^ e.2.1 * x 2 ^ e.2.2 := rfl

private lemma hasGradientAt_lvMonomial (a b c : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    HasGradientAt (lvMonomial (a, b, c))
      (WithLp.toLp 2 ![(a : ℝ) * x 0 ^ (a - 1) * x 1 ^ b * x 2 ^ c,
        (b : ℝ) * x 0 ^ a * x 1 ^ (b - 1) * x 2 ^ c,
        (c : ℝ) * x 0 ^ a * x 1 ^ b * x 2 ^ (c - 1)]) x := by
  have h0 := hasFDerivAt_coord (0 : Fin 3) x
  have h1 := hasFDerivAt_coord (1 : Fin 3) x
  have h2 := hasFDerivAt_coord (2 : Fin 3) x
  refine hasGradientAt_of_hasFDerivAt
    ![(a : ℝ) * x 0 ^ (a - 1) * x 1 ^ b * x 2 ^ c,
      (b : ℝ) * x 0 ^ a * x 1 ^ (b - 1) * x 2 ^ c,
      (c : ℝ) * x 0 ^ a * x 1 ^ b * x 2 ^ (c - 1)]
    (by simpa only [lvMonomial_def] using ((h0.pow a).fun_mul (h1.pow b)).fun_mul (h2.pow c))
    fun v ↦ ?_
  simp only [add_apply, smul_apply, nsmul_eq_mul, smul_eq_mul, PiLp.proj_apply, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

private lemma deriv_coord_mul (e : ℕ) (x d : ℝ) :
    (e : ℝ) * x ^ (e - 1) * (x * d) = x ^ e * ((e : ℝ) * d) := by
  cases e with
  | zero => simp
  | succ m => simp [pow_succ]; ring

private lemma inner_gradient_lvMonomial (e : ℕ × ℕ × ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (gradient (lvMonomial e) x) (lvField x) =
      x 0 ^ e.1 * x 1 ^ e.2.1 * x 2 ^ e.2.2 *
        (((e.2.2 : ℝ) - e.2.1) * x 0 + ((e.1 : ℝ) - e.2.2) * x 1 +
          ((e.2.1 : ℝ) - e.1) * x 2) := by
  have hg := (hasGradientAt_lvMonomial e.1 e.2.1 e.2.2 x).gradient
  change gradient (lvMonomial e) x = _ at hg
  rw [hg, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial, lvField_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  calc
    (x 0 * (x 1 - x 2)) * ((e.1 : ℝ) * x 0 ^ (e.1 - 1) * x 1 ^ e.2.1 * x 2 ^ e.2.2) +
        (x 1 * (x 2 - x 0)) * ((e.2.1 : ℝ) * x 0 ^ e.1 * x 1 ^ (e.2.1 - 1) * x 2 ^ e.2.2) +
        (x 2 * (x 0 - x 1)) * ((e.2.2 : ℝ) * x 0 ^ e.1 * x 1 ^ e.2.1 * x 2 ^ (e.2.2 - 1))
      = ((e.1 : ℝ) * x 0 ^ (e.1 - 1) * (x 0 * (x 1 - x 2))) * x 1 ^ e.2.1 * x 2 ^ e.2.2 +
          x 0 ^ e.1 * ((e.2.1 : ℝ) * x 1 ^ (e.2.1 - 1) * (x 1 * (x 2 - x 0))) * x 2 ^ e.2.2 +
          x 0 ^ e.1 * x 1 ^ e.2.1 * ((e.2.2 : ℝ) * x 2 ^ (e.2.2 - 1) * (x 2 * (x 0 - x 1))) := by
        ring
    _ = (x 0 ^ e.1 * ((e.1 : ℝ) * (x 1 - x 2))) * x 1 ^ e.2.1 * x 2 ^ e.2.2 +
          x 0 ^ e.1 * (x 1 ^ e.2.1 * ((e.2.1 : ℝ) * (x 2 - x 0))) * x 2 ^ e.2.2 +
          x 0 ^ e.1 * x 1 ^ e.2.1 * (x 2 ^ e.2.2 * ((e.2.2 : ℝ) * (x 0 - x 1))) := by
        rw [deriv_coord_mul, deriv_coord_mul, deriv_coord_mul]
    _ = _ := by ring

/-- Exponent list for all 19 non-constant trivariate monomials of degree `≤ 3`. -/
@[expose] def lvExponents3 : Fin 19 → ℕ × ℕ × ℕ :=
  ![(1, 0, 0), (0, 1, 0), (0, 0, 1), (2, 0, 0), (0, 2, 0), (0, 0, 2), (1, 1, 0), (0, 1, 1),
    (1, 0, 1), (3, 0, 0), (0, 3, 0), (0, 0, 3), (2, 1, 0), (1, 2, 0), (0, 2, 1), (0, 1, 2),
    (1, 0, 2), (2, 0, 1), (1, 1, 1)]

/-- Definitional expansion of `lvExponents3`. -/
theorem lvExponents3_def :
    lvExponents3 = ![(1, 0, 0), (0, 1, 0), (0, 0, 1), (2, 0, 0), (0, 2, 0), (0, 0, 2),
      (1, 1, 0), (0, 1, 1), (1, 0, 1), (3, 0, 0), (0, 3, 0), (0, 0, 3), (2, 1, 0), (1, 2, 0),
      (0, 2, 1), (0, 1, 2), (1, 0, 2), (2, 0, 1), (1, 1, 1)] := rfl

/-- Polynomial basis up to degree `3` (`K₃ = 19`). -/
@[expose] def lvBasis3 (i : Fin 19) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  lvMonomial (lvExponents3 i) x

/-- Definitional expansion of `lvBasis3`. -/
theorem lvBasis3_def :
    lvBasis3 = fun i : Fin 19 ↦ fun x ↦ lvMonomial (lvExponents3 i) x := rfl

/-- Pointwise evaluation of `lvBasis3`. -/
@[simp]
theorem lvBasis3_apply (i : Fin 19) (x : EuclideanSpace ℝ (Fin 3)) :
    lvBasis3 i x = lvMonomial (lvExponents3 i) x := rfl

/-- Polynomial basis up to degree `2` (`K₂ = 9`). -/
@[expose] def lvBasis2 (i : Fin 9) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  lvBasis3 (Fin.castLE (by decide) i) x

/-- Definitional expansion of `lvBasis2`. -/
theorem lvBasis2_def :
    lvBasis2 = fun i : Fin 9 ↦ fun x ↦ lvBasis3 (Fin.castLE (by decide) i) x := rfl

/-- Pointwise evaluation of `lvBasis2`. -/
@[simp]
theorem lvBasis2_apply (i : Fin 9) (x : EuclideanSpace ℝ (Fin 3)) :
    lvBasis2 i x = lvBasis3 (Fin.castLE (by decide) i) x := rfl

/-- Polynomial basis of degree `1` (`K₁ = 3`). -/
@[expose] def lvBasis1 (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  lvBasis3 (Fin.castLE (by decide) i) x

/-- Definitional expansion of `lvBasis1`. -/
theorem lvBasis1_def :
    lvBasis1 = fun i : Fin 3 ↦ fun x ↦ lvBasis3 (Fin.castLE (by decide) i) x := rfl

/-- Pointwise evaluation of `lvBasis1`. -/
@[simp]
theorem lvBasis1_apply (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    lvBasis1 i x = lvBasis3 (Fin.castLE (by decide) i) x := rfl

/-- Differentiability of every degree-`≤ 3` basis monomial. -/
theorem differentiableAt_lvBasis3 (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 19) :
    DifferentiableAt ℝ (lvBasis3 i) x :=
  (hasGradientAt_lvMonomial (lvExponents3 i).1 (lvExponents3 i).2.1
    (lvExponents3 i).2.2 x).differentiableAt

/-- Differentiability of every degree-`≤ 2` basis monomial. -/
theorem differentiableAt_lvBasis2 (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 9) :
    DifferentiableAt ℝ (lvBasis2 i) x :=
  differentiableAt_lvBasis3 x (Fin.castLE (by decide) i)

/-- Differentiability of every degree-`1` basis monomial. -/
theorem differentiableAt_lvBasis1 (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    DifferentiableAt ℝ (lvBasis1 i) x :=
  differentiableAt_lvBasis3 x (Fin.castLE (by decide) i)

/-- Coefficient vector of `H₁` in `lvBasis1` (`K₁ = 3`). -/
@[expose] def lvCoeff1_H1 : Fin 3 → ℝ := ![1, 1, 1]

/-- Definitional expansion of `lvCoeff1_H1`. -/
theorem lvCoeff1_H1_def : lvCoeff1_H1 = ![1, 1, 1] := rfl

/-- Coefficient vector of `H₁` in `lvBasis2` (`K₂ = 9`). -/
@[expose] def lvCoeff2_H1 : Fin 9 → ℝ := ![1, 1, 1, 0, 0, 0, 0, 0, 0]

/-- Definitional expansion of `lvCoeff2_H1`. -/
theorem lvCoeff2_H1_def : lvCoeff2_H1 = ![1, 1, 1, 0, 0, 0, 0, 0, 0] := rfl

/-- Coefficient vector of `H₁²` in `lvBasis2` (`K₂ = 9`). -/
@[expose] def lvCoeff2_H1Sq : Fin 9 → ℝ := ![0, 0, 0, 1, 1, 1, 2, 2, 2]

/-- Definitional expansion of `lvCoeff2_H1Sq`. -/
theorem lvCoeff2_H1Sq_def : lvCoeff2_H1Sq = ![0, 0, 0, 1, 1, 1, 2, 2, 2] := rfl

/-- Coefficient vector of `H₁` in `lvBasis3` (`K₃ = 19`). -/
@[expose] def lvCoeff3_H1 : Fin 19 → ℝ :=
  ![1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- Definitional expansion of `lvCoeff3_H1`. -/
theorem lvCoeff3_H1_def :
    lvCoeff3_H1 = ![1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := rfl

/-- Coefficient vector of `H₁²` in `lvBasis3` (`K₃ = 19`). -/
@[expose] def lvCoeff3_H1Sq : Fin 19 → ℝ :=
  ![0, 0, 0, 1, 1, 1, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- Definitional expansion of `lvCoeff3_H1Sq`. -/
theorem lvCoeff3_H1Sq_def :
    lvCoeff3_H1Sq = ![0, 0, 0, 1, 1, 1, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := rfl

/-- Coefficient vector of `H₁³` in `lvBasis3` (`K₃ = 19`). -/
@[expose] def lvCoeff3_H1Cube : Fin 19 → ℝ :=
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 3, 3, 3, 3, 3, 3, 6]

/-- Definitional expansion of `lvCoeff3_H1Cube`. -/
theorem lvCoeff3_H1Cube_def :
    lvCoeff3_H1Cube = ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 3, 3, 3, 3, 3, 3, 6] := rfl

/-- Coefficient vector of `H₂ = xyz` in `lvBasis3` (`K₃ = 19`). -/
@[expose] def lvCoeff3_H2 : Fin 19 → ℝ :=
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

/-- Definitional expansion of `lvCoeff3_H2`. -/
theorem lvCoeff3_H2_def :
    lvCoeff3_H2 = ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] := rfl

private lemma fin_sum_univ_19 (f : Fin 19 → ℝ) :
    ∑ i : Fin 19, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 +
      f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, ← add_assoc]; rfl

private lemma fin_sum_univ_9 (f : Fin 9 → ℝ) :
    ∑ i : Fin 9, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, ← add_assoc]; rfl

/-- `linComb lvBasis1 lvCoeff1_H1` equals `lvH1`. -/
theorem linComb_lvCoeff1_H1 : linComb lvBasis1 lvCoeff1_H1 = lvH1 := by
  ext x; simp [linComb_apply, lvCoeff1_H1_def, lvExponents3_def, Fin.sum_univ_three]

/-- `linComb lvBasis2 lvCoeff2_H1` equals `lvH1`. -/
theorem linComb_lvCoeff2_H1 : linComb lvBasis2 lvCoeff2_H1 = lvH1 := by
  ext x; rw [linComb_apply, fin_sum_univ_9]; simp [lvCoeff2_H1_def, lvExponents3_def]

/-- `linComb lvBasis2 lvCoeff2_H1Sq` equals `fun x ↦ lvH1 x ^ 2`. -/
theorem linComb_lvCoeff2_H1Sq : linComb lvBasis2 lvCoeff2_H1Sq = fun x ↦ lvH1 x ^ 2 := by
  ext x; rw [linComb_apply, fin_sum_univ_9]; simp [lvCoeff2_H1Sq_def, lvExponents3_def]; ring

/-- `linComb lvBasis3 lvCoeff3_H1` equals `lvH1`. -/
theorem linComb_lvCoeff3_H1 : linComb lvBasis3 lvCoeff3_H1 = lvH1 := by
  ext x; rw [linComb_apply, fin_sum_univ_19]; simp [lvCoeff3_H1_def, lvExponents3_def]

/-- `linComb lvBasis3 lvCoeff3_H1Sq` equals `fun x ↦ lvH1 x ^ 2`. -/
theorem linComb_lvCoeff3_H1Sq : linComb lvBasis3 lvCoeff3_H1Sq = fun x ↦ lvH1 x ^ 2 := by
  ext x; rw [linComb_apply, fin_sum_univ_19]; simp [lvCoeff3_H1Sq_def, lvExponents3_def]; ring

/-- `linComb lvBasis3 lvCoeff3_H1Cube` equals `fun x ↦ lvH1 x ^ 3`. -/
theorem linComb_lvCoeff3_H1Cube : linComb lvBasis3 lvCoeff3_H1Cube = fun x ↦ lvH1 x ^ 3 := by
  ext x; rw [linComb_apply, fin_sum_univ_19]; simp [lvCoeff3_H1Cube_def, lvExponents3_def]; ring

/-- `linComb lvBasis3 lvCoeff3_H2` equals `lvH2`. -/
theorem linComb_lvCoeff3_H2 : linComb lvBasis3 lvCoeff3_H2 = lvH2 := by
  ext x; rw [linComb_apply, fin_sum_univ_19]; simp [lvCoeff3_H2_def, lvExponents3_def]

/-- Conservation of `lvH1²` along `lvField`. -/
theorem lvH1Sq_isConservedAlong : IsConservedAlong lvField (fun x ↦ lvH1 x ^ 2) := fun x ↦ by
  have hc : inner ℝ (gradient lvH1 x) (lvField x) = 0 := lvH1_isConservedAlong x
  rw [isConservedAt_def, (hasGradientAt_pow_fn (hasGradientAt_lvH1 x) 2).gradient,
    inner_smul_left, RCLike.conj_to_real, ← gradient_lvH1 x, hc, mul_zero]

/-- Conservation of `lvH1³` along `lvField`. -/
theorem lvH1Cube_isConservedAlong : IsConservedAlong lvField (fun x ↦ lvH1 x ^ 3) := fun x ↦ by
  have hc : inner ℝ (gradient lvH1 x) (lvField x) = 0 := lvH1_isConservedAlong x
  rw [isConservedAt_def, (hasGradientAt_pow_fn (hasGradientAt_lvH1 x) 3).gradient,
    inner_smul_left, RCLike.conj_to_real, ← gradient_lvH1 x, hc, mul_zero]

/-- Submodule of `θ : Fin K → ℝ` such that `linComb b θ` is conserved along `lvField`. -/
@[expose] def lvConservedSubspace {K : ℕ} (b : Fin K → EuclideanSpace ℝ (Fin 3) → ℝ)
    (hb : ∀ x i, DifferentiableAt ℝ (b i) x) : Submodule ℝ (Fin K → ℝ) where
  carrier := {θ | IsConservedAlong lvField (linComb b θ)}
  zero_mem' x := by
    rw [show linComb b 0 = fun _ ↦ 0 from funext (linComb_zero b)]
    exact isConservedAlong_const lvField 0 x
  add_mem' {θ₁ θ₂} h₁ h₂ x := by
    rw [show linComb b (θ₁ + θ₂) = fun y ↦ linComb b θ₁ y + linComb b θ₂ y from
      funext (linComb_add b θ₁ θ₂)]
    exact IsConservedAt.add (DifferentiableAt.fun_sum fun i _ ↦ (hb x i).const_mul (θ₁ i))
      (DifferentiableAt.fun_sum fun i _ ↦ (hb x i).const_mul (θ₂ i)) (h₁ x) (h₂ x)
  smul_mem' c {θ} h x := by
    rw [show linComb b (c • θ) = fun y ↦ c * linComb b θ y from funext (linComb_smul b c θ)]
    exact IsConservedAt.smul (DifferentiableAt.fun_sum fun i _ ↦ (hb x i).const_mul (θ i)) (h x) c

/-- Membership characterization for `lvConservedSubspace`. -/
@[simp]
theorem mem_lvConservedSubspace {K : ℕ} (b : Fin K → EuclideanSpace ℝ (Fin 3) → ℝ)
    (hb : ∀ x i, DifferentiableAt ℝ (b i) x) (θ : Fin K → ℝ) :
    θ ∈ lvConservedSubspace b hb ↔ IsConservedAlong lvField (linComb b θ) := Iff.rfl

/-- Scaling factors `{1, -1, 2}` for the 27-point unisolvent sample set. -/
@[expose] def lvSampleScale : Fin 3 → ℝ := ![1, -1, 2]

/-- Nine base directions for the 27-point unisolvent sample set. -/
@[expose] def lvSampleBase : Fin 9 → EuclideanSpace ℝ (Fin 3) :=
  ![WithLp.toLp 2 ![1, 1, 0], WithLp.toLp 2 ![2, 1, 0], WithLp.toLp 2 ![1, 2, 0],
    WithLp.toLp 2 ![0, 1, 1], WithLp.toLp 2 ![0, 2, 1], WithLp.toLp 2 ![0, 1, 2],
    WithLp.toLp 2 ![1, 0, 1], WithLp.toLp 2 ![1, 0, 2], WithLp.toLp 2 ![2, 0, 1]]

/-- Explicit 27-point unisolvent sample configuration for polynomial bases up to degree `3`. -/
@[expose] def lvSample3 (k : Fin 27) : EuclideanSpace ℝ (Fin 3) :=
  lvSampleScale ⟨k.1 / 9, by omega⟩ • lvSampleBase ⟨k.1 % 9, Nat.mod_lt _ (by decide)⟩

/-- Definitional expansion of `lvSample3`. -/
theorem lvSample3_def :
    lvSample3 = fun k : Fin 27 ↦
      lvSampleScale ⟨k.1 / 9, by omega⟩ • lvSampleBase ⟨k.1 % 9, Nat.mod_lt _ (by decide)⟩ := rfl

private lemma lvSample3_mk (i : Fin 3) (j : Fin 9) :
    lvSample3 ⟨9 * i.1 + j.1, by omega⟩ = lvSampleScale i • lvSampleBase j := by
  have hi : (9 * i.1 + j.1) / 9 = i.1 := by omega
  have hj : (9 * i.1 + j.1) % 9 = j.1 := by omega
  simp [lvSample3_def, hi, hj]

private noncomputable def lvProjDeg2 (θ : Fin 19 → ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  θ 0 * gradProjVec lvField lvBasis3 x 0 + θ 1 * gradProjVec lvField lvBasis3 x 1 +
    θ 2 * gradProjVec lvField lvBasis3 x 2

private noncomputable def lvProjDeg3 (θ : Fin 19 → ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  θ 3 * gradProjVec lvField lvBasis3 x 3 + θ 4 * gradProjVec lvField lvBasis3 x 4 +
    θ 5 * gradProjVec lvField lvBasis3 x 5 + θ 6 * gradProjVec lvField lvBasis3 x 6 +
    θ 7 * gradProjVec lvField lvBasis3 x 7 + θ 8 * gradProjVec lvField lvBasis3 x 8

private noncomputable def lvProjDeg4 (θ : Fin 19 → ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  θ 9 * gradProjVec lvField lvBasis3 x 9 + θ 10 * gradProjVec lvField lvBasis3 x 10 +
    θ 11 * gradProjVec lvField lvBasis3 x 11 + θ 12 * gradProjVec lvField lvBasis3 x 12 +
    θ 13 * gradProjVec lvField lvBasis3 x 13 + θ 14 * gradProjVec lvField lvBasis3 x 14 +
    θ 15 * gradProjVec lvField lvBasis3 x 15 + θ 16 * gradProjVec lvField lvBasis3 x 16 +
    θ 17 * gradProjVec lvField lvBasis3 x 17 + θ 18 * gradProjVec lvField lvBasis3 x 18

private lemma lvSum19_smul (θ : Fin 19 → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    ∑ i : Fin 19, θ i * gradProjVec lvField lvBasis3 (t • x) i =
      t ^ 2 * lvProjDeg2 θ x + t ^ 3 * lvProjDeg3 θ x + t ^ 4 * lvProjDeg4 θ x := by
  have hdeg : ∀ i : Fin 19, gradProjVec lvField lvBasis3 (t • x) i =
      t ^ ((lvExponents3 i).1 + (lvExponents3 i).2.1 + (lvExponents3 i).2.2 + 1) *
        gradProjVec lvField lvBasis3 x i := fun i ↦ by
    simp only [gradProjVec_apply, lvBasis3_def, inner_gradient_lvMonomial, PiLp.smul_apply,
      smul_eq_mul, mul_pow]; ring
  simp only [lvProjDeg2, lvProjDeg3, lvProjDeg4, fin_sum_univ_19, hdeg, lvExponents3_def,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

private lemma fin19_forall {P : Fin 19 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7)
    (h8 : P 8) (h9 : P 9) (h10 : P 10) (h11 : P 11) (h12 : P 12) (h13 : P 13) (h14 : P 14)
    (h15 : P 15) (h16 : P 16) (h17 : P 17) (h18 : P 18) : ∀ k, P k := by
  intro k; fin_cases k <;> assumption

private lemma lv_deg3_ker_eq_coeffs (θ : Fin 19 → ℝ)
    (hG : (gradProjMatrix lvField lvBasis3 lvSample3).mulVec θ = 0) :
    ∃ a b c d : ℝ,
      θ = a • lvCoeff3_H1 + b • lvCoeff3_H1Sq + c • lvCoeff3_H1Cube + d • lvCoeff3_H2 := by
  have hbase : ∀ j : Fin 9, lvProjDeg2 θ (lvSampleBase j) = 0 ∧
      lvProjDeg3 θ (lvSampleBase j) = 0 ∧ lvProjDeg4 θ (lvSampleBase j) = 0 := by
    intro j
    have hrow : ∀ i : Fin 3, lvSampleScale i ^ 2 * lvProjDeg2 θ (lvSampleBase j) +
        lvSampleScale i ^ 3 * lvProjDeg3 θ (lvSampleBase j) +
        lvSampleScale i ^ 4 * lvProjDeg4 θ (lvSampleBase j) = 0 := fun i ↦ by
      have h0 := congrFun hG ⟨9 * i.1 + j.1, by omega⟩
      simp only [Matrix.mulVec, dotProduct, gradProjMatrix_apply, Pi.zero_apply,
        lvSample3_mk i j] at h0
      rw [← lvSum19_smul]; simpa only [gradProjVec_apply, mul_comm] using h0
    have r0 := hrow 0; have r1 := hrow 1; have r2 := hrow 2
    simp only [lvSampleScale, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at r0 r1 r2
    exact ⟨by linarith, by linarith, by linarith⟩
  have e2_0 := (hbase 0).1; have e2_3 := (hbase 3).1
  simp only [lvProjDeg2, gradProjVec_apply, lvBasis3_def, inner_gradient_lvMonomial,
    lvSampleBase, lvExponents3_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at e2_0 e2_3
  norm_num at e2_0 e2_3
  have hθ1 : θ 1 = θ 0 := by linarith
  have hθ2 : θ 2 = θ 0 := by linarith
  have e3_0 := (hbase 0).2.1; have e3_1 := (hbase 1).2.1; have e3_3 := (hbase 3).2.1
  have e3_4 := (hbase 4).2.1; have e3_6 := (hbase 6).2.1; have e3_7 := (hbase 7).2.1
  simp only [lvProjDeg3, gradProjVec_apply, lvBasis3_def, inner_gradient_lvMonomial,
    lvSampleBase, lvExponents3_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at e3_0 e3_1 e3_3 e3_4 e3_6 e3_7
  norm_num at e3_0 e3_1 e3_3 e3_4 e3_6 e3_7
  have hθ4 : θ 4 = θ 3 := by linarith
  have hθ6 : θ 6 = 2 * θ 3 := by linarith
  have hθ5 : θ 5 = θ 3 := by linarith
  have hθ7 : θ 7 = 2 * θ 3 := by linarith
  have hθ8 : θ 8 = 2 * θ 3 := by linarith
  have e4_0 := (hbase 0).2.2; have e4_1 := (hbase 1).2.2; have e4_2 := (hbase 2).2.2
  have e4_3 := (hbase 3).2.2; have e4_4 := (hbase 4).2.2; have e4_5 := (hbase 5).2.2
  have e4_6 := (hbase 6).2.2; have e4_7 := (hbase 7).2.2; have e4_8 := (hbase 8).2.2
  simp only [lvProjDeg4, gradProjVec_apply, lvBasis3_def, inner_gradient_lvMonomial,
    lvSampleBase, lvExponents3_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at e4_0 e4_1 e4_2 e4_3 e4_4 e4_5 e4_6 e4_7 e4_8
  norm_num at e4_0 e4_1 e4_2 e4_3 e4_4 e4_5 e4_6 e4_7 e4_8
  have hθ10 : θ 10 = θ 9 := by linarith [e4_0, e4_1, e4_2]
  have hθ12 : θ 12 = 3 * θ 9 := by linarith [e4_0, e4_1, e4_2]
  have hθ13 : θ 13 = 3 * θ 9 := by linarith [e4_0, e4_1, e4_2]
  have hθ11 : θ 11 = θ 9 := by linarith [e4_3, e4_4, e4_5, hθ10]
  have hθ14 : θ 14 = 3 * θ 9 := by linarith [e4_3, e4_4, e4_5, hθ10]
  have hθ15 : θ 15 = 3 * θ 9 := by linarith [e4_3, e4_4, e4_5, hθ10]
  have hθ16 : θ 16 = 3 * θ 9 := by linarith [e4_6, e4_7, e4_8, hθ11]
  have hθ17 : θ 17 = 3 * θ 9 := by linarith [e4_6, e4_7, e4_8, hθ11]
  refine ⟨θ 0, θ 3, θ 9, θ 18 - 6 * θ 9, ?_⟩
  rw [lvCoeff3_H1_def, lvCoeff3_H1Sq_def, lvCoeff3_H1Cube_def, lvCoeff3_H2_def]
  refine funext (fin19_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  all_goals simp
  all_goals linarith [hθ1, hθ2, hθ4, hθ5, hθ6, hθ7, hθ8, hθ10, hθ11, hθ12, hθ13, hθ14, hθ15,
    hθ16, hθ17]

/-- Linear independence of `{lvCoeff3_H1, lvCoeff3_H1Sq, lvCoeff3_H1Cube, lvCoeff3_H2}` in `ℝ¹⁹`.
-/
theorem lvCoeff3_linearIndependent :
    LinearIndependent ℝ ![lvCoeff3_H1, lvCoeff3_H1Sq, lvCoeff3_H1Cube, lvCoeff3_H2] := by
  rw [Fintype.linearIndependent_iff]; intro g hg i
  have h0 := congrFun hg 0; have h3 := congrFun hg 3
  have h9 := congrFun hg 9; have h18 := congrFun hg 18
  simp only [Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, lvCoeff3_H1_def,
    lvCoeff3_H1Sq_def, lvCoeff3_H1Cube_def, lvCoeff3_H2_def] at h0 h3 h9 h18
  norm_num at h0 h3 h9 h18
  have h3' : g 3 = 0 := by linarith
  fin_cases i; exacts [h0, h3, h9, h3']

/-- Linear independence of `{lvCoeff2_H1, lvCoeff2_H1Sq}` in `ℝ⁹`. -/
theorem lvCoeff2_linearIndependent : LinearIndependent ℝ ![lvCoeff2_H1, lvCoeff2_H1Sq] := by
  rw [Fintype.linearIndependent_iff]; intro g hg i
  have h0 := congrFun hg 0; have h3 := congrFun hg 3
  simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, lvCoeff2_H1_def, lvCoeff2_H1Sq_def] at h0 h3
  norm_num at h0 h3
  fin_cases i; exacts [h0, h3]

/-- Kernel characterization for `K₃ = 19`. -/
theorem lvConservedSubspace3_eq_ker :
    LinearMap.ker (gradProjMatrix lvField lvBasis3 lvSample3).mulVecLin =
      lvConservedSubspace lvBasis3 differentiableAt_lvBasis3 := by
  ext θ
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, mem_lvConservedSubspace,
    gradProjMatrix_mulVec_eq_zero_iff (fun p i ↦ differentiableAt_lvBasis3 (lvSample3 p) i)]
  refine ⟨fun hp ↦ ?_, fun hall p ↦ hall (lvSample3 p)⟩
  have hmul : (gradProjMatrix lvField lvBasis3 lvSample3).mulVec θ = 0 :=
    (gradProjMatrix_mulVec_eq_zero_iff
      (fun p i ↦ differentiableAt_lvBasis3 (lvSample3 p) i) θ).mpr hp
  obtain ⟨a, b, c, d, rfl⟩ := lv_deg3_ker_eq_coeffs θ hmul
  rw [← mem_lvConservedSubspace lvBasis3 differentiableAt_lvBasis3]
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
  · refine Submodule.smul_mem _ a ?_
    rw [mem_lvConservedSubspace, linComb_lvCoeff3_H1]; exact lvH1_isConservedAlong
  · refine Submodule.smul_mem _ b ?_
    rw [mem_lvConservedSubspace, linComb_lvCoeff3_H1Sq]; exact lvH1Sq_isConservedAlong
  · refine Submodule.smul_mem _ c ?_
    rw [mem_lvConservedSubspace, linComb_lvCoeff3_H1Cube]; exact lvH1Cube_isConservedAlong
  · refine Submodule.smul_mem _ d ?_
    rw [mem_lvConservedSubspace, linComb_lvCoeff3_H2]; exact lvH2_isConservedAlong

/-- Degree-`≤ 3` conserved parameter space (`K₃ = 19`) equals
`span {lvCoeff3_H1, lvCoeff3_H1Sq, lvCoeff3_H1Cube, lvCoeff3_H2}`. -/
theorem lvConservedSubspace3_eq_span :
    lvConservedSubspace lvBasis3 differentiableAt_lvBasis3 =
      Submodule.span ℝ {lvCoeff3_H1, lvCoeff3_H1Sq, lvCoeff3_H1Cube, lvCoeff3_H2} := by
  apply le_antisymm
  · intro θ hθ
    rw [← lvConservedSubspace3_eq_ker, LinearMap.mem_ker, Matrix.mulVecLin_apply] at hθ
    obtain ⟨a, b, c, d, rfl⟩ := lv_deg3_ker_eq_coeffs θ hθ
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_ <;>
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · refine Submodule.span_le.mpr ?_; intro θ hθ
    rw [SetLike.mem_coe, ← lvConservedSubspace3_eq_ker, LinearMap.mem_ker, Matrix.mulVecLin_apply,
      gradProjMatrix_mulVec_eq_zero_iff (fun p i ↦ differentiableAt_lvBasis3 (lvSample3 p) i)]
    rcases hθ with rfl | rfl | rfl | rfl
    · intro p; rw [linComb_lvCoeff3_H1]; exact lvH1_isConservedAlong _
    · intro p; rw [linComb_lvCoeff3_H1Sq]; exact lvH1Sq_isConservedAlong _
    · intro p; rw [linComb_lvCoeff3_H1Cube]; exact lvH1Cube_isConservedAlong _
    · intro p; rw [linComb_lvCoeff3_H2]; exact lvH2_isConservedAlong _

/-- Nullity `M₃ = 4` for degree-`≤ 3` polynomials (`K₃ = 19`). -/
theorem lvConservedSubspace3_finrank :
    Module.finrank ℝ (lvConservedSubspace lvBasis3 differentiableAt_lvBasis3) = 4 := by
  rw [lvConservedSubspace3_eq_span]
  have hrange : Set.range ![lvCoeff3_H1, lvCoeff3_H1Sq, lvCoeff3_H1Cube, lvCoeff3_H2] =
      {lvCoeff3_H1, lvCoeff3_H1Sq, lvCoeff3_H1Cube, lvCoeff3_H2} := by
    ext v; refine ⟨fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp, fun h ↦ ?_⟩
    rcases h with rfl | rfl | rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
  rw [← hrange, finrank_span_eq_card lvCoeff3_linearIndependent, Fintype.card_fin]

/-- Nullity of `gradProjMatrix lvField lvBasis3 lvSample3` is `M₃ = 4`. -/
theorem gradProjMatrix_lv3_nullity :
    Module.finrank ℝ (LinearMap.ker (gradProjMatrix lvField lvBasis3 lvSample3).mulVecLin) = 4 := by
  rw [lvConservedSubspace3_eq_ker, lvConservedSubspace3_finrank]

/-- Rank of `gradProjMatrix lvField lvBasis3 lvSample3` is `15 = 19 - 4`. -/
theorem gradProjMatrix_lv3_rank :
    (gradProjMatrix lvField lvBasis3 lvSample3).rank = 15 := by
  have h := finrank_ker_gradProjMatrix_add_rank lvField lvBasis3 lvSample3
  rw [gradProjMatrix_lv3_nullity] at h; omega

private noncomputable def extendPrefix {k : ℕ} (θ : Fin k → ℝ) : Fin 19 → ℝ :=
  fun i ↦ if h : i.1 < k then θ ⟨i.1, h⟩ else 0

private lemma linComb_extend2 (θ : Fin 9 → ℝ) :
    linComb lvBasis3 (extendPrefix θ) = linComb lvBasis2 θ := by
  ext x; simp only [linComb_apply]; rw [fin_sum_univ_19, fin_sum_univ_9]
  simp [extendPrefix, lvBasis2_apply]

private lemma linComb_extend1 (θ : Fin 3 → ℝ) :
    linComb lvBasis3 (extendPrefix θ) = linComb lvBasis1 θ := by
  ext x; simp only [linComb_apply]; rw [fin_sum_univ_19, Fin.sum_univ_three]
  simp [extendPrefix, lvBasis1_apply]

private lemma prefix_eq_ker {k : ℕ} (b : Fin k → EuclideanSpace ℝ (Fin 3) → ℝ)
    (hb : ∀ x i, DifferentiableAt ℝ (b i) x) (θext : (Fin k → ℝ) → Fin 19 → ℝ)
    (hext : ∀ θ, linComb lvBasis3 (θext θ) = linComb b θ) :
    LinearMap.ker (gradProjMatrix lvField b lvSample3).mulVecLin =
      lvConservedSubspace b hb := by
  ext θ
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, mem_lvConservedSubspace,
    gradProjMatrix_mulVec_eq_zero_iff (fun p i ↦ hb (lvSample3 p) i)]
  refine ⟨fun hp x ↦ ?_, fun hall p ↦ hall (lvSample3 p)⟩
  have hker3 : θext θ ∈ LinearMap.ker (gradProjMatrix lvField lvBasis3 lvSample3).mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply,
      gradProjMatrix_mulVec_eq_zero_iff (fun p i ↦ differentiableAt_lvBasis3 (lvSample3 p) i)]
    intro p; rw [hext]; exact hp p
  rw [lvConservedSubspace3_eq_ker] at hker3
  rw [← hext]; exact hker3 x

/-- Kernel characterization for `K₂ = 9`. -/
theorem lvConservedSubspace2_eq_ker :
    LinearMap.ker (gradProjMatrix lvField lvBasis2 lvSample3).mulVecLin =
      lvConservedSubspace lvBasis2 differentiableAt_lvBasis2 :=
  prefix_eq_ker lvBasis2 differentiableAt_lvBasis2 extendPrefix linComb_extend2

/-- Degree-`≤ 2` conserved parameter space (`K₂ = 9`) equals `span {lvCoeff2_H1, lvCoeff2_H1Sq}`. -/
theorem lvConservedSubspace2_eq_span :
    lvConservedSubspace lvBasis2 differentiableAt_lvBasis2 =
      Submodule.span ℝ {lvCoeff2_H1, lvCoeff2_H1Sq} := by
  apply le_antisymm
  · intro θ hθ
    have hθ3 : extendPrefix θ ∈
        lvConservedSubspace lvBasis3 differentiableAt_lvBasis3 := fun x ↦ by
      rw [linComb_extend2]; exact hθ x
    rw [← lvConservedSubspace3_eq_ker, LinearMap.mem_ker, Matrix.mulVecLin_apply] at hθ3
    obtain ⟨a, b, c, d, heq⟩ := lv_deg3_ker_eq_coeffs (extendPrefix θ) hθ3
    have h9 := congrFun heq 9; have h18 := congrFun heq 18
    simp only [extendPrefix, Pi.add_apply, Pi.smul_apply, smul_eq_mul, lvCoeff3_H1_def,
      lvCoeff3_H1Sq_def, lvCoeff3_H1Cube_def, lvCoeff3_H2_def, Matrix.cons_val] at h9 h18
    norm_num at h9 h18
    have hc : c = 0 := by linarith
    have hd : d = 0 := by linarith
    have hθ_eq : θ = a • lvCoeff2_H1 + b • lvCoeff2_H1Sq := by
      ext i
      have hi := congrFun heq (Fin.castLE (by decide) i)
      dsimp only [extendPrefix, Fin.val_castLE] at hi
      split_ifs at hi with hlt
      · fin_cases i <;>
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hc, hd, zero_mul, add_zero,
            lvCoeff2_H1_def, lvCoeff2_H1Sq_def, lvCoeff3_H1_def, lvCoeff3_H1Sq_def,
            lvCoeff3_H1Cube_def, lvCoeff3_H2_def] at hi ⊢ <;>
          norm_num at hi ⊢ <;> linarith
      · exact absurd i.isLt hlt
    rw [hθ_eq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · refine Submodule.span_le.mpr ?_; intro θ hθ
    rw [SetLike.mem_coe, mem_lvConservedSubspace]
    rcases hθ with rfl | rfl
    · rw [linComb_lvCoeff2_H1]; exact lvH1_isConservedAlong
    · rw [linComb_lvCoeff2_H1Sq]; exact lvH1Sq_isConservedAlong

/-- Nullity `M₂ = 2` for degree-`≤ 2` polynomials (`K₂ = 9`). -/
theorem lvConservedSubspace2_finrank :
    Module.finrank ℝ (lvConservedSubspace lvBasis2 differentiableAt_lvBasis2) = 2 := by
  rw [lvConservedSubspace2_eq_span]
  have hrange : Set.range ![lvCoeff2_H1, lvCoeff2_H1Sq] = {lvCoeff2_H1, lvCoeff2_H1Sq} := by
    ext v; exact ⟨fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp,
      fun h ↦ by rcases h with rfl | rfl; exacts [⟨0, rfl⟩, ⟨1, rfl⟩]⟩
  rw [← hrange, finrank_span_eq_card lvCoeff2_linearIndependent, Fintype.card_fin]

/-- Nullity of `gradProjMatrix lvField lvBasis2 lvSample3` is `M₂ = 2`. -/
theorem gradProjMatrix_lv2_nullity :
    Module.finrank ℝ (LinearMap.ker (gradProjMatrix lvField lvBasis2 lvSample3).mulVecLin) = 2 := by
  rw [lvConservedSubspace2_eq_ker, lvConservedSubspace2_finrank]

/-- Rank of `gradProjMatrix lvField lvBasis2 lvSample3` is `7 = 9 - 2`. -/
theorem gradProjMatrix_lv2_rank : (gradProjMatrix lvField lvBasis2 lvSample3).rank = 7 := by
  have h := finrank_ker_gradProjMatrix_add_rank lvField lvBasis2 lvSample3
  rw [gradProjMatrix_lv2_nullity] at h; omega

/-- `H₂ = xyz` does not lie in the span of degree-`≤ 2` polynomials (`K₂ = 9`). -/
theorem lvH2_not_in_deg2_span : ¬ ∃ θ : Fin 9 → ℝ, ∀ x, linComb lvBasis2 θ x = lvH2 x := by
  rintro ⟨θ, hθ⟩
  have h1 := hθ (WithLp.toLp 2 ![1, 1, 1])
  have hm1 := hθ (WithLp.toLp 2 ![-1, -1, -1])
  have h2 := hθ (WithLp.toLp 2 ![2, 2, 2])
  simp only [linComb_apply, fin_sum_univ_9, lvBasis2_apply, lvBasis3_apply, lvMonomial_apply,
    lvExponents3_def, lvH2_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at h1 hm1 h2
  norm_num at h1 hm1 h2; linarith

/-- Functional rank of `{H₁}` is `1` everywhere. -/
theorem rank_gradMatrix_lv1_eq_one (x : EuclideanSpace ℝ (Fin 3)) :
    (gradMatrix ![lvH1] x).rank = 1 := by
  refine le_antisymm (by simpa using (gradMatrix ![lvH1] x).rank_le_width) ?_
  refine rank_pos_of_mulVec_ne_zero (gradMatrix ![lvH1] x) ![1] fun h ↦ ?_
  have h0 := congrFun h 0
  simp only [Matrix.mulVec, dotProduct, gradMatrix_apply, Fin.sum_univ_one, Matrix.cons_val_zero,
    mul_one, Pi.zero_apply] at h0
  change gradient lvH1 x 0 = 0 at h0
  rw [gradient_lvH1] at h0
  norm_num at h0

/-- Functional rank of `{H₁, H₁²}` is `1` everywhere. -/
theorem rank_gradMatrix_lv2_eq_one (x : EuclideanSpace ℝ (Fin 3)) :
    (gradMatrix ![lvH1, fun y ↦ lvH1 y ^ 2] x).rank = 1 := by
  have hgrad_sq : gradient (fun y ↦ lvH1 y ^ 2) x = (2 * lvH1 x) • gradient lvH1 x := by
    have h := (hasGradientAt_pow_fn (hasGradientAt_lvH1 x) 2).gradient
    rw [gradient_lvH1]
    simpa [pow_one] using h
  have hrange : LinearMap.range (gradMatrix ![lvH1, fun y ↦ lvH1 y ^ 2] x).mulVecLin =
      LinearMap.range (gradMatrix ![lvH1] x).mulVecLin := by
    ext v; simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]; constructor
    · rintro ⟨w, rfl⟩; refine ⟨![w 0 + (2 * lvH1 x) * w 1], ?_⟩; ext i
      simp only [Matrix.mulVec, dotProduct, gradMatrix_apply, Fin.sum_univ_two, Fin.sum_univ_one,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have hgi : gradient (fun y ↦ lvH1 y ^ 2) x i = (2 * lvH1 x) * gradient lvH1 x i := by
        simpa [PiLp.smul_apply, smul_eq_mul] using
          congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u.ofLp i) hgrad_sq
      change gradient lvH1 x i * (w 0 + 2 * lvH1 x * w 1) =
        gradient lvH1 x i * w 0 + gradient (fun y ↦ lvH1 y ^ 2) x i * w 1
      rw [hgi]; ring
    · rintro ⟨w, rfl⟩; refine ⟨![w 0, 0], ?_⟩; ext i
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [Matrix.rank, hrange]
  exact rank_gradMatrix_lv1_eq_one x

/-- Kernel characterization for `K₁ = 3`. -/
theorem lvConservedSubspace1_eq_ker :
    LinearMap.ker (gradProjMatrix lvField lvBasis1 lvSample3).mulVecLin =
      lvConservedSubspace lvBasis1 differentiableAt_lvBasis1 :=
  prefix_eq_ker lvBasis1 differentiableAt_lvBasis1 extendPrefix linComb_extend1

/-- Degree-`1` conserved parameter space (`K₁ = 3`) equals `span {lvCoeff1_H1}`. -/
theorem lvConservedSubspace1_eq_span :
    lvConservedSubspace lvBasis1 differentiableAt_lvBasis1 = Submodule.span ℝ {lvCoeff1_H1} := by
  apply le_antisymm
  · intro θ hθ
    have hθ3 : extendPrefix θ ∈
        lvConservedSubspace lvBasis3 differentiableAt_lvBasis3 := fun x ↦ by
      rw [linComb_extend1]; exact hθ x
    rw [← lvConservedSubspace3_eq_ker, LinearMap.mem_ker, Matrix.mulVecLin_apply] at hθ3
    obtain ⟨a, b, c, d, heq⟩ := lv_deg3_ker_eq_coeffs (extendPrefix θ) hθ3
    have h3 := congrFun heq 3; have h9 := congrFun heq 9; have h18 := congrFun heq 18
    simp only [extendPrefix, Pi.add_apply, Pi.smul_apply, smul_eq_mul, lvCoeff3_H1_def,
      lvCoeff3_H1Sq_def, lvCoeff3_H1Cube_def, lvCoeff3_H2_def, Matrix.cons_val] at h3 h9 h18
    norm_num at h3 h9 h18
    have hb : b = 0 := by linarith
    have hc : c = 0 := by linarith
    have hd : d = 0 := by linarith
    have hθ_eq : θ = a • lvCoeff1_H1 := by
      ext i
      have hi := congrFun heq (Fin.castLE (by decide) i)
      dsimp only [extendPrefix, Fin.val_castLE] at hi
      split_ifs at hi with hlt
      · fin_cases i <;>
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hb, hc, hd, zero_mul, add_zero,
            lvCoeff1_H1_def, lvCoeff3_H1_def, lvCoeff3_H1Sq_def, lvCoeff3_H1Cube_def,
            lvCoeff3_H2_def] at hi ⊢ <;>
          norm_num at hi ⊢ <;> linarith
      · exact absurd i.isLt hlt
    rw [hθ_eq]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · refine Submodule.span_le.mpr ?_; rintro θ rfl
    rw [SetLike.mem_coe, mem_lvConservedSubspace, linComb_lvCoeff1_H1]; exact lvH1_isConservedAlong

/-- Nullity `M₁ = 1` for degree-`1` polynomials (`K₁ = 3`). -/
theorem lvConservedSubspace1_finrank :
    Module.finrank ℝ (lvConservedSubspace lvBasis1 differentiableAt_lvBasis1) = 1 := by
  rw [lvConservedSubspace1_eq_span, finrank_span_singleton]
  intro h; have h0 := congrFun h 0; norm_num [lvCoeff1_H1_def] at h0

/-- Nullity of `gradProjMatrix lvField lvBasis1 lvSample3` is `M₁ = 1`. -/
theorem gradProjMatrix_lv1_nullity :
    Module.finrank ℝ (LinearMap.ker (gradProjMatrix lvField lvBasis1 lvSample3).mulVecLin) = 1 := by
  rw [lvConservedSubspace1_eq_ker, lvConservedSubspace1_finrank]

/-- Rank of `gradProjMatrix lvField lvBasis1 lvSample3` is `2 = 3 - 1`. -/
theorem gradProjMatrix_lv1_rank : (gradProjMatrix lvField lvBasis1 lvSample3).rank = 2 := by
  have h := finrank_ker_gradProjMatrix_add_rank lvField lvBasis1 lvSample3
  rw [gradProjMatrix_lv1_nullity] at h; omega

/-- `H₂ = xyz` does not lie in the span of degree-`1` polynomials (`K₁ = 3`). -/
theorem lvH2_not_in_deg1_span : ¬ ∃ θ : Fin 3 → ℝ, ∀ x, linComb lvBasis1 θ x = lvH2 x := by
  rintro ⟨θ, hθ⟩; apply lvH2_not_in_deg2_span
  refine ⟨fun i ↦ if h : i.1 < 3 then θ ⟨i.1, h⟩ else 0, fun x ↦ ?_⟩
  rw [← hθ x]; simp only [linComb_apply, fin_sum_univ_9, Fin.sum_univ_three, lvBasis2_apply,
    lvBasis1_apply, lvBasis3_apply]; norm_num

/-- Functional rank identity: `{H₁, H₁², H₁³, H₂}` has the same gradient rank as `{H₁, H₂}`. -/
theorem rank_gradMatrix_lv4_eq (x : EuclideanSpace ℝ (Fin 3)) :
    (gradMatrix ![lvH1, fun y ↦ lvH1 y ^ 2, fun y ↦ lvH1 y ^ 3, lvH2] x).rank =
      (gradMatrix ![lvH1, lvH2] x).rank := by
  have hgrad2 : gradient (fun y ↦ lvH1 y ^ 2) x = (2 * lvH1 x) • gradient lvH1 x := by
    have h := (hasGradientAt_pow_fn (hasGradientAt_lvH1 x) 2).gradient
    rw [gradient_lvH1]
    simpa [pow_one] using h
  have hgrad3 : gradient (fun y ↦ lvH1 y ^ 3) x = (3 * lvH1 x ^ 2) • gradient lvH1 x := by
    have h := (hasGradientAt_pow_fn (hasGradientAt_lvH1 x) 3).gradient
    rw [gradient_lvH1]
    simpa using h
  have hrange : LinearMap.range
        (gradMatrix ![lvH1, fun y ↦ lvH1 y ^ 2, fun y ↦ lvH1 y ^ 3, lvH2] x).mulVecLin =
      LinearMap.range (gradMatrix ![lvH1, lvH2] x).mulVecLin := by
    ext v; simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]; constructor
    · rintro ⟨w, rfl⟩; refine ⟨![w 0 + 2 * lvH1 x * w 1 + 3 * lvH1 x ^ 2 * w 2, w 3], ?_⟩; ext i
      simp only [Matrix.mulVec, dotProduct, gradMatrix_apply, Fin.sum_univ_four, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hg2i : gradient (fun y ↦ lvH1 y ^ 2) x i = 2 * lvH1 x * gradient lvH1 x i := by
        simpa [PiLp.smul_apply, smul_eq_mul] using
          congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u.ofLp i) hgrad2
      have hg3i : gradient (fun y ↦ lvH1 y ^ 3) x i = 3 * lvH1 x ^ 2 * gradient lvH1 x i := by
        simpa [PiLp.smul_apply, smul_eq_mul] using
          congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u.ofLp i) hgrad3
      change gradient lvH1 x i * (w 0 + 2 * lvH1 x * w 1 + 3 * lvH1 x ^ 2 * w 2) +
          gradient lvH2 x i * w 3 =
        gradient lvH1 x i * w 0 + gradient (fun y ↦ lvH1 y ^ 2) x i * w 1 +
          gradient (fun y ↦ lvH1 y ^ 3) x i * w 2 + gradient lvH2 x i * w 3
      rw [hg2i, hg3i]; ring
    · rintro ⟨w, rfl⟩; refine ⟨![w 0, 0, 0, w 1], ?_⟩; ext i
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two]
  rw [Matrix.rank, Matrix.rank, hrange]

/-- The 4 conserved polynomials `{H₁, H₁², H₁³, H₂}` have gradient-matrix rank `≤ 2`. -/
theorem rank_gradMatrix_lv4_le_two (x : EuclideanSpace ℝ (Fin 3)) :
    (gradMatrix ![lvH1, fun y ↦ lvH1 y ^ 2, fun y ↦ lvH1 y ^ 3, lvH2] x).rank ≤ 2 := by
  rw [rank_gradMatrix_lv4_eq]; simpa using (gradMatrix ![lvH1, lvH2] x).rank_le_width

/-- Off the degenerate locus, `{H₁, H₁², H₁³, H₂}` has exact functional rank `c = 2`. -/
theorem rank_gradMatrix_lv4_eq_two {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x 0 * x 1 ≠ x 1 * x 2 ∨ x 1 * x 2 ≠ x 2 * x 0) :
    (gradMatrix ![lvH1, fun y ↦ lvH1 y ^ 2, fun y ↦ lvH1 y ^ 3, lvH2] x).rank = 2 := by
  rw [rank_gradMatrix_lv4_eq]; exact rank_gradMatrix_lv_eq_two hx

/-- At `(1, 2, 3)`, the 4 conserved polynomials `{H₁, H₁², H₁³, H₂}` have functional rank `2`. -/
theorem rank_gradMatrix_lv4_at_123 :
    (gradMatrix ![lvH1, fun y ↦ lvH1 y ^ 2, fun y ↦ lvH1 y ^ 3, lvH2]
      (WithLp.toLp 2 ![1, 2, 3])).rank = 2 :=
  rank_gradMatrix_lv4_eq_two (Or.inl (by norm_num))

end LotkaVolterraPolynomialSweep

end Papers.arxiv_2305_19525
