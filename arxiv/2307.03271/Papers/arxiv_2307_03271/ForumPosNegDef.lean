module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. R. Mirotin, "On the spectra of
   multidimensional normal discrete Hausdorff operators", arXiv:2307.03271,
   https://arxiv.org/abs/2307.03271. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03271.ForumSpectral

import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Spectra of Positive- and Negative-Definite Discrete Hausdorff Operators (`[Forum]` Cors 7 & 8)

This module proves `[Forum, Corollary 7]` (positive-definite `A(k)`) and
`[Forum, Corollary 8]` (negative-definite `A(k)` for `d ≥ 1`), together with the block Schur
determinant identity `det_smul_one_add_smul_octantPermMatrix`.
-/

public section

open Filter MeasureTheory Set ContinuousLinearMap
open scoped ENNReal NNReal Topology InnerProductSpace Matrix ComplexConjugate Pointwise

namespace Papers.arxiv_2307_03271

section PositiveAndNegativeDefinite

/-- Matrix representing the antipodal hyperoctant flip `J_oct = octantPermCLM (fun _ ↦ false)`. -/
noncomputable def octantPermMatrix (d : ℕ) : Matrix (Octant d) (Octant d) ℂ :=
  fun σ τ ↦ if τ = (fun r ↦ !σ r) then 1 else 0

/-- Evaluation of `octantPermMatrix`. -/
@[simp]
theorem octantPermMatrix_apply {d : ℕ} (σ τ : Octant d) :
    octantPermMatrix d σ τ = if τ = (fun r ↦ !σ r) then 1 else 0 := by
  unfold octantPermMatrix
  rfl

/-- `Matrix.toEuclideanLin (octantPermMatrix d)` equals `octantPermCLM (fun _ ↦ false)`. -/
theorem toEuclideanLin_octantPermMatrix (d : ℕ) :
    (Matrix.toEuclideanLin (octantPermMatrix d) :
        EuclideanSpace ℂ (Octant d) →ₗ[ℂ] EuclideanSpace ℂ (Octant d)).toContinuousLinearMap =
      octantPermCLM (fun _ : Fin d ↦ false) := by
  ext v σ
  simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply, octantPermCLM_apply]
  change (∑ τ : Octant d, octantPermMatrix d σ τ * v τ) = v fun r ↦ (σ r == false)
  let σbar : Octant d := fun r ↦ !σ r
  rw [Finset.sum_eq_single σbar]
  · simp only [octantPermMatrix_apply, ↓reduceIte, one_mul, σbar]
    refine congrArg v.ofLp (funext fun r ↦ ?_)
    cases σ r <;> rfl
  · intro τ _ hne
    have hne' : τ ≠ fun r ↦ !σ r := hne
    simp [octantPermMatrix_apply, hne']
  · intro hmem
    exact absurd (Finset.mem_univ σbar) hmem

/-- **Block Schur determinant formula for `α • 1 + β • J_oct`**: when `d ≥ 1`,
`det (α • 1 + β • octantPermMatrix d) = ((α + β) * (α - β)) ^ (2 ^ (d - 1))`. -/
theorem det_smul_one_add_smul_octantPermMatrix {d : ℕ} [NeZero d] (α β : ℂ) :
    (α • (1 : Matrix (Octant d) (Octant d) ℂ) + β • octantPermMatrix d).det =
      ((α + β) * (α - β)) ^ (2 ^ (d - 1)) := by
  let i₀ : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
  let HalfOctant := {σ : Octant d // σ i₀ = true}
  let halfEquiv : HalfOctant ⊕ HalfOctant ≃ Octant d :=
    { toFun := Sum.elim Subtype.val (fun σ r ↦ !(σ.1 r))
      invFun := fun τ ↦ if h : τ i₀ = true then Sum.inl ⟨τ, h⟩
        else Sum.inr ⟨fun r ↦ !(τ r), by
          have hf : τ i₀ = false := Bool.eq_false_iff.mpr h
          simp [hf]⟩
      left_inv := fun x ↦ by
        rcases x with σ | σ
        · simp [σ.2]
        · have hnot : ¬ ((!(σ.1 i₀)) = true) := by simp [σ.2]
          dsimp only [Sum.elim]
          by_cases hcond : (!(σ.1 i₀)) = true
          · exact absurd hcond hnot
          · simp [hcond]
      right_inv := fun τ ↦ by
        by_cases h : τ i₀ = true
        · simp [h]
        · simp [h] }
  have hcard_half : Fintype.card HalfOctant = 2 ^ (d - 1) := by
    have hsum := Fintype.card_congr halfEquiv
    rw [Fintype.card_sum, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hsum
    have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by
      have hd : d = (d - 1) + 1 := (Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne d))).symm
      conv_lhs => rw [hd, pow_succ']
    omega
  let M : Matrix (Octant d) (Octant d) ℂ :=
    α • (1 : Matrix (Octant d) (Octant d) ℂ) + β • octantPermMatrix d
  have hsub : M.submatrix halfEquiv halfEquiv =
      Matrix.fromBlocks (α • (1 : Matrix HalfOctant HalfOctant ℂ))
        (β • (1 : Matrix HalfOctant HalfOctant ℂ))
        (β • (1 : Matrix HalfOctant HalfOctant ℂ))
        (α • (1 : Matrix HalfOctant HalfOctant ℂ)) := by
    ext x y
    rcases x with σ | σ <;> rcases y with τ | τ
    · have hneq : τ.1 ≠ (fun r ↦ !(σ.1 r)) := fun h ↦ by
        have h0 := congrFun h i₀
        simp [σ.2, τ.2] at h0
      simp only [Matrix.submatrix_apply, halfEquiv, Equiv.coe_fn_mk, Sum.elim_inl,
        Matrix.fromBlocks_apply₁₁, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        octantPermMatrix_apply, smul_eq_mul, M, ite_eq_right_iff.mpr fun h ↦ absurd h hneq,
        mul_zero, add_zero]
      by_cases hst : σ = τ
      · subst hst; simp
      · have hval : σ.1 ≠ τ.1 := fun h ↦ hst (Subtype.ext h)
        simp [hst, hval]
    · have hneq1 : σ.1 ≠ (fun r ↦ !(τ.1 r)) := fun h ↦ by
        have h0 := congrFun h i₀
        simp [σ.2, τ.2] at h0
      have heq2 : ((fun r ↦ !(τ.1 r)) = fun r ↦ !(σ.1 r)) ↔ σ = τ := by
        constructor
        · intro h
          ext r
          exact (Bool.not_inj (congrFun h r)).symm
        · rintro rfl; rfl
      simp only [Matrix.submatrix_apply, halfEquiv, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr,
        Matrix.fromBlocks_apply₁₂, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        octantPermMatrix_apply, smul_eq_mul, M, ite_eq_right_iff.mpr fun h ↦ absurd h hneq1,
        mul_zero, zero_add, heq2]
    · have hneq1 : (fun r ↦ !(σ.1 r)) ≠ τ.1 := fun h ↦ by
        have h0 := congrFun h i₀
        simp [σ.2, τ.2] at h0
      have heq2 : (τ.1 = fun r ↦ !(!(σ.1 r))) ↔ σ = τ := by
        constructor
        · intro h
          ext r
          have h' := congrFun h r
          simp only [Bool.not_not] at h'
          exact h'.symm
        · rintro rfl
          ext r
          simp
      simp only [Matrix.submatrix_apply, halfEquiv, Equiv.coe_fn_mk, Sum.elim_inr, Sum.elim_inl,
        Matrix.fromBlocks_apply₂₁, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        octantPermMatrix_apply, smul_eq_mul, M, ite_eq_right_iff.mpr fun h ↦ absurd h hneq1,
        mul_zero, zero_add, heq2]
    · have heq1 : ((fun r ↦ !(σ.1 r)) = fun r ↦ !(τ.1 r)) ↔ σ = τ := by
        constructor
        · intro h
          ext r
          exact Bool.not_inj (congrFun h r)
        · rintro rfl; rfl
      have hneq2 : (fun r ↦ !(τ.1 r)) ≠ fun r ↦ !(!(σ.1 r)) := fun h ↦ by
        have h0 := congrFun h i₀
        simp [σ.2, τ.2] at h0
      simp only [Matrix.submatrix_apply, halfEquiv, Equiv.coe_fn_mk, Sum.elim_inr,
        Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        octantPermMatrix_apply, smul_eq_mul, M, ite_eq_right_iff.mpr fun h ↦ absurd h hneq2,
        mul_zero, add_zero, heq1]
  let L : Matrix (HalfOctant ⊕ HalfOctant) (HalfOctant ⊕ HalfOctant) ℂ :=
    Matrix.fromBlocks 1 1 0 1
  let R : Matrix (HalfOctant ⊕ HalfOctant) (HalfOctant ⊕ HalfOctant) ℂ :=
    Matrix.fromBlocks 1 (-1) 0 1
  have hL_det : L.det = 1 := by
    simp [L]
  have hR_det : R.det = 1 := by
    simp [R]
  have hLR : L * M.submatrix halfEquiv halfEquiv * R =
      Matrix.fromBlocks ((α + β) • (1 : Matrix HalfOctant HalfOctant ℂ))
        0 (β • (1 : Matrix HalfOctant HalfOctant ℂ))
        ((α - β) • (1 : Matrix HalfOctant HalfOctant ℂ)) := by
    rw [hsub]
    dsimp only [L, R]
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, zero_add,
      add_zero, Matrix.mul_neg, ← add_smul]
    congr 1
    · rw [add_comm β α, neg_add_cancel]
    · rw [add_comm (-(β • (1 : Matrix HalfOctant HalfOctant ℂ))) (α • _),
        ← sub_eq_add_neg, ← sub_smul]
  have hdet_mul := congrArg Matrix.det hLR
  rw [Matrix.det_mul, Matrix.det_mul, hL_det, hR_det, one_mul, mul_one,
    Matrix.det_submatrix_equiv_self halfEquiv M, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_smul, Matrix.det_smul, Matrix.det_one, mul_one, mul_one, hcard_half,
    ← mul_pow] at hdet_mul
  exact hdet_mul

private lemma forall_eps_norm_mul_lt_iff {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℂ} {lam : ℂ}
    (hfb : ∃ Cf, ∀ s, ‖f s‖ ≤ Cf) (hgb : ∃ Cg, ∀ s, ‖g s‖ ≤ Cg) :
    (∀ ε > 0, ∃ s, ‖lam - f s‖ * ‖lam - g s‖ < ε) ↔
      lam ∈ closure (Set.range f) ∨ lam ∈ closure (Set.range g) := by
  constructor
  · intro hinf
    have hex : ∀ n : ℕ, ∃ s : EuclideanSpace ℝ (Fin d),
        ‖lam - f s‖ * ‖lam - g s‖ < ((n : ℝ) + 1)⁻¹ ^ 2 := fun n ↦
      hinf (((n : ℝ) + 1)⁻¹ ^ 2) (by positivity)
    choose s hs using hex
    by_cases hf_inf : ∀ N : ℕ, ∃ n ≥ N, ‖lam - f (s n)‖ < ((n : ℝ) + 1)⁻¹
    · left
      rw [Metric.mem_closure_range_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      rw [one_div] at hN
      obtain ⟨n, hn_ge, hn_lt⟩ := hf_inf N
      refine ⟨s n, ?_⟩
      rw [dist_eq_norm]
      have h1 : ((n : ℝ) + 1)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ :=
        inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hn_ge 1)
      linarith
    · right
      push Not at hf_inf
      obtain ⟨N, hN⟩ := hf_inf
      rw [Metric.mem_closure_range_iff]
      intro ε hε
      obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
      rw [one_div] at hM
      let n := max N M
      have hfn : ((n : ℝ) + 1)⁻¹ ≤ ‖lam - f (s n)‖ := hN n (le_max_left N M)
      have hgn : ‖lam - g (s n)‖ < ((n : ℝ) + 1)⁻¹ := by
        by_contra hge
        push Not at hge
        have hprod := mul_le_mul hfn hge (by positivity) (norm_nonneg _)
        rw [← sq] at hprod
        exact (hs n).not_ge hprod
      refine ⟨s n, ?_⟩
      rw [dist_eq_norm]
      have h1 : ((n : ℝ) + 1)⁻¹ ≤ ((M : ℝ) + 1)⁻¹ :=
        inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right (le_max_right N M) 1)
      linarith
  · rintro (hf | hg) ε hε
    · obtain ⟨Cg, hCg⟩ := hgb
      rw [Metric.mem_closure_range_iff] at hf
      let δ := ε / (‖lam‖ + Cg + 1)
      obtain ⟨s, hs⟩ := hf δ (by
        have hpos : 0 ≤ Cg := (norm_nonneg (g 0)).trans (hCg 0)
        positivity)
      refine ⟨s, ?_⟩
      rw [dist_eq_norm] at hs
      have hgs : ‖lam - g s‖ ≤ ‖lam‖ + Cg :=
        (norm_sub_le lam (g s)).trans (add_le_add le_rfl (hCg s))
      calc ‖lam - f s‖ * ‖lam - g s‖
          ≤ ‖lam - f s‖ * (‖lam‖ + Cg) := mul_le_mul_of_nonneg_left hgs (norm_nonneg _)
        _ ≤ δ * (‖lam‖ + Cg) := mul_le_mul_of_nonneg_right hs.le (by
            have hpos : 0 ≤ Cg := (norm_nonneg (g 0)).trans (hCg 0)
            positivity)
        _ < δ * (‖lam‖ + Cg + 1) := mul_lt_mul_of_pos_left (by linarith) (by
            have hpos : 0 ≤ Cg := (norm_nonneg (g 0)).trans (hCg 0)
            positivity)
        _ = ε := by
            have hpos : 0 ≤ Cg := (norm_nonneg (g 0)).trans (hCg 0)
            dsimp only [δ]
            field_simp [show ‖lam‖ + Cg + 1 ≠ 0 by positivity]
    · obtain ⟨Cf, hCf⟩ := hfb
      rw [Metric.mem_closure_range_iff] at hg
      let δ := ε / (‖lam‖ + Cf + 1)
      obtain ⟨s, hs⟩ := hg δ (by
        have hpos : 0 ≤ Cf := (norm_nonneg (f 0)).trans (hCf 0)
        positivity)
      refine ⟨s, ?_⟩
      rw [dist_eq_norm] at hs
      have hfs : ‖lam - f s‖ ≤ ‖lam‖ + Cf :=
        (norm_sub_le lam (f s)).trans (add_le_add le_rfl (hCf s))
      calc ‖lam - f s‖ * ‖lam - g s‖
          ≤ (‖lam‖ + Cf) * ‖lam - g s‖ := mul_le_mul_of_nonneg_right hfs (norm_nonneg _)
        _ ≤ (‖lam‖ + Cf) * δ := mul_le_mul_of_nonneg_left hs.le (by
            have hpos : 0 ≤ Cf := (norm_nonneg (f 0)).trans (hCf 0)
            positivity)
        _ < (‖lam‖ + Cf + 1) * δ := mul_lt_mul_of_pos_right (by linarith) (by
            have hpos : 0 ≤ Cf := (norm_nonneg (f 0)).trans (hCf 0)
            positivity)
        _ = ε := by
            have hpos : 0 ≤ Cf := (norm_nonneg (f 0)).trans (hCf 0)
            dsimp only [δ]
            field_simp [show ‖lam‖ + Cf + 1 ≠ 0 by positivity]

private lemma closure_range_neg_eq {d : ℕ} {α : Type*} [TopologicalSpace α] [InvolutiveNeg α]
    [ContinuousNeg α] (g : EuclideanSpace ℝ (Fin d) → α) :
    closure (Set.range fun s ↦ -g s) = -closure (Set.range g) := by
  have h1 : closure (Set.range fun s ↦ -g s) ⊆ -closure (Set.range g) := by
    have hcl : IsClosed ((fun z : α ↦ -z) ⁻¹' closure (Set.range g)) :=
      isClosed_closure.preimage continuous_neg
    have hsub : (Set.range fun s ↦ -g s) ⊆ (fun z : α ↦ -z) ⁻¹' closure (Set.range g) := by
      rintro _ ⟨s, rfl⟩
      exact subset_closure ⟨s, by simp⟩
    exact (closure_minimal hsub hcl).trans_eq (by ext z; simp)
  have h2 : closure (Set.range g) ⊆ (fun z : α ↦ -z) ⁻¹' closure (Set.range fun s ↦ -g s) :=
    closure_minimal (by rintro _ ⟨s, rfl⟩; exact subset_closure ⟨s, by simp⟩)
      (isClosed_closure.preimage continuous_neg)
  refine le_antisymm h1 fun z hz ↦ ?_
  rw [Set.mem_neg] at hz
  simpa using h2 hz

private lemma matrix_eq_of_toEuclideanLin_eq {n : Type*} [Fintype n] [DecidableEq n]
    {M N : Matrix n n ℂ}
    (h : (Matrix.toEuclideanLin M : EuclideanSpace ℂ n →ₗ[ℂ]
        EuclideanSpace ℂ n).toContinuousLinearMap =
      (Matrix.toEuclideanLin N : EuclideanSpace ℂ n →ₗ[ℂ]
        EuclideanSpace ℂ n).toContinuousLinearMap) :
    M = N := by
  ext i j
  have h1 := DFunLike.congr_fun h (PiLp.single 2 j (1 : ℂ))
  have h2 := congrArg (fun v : EuclideanSpace ℂ n ↦ v i) h1
  simpa [Matrix.toLpLin_apply, Matrix.mulVec, PiLp.single_apply] using h2

/-- **`[Forum]` Corollary 7 (`PosDef`)**: if all `A(k)` are positive definite and commute
pairwise, then `σ(H_{c, A}) = closure (range φ)` and `‖H_{c, A}‖ = ⨆ s, ‖φ(s)‖`. -/
theorem spectrum_discreteHausdorffOp_of_posDef {d : ℕ} (c : ℤ → ℂ)
    (A : ℤ → Matrix (Fin d) (Fin d) ℝ)
    (hc : HasFiniteHausdorffNorm 2 c A) (hA : ∀ k : ℤ, (A k).det ≠ 0)
    (hPos : ∀ k : ℤ, (A k).PosDef)
    (Q : Matrix (Fin d) (Fin d) ℝ) (a : ℤ → Fin d → ℝ)
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hdiag : ∀ k : ℤ, Qᵀ * A k * Q = Matrix.diagonal (a k)) :
    spectrum ℂ (discreteHausdorffOp 2 c A hc hA) = closure (Set.range (scalarSymbol c a)) ∧
      ‖discreteHausdorffOp 2 c A hc hA‖ =
        ⨆ s : EuclideanSpace ℝ (Fin d), ‖scalarSymbol c a s‖ := by
  let hc' := hasFiniteHausdorffNorm_diagonal_of_orthogonal hQ hdiag hc
  have ha_pos : ∀ (k : ℤ) (r : Fin d), 0 < a k r := fun k r ↦
    posDef_eigenvalues_pos_of_orthogonal_diag hQ (hdiag k) (hPos k) r
  have hΦ : ∀ s, matrixSymbolMatrix c a s = scalarSymbol c a s • 1 := fun s ↦ by
    apply matrix_eq_of_toEuclideanLin_eq
    rw [← matrixSymbol_def, matrixSymbol_posDef hc' ha_pos s]
    ext v σ
    simp
  have hspec : spectrum ℂ (discreteHausdorffOp 2 c A hc hA) =
      closure (Set.range (scalarSymbol c a)) := by
    ext lam
    rw [mem_spectrum_discreteHausdorffOp_iff c A hc hA Q a hQ hdiag lam,
      Metric.mem_closure_range_iff]
    simp_rw [hΦ, ← sub_smul, Matrix.det_smul, Matrix.det_one, mul_one, norm_pow, dist_eq_norm]
    have hcard_pos : 0 < Fintype.card (Octant d) := Fintype.card_pos
    constructor
    · intro hinf ε hε
      obtain ⟨s, hs⟩ := hinf (ε ^ Fintype.card (Octant d)) (pow_pos hε _)
      refine ⟨s, ?_⟩
      by_contra hge
      push Not at hge
      have hpow : ε ^ Fintype.card (Octant d) ≤
          ‖lam - scalarSymbol c a s‖ ^ Fintype.card (Octant d) :=
        pow_le_pow_left₀ hε.le hge _
      linarith
    · intro hex ε hε
      let δ := ε ^ ((Fintype.card (Octant d) : ℝ)⁻¹)
      have hδ : 0 < δ := Real.rpow_pos_of_pos hε _
      obtain ⟨s, hs⟩ := hex δ hδ
      refine ⟨s, ?_⟩
      calc ‖lam - scalarSymbol c a s‖ ^ Fintype.card (Octant d)
          < δ ^ Fintype.card (Octant d) := pow_lt_pow_left₀ hs (norm_nonneg _) hcard_pos.ne'
        _ = ε := by
            dsimp only [δ]
            rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le,
              inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hcard_pos.ne'), Real.rpow_one]
  refine ⟨hspec, ?_⟩
  have : Nontrivial (EuclideanSpace ℂ (Octant d)) :=
    ⟨⟨PiLp.single 2 (fun _ ↦ false) 1, 0, fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℂ (Octant d) ↦ v (fun _ ↦ false)) h
      simp at h0⟩⟩
  rw [norm_discreteHausdorffOp_eq_iSup_symbol c A hc hA Q a hQ hdiag]
  congr 1
  ext s
  rw [matrixSymbol_posDef hc' ha_pos s]
  change ‖scalarSymbol c a s • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Octant d))‖ =
    ‖scalarSymbol c a s‖
  rw [norm_smul, ContinuousLinearMap.norm_id, mul_one]

/-- **`[Forum]` Corollary 8 (`NegDef`, `d ≥ 1`)**: if all `A(k)` are negative definite and
commute pairwise, then `σ(H_{c, A}) = -closure (range φ) ∪ closure (range φ)` and
`‖H_{c, A}‖ = ⨆ s, ‖φ(s)‖`. -/
theorem spectrum_discreteHausdorffOp_of_negDef {d : ℕ} [NeZero d] (c : ℤ → ℂ)
    (A : ℤ → Matrix (Fin d) (Fin d) ℝ)
    (hc : HasFiniteHausdorffNorm 2 c A) (hA : ∀ k : ℤ, (A k).det ≠ 0)
    (hNeg : ∀ k : ℤ, (-A k).PosDef)
    (Q : Matrix (Fin d) (Fin d) ℝ) (a : ℤ → Fin d → ℝ)
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hdiag : ∀ k : ℤ, Qᵀ * A k * Q = Matrix.diagonal (a k)) :
    spectrum ℂ (discreteHausdorffOp 2 c A hc hA) =
        -closure (Set.range (scalarSymbol c a)) ∪ closure (Set.range (scalarSymbol c a)) ∧
      ‖discreteHausdorffOp 2 c A hc hA‖ =
        ⨆ s : EuclideanSpace ℝ (Fin d), ‖scalarSymbol c a s‖ := by
  let hc' := hasFiniteHausdorffNorm_diagonal_of_orthogonal hQ hdiag hc
  have hdiag_neg : ∀ k : ℤ, Qᵀ * (-A k) * Q = Matrix.diagonal (-a k) := fun k ↦ by
    rw [Matrix.mul_neg, Matrix.neg_mul, hdiag k, Matrix.diagonal_neg]
    rfl
  have ha_neg : ∀ (k : ℤ) (r : Fin d), a k r < 0 := fun k r ↦ by
    have hp := posDef_eigenvalues_pos_of_orthogonal_diag hQ (hdiag_neg k) (hNeg k) r
    simpa using hp
  have hΦ : ∀ s, matrixSymbolMatrix c a s = scalarSymbol c a s • octantPermMatrix d := fun s ↦ by
    apply matrix_eq_of_toEuclideanLin_eq
    rw [← matrixSymbol_def, matrixSymbol_negDef hc' ha_neg s]
    ext v σ
    rw [← toEuclideanLin_octantPermMatrix d]
    simp [Matrix.toLpLin_apply]
  have hdet_eq : ∀ lam s,
      (lam • (1 : Matrix (Octant d) (Octant d) ℂ) - matrixSymbolMatrix c a s).det =
        ((lam - scalarSymbol c a s) * (lam + scalarSymbol c a s)) ^ (2 ^ (d - 1)) := by
    intro lam s
    rw [hΦ s, sub_eq_add_neg, ← neg_smul]
    have h := det_smul_one_add_smul_octantPermMatrix (d := d) lam (-scalarSymbol c a s)
    rw [h]
    congr 1
    ring
  have hspec : spectrum ℂ (discreteHausdorffOp 2 c A hc hA) =
      -closure (Set.range (scalarSymbol c a)) ∪ closure (Set.range (scalarSymbol c a)) := by
    ext lam
    rw [mem_spectrum_discreteHausdorffOp_iff c A hc hA Q a hQ hdiag lam]
    simp_rw [hdet_eq, norm_pow, norm_mul]
    let kpow : ℕ := 2 ^ (d - 1)
    have hkpow : 0 < kpow := pow_pos (by norm_num) _
    have hpow_iff :
        (∀ ε > 0, ∃ s, (‖lam - scalarSymbol c a s‖ * ‖lam + scalarSymbol c a s‖) ^ kpow < ε) ↔
          ∀ ε > 0, ∃ s, ‖lam - scalarSymbol c a s‖ * ‖lam - (-scalarSymbol c a s)‖ < ε := by
      constructor
      · intro hinf ε hε
        obtain ⟨s, hs⟩ := hinf (ε ^ kpow) (pow_pos hε _)
        refine ⟨s, ?_⟩
        rw [sub_neg_eq_add]
        by_contra hge
        push Not at hge
        have hp := pow_le_pow_left₀ hε.le hge kpow
        linarith
      · intro hinf ε hε
        let δ := ε ^ ((kpow : ℝ)⁻¹)
        have hδ : 0 < δ := Real.rpow_pos_of_pos hε _
        obtain ⟨s, hs⟩ := hinf δ hδ
        refine ⟨s, ?_⟩
        rw [sub_neg_eq_add] at hs
        calc (‖lam - scalarSymbol c a s‖ * ‖lam + scalarSymbol c a s‖) ^ kpow
            < δ ^ kpow := pow_lt_pow_left₀ hs (mul_nonneg (norm_nonneg _) (norm_nonneg _))
                hkpow.ne'
          _ = ε := by
              dsimp only [δ]
              rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le,
                inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hkpow.ne'), Real.rpow_one]
    have hbd1 : ∃ C, ∀ s, ‖scalarSymbol c a s‖ ≤ C :=
      ⟨hausdorffNorm 2 c (fun k ↦ Matrix.diagonal (a k)), norm_scalarSymbol_le hc'⟩
    have hbd2 : ∃ C, ∀ s, ‖-scalarSymbol c a s‖ ≤ C :=
      ⟨hausdorffNorm 2 c (fun k ↦ Matrix.diagonal (a k)),
        fun s ↦ by rw [norm_neg]; exact norm_scalarSymbol_le hc' s⟩
    rw [hpow_iff, forall_eps_norm_mul_lt_iff hbd1 hbd2, closure_range_neg_eq, Set.mem_union,
      or_comm]
  refine ⟨hspec, ?_⟩
  rw [norm_discreteHausdorffOp_eq_iSup_symbol c A hc hA Q a hQ hdiag]
  congr 1
  ext s
  rw [matrixSymbol_negDef hc' ha_neg s, norm_smul, norm_octantPermCLM, mul_one]

end PositiveAndNegativeDefinite

end Papers.arxiv_2307_03271
