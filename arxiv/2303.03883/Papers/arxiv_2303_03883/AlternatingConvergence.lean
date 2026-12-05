module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shravan Mohan,
"A note on the Bures-Wasserstein metric", arXiv:2303.03883 (v1),
https://arxiv.org/abs/2303.03883v1. Original paper copyright (c) 2023 Shravan Mohan,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2303_03883/README.md.
-/

public import Papers.arxiv_2303_03883.ConvexSets

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Topology.Bases
import Mathlib.Topology.ClusterPt
import Mathlib.Topology.Sequences
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Topology.Instances.Matrix

/-!
# Global Convergence of Alternating Bures–Wasserstein Projections

This module closes the global convergence claim of Section II
(`bare_jrnl.tex`, line 245 and Figure 1, item 1) of Shravan Mohan,
*"A note on the Bures-Wasserstein metric"* (`arXiv:2303.03883v1`), establishing:

1. **Continuity on the positive-semidefinite cone & existence of alternating sequences**:
   joint continuity of `buresWassersteinSq` and `buresWassersteinDist` on
   `{p | p.1.PosSemidef ∧ p.2.PosSemidef}` (and on `BuresPosDef n × BuresPosDef n`, together with a
   counterexample showing why ambient continuity on
   `Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ` fails outside the symmetric
   positive-semidefinite cone where `CFC.sqrt` vanishes), and recursive construction of alternating
   projection sequences (`IsAlternatingBuresSeq`) on nonempty compact sets.
2. **Bures optimal transport map & subgradient lower bound**: definition and symmetry/positivity
   properties of `buresOptimalTransportMap`, the congruence identity `T * A * T = B`, the
   swap-inverse law `T(A, B)⁻¹ = T(B, A)`, and the exact Bures–Wasserstein subgradient inequality
   and equality.
3. **Elementary first-order optimality & coordinatewise-to-global optimality**: an elementary
   Schur-complement proof of the variational inequality
   `0 ≤ ((1 - (buresOptimalTransportMap A₀ B₀)⁻¹) * (B - B₀)).trace` at any point-to-set
   minimizer `B₀ ∈ ℬ`, yielding global joint optimality on `𝒜 ×ˢ ℬ` from coordinatewise optimality.
4. **Global convergence of alternating projections**: every cluster point `(A_star, B_star)` of an
   alternating Bures–Wasserstein projection sequence between compact convex sets `𝒜, ℬ` of
   positive-definite matrices is a global minimizer of both `buresWassersteinSq` and
   `buresWassersteinDist` on `𝒜 ×ˢ ℬ`, the objective sequence converges to the set-to-set infimum,
   and the iterates converge to `(A_star, B_star)` whenever the global minimizer is unique.
5. **Concrete `Fin 2` witness**: non-vacuity and convergence on explicit compact convex diagonal
   segments in `Matrix (Fin 2) (Fin 2) ℝ`.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_03883

open Filter Matrix Topology
open scoped MatrixOrder

/-! ### Private Helpers -/

section Helpers

attribute [local instance] Classical.decEq

private lemma cfc_sqrt_transpose_self {n : Type*} [Fintype n] (X : Matrix n n ℝ) :
    (CFC.sqrt X)ᵀ = CFC.sqrt X := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)).isHermitian.eq

private lemma posSemidef_sqrt_sandwich {n : Type*} [Fintype n] (X : Matrix n n ℝ)
    {B : Matrix n n ℝ} (hB : B.PosSemidef) : (CFC.sqrt X * B * CFC.sqrt X).PosSemidef := by
  have hconj : (CFC.sqrt X)ᴴ = CFC.sqrt X := by
    rw [conjTranspose_eq_transpose_of_trivial, cfc_sqrt_transpose_self]
  simpa only [hconj] using hB.conjTranspose_mul_mul_same (CFC.sqrt X)

private lemma posDef_cfc_sqrt_of_posDef {n : Type*} [Fintype n]
    {X : Matrix n n ℝ} (hX : X.PosDef) : (CFC.sqrt X).PosDef := by
  classical
  obtain ⟨U, σ, hU, hσ, _, hsqrt⟩ := exists_orthogonal_mul_diagonal_sqrt_mul_transpose_of_posDef hX
  have hUUt : U * Uᵀ = 1 := mul_eq_one_comm.mp hU
  have hinj : Function.Injective U.vecMul := fun u v huv ↦ by
    have h1 := congrArg (fun w ↦ w ᵥ* Uᵀ) huv
    dsimp only at h1
    simpa only [vecMul_vecMul, hUUt, vecMul_one] using h1
  have hD : (diagonal fun i ↦ Real.sqrt (σ i)).PosDef :=
    PosDef.diagonal fun i ↦ Real.sqrt_pos.mpr (hσ i)
  rw [hsqrt]
  simpa only [conjTranspose_eq_transpose_of_trivial] using hD.mul_mul_conjTranspose_same hinj

private lemma posDef_conj_of_posDef {n : Type*} [Fintype n]
    {P Q : Matrix n n ℝ} (hP : P.PosDef) (hQ : Q.PosDef) (hQs : Qᵀ = Q) :
    (Q * P * Q).PosDef := by
  classical
  have hQ_unit : IsUnit Q.det := isUnit_iff_ne_zero.mpr hQ.det_pos.ne'
  have hinj : Function.Injective Q.vecMul := fun u v huv ↦ by
    have h1 := congrArg (fun w ↦ w ᵥ* Q⁻¹) huv
    dsimp only at h1
    simpa only [vecMul_vecMul, mul_nonsing_inv Q hQ_unit, vecMul_one] using h1
  simpa only [conjTranspose_eq_transpose_of_trivial, hQs] using
    hP.mul_mul_conjTranspose_same hinj

private lemma posSemidef_trace_smul_one_sub {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℝ} (hP : P.PosSemidef) :
    (P.trace • (1 : Matrix n n ℝ) - P).PosSemidef := by
  obtain ⟨U, σ, hU, hσ, hP_eq, _⟩ := exists_orthogonal_mul_diagonal_sqrt_mul_transpose hP
  have hUUt : U * Uᵀ = 1 := mul_eq_one_comm.mp hU
  have htr : P.trace = ∑ i, σ i := by
    calc P.trace
        = ((U * diagonal σ) * Uᵀ).trace := by rw [hP_eq]
      _ = (Uᵀ * (U * diagonal σ)).trace := trace_mul_comm _ Uᵀ
      _ = ((Uᵀ * U) * diagonal σ).trace := by rw [← Matrix.mul_assoc]
      _ = (diagonal σ).trace := by rw [hU, Matrix.one_mul]
      _ = ∑ i, σ i := trace_diagonal σ
  have hdiag_eq : diagonal (fun i ↦ (∑ j, σ j) - σ i) =
      (∑ j, σ j) • (1 : Matrix n n ℝ) - diagonal σ := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have heq : P.trace • (1 : Matrix n n ℝ) - P =
      U * diagonal (fun i ↦ (∑ j, σ j) - σ i) * Uᵀ := by
    rw [hdiag_eq, htr, hP_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hUUt]
  have hD : (diagonal fun i ↦ (∑ j, σ j) - σ i).PosSemidef :=
    PosSemidef.diagonal fun i ↦
      sub_nonneg.mpr (Finset.single_le_sum (fun j _ ↦ hσ j) (Finset.mem_univ i))
  rw [heq]
  simpa only [conjTranspose_eq_transpose_of_trivial] using hD.mul_mul_conjTranspose_same U

end Helpers

/-! ### 1. Continuity on the PSD Cone and Existence of Alternating Sequences -/

section ContinuityAndExistence

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Joint continuity of `buresWassersteinSq` on `{p | p.1.PosSemidef ∧ p.2.PosSemidef}`. -/
theorem continuousOn_buresWassersteinSq :
    ContinuousOn
      (fun p : Matrix n n ℝ × Matrix n n ℝ ↦ buresWassersteinSq p.1 p.2)
      {p | p.1.PosSemidef ∧ p.2.PosSemidef} := by
  let S : Set (Matrix n n ℝ × Matrix n n ℝ) := {p | p.1.PosSemidef ∧ p.2.PosSemidef}
  have hcfc : ContinuousOn (CFC.sqrt : Matrix n n ℝ → Matrix n n ℝ) {A | A.PosSemidef} := by
    open scoped Matrix.Norms.L2Operator in
    simpa only [nonneg_iff_posSemidef] using (CFC.continuousOn_sqrt (A := Matrix n n ℝ))
  have hsqrt_res : Continuous (fun x : ↥{A : Matrix n n ℝ | A.PosSemidef} ↦ CFC.sqrt x.1) :=
    continuousOn_iff_continuous_domRestrict.mp hcfc
  have hfst : Continuous (fun x : ↥S ↦ x.1.1) := continuous_fst.comp continuous_subtype_val
  have hsnd : Continuous (fun x : ↥S ↦ x.1.2) := continuous_snd.comp continuous_subtype_val
  have hsqrt1 : Continuous (fun x : ↥S ↦ CFC.sqrt x.1.1) :=
    hsqrt_res.comp (Continuous.subtype_mk hfst fun x ↦ x.2.1)
  have hsand : Continuous (fun x : ↥S ↦ CFC.sqrt x.1.1 * x.1.2 * CFC.sqrt x.1.1) :=
    (hsqrt1.matrix_mul hsnd).matrix_mul hsqrt1
  have hinner :
      Continuous (fun x : ↥S ↦ (CFC.sqrt (CFC.sqrt x.1.1 * x.1.2 * CFC.sqrt x.1.1)).trace) :=
    (hsqrt_res.comp
      (Continuous.subtype_mk hsand fun x ↦ posSemidef_sqrt_sandwich x.1.1 x.2.2)).matrix_trace
  rw [continuousOn_iff_continuous_domRestrict]
  exact (hfst.matrix_trace.add hsnd.matrix_trace).sub (continuous_const.mul hinner)

/-- Joint continuity of `buresWassersteinDist` on `{p | p.1.PosSemidef ∧ p.2.PosSemidef}`. -/
theorem continuousOn_buresWassersteinDist :
    ContinuousOn
      (fun p : Matrix n n ℝ × Matrix n n ℝ ↦ buresWassersteinDist p.1 p.2)
      {p | p.1.PosSemidef ∧ p.2.PosSemidef} :=
  Real.continuous_sqrt.comp_continuousOn continuousOn_buresWassersteinSq

/-- Continuity of `X ↦ buresWassersteinSq A X` on `{X | X.PosSemidef}` for `A.PosSemidef`. -/
theorem continuousOn_buresWassersteinSq_right {A : Matrix n n ℝ} (hA : A.PosSemidef) :
    ContinuousOn (fun X : Matrix n n ℝ ↦ buresWassersteinSq A X) {X | X.PosSemidef} :=
  continuousOn_buresWassersteinSq.comp (continuousOn_const.prodMk continuousOn_id)
    fun _ hX ↦ ⟨hA, hX⟩

/-- Continuity of `buresWassersteinDist` on `BuresPosDef n × BuresPosDef n`. -/
theorem continuous_buresWassersteinDist_buresPosDef :
    Continuous (fun p : BuresPosDef n × BuresPosDef n ↦ buresWassersteinDist p.1.val p.2.val) := by
  simpa only [BuresPosDef.dist_eq] using
    (continuous_dist : Continuous (fun p : BuresPosDef n × BuresPosDef n ↦ dist p.1 p.2))

/-- Continuity of `buresWassersteinSq` on `BuresPosDef n × BuresPosDef n`. -/
theorem continuous_buresWassersteinSq_buresPosDef :
    Continuous (fun p : BuresPosDef n × BuresPosDef n ↦ buresWassersteinSq p.1.val p.2.val) := by
  have hsq : (fun p : BuresPosDef n × BuresPosDef n ↦ buresWassersteinSq p.1.val p.2.val) =
      fun p : BuresPosDef n × BuresPosDef n ↦ dist p.1 p.2 ^ 2 := by
    ext p
    exact (BuresPosDef.dist_sq_eq p.1 p.2).symm
  rw [hsq]
  exact continuous_dist.pow 2

/-- Ambient discontinuity counterexample on `Fin 2`: because `CFC.sqrt` is defined via the
non-unital continuous functional calculus on `{A | 0 ≤ A}` and vanishes outside the symmetric
positive-semidefinite cone, `(p ↦ buresWassersteinSq p.1 p.2)` is discontinuous at `(1, 1)`
on the ambient space `Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem not_continuous_buresWassersteinSq :
    ¬ Continuous (fun p : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ ↦
      buresWassersteinSq p.1 p.2) := by
  intro hcont
  let u : ℕ → Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ :=
    fun k ↦ (Matrix.of ![![1, (1 : ℝ) / (k + 1)], ![0, 1]], 1)
  have hof_cont :
      Continuous (Matrix.of : (Fin 2 → Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) :=
    continuous_matrix fun i j ↦ (continuous_apply j).comp (continuous_apply i)
  have h1_eq : (1 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.of ![![1, 0], ![0, 1]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hu1 : Tendsto (fun k ↦ (u k).1) atTop (𝓝 (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    rw [h1_eq]
    refine (hof_cont.tendsto ![![1, 0], ![0, 1]]).comp ?_
    rw [tendsto_pi_nhds]
    intro i
    rw [tendsto_pi_nhds]
    intro j
    fin_cases i <;> fin_cases j
    · simp
    · exact tendsto_one_div_add_atTop_nhds_zero_nat
    · simp
    · simp
  have hu_lim : Tendsto u atTop (𝓝 ((1 : Matrix (Fin 2) (Fin 2) ℝ), 1)) :=
    hu1.prodMk_nhds tendsto_const_nhds
  have hval_lim : Tendsto (fun k ↦ buresWassersteinSq (u k).1 (u k).2) atTop
      (𝓝 (buresWassersteinSq (1 : Matrix (Fin 2) (Fin 2) ℝ) 1)) :=
    (hcont.tendsto (1, 1)).comp hu_lim
  have hnot_le : ∀ k : ℕ, ¬ ((0 : Matrix (Fin 2) (Fin 2) ℝ) ≤ (u k).1) := by
    intro k hle
    have hHerm := (nonneg_iff_posSemidef.mp hle).isHermitian
    have h01 : (u k).1 1 0 = star ((u k).1 0 1) := hHerm.apply 0 1
    simp only [u, of_apply, cons_val_one, cons_val_zero, star_trivial, one_div] at h01
    exact Nat.cast_add_one_ne_zero k (inv_eq_zero.mp h01.symm)
  have hval_eq : ∀ k : ℕ, buresWassersteinSq (u k).1 (u k).2 = 4 := by
    intro k
    have hsqrt0 : CFC.sqrt (u k).1 = 0 := by
      rw [CFC.sqrt_eq_nnrpow]
      exact cfcₙ_apply_of_not_predicate (u k).1 (hnot_le k)
    rw [buresWassersteinSq_def, hsqrt0]
    simp only [u, Matrix.zero_mul, CFC.sqrt_zero, Matrix.trace_zero, mul_zero, sub_zero]
    dsimp only [Matrix.trace, Matrix.diag]
    rw [Fin.sum_univ_two]
    simp only [of_apply, cons_val_zero, cons_val_one, one_apply_eq]
    norm_num
  have hlim4 : Tendsto (fun k ↦ buresWassersteinSq (u k).1 (u k).2) atTop (𝓝 (4 : ℝ)) := by
    simp_rw [hval_eq]
    exact tendsto_const_nhds
  have h11 : buresWassersteinSq (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 = 0 :=
    buresWassersteinSq_self PosDef.one.posSemidef
  rw [h11] at hval_lim
  have heq : (4 : ℝ) = 0 := tendsto_nhds_unique hlim4 hval_lim
  norm_num at heq

/-- **Existence of alternating Bures–Wasserstein projection sequences on compact sets**: for any
nonempty compact subsets `𝒜, ℬ` of positive-semidefinite matrices and any starting point `A₀ ∈ 𝒜`,
there exist sequences `A, B : ℕ → Matrix n n ℝ` with `A 0 = A₀` satisfying
`IsAlternatingBuresSeq 𝒜 ℬ A B`. -/
theorem exists_isAlternatingBuresSeq_of_isCompact {𝒜 ℬ : Set (Matrix n n ℝ)}
    (h𝒜_comp : IsCompact 𝒜) (hℬ_comp : IsCompact ℬ)
    (h𝒜_ne : 𝒜.Nonempty) (hℬ_ne : ℬ.Nonempty)
    (h𝒜 : ∀ A ∈ 𝒜, A.PosSemidef) (hℬ : ∀ B ∈ ℬ, B.PosSemidef)
    {A₀ : Matrix n n ℝ} (hA₀ : A₀ ∈ 𝒜) :
    ∃ A B : ℕ → Matrix n n ℝ, A 0 = A₀ ∧ IsAlternatingBuresSeq 𝒜 ℬ A B := by
  let stepB (A : Matrix n n ℝ) (hA : A ∈ 𝒜) :
      {B : Matrix n n ℝ // B ∈ ℬ ∧ IsMinOn (fun X ↦ buresWassersteinSq A X) ℬ B} :=
    let ex := hℬ_comp.exists_isMinOn hℬ_ne
      ((continuousOn_buresWassersteinSq_right (h𝒜 A hA)).mono hℬ)
    ⟨Classical.choose ex, Classical.choose_spec ex⟩
  let stepA (B : Matrix n n ℝ) (hB : B ∈ ℬ) :
      {A : Matrix n n ℝ // A ∈ 𝒜 ∧ IsMinOn (fun X ↦ buresWassersteinSq B X) 𝒜 A} :=
    let ex := h𝒜_comp.exists_isMinOn h𝒜_ne
      ((continuousOn_buresWassersteinSq_right (hℬ B hB)).mono h𝒜)
    ⟨Classical.choose ex, Classical.choose_spec ex⟩
  let pairSeq : ℕ → {A : Matrix n n ℝ // A ∈ 𝒜} × {B : Matrix n n ℝ // B ∈ ℬ} :=
    Nat.rec
      (let b₀ := stepB A₀ hA₀
       (⟨A₀, hA₀⟩, ⟨b₀.1, b₀.2.1⟩))
      (fun _ prev ↦
        let a_next := stepA prev.2.1 prev.2.2
        let b_next := stepB a_next.1 a_next.2.1
        (⟨a_next.1, a_next.2.1⟩, ⟨b_next.1, b_next.2.1⟩))
  refine ⟨fun k ↦ (pairSeq k).1.1, fun k ↦ (pairSeq k).2.1, rfl, ?_⟩
  rw [isAlternatingBuresSeq_iff]
  refine ⟨hA₀, fun k ↦ ?_, fun k ↦ ?_⟩
  · cases k with
    | zero => exact (stepB A₀ hA₀).2
    | succ m =>
      let a_next := stepA (pairSeq m).2.1 (pairSeq m).2.2
      exact (stepB a_next.1 a_next.2.1).2
  · exact (stepA (pairSeq k).2.1 (pairSeq k).2.2).2

end ContinuityAndExistence

/-! ### 2. Bures Optimal Transport Map and Subgradient Lower Bound -/

section OptimalTransportMap

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The Bures–Wasserstein optimal transport map
`T(A, B) = CFC.sqrt A⁻¹ * CFC.sqrt (CFC.sqrt A * B * CFC.sqrt A) * CFC.sqrt A⁻¹`
pushing forward `N(0, A)` to `N(0, B)`. -/
@[expose] def buresOptimalTransportMap (A B : Matrix n n ℝ) : Matrix n n ℝ :=
  CFC.sqrt A⁻¹ * CFC.sqrt (CFC.sqrt A * B * CFC.sqrt A) * CFC.sqrt A⁻¹

/-- Definitional expansion of `buresOptimalTransportMap`. -/
theorem buresOptimalTransportMap_def (A B : Matrix n n ℝ) :
    buresOptimalTransportMap A B =
      CFC.sqrt A⁻¹ * CFC.sqrt (CFC.sqrt A * B * CFC.sqrt A) * CFC.sqrt A⁻¹ := rfl

/-- Symmetry of `buresOptimalTransportMap A B`. -/
theorem buresOptimalTransportMap_transpose (A B : Matrix n n ℝ) :
    (buresOptimalTransportMap A B)ᵀ = buresOptimalTransportMap A B := by
  rw [buresOptimalTransportMap_def, transpose_mul, transpose_mul, cfc_sqrt_transpose_self,
    cfc_sqrt_transpose_self, ← Matrix.mul_assoc]

/-- Positive definiteness of `buresOptimalTransportMap A B` when `A` and `B` are positive
definite. -/
theorem posDef_buresOptimalTransportMap {A B : Matrix n n ℝ}
    (hA : A.PosDef) (hB : B.PosDef) : (buresOptimalTransportMap A B).PosDef := by
  rw [buresOptimalTransportMap_def]
  have hM : (CFC.sqrt A * B * CFC.sqrt A).PosDef :=
    posDef_conj_of_posDef hB (posDef_cfc_sqrt_of_posDef hA) (cfc_sqrt_transpose_self A)
  exact posDef_conj_of_posDef (posDef_cfc_sqrt_of_posDef hM)
    (posDef_cfc_sqrt_of_posDef hA.inv) (cfc_sqrt_transpose_self A⁻¹)

/-- Congruence identity `T * A * T = B` for `T = buresOptimalTransportMap A B` when `A` and `B`
are positive definite. -/
theorem buresOptimalTransportMap_mul_mul_eq {A B : Matrix n n ℝ}
    (hA : A.PosDef) (hB : B.PosDef) :
    buresOptimalTransportMap A B * A * buresOptimalTransportMap A B = B := by
  set S : Matrix n n ℝ := CFC.sqrt A
  set Sinv : Matrix n n ℝ := CFC.sqrt A⁻¹
  set M : Matrix n n ℝ := S * B * S
  set R : Matrix n n ℝ := CFC.sqrt M
  have hS_unit : IsUnit S.det := isUnit_iff_ne_zero.mpr (posDef_cfc_sqrt_of_posDef hA).det_pos.ne'
  have hSinv_eq : Sinv = S⁻¹ := (hA.posSemidef.inv_sqrt).symm
  have hSSinv : S * Sinv = 1 := by rw [hSinv_eq]; exact mul_nonsing_inv S hS_unit
  have hSinvS : Sinv * S = 1 := by rw [hSinv_eq]; exact nonsing_inv_mul S hS_unit
  have hSS : S * S = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hM_psd : M.PosSemidef := posSemidef_sqrt_sandwich A hB.posSemidef
  have hRR : R * R = M := CFC.sqrt_mul_sqrt_self M hM_psd.nonneg
  rw [buresOptimalTransportMap_def]
  calc (Sinv * R * Sinv) * A * (Sinv * R * Sinv)
      = (Sinv * R * Sinv) * (S * S) * (Sinv * R * Sinv) := by rw [hSS]
    _ = Sinv * R * (Sinv * S) * (S * Sinv) * R * Sinv := by simp only [Matrix.mul_assoc]
    _ = Sinv * (R * R) * Sinv := by
        rw [hSinvS, hSSinv, Matrix.mul_one, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = Sinv * (S * B * S) * Sinv := by rw [hRR]
    _ = (Sinv * S) * B * (S * Sinv) := by simp only [Matrix.mul_assoc]
    _ = B := by rw [hSinvS, hSSinv, Matrix.one_mul, Matrix.mul_one]

/-- Swap-inverse identity `(buresOptimalTransportMap A B)⁻¹ = buresOptimalTransportMap B A` for
positive-definite `A` and `B`. -/
theorem buresOptimalTransportMap_inv_eq_swap {A B : Matrix n n ℝ}
    (hA : A.PosDef) (hB : B.PosDef) :
    (buresOptimalTransportMap A B)⁻¹ = buresOptimalTransportMap B A := by
  set T : Matrix n n ℝ := buresOptimalTransportMap A B
  have hT : T.PosDef := posDef_buresOptimalTransportMap hA hB
  have hT_unit : IsUnit T.det := isUnit_iff_ne_zero.mpr hT.det_pos.ne'
  have hTTinv : T * T⁻¹ = 1 := mul_nonsing_inv T hT_unit
  have hTinvT : T⁻¹ * T = 1 := nonsing_inv_mul T hT_unit
  have hTinvBTinv : T⁻¹ * B * T⁻¹ = A := by
    calc T⁻¹ * B * T⁻¹
        = T⁻¹ * (T * A * T) * T⁻¹ := by rw [buresOptimalTransportMap_mul_mul_eq hA hB]
      _ = (T⁻¹ * T) * A * (T * T⁻¹) := by simp only [Matrix.mul_assoc]
      _ = A := by rw [hTinvT, hTTinv, Matrix.one_mul, Matrix.mul_one]
  set SB : Matrix n n ℝ := CFC.sqrt B
  set SBinv : Matrix n n ℝ := CFC.sqrt B⁻¹
  have hSB_unit : IsUnit SB.det :=
    isUnit_iff_ne_zero.mpr (posDef_cfc_sqrt_of_posDef hB).det_pos.ne'
  have hSBinv_eq : SBinv = SB⁻¹ := (hB.posSemidef.inv_sqrt).symm
  have hSBSBinv : SB * SBinv = 1 := by rw [hSBinv_eq]; exact mul_nonsing_inv SB hSB_unit
  have hSBinvSB : SBinv * SB = 1 := by rw [hSBinv_eq]; exact nonsing_inv_mul SB hSB_unit
  have hSBSB : SB * SB = B := CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
  have hsq : (SB * T⁻¹ * SB) * (SB * T⁻¹ * SB) = SB * A * SB := by
    calc (SB * T⁻¹ * SB) * (SB * T⁻¹ * SB)
        = SB * T⁻¹ * (SB * SB) * T⁻¹ * SB := by simp only [Matrix.mul_assoc]
      _ = SB * (T⁻¹ * B * T⁻¹) * SB := by rw [hSBSB]; simp only [Matrix.mul_assoc]
      _ = SB * A * SB := by rw [hTinvBTinv]
  have hpsd : (SB * T⁻¹ * SB).PosSemidef := posSemidef_sqrt_sandwich B hT.inv.posSemidef
  have hsqrt_eq : CFC.sqrt (SB * A * SB) = SB * T⁻¹ * SB :=
    CFC.sqrt_unique hsq hpsd.nonneg
  rw [buresOptimalTransportMap_def]
  calc T⁻¹
      = (SBinv * SB) * T⁻¹ * (SB * SBinv) := by
        rw [hSBinvSB, hSBSBinv, Matrix.one_mul, Matrix.mul_one]
    _ = SBinv * (SB * T⁻¹ * SB) * SBinv := by simp only [Matrix.mul_assoc]
    _ = SBinv * CFC.sqrt (SB * A * SB) * SBinv := by rw [hsqrt_eq]

/-- **Bures–Wasserstein subgradient lower bound**: for any `T.PosDef` and positive-semidefinite
`A, B`, `((1 - T) * A).trace + ((1 - T⁻¹) * B).trace ≤ buresWassersteinSq A B`. -/
theorem buresWassersteinSq_subgradient_lower_bound {T A B : Matrix n n ℝ}
    (hT : T.PosDef) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ((1 - T) * A).trace + ((1 - T⁻¹) * B).trace ≤ buresWassersteinSq A B := by
  obtain ⟨C, hC_psd, hC_eq⟩ := (isLeast_joint_bures_sdp hA hB).1
  dsimp only at hC_eq
  set S : Matrix n n ℝ := CFC.sqrt T
  set Sinv : Matrix n n ℝ := CFC.sqrt T⁻¹
  have hS_unit : IsUnit S.det := isUnit_iff_ne_zero.mpr (posDef_cfc_sqrt_of_posDef hT).det_pos.ne'
  have hSinv_eq : Sinv = S⁻¹ := (hT.posSemidef.inv_sqrt).symm
  have hSSinv : S * Sinv = 1 := by rw [hSinv_eq]; exact mul_nonsing_inv S hS_unit
  have hSinvS : Sinv * S = 1 := by rw [hSinv_eq]; exact nonsing_inv_mul S hS_unit
  have hSS : S * S = T := CFC.sqrt_mul_sqrt_self T hT.posSemidef.nonneg
  have hSinvSinv : Sinv * Sinv = T⁻¹ := CFC.sqrt_mul_sqrt_self T⁻¹ hT.inv.posSemidef.nonneg
  let W : Matrix (n ⊕ n) (n ⊕ n) ℝ := fromBlocks S (-Sinv) 0 0
  have hW_conj : Wᴴ = fromBlocks S 0 (-Sinv) 0 := by
    rw [conjTranspose_eq_transpose_of_trivial]
    dsimp only [W]
    rw [fromBlocks_transpose, transpose_neg, cfc_sqrt_transpose_self, cfc_sqrt_transpose_self,
      transpose_zero]
  have hcong : (W * fromBlocks A C Cᵀ B * Wᴴ).PosSemidef :=
    hC_psd.mul_mul_conjTranspose_same W
  have hsub_psd : ((W * fromBlocks A C Cᵀ B * Wᴴ).submatrix Sum.inl Sum.inl).PosSemidef :=
    hcong.submatrix Sum.inl
  have hsub_eq : (W * fromBlocks A C Cᵀ B * Wᴴ).submatrix Sum.inl Sum.inl =
      S * A * S - S * C * Sinv - Sinv * Cᵀ * S + Sinv * B * Sinv := by
    have hblk_mul : (W * fromBlocks A C Cᵀ B * Wᴴ).submatrix Sum.inl Sum.inl =
        (S * A - Sinv * Cᵀ) * S - (S * C - Sinv * B) * Sinv := by
      ext i j
      simp only [submatrix_apply, W, hW_conj, fromBlocks_multiply, fromBlocks_apply₁₁,
        Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.neg_mul, Matrix.mul_neg,
        Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply]
      ring
    rw [hblk_mul, Matrix.sub_mul, Matrix.sub_mul]
    abel
  have htr_nonneg : 0 ≤ (S * A * S - S * C * Sinv - Sinv * Cᵀ * S + Sinv * B * Sinv).trace :=
    hsub_eq ▸ hsub_psd.trace_nonneg
  have htr_SAS : (S * A * S).trace = (T * A).trace := by
    calc ((S * A) * S).trace
        = (S * (S * A)).trace := trace_mul_comm _ S
      _ = ((S * S) * A).trace := by rw [← Matrix.mul_assoc]
      _ = (T * A).trace := by rw [hSS]
  have htr_SinvBSinv : (Sinv * B * Sinv).trace = (T⁻¹ * B).trace := by
    calc ((Sinv * B) * Sinv).trace
        = (Sinv * (Sinv * B)).trace := trace_mul_comm _ Sinv
      _ = ((Sinv * Sinv) * B).trace := by rw [← Matrix.mul_assoc]
      _ = (T⁻¹ * B).trace := by rw [hSinvSinv]
  have htr_SCSinv : (S * C * Sinv).trace = C.trace := by
    calc ((S * C) * Sinv).trace
        = (Sinv * (S * C)).trace := trace_mul_comm _ Sinv
      _ = ((Sinv * S) * C).trace := by rw [← Matrix.mul_assoc]
      _ = C.trace := by rw [hSinvS, Matrix.one_mul]
  have htr_SinvCtS : (Sinv * Cᵀ * S).trace = C.trace := by
    calc ((Sinv * Cᵀ) * S).trace
        = (S * (Sinv * Cᵀ)).trace := trace_mul_comm _ S
      _ = ((S * Sinv) * Cᵀ).trace := by rw [← Matrix.mul_assoc]
      _ = Cᵀ.trace := by rw [hSSinv, Matrix.one_mul]
      _ = C.trace := trace_transpose C
  simp only [trace_add, trace_sub, htr_SAS, htr_SinvBSinv, htr_SCSinv, htr_SinvCtS] at htr_nonneg
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul, Matrix.one_mul, trace_sub, trace_sub,
    ← hC_eq]
  linarith

/-- **Bures–Wasserstein subgradient equality at the optimal transport map**: for positive-definite
`A` and `B`,
`((1 - buresOptimalTransportMap A B) * A).trace +
  ((1 - (buresOptimalTransportMap A B)⁻¹) * B).trace = buresWassersteinSq A B`. -/
theorem buresWassersteinSq_subgradient_eq {A B : Matrix n n ℝ}
    (hA : A.PosDef) (hB : B.PosDef) :
    ((1 - buresOptimalTransportMap A B) * A).trace +
        ((1 - (buresOptimalTransportMap A B)⁻¹) * B).trace =
      buresWassersteinSq A B := by
  set T : Matrix n n ℝ := buresOptimalTransportMap A B
  have hT : T.PosDef := posDef_buresOptimalTransportMap hA hB
  have hT_unit : IsUnit T.det := isUnit_iff_ne_zero.mpr hT.det_pos.ne'
  have hTinvT : T⁻¹ * T = 1 := nonsing_inv_mul T hT_unit
  set S : Matrix n n ℝ := CFC.sqrt A
  set Sinv : Matrix n n ℝ := CFC.sqrt A⁻¹
  set R : Matrix n n ℝ := CFC.sqrt (S * B * S)
  have hS_unit : IsUnit S.det := isUnit_iff_ne_zero.mpr (posDef_cfc_sqrt_of_posDef hA).det_pos.ne'
  have hSinv_eq : Sinv = S⁻¹ := (hA.posSemidef.inv_sqrt).symm
  have hSSinv : S * Sinv = 1 := by rw [hSinv_eq]; exact mul_nonsing_inv S hS_unit
  have hSinvS : Sinv * S = 1 := by rw [hSinv_eq]; exact nonsing_inv_mul S hS_unit
  have hSS : S * S = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have htr_TA : (T * A).trace = R.trace := by
    calc (T * A).trace
        = ((Sinv * R * Sinv) * (S * S)).trace := by
          dsimp only [T]
          rw [buresOptimalTransportMap_def, hSS]
      _ = ((Sinv * R * (Sinv * S)) * S).trace := by simp only [Matrix.mul_assoc]
      _ = ((Sinv * R) * S).trace := by rw [hSinvS, Matrix.mul_one]
      _ = (S * (Sinv * R)).trace := trace_mul_comm _ S
      _ = ((S * Sinv) * R).trace := by rw [← Matrix.mul_assoc]
      _ = R.trace := by rw [hSSinv, Matrix.one_mul]
  have htr_TinvB : (T⁻¹ * B).trace = R.trace := by
    calc (T⁻¹ * B).trace
        = (T⁻¹ * (T * A * T)).trace := by rw [buresOptimalTransportMap_mul_mul_eq hA hB]
      _ = ((T⁻¹ * T) * (A * T)).trace := by simp only [Matrix.mul_assoc]
      _ = (T * A).trace := by rw [hTinvT, Matrix.one_mul, trace_mul_comm]
      _ = R.trace := htr_TA
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul, Matrix.one_mul, trace_sub, trace_sub,
    htr_TA, htr_TinvB, buresWassersteinSq_def]
  ring

end OptimalTransportMap

/-! ### 3. Elementary First-Order Optimality and Coordinatewise-to-Global Optimality -/

section CoordinatewiseOptimality

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Elementary first-order variational inequality for point-to-set Bures–Wasserstein minimizers**:
if `ℬ` is convex, `A₀` and `B₀` are positive definite with `B₀ ∈ ℬ`, and `B₀` minimizes
`X ↦ buresWassersteinSq A₀ X` over `ℬ`, then for every positive-semidefinite `B ∈ ℬ`,
`0 ≤ ((1 - (buresOptimalTransportMap A₀ B₀)⁻¹) * (B - B₀)).trace`. -/
theorem trace_one_sub_inv_buresOptimalTransportMap_mul_sub_nonneg
    {ℬ : Set (Matrix n n ℝ)} (hℬ_conv : Convex ℝ ℬ)
    {A₀ B₀ : Matrix n n ℝ} (hA₀ : A₀.PosDef) (hB₀ : B₀.PosDef) (hB₀_mem : B₀ ∈ ℬ)
    (hmin : IsMinOn (fun X ↦ buresWassersteinSq A₀ X) ℬ B₀)
    {B : Matrix n n ℝ} (hB_mem : B ∈ ℬ) (hB_psd : B.PosSemidef) :
    0 ≤ ((1 - (buresOptimalTransportMap A₀ B₀)⁻¹) * (B - B₀)).trace := by
  by_contra hlt
  push Not at hlt
  set T : Matrix n n ℝ := buresOptimalTransportMap A₀ B₀
  set C₀ : Matrix n n ℝ := A₀ * T
  set H : Matrix n n ℝ := B - B₀
  set Δ₀ : Matrix n n ℝ := (1 / 2 : ℝ) • (T⁻¹ * H)
  have hT : T.PosDef := posDef_buresOptimalTransportMap hA₀ hB₀
  have hT_inv : T⁻¹.PosDef := hT.inv
  have hA₀_inv : A₀⁻¹.PosDef := hA₀.inv
  have hT_unit : IsUnit T.det := isUnit_iff_ne_zero.mpr hT.det_pos.ne'
  have hA₀_unit : IsUnit A₀.det := isUnit_iff_ne_zero.mpr hA₀.det_pos.ne'
  have hTTinv : T * T⁻¹ = 1 := mul_nonsing_inv T hT_unit
  have hTinvT : T⁻¹ * T = 1 := nonsing_inv_mul T hT_unit
  have hA₀A₀inv : A₀ * A₀⁻¹ = 1 := mul_nonsing_inv A₀ hA₀_unit
  have hA₀invA₀ : A₀⁻¹ * A₀ = 1 := nonsing_inv_mul A₀ hA₀_unit
  have hT_symm : Tᵀ = T := buresOptimalTransportMap_transpose A₀ B₀
  have hTinv_symm : (T⁻¹)ᵀ = T⁻¹ := hT_inv.isHermitian.eq
  have hA₀_symm : A₀ᵀ = A₀ := hA₀.isHermitian.eq
  have hB_symm : Bᵀ = B := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hB_psd.isHermitian.eq
  have hB₀_symm : B₀ᵀ = B₀ := hB₀.isHermitian.eq
  have hH_symm : Hᵀ = H := by
    dsimp only [H]
    rw [transpose_sub, hB_symm, hB₀_symm]
  have hquad_psd : ∀ M : Matrix n n ℝ, (Mᵀ * A₀⁻¹ * M).PosSemidef := fun M ↦ by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hA₀_inv.posSemidef.conjTranspose_mul_mul_same M
  have hP_psd : (Δ₀ᵀ * A₀⁻¹ * Δ₀).PosSemidef := hquad_psd Δ₀
  have hK_psd : (T⁻¹ * A₀⁻¹ * T⁻¹).PosSemidef := by
    simpa only [hTinv_symm] using hquad_psd T⁻¹
  set α : ℝ := 2 * (Δ₀ᵀ * A₀⁻¹ * Δ₀).trace + 1
  have hα_pos : 0 < α := by have := hP_psd.trace_nonneg; positivity
  set Ktr : ℝ := (T⁻¹ * A₀⁻¹ * T⁻¹).trace
  have hKtr_nonneg : 0 ≤ Ktr := hK_psd.trace_nonneg
  set δ : ℝ := min 1 (1 / (2 * α * (Ktr + 1)))
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_one : δ ≤ 1 := min_le_left _ _
  have hδ_le_inv : δ ≤ 1 / (2 * α * (Ktr + 1)) := min_le_right _ _
  have hC₀tA₀inv : C₀ᵀ * A₀⁻¹ = T := by
    calc C₀ᵀ * A₀⁻¹
        = (Tᵀ * A₀ᵀ) * A₀⁻¹ := by dsimp only [C₀]; rw [transpose_mul]
      _ = T * (A₀ * A₀⁻¹) := by rw [hT_symm, hA₀_symm, Matrix.mul_assoc]
      _ = T := by rw [hA₀A₀inv, Matrix.mul_one]
  have hA₀invC₀ : A₀⁻¹ * C₀ = T := by
    calc A₀⁻¹ * C₀
        = (A₀⁻¹ * A₀) * T := by dsimp only [C₀]; rw [Matrix.mul_assoc]
      _ = T := by rw [hA₀invA₀, Matrix.one_mul]
  have hC₀_quad : C₀ᵀ * A₀⁻¹ * C₀ = B₀ := by
    calc C₀ᵀ * A₀⁻¹ * C₀
        = T * (A₀ * T) := by rw [hC₀tA₀inv]
      _ = T * A₀ * T := by rw [Matrix.mul_assoc]
      _ = B₀ := buresOptimalTransportMap_mul_mul_eq hA₀ hB₀
  have hTΔ₀ : T * Δ₀ = (1 / 2 : ℝ) • H := by
    calc T * Δ₀
        = (1 / 2 : ℝ) • ((T * T⁻¹) * H) := by
          dsimp only [Δ₀]; rw [Matrix.mul_smul, Matrix.mul_assoc]
      _ = (1 / 2 : ℝ) • H := by rw [hTTinv, Matrix.one_mul]
  have hΔ₀tT : Δ₀ᵀ * T = (1 / 2 : ℝ) • H := by
    calc Δ₀ᵀ * T
        = (1 / 2 : ℝ) • (Hᵀ * (T⁻¹)ᵀ * T) := by
          dsimp only [Δ₀]; rw [transpose_smul, transpose_mul, Matrix.smul_mul]
      _ = (1 / 2 : ℝ) • (H * (T⁻¹ * T)) := by rw [hH_symm, hTinv_symm, Matrix.mul_assoc]
      _ = (1 / 2 : ℝ) • H := by rw [hTinvT, Matrix.mul_one]
  have hstep : ∀ t : ℝ, 0 < t → t ≤ δ →
      0 ≤ t * ((1 - T⁻¹) * H).trace + 2 * t ^ 2 * α * T⁻¹.trace := by
    intro t ht_pos ht_le
    have ht_le_one : t ≤ 1 := ht_le.trans hδ_le_one
    let v : Matrix n n ℝ := (t * α) • T⁻¹
    let Δ_t : Matrix n n ℝ := Δ₀ - v
    let C_t : Matrix n n ℝ := C₀ + t • Δ_t
    let B_t : Matrix n n ℝ := (1 - t) • B₀ + t • B
    have hB_t_eq : B_t = B₀ + t • H := by
      dsimp only [B_t, H]
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hTΔ_t : T * Δ_t + Δ_tᵀ * T = H - (2 * t * α) • (1 : Matrix n n ℝ) := by
      have hTv : T * v = (t * α) • (1 : Matrix n n ℝ) := by
        dsimp only [v]
        rw [Matrix.mul_smul, hTTinv]
      have hvtT : vᵀ * T = (t * α) • (1 : Matrix n n ℝ) := by
        dsimp only [v]
        rw [transpose_smul, Matrix.smul_mul, hTinv_symm, hTinvT]
      dsimp only [Δ_t]
      rw [Matrix.mul_sub, transpose_sub, Matrix.sub_mul, hTΔ₀, hΔ₀tT, hTv, hvtT]
      have hhalf : (1 / 2 : ℝ) • H + (1 / 2 : ℝ) • H = H := by
        rw [← add_smul]
        norm_num
      have htwo : (t * α) • (1 : Matrix n n ℝ) + (t * α) • (1 : Matrix n n ℝ) =
          (2 * t * α) • (1 : Matrix n n ℝ) := by
        rw [← add_smul]
        ring_nf
      calc (1 / 2 : ℝ) • H - (t * α) • 1 + ((1 / 2 : ℝ) • H - (t * α) • 1)
          = ((1 / 2 : ℝ) • H + (1 / 2 : ℝ) • H) -
              ((t * α) • (1 : Matrix n n ℝ) + (t * α) • (1 : Matrix n n ℝ)) := by abel
        _ = H - (2 * t * α) • (1 : Matrix n n ℝ) := by rw [hhalf, htwo]
    have hschur_eq : B_t - C_tᵀ * A₀⁻¹ * C_t =
        t ^ 2 • ((2 * α) • (1 : Matrix n n ℝ) - Δ_tᵀ * A₀⁻¹ * Δ_t) := by
      have hC_t_quad : C_tᵀ * A₀⁻¹ * C_t =
          B₀ + t • (T * Δ_t + Δ_tᵀ * T) + t ^ 2 • (Δ_tᵀ * A₀⁻¹ * Δ_t) := by
        dsimp only [C_t]
        rw [transpose_add, transpose_smul]
        calc (C₀ᵀ + t • Δ_tᵀ) * A₀⁻¹ * (C₀ + t • Δ_t)
            = C₀ᵀ * A₀⁻¹ * C₀ + t • (C₀ᵀ * A₀⁻¹ * Δ_t + Δ_tᵀ * (A₀⁻¹ * C₀)) +
                (t * t) • (Δ_tᵀ * A₀⁻¹ * Δ_t) := by
              simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
                Matrix.mul_assoc]
              module
          _ = B₀ + t • (T * Δ_t + Δ_tᵀ * T) + t ^ 2 • (Δ_tᵀ * A₀⁻¹ * Δ_t) := by
              rw [hC₀_quad, hC₀tA₀inv, hA₀invC₀, sq]
      rw [hB_t_eq, hC_t_quad, hTΔ_t]
      module
    have hinner_psd : ((2 * α) • (1 : Matrix n n ℝ) - Δ_tᵀ * A₀⁻¹ * Δ_t).PosSemidef := by
      set P : Matrix n n ℝ := Δ₀ᵀ * A₀⁻¹ * Δ₀
      set Q : Matrix n n ℝ := vᵀ * A₀⁻¹ * v
      have hQ_psd : Q.PosSemidef := hquad_psd v
      have hsum_psd : ((Δ₀ + v)ᵀ * A₀⁻¹ * (Δ₀ + v)).PosSemidef := hquad_psd (Δ₀ + v)
      have hpara : Δ_tᵀ * A₀⁻¹ * Δ_t + (Δ₀ + v)ᵀ * A₀⁻¹ * (Δ₀ + v) = 2 • P + 2 • Q := by
        dsimp only [Δ_t, P, Q]
        rw [transpose_sub, transpose_add]
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
          Matrix.mul_assoc]
        rw [two_smul, two_smul]
        abel
      have hQ_eq : Q = (t * α) ^ 2 • (T⁻¹ * A₀⁻¹ * T⁻¹) := by
        dsimp only [Q, v]
        rw [transpose_smul, hTinv_symm, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
          smul_smul, ← sq]
      have hQtr_eq : Q.trace = (t * α) ^ 2 * Ktr := by
        rw [hQ_eq, trace_smul, smul_eq_mul]
      have h2Q_le : 2 * Q.trace ≤ α := by
        have htsq_le : t ^ 2 ≤ t := by nlinarith
        have h1 : 2 * t * α * (Ktr + 1) ≤ 1 := by
          have := mul_le_mul_of_nonneg_right (ht_le.trans hδ_le_inv)
            (by positivity : 0 ≤ 2 * α * (Ktr + 1))
          have hne : 2 * α * (Ktr + 1) ≠ 0 := by positivity
          rw [one_div_mul_cancel hne] at this
          linarith
        have hK1 : Ktr ≤ Ktr + 1 := le_add_of_nonneg_right zero_le_one
        have h_a : 2 * t ^ 2 * α ^ 2 * Ktr ≤ 2 * t * α ^ 2 * Ktr := by
          have hle1 := mul_le_mul_of_nonneg_right htsq_le (by positivity : 0 ≤ 2 * α ^ 2 * Ktr)
          linarith
        have h_b : 2 * t * α ^ 2 * Ktr ≤ 2 * t * α ^ 2 * (Ktr + 1) := by
          have hle2 := mul_le_mul_of_nonneg_left hK1 (by positivity : 0 ≤ 2 * t * α ^ 2)
          linarith
        calc 2 * Q.trace
            = 2 * t ^ 2 * α ^ 2 * Ktr := by rw [hQtr_eq]; ring
          _ ≤ 2 * t * α ^ 2 * (Ktr + 1) := h_a.trans h_b
          _ = (2 * t * α * (Ktr + 1)) * α := by ring
          _ ≤ 1 * α := mul_le_mul_of_nonneg_right h1 hα_pos.le
          _ = α := one_mul α
      have hrem_nonneg : 0 ≤ 2 * α - (2 * P.trace + 2 * Q.trace) := by
        have := hP_psd.trace_nonneg
        dsimp only [α] at *
        linarith
      have hdecomp : (2 * α) • (1 : Matrix n n ℝ) - Δ_tᵀ * A₀⁻¹ * Δ_t =
          (2 * α - (2 * P.trace + 2 * Q.trace)) • (1 : Matrix n n ℝ) +
            2 • (P.trace • (1 : Matrix n n ℝ) - P) +
            2 • (Q.trace • (1 : Matrix n n ℝ) - Q) +
            (Δ₀ + v)ᵀ * A₀⁻¹ * (Δ₀ + v) := by
        have hdt : Δ_tᵀ * A₀⁻¹ * Δ_t =
            2 • P + 2 • Q - (Δ₀ + v)ᵀ * A₀⁻¹ * (Δ₀ + v) :=
          eq_sub_of_add_eq hpara
        rw [hdt]
        module
      rw [hdecomp]
      refine (((PosDef.one.posSemidef.smul hrem_nonneg).add
        ((posSemidef_trace_smul_one_sub hP_psd).smul (by norm_num))).add
        ((posSemidef_trace_smul_one_sub hQ_psd).smul (by norm_num))).add hsum_psd
    have hschur_psd : (B_t - C_tᴴ * A₀⁻¹ * C_t).PosSemidef := by
      rw [conjTranspose_eq_transpose_of_trivial, hschur_eq]
      exact hinner_psd.smul (sq_nonneg t)
    have hblk_psd : (fromBlocks A₀ C_t C_tᵀ B_t).PosSemidef := by
      let : Invertible A₀ := invertibleOfIsUnitDet A₀ hA₀_unit
      have hblk := (PosDef.fromBlocks₁₁ C_t B_t hA₀).mpr hschur_psd
      rwa [conjTranspose_eq_transpose_of_trivial] at hblk
    have hB_t_psd : B_t.PosSemidef :=
      (hB₀.posSemidef.smul (sub_nonneg.mpr ht_le_one)).add (hB_psd.smul ht_pos.le)
    have hB_t_mem : B_t ∈ ℬ :=
      hℬ_conv hB₀_mem hB_mem (sub_nonneg.mpr ht_le_one) ht_pos.le (sub_add_cancel 1 t)
    have hsdp_t : buresWassersteinSq A₀ B_t ≤ A₀.trace + B_t.trace - 2 * C_t.trace :=
      (isLeast_joint_bures_sdp hA₀.posSemidef hB_t_psd).2 ⟨C_t, hblk_psd, rfl⟩
    have hmin_t : buresWassersteinSq A₀ B₀ ≤ buresWassersteinSq A₀ B_t := hmin hB_t_mem
    have hC₀_eq : buresWassersteinSq A₀ B₀ = A₀.trace + B₀.trace - 2 * C₀.trace := by
      have htr_C₀ : C₀.trace = (CFC.sqrt (CFC.sqrt A₀ * B₀ * CFC.sqrt A₀)).trace := by
        have hsubg := buresWassersteinSq_subgradient_eq hA₀ hB₀
        rw [buresWassersteinSq_def, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul,
          Matrix.one_mul, trace_sub, trace_sub] at hsubg
        have hTA₀ : (T * A₀).trace = (CFC.sqrt (CFC.sqrt A₀ * B₀ * CFC.sqrt A₀)).trace := by
          have hTinvB₀ : (T⁻¹ * B₀).trace = (T * A₀).trace := by
            calc (T⁻¹ * B₀).trace
                = (T⁻¹ * (T * A₀ * T)).trace := by rw [buresOptimalTransportMap_mul_mul_eq hA₀ hB₀]
              _ = ((T⁻¹ * T) * (A₀ * T)).trace := by simp only [Matrix.mul_assoc]
              _ = (T * A₀).trace := by rw [hTinvT, Matrix.one_mul, trace_mul_comm]
          linarith
        dsimp only [C₀]
        rw [trace_mul_comm, hTA₀]
      rw [buresWassersteinSq_def, htr_C₀]
    have htr_Bt : B_t.trace = B₀.trace + t * H.trace := by
      rw [hB_t_eq, trace_add, trace_smul, smul_eq_mul]
    have htr_Ct : C_t.trace =
      C₀.trace + t * ((1 / 2 : ℝ) * (T⁻¹ * H).trace - t * α * T⁻¹.trace) := by
      dsimp only [C_t, Δ_t, v, Δ₀]
      rw [trace_add, trace_smul, trace_sub, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul,
        smul_eq_mul]
    have htr_H : ((1 - T⁻¹) * H).trace = H.trace - (T⁻¹ * H).trace := by
      rw [Matrix.sub_mul, Matrix.one_mul, trace_sub]
    have hcomb_eq : (A₀.trace + B_t.trace - 2 * C_t.trace) - (A₀.trace + B₀.trace - 2 * C₀.trace) =
        t * ((1 - T⁻¹) * H).trace + 2 * t ^ 2 * α * T⁻¹.trace := by
      rw [htr_Bt, htr_Ct, htr_H]
      ring
    linarith
  set γ : ℝ := -((1 - T⁻¹) * H).trace
  have hγ_pos : 0 < γ := neg_pos.mpr hlt
  have hTinv_tr_nonneg : 0 ≤ T⁻¹.trace := hT_inv.posSemidef.trace_nonneg
  set t₀ : ℝ := min δ (γ / (4 * α * (T⁻¹.trace + 1)))
  have ht₀_pos : 0 < t₀ := by positivity
  have ht₀_le_δ : t₀ ≤ δ := min_le_left _ _
  have ht₀_le_γ : t₀ ≤ γ / (4 * α * (T⁻¹.trace + 1)) := min_le_right _ _
  have hineq := hstep t₀ ht₀_pos ht₀_le_δ
  have hdiv : γ ≤ 2 * t₀ * α * T⁻¹.trace := by
    have h1 : t₀ * γ ≤ 2 * t₀ ^ 2 * α * T⁻¹.trace := by
      dsimp only [γ]
      linarith
    have h2 : t₀ * γ ≤ t₀ * (2 * t₀ * α * T⁻¹.trace) := by
      calc t₀ * γ
          ≤ 2 * t₀ ^ 2 * α * T⁻¹.trace := h1
        _ = t₀ * (2 * t₀ * α * T⁻¹.trace) := by ring
    exact le_of_mul_le_mul_left h2 ht₀_pos
  have hupper : 2 * t₀ * α * T⁻¹.trace ≤ γ / 2 := by
    have hT1 : T⁻¹.trace ≤ T⁻¹.trace + 1 := le_add_of_nonneg_right zero_le_one
    have h2a : 2 * t₀ * α * T⁻¹.trace ≤ 2 * t₀ * α * (T⁻¹.trace + 1) := by
      have hle := mul_le_mul_of_nonneg_left hT1 (by positivity : 0 ≤ 2 * t₀ * α)
      linarith
    have h2b : 2 * t₀ * α * (T⁻¹.trace + 1) ≤ γ / 2 := by
      have hne : 4 * α * (T⁻¹.trace + 1) ≠ 0 := by positivity
      have hle := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ht₀_le_γ (by positivity : 0 ≤ 2 * α))
        (by positivity : 0 ≤ T⁻¹.trace + 1)
      calc 2 * t₀ * α * (T⁻¹.trace + 1)
          = 2 * α * t₀ * (T⁻¹.trace + 1) := by ring
        _ ≤ 2 * α * (γ / (4 * α * (T⁻¹.trace + 1))) * (T⁻¹.trace + 1) := hle
        _ = (γ / 2) * ((4 * α * (T⁻¹.trace + 1)) / (4 * α * (T⁻¹.trace + 1))) := by ring
        _ = γ / 2 := by rw [div_self hne, mul_one]
    exact h2a.trans h2b
  linarith

/-- **Coordinatewise-to-global optimality for squared Bures–Wasserstein distance on products of
convex sets**: if `𝒜, ℬ` are convex subsets of positive-semidefinite matrices, `A₀ ∈ 𝒜` and
`B₀ ∈ ℬ` are positive definite, `B₀` minimizes `B ↦ buresWassersteinSq A₀ B` on `ℬ`, and `A₀`
minimizes `A ↦ buresWassersteinSq A B₀` on `𝒜`, then `(A₀, B₀)` is a global minimizer of
`(A, B) ↦ buresWassersteinSq A B` on `𝒜 ×ˢ ℬ`. -/
theorem isMinOn_buresWassersteinSq_prod_of_coordinatewise_isMinOn
    {𝒜 ℬ : Set (Matrix n n ℝ)} (h𝒜_conv : Convex ℝ 𝒜) (hℬ_conv : Convex ℝ ℬ)
    (h𝒜_psd : ∀ A ∈ 𝒜, A.PosSemidef) (hℬ_psd : ∀ B ∈ ℬ, B.PosSemidef)
    {A₀ B₀ : Matrix n n ℝ} (hA₀_mem : A₀ ∈ 𝒜) (hB₀_mem : B₀ ∈ ℬ)
    (hA₀ : A₀.PosDef) (hB₀ : B₀.PosDef)
    (hminB : IsMinOn (fun B ↦ buresWassersteinSq A₀ B) ℬ B₀)
    (hminA : IsMinOn (fun A ↦ buresWassersteinSq A B₀) 𝒜 A₀) :
    IsMinOn (fun p : Matrix n n ℝ × Matrix n n ℝ ↦ buresWassersteinSq p.1 p.2)
      (𝒜 ×ˢ ℬ) (A₀, B₀) := by
  rw [isMinOn_iff]
  rintro ⟨A, B⟩ ⟨hA_mem, hB_mem⟩
  dsimp only
  have hA_psd : A.PosSemidef := h𝒜_psd A hA_mem
  have hB_psd : B.PosSemidef := hℬ_psd B hB_mem
  set T : Matrix n n ℝ := buresOptimalTransportMap A₀ B₀
  have hT : T.PosDef := posDef_buresOptimalTransportMap hA₀ hB₀
  have hineqB : 0 ≤ ((1 - T⁻¹) * (B - B₀)).trace :=
    trace_one_sub_inv_buresOptimalTransportMap_mul_sub_nonneg
      hℬ_conv hA₀ hB₀ hB₀_mem hminB hB_mem hB_psd
  have hminA' : IsMinOn (fun X ↦ buresWassersteinSq B₀ X) 𝒜 A₀ := by
    rw [isMinOn_iff] at hminA ⊢
    intro X hX
    rw [buresWassersteinSq_comm hB₀.posSemidef hA₀.posSemidef,
      buresWassersteinSq_comm hB₀.posSemidef (h𝒜_psd X hX)]
    exact hminA X hX
  have hineqA : 0 ≤ ((1 - T) * (A - A₀)).trace := by
    have h := trace_one_sub_inv_buresOptimalTransportMap_mul_sub_nonneg
      h𝒜_conv hB₀ hA₀ hA₀_mem hminA' hA_mem hA_psd
    dsimp only at h
    rwa [buresOptimalTransportMap_inv_eq_swap hB₀ hA₀] at h
  rw [Matrix.mul_sub, trace_sub] at hineqA hineqB
  have heq0 : ((1 - T) * A₀).trace + ((1 - T⁻¹) * B₀).trace = buresWassersteinSq A₀ B₀ :=
    buresWassersteinSq_subgradient_eq hA₀ hB₀
  have hleAB : ((1 - T) * A).trace + ((1 - T⁻¹) * B).trace ≤ buresWassersteinSq A B :=
    buresWassersteinSq_subgradient_lower_bound hT hA_psd hB_psd
  linarith

end CoordinatewiseOptimality

/-! ### 4. Global Convergence of Alternating Bures–Wasserstein Projections -/

section GlobalConvergence

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma mem_left_of_isAlternatingBuresSeq {𝒜 ℬ : Set (Matrix n n ℝ)}
    {A B : ℕ → Matrix n n ℝ} (hseq : IsAlternatingBuresSeq 𝒜 ℬ A B) (k : ℕ) :
    A k ∈ 𝒜 := by
  obtain ⟨hA0, _, hAstep⟩ := isAlternatingBuresSeq_iff.mp hseq
  cases k with
  | zero => exact hA0
  | succ m => exact (hAstep m).1

private lemma mapClusterPt_of_tendsto_comp {X : Type*} [TopologicalSpace X]
    {u : ℕ → X} {x : X} {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop)
    (hlim : Tendsto (u ∘ ψ) atTop (𝓝 x)) :
    MapClusterPt x atTop u := by
  rw [mapClusterPt_iff_frequently]
  intro s hs
  rw [frequently_atTop]
  intro N
  have h1 : ∀ᶠ j in atTop, u (ψ j) ∈ s := hlim hs
  have h2 : ∀ᶠ j in atTop, N ≤ ψ j := hψ (eventually_ge_atTop N)
  obtain ⟨j, hj1, hj2⟩ := (h1.and h2).exists
  exact ⟨ψ j, hj2, hj1⟩

private lemma tendsto_buresWassersteinSq_comp {A B : ℕ → Matrix n n ℝ}
    (hA_psd : ∀ k, (A k).PosSemidef) (hB_psd : ∀ k, (B k).PosSemidef)
    {A_star B_star : Matrix n n ℝ} (hA_star : A_star.PosSemidef) (hB_star : B_star.PosSemidef)
    {φ : ℕ → ℕ} (hA_lim : Tendsto (fun j ↦ A (φ j)) atTop (𝓝 A_star))
    (hB_lim : Tendsto (fun j ↦ B (φ j)) atTop (𝓝 B_star)) :
    Tendsto (fun j ↦ buresWassersteinSq (A (φ j)) (B (φ j))) atTop
      (𝓝 (buresWassersteinSq A_star B_star)) := by
  let S : Set (Matrix n n ℝ × Matrix n n ℝ) := {p | p.1.PosSemidef ∧ p.2.PosSemidef}
  have hcont : ContinuousWithinAt
      (fun p : Matrix n n ℝ × Matrix n n ℝ ↦ buresWassersteinSq p.1 p.2)
      S (A_star, B_star) :=
    continuousOn_buresWassersteinSq (A_star, B_star) ⟨hA_star, hB_star⟩
  have hsub : Tendsto (fun j ↦ (A (φ j), B (φ j))) atTop (𝓝[S] (A_star, B_star)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨hA_lim.prodMk_nhds hB_lim, Eventually.of_forall fun j ↦ ⟨hA_psd (φ j), hB_psd (φ j)⟩⟩
  exact hcont.tendsto.comp hsub

private lemma isMinOn_right_of_tendsto_subseq {𝒜 ℬ : Set (Matrix n n ℝ)}
    (h𝒜_psd : ∀ X ∈ 𝒜, X.PosSemidef) (hℬ_psd : ∀ X ∈ ℬ, X.PosSemidef)
    {A B : ℕ → Matrix n n ℝ} (hseq : IsAlternatingBuresSeq 𝒜 ℬ A B)
    {A_star B_star : Matrix n n ℝ} (hA_star : A_star.PosSemidef) (hB_star : B_star.PosSemidef)
    {φ : ℕ → ℕ} (hA_lim : Tendsto (fun j ↦ A (φ j)) atTop (𝓝 A_star))
    (hB_lim : Tendsto (fun j ↦ B (φ j)) atTop (𝓝 B_star)) :
    IsMinOn (fun X ↦ buresWassersteinSq A_star X) ℬ B_star := by
  have hAmem : ∀ k, A k ∈ 𝒜 := mem_left_of_isAlternatingBuresSeq hseq
  obtain ⟨_, hBstep, _⟩ := isAlternatingBuresSeq_iff.mp hseq
  have hBmem : ∀ k, B k ∈ ℬ := fun k ↦ (hBstep k).1
  intro X hX
  dsimp only
  have hlhs : Tendsto (fun j ↦ buresWassersteinSq (A (φ j)) (B (φ j))) atTop
      (𝓝 (buresWassersteinSq A_star B_star)) :=
    tendsto_buresWassersteinSq_comp (fun k ↦ h𝒜_psd (A k) (hAmem k))
      (fun k ↦ hℬ_psd (B k) (hBmem k)) hA_star hB_star hA_lim hB_lim
  have hrhs : Tendsto (fun j ↦ buresWassersteinSq (A (φ j)) X) atTop
      (𝓝 (buresWassersteinSq A_star X)) :=
    tendsto_buresWassersteinSq_comp (fun k ↦ h𝒜_psd (A k) (hAmem k))
      (fun _ ↦ hℬ_psd X hX) hA_star (hℬ_psd X hX) hA_lim tendsto_const_nhds
  exact le_of_tendsto_of_tendsto' hlhs hrhs fun j ↦ (hBstep (φ j)).2 hX

private lemma isMinOn_left_of_tendsto_subseq {𝒜 ℬ : Set (Matrix n n ℝ)}
    (h𝒜_psd : ∀ X ∈ 𝒜, X.PosSemidef) (hℬ_psd : ∀ X ∈ ℬ, X.PosSemidef)
    {A B : ℕ → Matrix n n ℝ} (hseq : IsAlternatingBuresSeq 𝒜 ℬ A B)
    {A_star B_star : Matrix n n ℝ} (hA_star : A_star.PosSemidef) (hB_star : B_star.PosSemidef)
    {φ : ℕ → ℕ} (hφ_mono : StrictMono φ)
    (hA_lim : Tendsto (fun j ↦ A (φ j)) atTop (𝓝 A_star))
    (hB_lim : Tendsto (fun j ↦ B (φ j)) atTop (𝓝 B_star)) :
    IsMinOn (fun X ↦ buresWassersteinSq X B_star) 𝒜 A_star := by
  have hAmem : ∀ k, A k ∈ 𝒜 := mem_left_of_isAlternatingBuresSeq hseq
  obtain ⟨_, hBstep, hAstep⟩ := isAlternatingBuresSeq_iff.mp hseq
  have hBmem : ∀ k, B k ∈ ℬ := fun k ↦ (hBstep k).1
  let u : ℕ → ℝ := fun k ↦ buresWassersteinSq (A k) (B k)
  let v : ℕ → ℝ := fun k ↦ buresWassersteinSq (A (k + 1)) (B k)
  have hu_anti : Antitone u := buresWassersteinSq_antitone_of_isAlternatingBuresSeq
    h𝒜_psd hℬ_psd hseq
  have hu_bdd : BddBelow (Set.range u) := ⟨0, by
    rintro _ ⟨k, rfl⟩
    exact buresWassersteinSq_nonneg (h𝒜_psd (A k) (hAmem k)) (hℬ_psd (B k) (hBmem k))⟩
  have hu_inf : Tendsto u atTop (𝓝 (⨅ k, u k)) := tendsto_atTop_ciInf hu_anti hu_bdd
  have hu_sub_inf : Tendsto (fun j ↦ u (φ j)) atTop (𝓝 (⨅ k, u k)) :=
    hu_inf.comp hφ_mono.tendsto_atTop
  have hu_sub_star : Tendsto (fun j ↦ u (φ j)) atTop
      (𝓝 (buresWassersteinSq A_star B_star)) :=
    tendsto_buresWassersteinSq_comp (fun k ↦ h𝒜_psd (A k) (hAmem k))
      (fun k ↦ hℬ_psd (B k) (hBmem k)) hA_star hB_star hA_lim hB_lim
  have hinf_eq : (⨅ k, u k) = buresWassersteinSq A_star B_star :=
    tendsto_nhds_unique hu_sub_inf hu_sub_star
  have hu_lim : Tendsto u atTop (𝓝 (buresWassersteinSq A_star B_star)) :=
    hinf_eq ▸ hu_inf
  have hu_succ_lim : Tendsto (fun k ↦ u (k + 1)) atTop
      (𝓝 (buresWassersteinSq A_star B_star)) :=
    (tendsto_add_atTop_iff_nat 1).mpr hu_lim
  have hv_lim : Tendsto v atTop (𝓝 (buresWassersteinSq A_star B_star)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hu_succ_lim hu_lim
      (fun k ↦ (buresWassersteinSq_step_le_of_isAlternatingBuresSeq h𝒜_psd hℬ_psd hseq k).1)
      (fun k ↦ (buresWassersteinSq_step_le_of_isAlternatingBuresSeq h𝒜_psd hℬ_psd hseq k).2)
  have hv_sub : Tendsto (fun j ↦ v (φ j)) atTop (𝓝 (buresWassersteinSq A_star B_star)) :=
    hv_lim.comp hφ_mono.tendsto_atTop
  intro X hX
  dsimp only
  have hrhs : Tendsto (fun j ↦ buresWassersteinSq X (B (φ j))) atTop
      (𝓝 (buresWassersteinSq X B_star)) :=
    tendsto_buresWassersteinSq_comp (fun _ ↦ h𝒜_psd X hX)
      (fun k ↦ hℬ_psd (B k) (hBmem k)) (h𝒜_psd X hX) hB_star tendsto_const_nhds hB_lim
  refine le_of_tendsto_of_tendsto' hv_sub hrhs fun j ↦ ?_
  dsimp only [v]
  rw [buresWassersteinSq_comm (h𝒜_psd (A (φ j + 1)) (hAmem (φ j + 1)))
      (hℬ_psd (B (φ j)) (hBmem (φ j))),
    buresWassersteinSq_comm (h𝒜_psd X hX) (hℬ_psd (B (φ j)) (hBmem (φ j)))]
  exact (hAstep (φ j)).2 hX

/-- **Global optimality of cluster points of alternating Bures–Wasserstein projections**: let
`𝒜, ℬ` be compact convex subsets of positive-definite matrices and `(A, B)` be an alternating
projection sequence (`IsAlternatingBuresSeq 𝒜 ℬ A B`). Then every cluster point
`(A_star, B_star)` of `k ↦ (A k, B k)` belongs to `𝒜 ×ˢ ℬ` and is a global minimizer of both
`buresWassersteinSq` and `buresWassersteinDist` on `𝒜 ×ˢ ℬ`. -/
theorem isMinOn_of_mapClusterPt_isAlternatingBuresSeq
    {𝒜 ℬ : Set (Matrix n n ℝ)} (h𝒜_comp : IsCompact 𝒜) (hℬ_comp : IsCompact ℬ)
    (h𝒜_conv : Convex ℝ 𝒜) (hℬ_conv : Convex ℝ ℬ)
    (h𝒜_pd : ∀ A ∈ 𝒜, A.PosDef) (hℬ_pd : ∀ B ∈ ℬ, B.PosDef)
    {A B : ℕ → Matrix n n ℝ} (hseq : IsAlternatingBuresSeq 𝒜 ℬ A B)
    {A_star B_star : Matrix n n ℝ}
    (hclus : MapClusterPt (A_star, B_star) Filter.atTop (fun k ↦ (A k, B k))) :
    (A_star, B_star) ∈ 𝒜 ×ˢ ℬ ∧
      IsMinOn (fun p : Matrix n n ℝ × Matrix n n ℝ ↦ buresWassersteinSq p.1 p.2)
        (𝒜 ×ˢ ℬ) (A_star, B_star) ∧
      IsMinOn (fun p : Matrix n n ℝ × Matrix n n ℝ ↦ buresWassersteinDist p.1 p.2)
        (𝒜 ×ˢ ℬ) (A_star, B_star) := by
  have h𝒜_psd : ∀ X ∈ 𝒜, X.PosSemidef := fun X hX ↦ (h𝒜_pd X hX).posSemidef
  have hℬ_psd : ∀ X ∈ ℬ, X.PosSemidef := fun X hX ↦ (hℬ_pd X hX).posSemidef
  have hAmem : ∀ k, A k ∈ 𝒜 := mem_left_of_isAlternatingBuresSeq hseq
  have hBmem : ∀ k, B k ∈ ℬ := fun k ↦ (isAlternatingBuresSeq_iff.mp hseq).2.1 k |>.1
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := hclus.tendsto_subseq
  have hA_lim : Tendsto (fun j ↦ A (φ j)) atTop (𝓝 A_star) :=
    continuous_fst.continuousAt.tendsto.comp hφ_lim
  have hB_lim : Tendsto (fun j ↦ B (φ j)) atTop (𝓝 B_star) :=
    continuous_snd.continuousAt.tendsto.comp hφ_lim
  have hA_star_mem : A_star ∈ 𝒜 :=
    h𝒜_comp.isClosed.mem_of_tendsto hA_lim (Eventually.of_forall fun j ↦ hAmem (φ j))
  have hB_star_mem : B_star ∈ ℬ :=
    hℬ_comp.isClosed.mem_of_tendsto hB_lim (Eventually.of_forall fun j ↦ hBmem (φ j))
  have hA_star_pd : A_star.PosDef := h𝒜_pd A_star hA_star_mem
  have hB_star_pd : B_star.PosDef := hℬ_pd B_star hB_star_mem
  have hminB := isMinOn_right_of_tendsto_subseq h𝒜_psd hℬ_psd hseq
    hA_star_pd.posSemidef hB_star_pd.posSemidef hA_lim hB_lim
  have hminA := isMinOn_left_of_tendsto_subseq h𝒜_psd hℬ_psd hseq
    hA_star_pd.posSemidef hB_star_pd.posSemidef hφ_mono hA_lim hB_lim
  have hmin_prod_sq := isMinOn_buresWassersteinSq_prod_of_coordinatewise_isMinOn
    h𝒜_conv hℬ_conv h𝒜_psd hℬ_psd hA_star_mem hB_star_mem hA_star_pd hB_star_pd hminB hminA
  exact ⟨⟨hA_star_mem, hB_star_mem⟩, hmin_prod_sq,
    (isMinOn_buresWassersteinDist_prod_iff_sq h𝒜_psd hℬ_psd).mpr hmin_prod_sq⟩

/-- **Convergence of squared distances to the set-to-set infimum**: for compact convex sets
`𝒜, ℬ` of positive-definite matrices and any alternating sequence `IsAlternatingBuresSeq 𝒜 ℬ A B`,
`buresWassersteinSq (A k) (B k)` converges to the global minimum of `buresWassersteinSq` on
`𝒜 ×ˢ ℬ`. -/
theorem tendsto_sInf_buresWassersteinSq_of_isAlternatingBuresSeq
    {𝒜 ℬ : Set (Matrix n n ℝ)} (h𝒜_comp : IsCompact 𝒜) (hℬ_comp : IsCompact ℬ)
    (h𝒜_conv : Convex ℝ 𝒜) (hℬ_conv : Convex ℝ ℬ)
    (h𝒜_pd : ∀ A ∈ 𝒜, A.PosDef) (hℬ_pd : ∀ B ∈ ℬ, B.PosDef)
    {A B : ℕ → Matrix n n ℝ} (hseq : IsAlternatingBuresSeq 𝒜 ℬ A B) :
    Filter.Tendsto (fun k ↦ buresWassersteinSq (A k) (B k)) Filter.atTop
      (nhds (sInf ((fun p : Matrix n n ℝ × Matrix n n ℝ ↦ buresWassersteinSq p.1 p.2) ''
        (𝒜 ×ˢ ℬ)))) := by
  have h𝒜_psd : ∀ X ∈ 𝒜, X.PosSemidef := fun X hX ↦ (h𝒜_pd X hX).posSemidef
  have hℬ_psd : ∀ X ∈ ℬ, X.PosSemidef := fun X hX ↦ (hℬ_pd X hX).posSemidef
  have hAmem : ∀ k, A k ∈ 𝒜 := mem_left_of_isAlternatingBuresSeq hseq
  have hBmem : ∀ k, B k ∈ ℬ := fun k ↦ (isAlternatingBuresSeq_iff.mp hseq).2.1 k |>.1
  obtain ⟨⟨A_star, B_star⟩, hmem_star, φ, hφ_mono, hφ_lim⟩ :=
    (h𝒜_comp.prod hℬ_comp).tendsto_subseq (x := fun k ↦ (A k, B k)) fun k ↦ ⟨hAmem k, hBmem k⟩
  have hclus : MapClusterPt (A_star, B_star) atTop (fun k ↦ (A k, B k)) :=
    mapClusterPt_of_tendsto_comp hφ_mono.tendsto_atTop hφ_lim
  obtain ⟨_, hmin_sq, _⟩ :=
    isMinOn_of_mapClusterPt_isAlternatingBuresSeq
      h𝒜_comp hℬ_comp h𝒜_conv hℬ_conv h𝒜_pd hℬ_pd hseq hclus
  have hleast : IsLeast
      ((fun p : Matrix n n ℝ × Matrix n n ℝ ↦ buresWassersteinSq p.1 p.2) '' (𝒜 ×ˢ ℬ))
      (buresWassersteinSq A_star B_star) := by
    refine ⟨⟨(A_star, B_star), hmem_star, rfl⟩, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    exact hmin_sq hp
  rw [hleast.csInf_eq]
  let u : ℕ → ℝ := fun k ↦ buresWassersteinSq (A k) (B k)
  have hu_anti : Antitone u :=
    buresWassersteinSq_antitone_of_isAlternatingBuresSeq h𝒜_psd hℬ_psd hseq
  have hu_bdd : BddBelow (Set.range u) := ⟨0, by
    rintro _ ⟨k, rfl⟩
    exact buresWassersteinSq_nonneg (h𝒜_psd (A k) (hAmem k)) (hℬ_psd (B k) (hBmem k))⟩
  have hu_inf : Tendsto u atTop (𝓝 (⨅ k, u k)) := tendsto_atTop_ciInf hu_anti hu_bdd
  have hu_sub_inf : Tendsto (fun j ↦ u (φ j)) atTop (𝓝 (⨅ k, u k)) :=
    hu_inf.comp hφ_mono.tendsto_atTop
  have hu_sub_star : Tendsto (fun j ↦ u (φ j)) atTop
      (𝓝 (buresWassersteinSq A_star B_star)) :=
    tendsto_buresWassersteinSq_comp (fun k ↦ h𝒜_psd (A k) (hAmem k))
      (fun k ↦ hℬ_psd (B k) (hBmem k)) (h𝒜_pd A_star hmem_star.1).posSemidef
      (hℬ_pd B_star hmem_star.2).posSemidef
      (continuous_fst.continuousAt.tendsto.comp hφ_lim)
      (continuous_snd.continuousAt.tendsto.comp hφ_lim)
  have hinf_eq : (⨅ k, u k) = buresWassersteinSq A_star B_star :=
    tendsto_nhds_unique hu_sub_inf hu_sub_star
  exact hinf_eq ▸ hu_inf

/-- **Convergence of Bures–Wasserstein distances to the set-to-set infimum**: for compact convex
sets `𝒜, ℬ` of positive-definite matrices and any alternating sequence
`IsAlternatingBuresSeq 𝒜 ℬ A B`, `buresWassersteinDist (A k) (B k)` converges to the global
minimum of `buresWassersteinDist` on `𝒜 ×ˢ ℬ`. -/
theorem tendsto_sInf_buresWassersteinDist_of_isAlternatingBuresSeq
    {𝒜 ℬ : Set (Matrix n n ℝ)} (h𝒜_comp : IsCompact 𝒜) (hℬ_comp : IsCompact ℬ)
    (h𝒜_conv : Convex ℝ 𝒜) (hℬ_conv : Convex ℝ ℬ)
    (h𝒜_pd : ∀ A ∈ 𝒜, A.PosDef) (hℬ_pd : ∀ B ∈ ℬ, B.PosDef)
    {A B : ℕ → Matrix n n ℝ} (hseq : IsAlternatingBuresSeq 𝒜 ℬ A B) :
    Filter.Tendsto (fun k ↦ buresWassersteinDist (A k) (B k)) Filter.atTop
      (nhds (sInf ((fun p : Matrix n n ℝ × Matrix n n ℝ ↦ buresWassersteinDist p.1 p.2) ''
        (𝒜 ×ˢ ℬ)))) := by
  have hAmem : ∀ k, A k ∈ 𝒜 := mem_left_of_isAlternatingBuresSeq hseq
  have hBmem : ∀ k, B k ∈ ℬ := fun k ↦ (isAlternatingBuresSeq_iff.mp hseq).2.1 k |>.1
  obtain ⟨⟨A_star, B_star⟩, hmem_star, φ, hφ_mono, hφ_lim⟩ :=
    (h𝒜_comp.prod hℬ_comp).tendsto_subseq (x := fun k ↦ (A k, B k)) fun k ↦ ⟨hAmem k, hBmem k⟩
  have hclus : MapClusterPt (A_star, B_star) atTop (fun k ↦ (A k, B k)) :=
    mapClusterPt_of_tendsto_comp hφ_mono.tendsto_atTop hφ_lim
  obtain ⟨_, hmin_sq, hmin_dist⟩ :=
    isMinOn_of_mapClusterPt_isAlternatingBuresSeq
      h𝒜_comp hℬ_comp h𝒜_conv hℬ_conv h𝒜_pd hℬ_pd hseq hclus
  have hleast_sq : IsLeast
      ((fun p : Matrix n n ℝ × Matrix n n ℝ ↦ buresWassersteinSq p.1 p.2) '' (𝒜 ×ˢ ℬ))
      (buresWassersteinSq A_star B_star) := by
    refine ⟨⟨(A_star, B_star), hmem_star, rfl⟩, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    exact hmin_sq hp
  have hleast_dist : IsLeast
      ((fun p : Matrix n n ℝ × Matrix n n ℝ ↦ buresWassersteinDist p.1 p.2) '' (𝒜 ×ˢ ℬ))
      (buresWassersteinDist A_star B_star) := by
    refine ⟨⟨(A_star, B_star), hmem_star, rfl⟩, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    exact hmin_dist hp
  rw [hleast_dist.csInf_eq]
  have hsq_lim := tendsto_sInf_buresWassersteinSq_of_isAlternatingBuresSeq
    h𝒜_comp hℬ_comp h𝒜_conv hℬ_conv h𝒜_pd hℬ_pd hseq
  rw [hleast_sq.csInf_eq] at hsq_lim
  exact (Real.continuous_sqrt.tendsto (buresWassersteinSq A_star B_star)).comp hsq_lim

/-- **Iterate convergence under a unique global minimizer**: if `𝒜, ℬ` are compact convex sets of
positive-definite matrices, `(A_star, B_star) ∈ 𝒜 ×ˢ ℬ` is the unique global minimizer of
`buresWassersteinDist` on `𝒜 ×ˢ ℬ`, and `IsAlternatingBuresSeq 𝒜 ℬ A B`, then
`k ↦ (A k, B k)` converges to `(A_star, B_star)`. -/
theorem tendsto_of_unique_isMinOn_isAlternatingBuresSeq
    {𝒜 ℬ : Set (Matrix n n ℝ)} (h𝒜_comp : IsCompact 𝒜) (hℬ_comp : IsCompact ℬ)
    (h𝒜_conv : Convex ℝ 𝒜) (hℬ_conv : Convex ℝ ℬ)
    (h𝒜_pd : ∀ A ∈ 𝒜, A.PosDef) (hℬ_pd : ∀ B ∈ ℬ, B.PosDef)
    {A B : ℕ → Matrix n n ℝ} (hseq : IsAlternatingBuresSeq 𝒜 ℬ A B)
    {A_star B_star : Matrix n n ℝ}
    (huniq : ∀ p ∈ 𝒜 ×ˢ ℬ,
      IsMinOn (fun q : Matrix n n ℝ × Matrix n n ℝ ↦ buresWassersteinDist q.1 q.2)
        (𝒜 ×ˢ ℬ) p → p = (A_star, B_star)) :
    Filter.Tendsto (fun k ↦ (A k, B k)) Filter.atTop (nhds (A_star, B_star)) := by
  have hAmem : ∀ k, A k ∈ 𝒜 := mem_left_of_isAlternatingBuresSeq hseq
  have hBmem : ∀ k, B k ∈ ℬ := fun k ↦ (isAlternatingBuresSeq_iff.mp hseq).2.1 k |>.1
  refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨p_star, hp_mem, ms, hms_mono, hms_lim⟩ :=
    (h𝒜_comp.prod hℬ_comp).tendsto_subseq (x := fun m ↦ (A (ns m), B (ns m)))
      fun m ↦ ⟨hAmem (ns m), hBmem (ns m)⟩
  have hclus : MapClusterPt p_star atTop (fun k ↦ (A k, B k)) :=
    mapClusterPt_of_tendsto_comp (hns.comp hms_mono.tendsto_atTop) hms_lim
  obtain ⟨_, _, hmin_dist⟩ :=
    isMinOn_of_mapClusterPt_isAlternatingBuresSeq
      h𝒜_comp hℬ_comp h𝒜_conv hℬ_conv h𝒜_pd hℬ_pd hseq hclus
  have hp_eq : p_star = (A_star, B_star) := huniq p_star hp_mem hmin_dist
  exact ⟨ms, hp_eq ▸ hms_lim⟩

end GlobalConvergence

/-! ### 5. Concrete Non-Vacuity `Fin 2` Witness -/

section FinTwoWitness

/-- **Concrete `Fin 2` non-degenerate witness for global alternating-projection convergence**:
for the nonempty compact convex subsets
`𝒜 = {diagonal ![t, 1] | t ∈ [1, 4]}` and `ℬ = {diagonal ![s, 4] | s ∈ [9, 16]}`
of positive-definite `2 × 2` real matrices, `(diagonal ![4, 1], diagonal ![9, 4])` is the unique
global minimizer of `buresWassersteinDist` on `𝒜 ×ˢ ℬ` with squared distance `2` and distance
`Real.sqrt 2`, and the alternating Bures–Wasserstein projection sequence starting from
`A₀ = diagonal ![1, 1]` exists and converges to `(diagonal ![4, 1], diagonal ![9, 4])`. -/
theorem alternating_bures_compact_convex_fin_two_witness :
    let 𝒜 : Set (Matrix (Fin 2) (Fin 2) ℝ) :=
      Set.image (fun t : ℝ ↦ diagonal (![t, 1] : Fin 2 → ℝ)) (Set.Icc 1 4)
    let ℬ : Set (Matrix (Fin 2) (Fin 2) ℝ) :=
      Set.image (fun s : ℝ ↦ diagonal (![s, 4] : Fin 2 → ℝ)) (Set.Icc 9 16)
    let A_star : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![4, 1]
    let B_star : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![9, 4]
    IsCompact 𝒜 ∧ IsCompact ℬ ∧ Convex ℝ 𝒜 ∧ Convex ℝ ℬ ∧
      (∀ X ∈ 𝒜, X.PosDef) ∧ (∀ Y ∈ ℬ, Y.PosDef) ∧
      (A_star, B_star) ∈ 𝒜 ×ˢ ℬ ∧
      buresWassersteinSq A_star B_star = 2 ∧
      buresWassersteinDist A_star B_star = Real.sqrt 2 ∧
      (∀ p ∈ 𝒜 ×ˢ ℬ,
        IsMinOn (fun q : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ ↦
          buresWassersteinDist q.1 q.2) (𝒜 ×ˢ ℬ) p → p = (A_star, B_star)) ∧
      ∃ A B : ℕ → Matrix (Fin 2) (Fin 2) ℝ,
        A 0 = diagonal ![1, 1] ∧
        IsAlternatingBuresSeq 𝒜 ℬ A B ∧
        Filter.Tendsto (fun k ↦ (A k, B k)) Filter.atTop (nhds (A_star, B_star)) ∧
        Filter.Tendsto (fun k ↦ buresWassersteinSq (A k) (B k)) Filter.atTop (nhds 2) ∧
        Filter.Tendsto (fun k ↦ buresWassersteinDist (A k) (B k)) Filter.atTop
          (nhds (Real.sqrt 2)) := by
  intro 𝒜 ℬ A_star B_star
  let fA : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ diagonal (![t, 1] : Fin 2 → ℝ)
  let fB : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦ diagonal (![s, 4] : Fin 2 → ℝ)
  have hfA_cont : Continuous fA := by
    refine continuous_matrix fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> dsimp only [fA] <;> fun_prop
  have hfB_cont : Continuous fB := by
    refine continuous_matrix fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> dsimp only [fB] <;> fun_prop
  have h𝒜_comp : IsCompact 𝒜 := isCompact_Icc.image hfA_cont
  have hℬ_comp : IsCompact ℬ := isCompact_Icc.image hfB_cont
  have h𝒜_conv : Convex ℝ 𝒜 := by
    rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ a b ha hb hab
    refine ⟨a * t₁ + b * t₂, convex_Icc (1 : ℝ) 4 ht₁ ht₂ ha hb hab, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hab]
  have hℬ_conv : Convex ℝ ℬ := by
    rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩ a b ha hb hab
    refine ⟨a * s₁ + b * s₂, convex_Icc (9 : ℝ) 16 hs₁ hs₂ ha hb hab, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    linarith
  have h𝒜_pd : ∀ X ∈ 𝒜, X.PosDef := by
    rintro _ ⟨t, ⟨ht1, _⟩, rfl⟩
    refine PosDef.diagonal fun i ↦ ?_
    fin_cases i <;> simp; linarith
  have hℬ_pd : ∀ Y ∈ ℬ, Y.PosDef := by
    rintro _ ⟨s, ⟨hs9, _⟩, rfl⟩
    refine PosDef.diagonal fun i ↦ ?_
    fin_cases i <;> simp; linarith
  have h𝒜_psd : ∀ X ∈ 𝒜, X.PosSemidef := fun X hX ↦ (h𝒜_pd X hX).posSemidef
  have hℬ_psd : ∀ Y ∈ ℬ, Y.PosSemidef := fun Y hY ↦ (hℬ_pd Y hY).posSemidef
  have hA_star_mem : A_star ∈ 𝒜 := ⟨4, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hB_star_mem : B_star ∈ ℬ := ⟨9, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hbw_formula : ∀ (t s : ℝ), t ∈ Set.Icc (1 : ℝ) 4 → s ∈ Set.Icc (9 : ℝ) 16 →
      buresWassersteinSq (fA t) (fB s) = (Real.sqrt s - Real.sqrt t) ^ 2 + 1 := by
    intro t s ⟨ht1, _⟩ ⟨hs9, _⟩
    rw [buresWassersteinSq_diagonal
      (fun i ↦ by fin_cases i <;> simp; linarith)
      (fun i ↦ by fin_cases i <;> simp; linarith),
      Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.sqrt_one, hsqrt4]
    ring
  have hsq_star : buresWassersteinSq A_star B_star = 2 := by
    change buresWassersteinSq (fA 4) (fB 9) = 2
    rw [hbw_formula 4 9 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩, hsqrt4, hsqrt9]
    norm_num
  have hdist_star : buresWassersteinDist A_star B_star = Real.sqrt 2 := by
    rw [buresWassersteinDist_def, hsq_star]
  have hmin_sq_star :
      IsMinOn (fun p : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ ↦
        buresWassersteinSq p.1 p.2) (𝒜 ×ˢ ℬ) (A_star, B_star) := by
    rintro ⟨_, _⟩ ⟨⟨t, ht, rfl⟩, ⟨s, hs, rfl⟩⟩
    change buresWassersteinSq A_star B_star ≤ buresWassersteinSq (fA t) (fB s)
    rw [hsq_star, hbw_formula t s ht hs]
    have hst_le : Real.sqrt t ≤ 2 := hsqrt4 ▸ Real.sqrt_le_sqrt ht.2
    have hss_ge : 3 ≤ Real.sqrt s := hsqrt9 ▸ Real.sqrt_le_sqrt hs.1
    have hdiff : 1 ≤ Real.sqrt s - Real.sqrt t := by linarith
    nlinarith
  have huniq : ∀ p ∈ 𝒜 ×ˢ ℬ,
      IsMinOn (fun q : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ ↦
        buresWassersteinDist q.1 q.2) (𝒜 ×ˢ ℬ) p → p = (A_star, B_star) := by
    rintro ⟨_, _⟩ ⟨⟨t, ht, rfl⟩, ⟨s, hs, rfl⟩⟩ hmin_p
    have hmin_p_sq := (isMinOn_buresWassersteinDist_prod_iff_sq h𝒜_psd hℬ_psd).mp hmin_p
    have hle1 : buresWassersteinSq (fA t) (fB s) ≤ 2 := by
      rw [← hsq_star]
      exact hmin_p_sq (Set.mk_mem_prod hA_star_mem hB_star_mem)
    rw [hbw_formula t s ht hs] at hle1
    have hst_le : Real.sqrt t ≤ 2 := hsqrt4 ▸ Real.sqrt_le_sqrt ht.2
    have hss_ge : 3 ≤ Real.sqrt s := hsqrt9 ▸ Real.sqrt_le_sqrt hs.1
    have hdiff_ge : 1 ≤ Real.sqrt s - Real.sqrt t := by linarith
    have hdiff_sq_le : (Real.sqrt s - Real.sqrt t) ^ 2 ≤ 1 := by linarith
    have hdiff_le : Real.sqrt s - Real.sqrt t ≤ 1 := by nlinarith
    have hst_eq : Real.sqrt t = 2 := by linarith
    have hss_eq : Real.sqrt s = 3 := by linarith
    have ht_eq : t = 4 := by
      calc t = Real.sqrt t ^ 2 := (Real.sq_sqrt (by linarith [ht.1])).symm
        _ = 4 := by rw [hst_eq]; norm_num
    have hs_eq : s = 9 := by
      calc s = Real.sqrt s ^ 2 := (Real.sq_sqrt (by linarith [hs.1])).symm
        _ = 9 := by rw [hss_eq]; norm_num
    subst ht_eq hs_eq
    rfl
  have hA₀_mem : diagonal (![1, 1] : Fin 2 → ℝ) ∈ 𝒜 :=
    ⟨1, ⟨by norm_num, by norm_num⟩, rfl⟩
  obtain ⟨A, B, hA0, hseq⟩ := exists_isAlternatingBuresSeq_of_isCompact
    h𝒜_comp hℬ_comp ⟨_, hA₀_mem⟩ ⟨_, hB_star_mem⟩ h𝒜_psd hℬ_psd hA₀_mem
  have hlim_ab := tendsto_of_unique_isMinOn_isAlternatingBuresSeq
    h𝒜_comp hℬ_comp h𝒜_conv hℬ_conv h𝒜_pd hℬ_pd hseq huniq
  have hlim_sq := tendsto_sInf_buresWassersteinSq_of_isAlternatingBuresSeq
    h𝒜_comp hℬ_comp h𝒜_conv hℬ_conv h𝒜_pd hℬ_pd hseq
  have hlim_dist := tendsto_sInf_buresWassersteinDist_of_isAlternatingBuresSeq
    h𝒜_comp hℬ_comp h𝒜_conv hℬ_conv h𝒜_pd hℬ_pd hseq
  have hleast_sq : IsLeast
      ((fun p : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ ↦
        buresWassersteinSq p.1 p.2) '' (𝒜 ×ˢ ℬ)) 2 := by
    refine ⟨⟨(A_star, B_star), Set.mk_mem_prod hA_star_mem hB_star_mem, hsq_star⟩, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    exact hsq_star ▸ hmin_sq_star hp
  have hmin_dist_star :=
    (isMinOn_buresWassersteinDist_prod_iff_sq h𝒜_psd hℬ_psd).mpr hmin_sq_star
  have hleast_dist : IsLeast
      ((fun p : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ ↦
        buresWassersteinDist p.1 p.2) '' (𝒜 ×ˢ ℬ)) (Real.sqrt 2) := by
    refine ⟨⟨(A_star, B_star), Set.mk_mem_prod hA_star_mem hB_star_mem, hdist_star⟩, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    exact hdist_star ▸ hmin_dist_star hp
  rw [hleast_sq.csInf_eq] at hlim_sq
  rw [hleast_dist.csInf_eq] at hlim_dist
  exact ⟨h𝒜_comp, hℬ_comp, h𝒜_conv, hℬ_conv, h𝒜_pd, hℬ_pd,
    ⟨hA_star_mem, hB_star_mem⟩, hsq_star, hdist_star, huniq,
    ⟨A, B, hA0, hseq, hlim_ab, hlim_sq, hlim_dist⟩⟩

end FinTwoWitness

end Papers.arxiv_2303_03883

end

end
