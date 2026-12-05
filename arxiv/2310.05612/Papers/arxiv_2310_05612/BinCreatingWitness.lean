module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Dienstbier, F. Liers, J. Rolfes, "A
   Positive Semidefinite Safe Approximation of Multivariate Distributionally Robust Constraints
   Determined by Simple Functions", arXiv:2310.05612, https://arxiv.org/abs/2310.05612. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_05612.SafeApproximations

/-!
# Bin-Creating Safe Approximation, Feasibility Threshold, and Two-Dimensional Witness

This module formalizes under standard Lean axioms the bin-creating benchmark problem, its
simplified single-box mixed-integer semidefinite safe approximation, analytical grid-refinement
feasibility threshold, and two-dimensional Slater and non-vacuity witnesses from J. Dienstbier,
F. Liers, and J. Rolfes, *A Positive Semidefinite Safe Approximation of Multivariate
Distributionally Robust Constraints Determined by Simple Functions* (`arXiv:2310.05612`).

## Main declarations

- `Papers.arxiv_2310_05612.IsBinSafeApproxFeasible`: simplified single-box bin-creating MISDP
  feasibility predicate.
- `Papers.arxiv_2310_05612.erratum_binSafeApprox_missing_box_containment`: counterexample showing
  that width-only box constraints allow `[xMinus, xPlus]` to miss active grid points where
  `bTilde = 1`.
- `Papers.arxiv_2310_05612.isCase2Feasible_of_isBinSafeApproxFeasible`: safety restoration under
  backward grid-cell containment.
- `Papers.arxiv_2310_05612.exists_case2MISDPFeasible_fullCube_of_delta_le`: analytical full-cube
  MISDP feasibility threshold `L * δ * √m ≤ 1 - b`.
- `Papers.arxiv_2310_05612.binSigmaSymm` and
  `Papers.arxiv_2310_05612.binCreating_misdp_nonvacuous_witness_m2`: joint two-dimensional
  intended-domain non-vacuity witness on `m = 2`, `T = [0, 1]^2`, `b = 1 / 10`, `epsMu = 1 / 10`,
  `epsSigma = 1`, `μ = 0`, and `S = binSigmaSymm`.

## Source correspondence

- `computational_results.tex`, lines 10–156: `IsBinSafeApproxFeasible`,
  `erratum_binSafeApprox_missing_box_containment`, `isCase2Feasible_of_isBinSafeApproxFeasible`,
  `exists_case2MISDPFeasible_fullCube_of_delta_le`, `binSigmaSymm`,
  `binCreating_misdp_nonvacuous_witness_m2`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2310_05612

/-- Feasibility of `(xMinus, xPlus, bTilde, y, Y₁, Y₂)` for the simplified single-box bin-creating
mixed-integer semidefinite program on `[0, N * δ]^m`. -/
def IsBinSafeApproxFeasible {m : ℕ} (N : ℕ) (b L δ : ℝ) (S : Matrix.SymmFrobenius (Fin m))
    (μ : EuclideanSpace ℝ (Fin m)) (epsMu epsSigma : ℝ) (xMinus xPlus : EuclideanSpace ℝ (Fin m))
    (bTilde : EuclideanSpace ℝ (Fin m) → ℝ) (y : Fin 2 → ℝ)
    (Y₁ : Matrix.SymmFrobenius (Fin m ⊕ Unit)) (Y₂ : Matrix.SymmFrobenius (Fin m)) : Prop :=
  xMinus ∈ scaledUnitCube m ((N : ℝ) * δ) ∧ xPlus ∈ scaledUnitCube m ((N : ℝ) * δ) ∧
    Y₁ ∈ ProperCone.psdCone (Fin m ⊕ Unit) ∧ Y₂ ∈ ProperCone.psdCone (Fin m) ∧
    (∀ i : Fin 2, 0 ≤ y i) ∧ b ≤ -y 0 + y 1 - epsSigma * inner ℝ S Y₂ ∧
    (∀ tBar ∈ cubeGridFinset m N δ, bTilde tBar ∈ ({0, 1} : Set ℝ)) ∧
    (∀ tBar ∈ cubeGridFinset m N δ,
      0 ≤ bTilde tBar + dualQuadPoly S μ epsMu Y₁ Y₂ tBar - (-y 0 + y 1) -
        L * δ * Real.sqrt (m : ℝ)) ∧
    ∀ j : Fin m, ∀ t₀ ∈ gridBoundaryFinset m N δ j,
      δ * ((∑ r ∈ Finset.range (N + 1), bTilde (t₀ + ((r : ℝ) * δ) • eBasis m j)) - 1) ≤
        xPlus.ofLp j - xMinus.ofLp j

lemma isBinSafeApproxFeasible_def {m : ℕ} (N : ℕ) (b L δ : ℝ) (S : Matrix.SymmFrobenius (Fin m))
    (μ : EuclideanSpace ℝ (Fin m)) (epsMu epsSigma : ℝ) (xMinus xPlus : EuclideanSpace ℝ (Fin m))
    (bTilde : EuclideanSpace ℝ (Fin m) → ℝ) (y : Fin 2 → ℝ)
    (Y₁ : Matrix.SymmFrobenius (Fin m ⊕ Unit)) (Y₂ : Matrix.SymmFrobenius (Fin m)) :
    IsBinSafeApproxFeasible N b L δ S μ epsMu epsSigma xMinus xPlus bTilde y Y₁ Y₂ =
      (xMinus ∈ scaledUnitCube m ((N : ℝ) * δ) ∧ xPlus ∈ scaledUnitCube m ((N : ℝ) * δ) ∧
        Y₁ ∈ ProperCone.psdCone (Fin m ⊕ Unit) ∧ Y₂ ∈ ProperCone.psdCone (Fin m) ∧
        (∀ i : Fin 2, 0 ≤ y i) ∧ b ≤ -y 0 + y 1 - epsSigma * inner ℝ S Y₂ ∧
        (∀ tBar ∈ cubeGridFinset m N δ, bTilde tBar ∈ ({0, 1} : Set ℝ)) ∧
        (∀ tBar ∈ cubeGridFinset m N δ,
          0 ≤ bTilde tBar + dualQuadPoly S μ epsMu Y₁ Y₂ tBar - (-y 0 + y 1) -
            L * δ * Real.sqrt (m : ℝ)) ∧
        ∀ j : Fin m, ∀ t₀ ∈ gridBoundaryFinset m N δ j,
          δ * ((∑ r ∈ Finset.range (N + 1), bTilde (t₀ + ((r : ℝ) * δ) • eBasis m j)) - 1) ≤
            xPlus.ofLp j - xMinus.ofLp j) := rfl

/-- **Counterexample to width-only box constraints without active-cell containment** (`m = 1`,
`N = 2`, `δ = 1 / 2`, `b = 1 / 10`, `L = 1`, `[xMinus, xPlus] = [1/2, 1]`, `Measure.dirac 0`). -/
theorem erratum_binSafeApprox_missing_box_containment :
    let eHalf : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ 1 / 2
    let e1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ 1
    let T : Set (EuclideanSpace ℝ (Fin 1)) := scaledUnitCube 1 ((2 : ℝ) * (1 / 2))
    let S : Matrix.SymmFrobenius (Fin 1) := Matrix.SymmFrobenius.symmSingle 0 0
    ∃ (bTilde : EuclideanSpace ℝ (Fin 1) → ℝ) (y : Fin 2 → ℝ)
      (Y₁ : Matrix.SymmFrobenius (Fin 1 ⊕ Unit)),
      LipschitzOnWith (Real.toNNReal 1) (dualQuadPoly S 0 (1 / 100) Y₁ 0) T ∧
      IsBinSafeApproxFeasible 2 (1 / 10) 1 (1 / 2) S 0 (1 / 100) 1 eHalf e1 bTilde y Y₁ 0 ∧
      Measure.dirac 0 ∈ momentConfidenceAmbigSet T S 0 (1 / 100) 1 ![-1, 1] ![T, T] ∧
      (Measure.dirac 0).real (hypercube eHalf e1) < 1 / 10 := by
  intro eHalf e1 T S
  let w : EuclideanSpace ℝ (Fin 1 ⊕ Unit) :=
    WithLp.toLp 2 (Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ (-5 : ℝ)))
  let Y₁ : Matrix.SymmFrobenius (Fin 1 ⊕ Unit) := (1 / 10 : ℝ) • Matrix.SymmFrobenius.outerSelf w
  let bTilde : EuclideanSpace ℝ (Fin 1) → ℝ := fun t ↦ if t.ofLp 0 ≤ 1 / 2 then 1 else 0
  let y : Fin 2 → ℝ := ![0, 1 / 10]
  have hSeq : S.toMatrix = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp [S]
  have hd_val : ∀ t, dualQuadPoly S 0 (1 / 100) Y₁ 0 t = t.ofLp 0 - 1 / 8 := fun t ↦ by
    rw [dualQuadPoly_def, inner_zero_right, add_zero]; dsimp only [Y₁]
    rw [inner_smul_right, Matrix.SymmFrobenius.inner_outerSelf_right]
    simp only [w, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Finset.univ_unique,
      Fin.default_eq_zero, PUnit.default_eq_unit, Finset.sum_singleton, Sum.elim_inl, Sum.elim_inr,
      toMatrix_quadBlockSymm_inl_inl, toMatrix_quadBlockSymm_inl_inr,
      toMatrix_quadBlockSymm_inr_inl, toMatrix_quadBlockSymm_inr_inr, hSeq, Matrix.one_apply_eq,
      sub_zero]; ring
  have hY₁_psd : Y₁ ∈ ProperCone.psdCone (Fin 1 ⊕ Unit) :=
    ProperCone.mem_psdCone_iff.mpr
      ((ProperCone.mem_psdCone_iff.mp (ProperCone.outerSelf_mem_psdCone w)).smul (by norm_num))
  have hT_meas : MeasurableSet T := measurableSet_hypercube _ _
  have h0T : (0 : EuclideanSpace ℝ (Fin 1)) ∈ T := mem_scaledUnitCube_iff.mpr fun _ ↦ by norm_num
  have h0Tc : (Measure.dirac 0) Tᶜ = 0 := by rw [Measure.dirac_apply' 0 hT_meas.compl]; simp [h0T]
  refine ⟨bTilde, y, Y₁, ?_, ?_, ?_, ?_⟩
  · refine LipschitzOnWith.of_dist_le_mul fun t₁ _ t₂ _ ↦ ?_
    rw [Real.coe_toNNReal 1 zero_le_one, one_mul, Real.dist_eq, hd_val t₁, hd_val t₂, dist_eq_norm]
    exact ((sq_eq_sq₀ (abs_nonneg _) (norm_nonneg _)).mp <| by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, WithLp.ofLp_sub, Pi.sub_apply,
        Real.norm_eq_abs, sq_abs, sq_abs]; ring).le
  · refine ⟨mem_scaledUnitCube_iff.mpr fun _ ↦ by simp [eHalf]; norm_num,
      mem_scaledUnitCube_iff.mpr fun _ ↦ by simp [e1], hY₁_psd, (ProperCone.psdCone _).zero_mem,
      fun i ↦ by fin_cases i <;> norm_num [y], by rw [inner_zero_right]; norm_num [y],
      fun _ _ ↦ by dsimp only [bTilde]; split_ifs <;> simp, ?_, ?_⟩
    · intro tBar htBar; rw [Nat.cast_one, Real.sqrt_one, hd_val tBar]
      obtain ⟨idx, rfl⟩ := mem_cubeGridFinset_iff_exists_gridPoint.mp htBar
      have hidx0 : (idx 0 : ℕ) = 0 ∨ (idx 0 : ℕ) = 1 ∨ (idx 0 : ℕ) = 2 := by omega
      have hg_val : (gridPoint 1 2 (1 / 2) idx).ofLp 0 = ((idx 0 : ℕ) : ℝ) * (1 / 2) := rfl
      dsimp only [bTilde, y]; rw [hg_val]
      rcases hidx0 with h0 | h1 | h2
      · simp only [h0, Nat.cast_zero, zero_mul, Fin.isValue]; norm_num
      · simp only [h1, Nat.cast_one, one_mul, Fin.isValue]; norm_num
      · simp only [h2, Nat.cast_ofNat, Fin.isValue]; norm_num
    · intro j t₀ ht₀; fin_cases j
      have ht₀0 : t₀.ofLp 0 = 0 := (mem_gridBoundaryFinset_iff.mp ht₀).2
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      have hp : ∀ r : ℝ, (t₀ + (r * (1 / 2)) • eBasis 1 0).ofLp 0 = r * (1 / 2) := fun r ↦ by
        simp [ht₀0, ofLp_eBasis]
      dsimp only [bTilde]
      simp only [Fin.zero_eta, Fin.isValue, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, hp]
      change (1 / 2 : ℝ) * (((if (0 : ℝ) * (1 / 2) ≤ 1 / 2 then 1 else 0) +
        (if (1 : ℝ) * (1 / 2) ≤ 1 / 2 then 1 else 0) +
        (if (2 : ℝ) * (1 / 2) ≤ 1 / 2 then 1 else 0)) - 1) ≤ 1 - 1 / 2; norm_num
  · refine ⟨inferInstance, h0Tc,
      memLp_two_id_of_isBounded_of_compl_eq_zero (isCompact_hypercube _ _).isBounded _ h0Tc,
      ?_, ?_, fun i ↦ ?_⟩
    · rw [integral_dirac]
      refine ProperCone.mem_psdCone_iff.mpr (Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
        (firstMomentSymm S 0 (1 / 100) 0).isHermitian_toMatrix fun v ↦ ?_)
      rw [star_trivial]
      exact (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i))).trans
        (rayleigh_firstMomentSymm_at_mean 0 (c := 1) (epsMu := 1 / 100) (S := S)
          (fun u ↦ by simp [dotProduct, Matrix.mulVec, hSeq]) v)
    · rw [integral_dirac, secondMomentSymm_eq_neg_posSecondMomentSymm, posSecondMomentSymm_def,
        sub_self, Matrix.SymmFrobenius.outerSelf_zero, neg_zero, zero_sub, neg_neg, one_smul]
      exact ProperCone.mem_psdCone_iff.mpr (hSeq ▸ Matrix.PosDef.one).posSemidef
    · rw [Measure.real, Measure.dirac_apply' 0 (by fin_cases i <;> exact hT_meas)]
      fin_cases i <;> simp [h0T]
  · have hnot : (0 : EuclideanSpace ℝ (Fin 1)) ∉ hypercube eHalf e1 := fun h ↦ by
      have h0 := (h 0).1; simp [eHalf] at h0; linarith
    rw [Measure.real, Measure.dirac_apply' 0 (measurableSet_hypercube eHalf e1)]
    simp [hnot]

/-- **Repaired bin-creating safe approximation** under backward grid-cell containment. -/
theorem isCase2Feasible_of_isBinSafeApproxFeasible {m N : ℕ} {b L δ : ℝ} (hδ : 0 < δ) (hL : 0 ≤ L)
    {S : Matrix.SymmFrobenius (Fin m)} {μ : EuclideanSpace ℝ (Fin m)} {epsMu epsSigma : ℝ}
    {xMinus xPlus : EuclideanSpace ℝ (Fin m)} {bTilde : EuclideanSpace ℝ (Fin m) → ℝ}
    {y : Fin 2 → ℝ} {Y₁ : Matrix.SymmFrobenius (Fin m ⊕ Unit)} {Y₂ : Matrix.SymmFrobenius (Fin m)}
    (hlip : LipschitzOnWith (Real.toNNReal L) (dualQuadPoly S μ epsMu Y₁ Y₂)
      (scaledUnitCube m ((N : ℝ) * δ)))
    (hContain : ∀ tBar ∈ cubeGridFinset m N δ, bTilde tBar = 1 → ∀ j : Fin m,
      xMinus.ofLp j ≤ max 0 (tBar.ofLp j - δ) ∧ tBar.ofLp j ≤ xPlus.ofLp j)
    (hBin : IsBinSafeApproxFeasible N b L δ S μ epsMu epsSigma xMinus xPlus bTilde y Y₁ Y₂) :
    let T := scaledUnitCube m ((N : ℝ) * δ)
    IsCase2Feasible {p | p.1 0 ∈ T ∧ p.2 0 ∈ T} b
      (momentConfidenceAmbigSet T S μ epsMu epsSigma ![-1, 1] ![T, T]) ![1] ![xMinus] ![xPlus] := by
  intro T; obtain ⟨hxm, hxp, hY₁, hY₂, hy, hobj, hb_mem, hdisc, -⟩ := hBin
  refine ⟨⟨hxm, hxp⟩, isSimpleDROFeasible_of_isTrueDualFeasible
    (fun _ ↦ measurableSet_hypercube _ _)
    (fun i ↦ by fin_cases i <;> exact measurableSet_hypercube _ _) ⟨hY₁, hY₂, hy, ?_, ?_⟩⟩
  · rw [Fin.sum_univ_two]; simpa using hobj
  · intro t ht
    have ht_b := mem_scaledUnitCube_iff.mp ht
    let idx : Fin m → Fin (N + 1) := fun j ↦
      ⟨⌈t.ofLp j / δ⌉₊, Nat.lt_succ_of_le (Nat.ceil_le.mpr ((div_le_iff₀ hδ).mpr (ht_b j).2))⟩
    let tBar : EuclideanSpace ℝ (Fin m) := gridPoint m N δ idx
    have htBar_mem : tBar ∈ cubeGridFinset m N δ :=
      mem_cubeGridFinset_iff_exists_gridPoint.mpr ⟨idx, rfl⟩
    have hcell : ∀ j : Fin m, t.ofLp j ≤ tBar.ofLp j ∧ tBar.ofLp j - δ ≤ t.ofLp j := fun j ↦ by
      refine ⟨(div_le_iff₀ hδ).mp (Nat.le_ceil (t.ofLp j / δ)), ?_⟩
      have hmul := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg (ht_b j).1 hδ.le)) hδ
      simp only [tBar, ofLp_gridPoint, idx]; linarith [div_mul_cancel₀ (t.ofLp j) hδ.ne']
    have hnorm : ‖t - tBar‖ ≤ δ * Real.sqrt (m : ℝ) := by
      refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hδ.le (Real.sqrt_nonneg _))).mp ?_
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ j : Fin m, ‖(t - tBar).ofLp j‖ ^ 2
        _ = ∑ j : Fin m, |t.ofLp j - tBar.ofLp j| ^ 2 :=
            Finset.sum_congr rfl fun j _ ↦ by rw [WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs]
        _ ≤ ∑ _j : Fin m, δ ^ 2 := Finset.sum_le_sum fun j _ ↦ by
            obtain ⟨hc1, hc2⟩ := hcell j
            exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩) 2
        _ = (δ * Real.sqrt (m : ℝ)) ^ 2 := by
            simp [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m), mul_comm]
    have hb_le_ind : bTilde tBar ≤ (hypercube xMinus xPlus).indicator 1 t := by
      rcases hb_mem tBar htBar_mem with hb0 | hb1
      · rw [Set.mem_singleton_iff.mp hb0]
        by_cases hmem : t ∈ hypercube xMinus xPlus <;> simp [hmem]
      · have h1 : bTilde tBar = 1 := hb1
        have ht_in : t ∈ hypercube xMinus xPlus := fun j ↦
          ⟨(hContain tBar htBar_mem h1 j).1.trans (max_le (ht_b j).1 (hcell j).2),
            (hcell j).1.trans (hContain tBar htBar_mem h1 j).2⟩
        rw [h1, Set.indicator_of_mem ht_in, Pi.one_apply]
    have hd := hlip.dist_le_mul t ht tBar
      (mem_scaledUnitCube_iff.mpr ((mem_cubeGridFinset_iff_mem_cubeGridSet hδ).mp htBar_mem).1)
    rw [Real.coe_toNNReal L hL, Real.dist_eq, dist_eq_norm] at hd
    rw [trueDualFunc_def, Fin.sum_univ_one, Fin.sum_univ_two]
    change 0 ≤ 1 * (hypercube xMinus xPlus).indicator 1 t + dualQuadPoly S μ epsMu Y₁ Y₂ t -
      (signReal (-1) * T.indicator 1 t * y 0 + signReal 1 * T.indicator 1 t * y 1)
    rw [signReal_of_neg (by norm_num), signReal_of_pos (by norm_num), Set.indicator_of_mem ht,
      Pi.one_apply]
    linarith [hdisc tBar htBar_mem, (abs_le.mp hd).1, mul_le_mul_of_nonneg_left hnorm hL]

/-- **Analytical full-cube MISDP feasibility threshold**: whenever `0 < δ`, `0 ≤ L`, `0 ≤ b`, and
`L * δ * √m ≤ 1 - b`, `xMinus = 0 ∈ [0, N * δ]^m` and `xPlus = (N * δ, ..., N * δ)` satisfy
`IsCase2MISDPFeasible` with `Y₁ = 0`, `Y₂ = 0`, and `y = ![0, b]`. -/
theorem exists_case2MISDPFeasible_fullCube_of_delta_le {m N : ℕ} {b L δ : ℝ}
    (hδ : 0 < δ) (hL : 0 ≤ L) (hb0 : 0 ≤ b) (hδ_le : L * δ * Real.sqrt (m : ℝ) ≤ 1 - b)
    (S : Matrix.SymmFrobenius (Fin m)) (μ : EuclideanSpace ℝ (Fin m)) (epsMu epsSigma : ℝ) :
    let T := scaledUnitCube m ((N : ℝ) * δ)
    let xMinus : Fin 1 → EuclideanSpace ℝ (Fin m) := fun _ ↦ 0
    let xPlus : Fin 1 → EuclideanSpace ℝ (Fin m) := fun _ ↦ WithLp.toLp 2 fun _ ↦ (N : ℝ) * δ
    ∃ (bTilde : Fin 1 → EuclideanSpace ℝ (Fin m) → ℝ)
      (deltaMinus deltaPlus : Fin 1 → Fin m → EuclideanSpace ℝ (Fin m) → ℝ),
      xMinus 0 ∈ T ∧ xPlus 0 ∈ T ∧
      IsCase2MISDPFeasible {p | p.1 0 ∈ T ∧ p.2 0 ∈ T} N b L δ ![1] S μ epsMu epsSigma
        ![-1, 1] ![T, T] xMinus xPlus bTilde deltaMinus deltaPlus ![0, b] 0 0 := by
  classical
  intro T xMinus xPlus
  have hxm : xMinus 0 ∈ T := mem_scaledUnitCube_iff.mpr fun _ ↦ ⟨le_rfl, by positivity⟩
  have hxp : xPlus 0 ∈ T := mem_scaledUnitCube_iff.mpr fun _ ↦ ⟨by positivity, le_rfl⟩
  have hMIP := satisfiesBoxJumpMIP_fullCube m 1 N hδ
  refine ⟨fun _ t ↦ if t ∈ cubeGridFinset m N δ then 1 else 0, fun _ _ _ ↦ 0,
    fun _ j t ↦ if t ∈ cubeGridFinset m N δ ∧ t.ofLp j = (N : ℝ) * δ then 1 else 0,
    hxm, hxp, ⟨hxm, hxp⟩, (ProperCone.psdCone _).zero_mem, (ProperCone.psdCone _).zero_mem,
    fun i ↦ by fin_cases i <;> [exact le_rfl; exact hb0],
    by rw [Fin.sum_univ_two, inner_zero_right]; simp, ?_, ?_⟩
  · intro tBar htBar
    have htBar_T : tBar ∈ T :=
      mem_scaledUnitCube_iff.mpr ((mem_cubeGridFinset_iff_mem_cubeGridSet hδ).mp htBar).1
    rw [Fin.sum_univ_one, Fin.sum_univ_two, dualQuadPoly_def, inner_zero_right, inner_zero_right]
    change 0 ≤ 1 * (if tBar ∈ cubeGridFinset m N δ then (1 : ℝ) else 0) + (-0 + 0) -
      (signReal (-1) * T.indicator 1 tBar * 0 + signReal 1 * T.indicator 1 tBar * b) -
      L * δ * Real.sqrt (m : ℝ)
    simp only [htBar, ↓reduceIte]
    rw [signReal_of_pos zero_lt_one, Set.indicator_of_mem htBar_T, Pi.one_apply]
    have _ := hL; linarith
  · convert hMIP

/-- Symmetric Frobenius wrapper around `binSigma = !![2, 1/2; 1/2, 1]`. -/
def binSigmaSymm : Matrix.SymmFrobenius (Fin 2) :=
  Matrix.SymmFrobenius.ofIsSymm binSigma isSymm_binSigma

private lemma binCreating_slater_measure_witness :
    let T : Set (EuclideanSpace ℝ (Fin 2)) := scaledUnitCube 2 1
    let S : Matrix.SymmFrobenius (Fin 2) := binSigmaSymm
    let μ : EuclideanSpace ℝ (Fin 2) := 0
    ∃ P₀ ∈ momentConfidenceAmbigSet T S μ (1 / 10) 1 ![-1, 1] ![T, T],
      IsProbabilityMeasure P₀ ∧ (∀ q, P₀ ≠ Measure.dirac q) ∧
      (∫ t, firstMomentSymm S μ (1 / 10) t ∂P₀).toMatrix.PosDef ∧
      ((∫ t, secondMomentSymm μ t ∂P₀) - (-(1 • S))).toMatrix.PosDef := by
  intro T S μ
  have hS_eq : S.toMatrix = binSigma := rfl
  have hb00 : binSigma 0 0 = 2 := rfl
  have hb01 : binSigma 0 1 = 1 / 2 := rfl
  have hb10 : binSigma 1 0 = 1 / 2 := rfl
  have hb11 : binSigma 1 1 = 1 := rfl
  have hT_meas : MeasurableSet T := measurableSet_hypercube _ _
  let p₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 / 5 : ℝ), 0]
  let μ₁ : Measure (EuclideanSpace ℝ (Fin 2)) := (1 / 2 : ENNReal) • Measure.dirac 0
  let μ₂ : Measure (EuclideanSpace ℝ (Fin 2)) := (1 / 2 : ENNReal) • Measure.dirac p₂
  let P₀ : Measure (EuclideanSpace ℝ (Fin 2)) := μ₁ + μ₂
  have h0T : (0 : EuclideanSpace ℝ (Fin 2)) ∈ T :=
    mem_scaledUnitCube_iff.mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩
  have hp₂T : p₂ ∈ T := mem_scaledUnitCube_iff.mpr fun j ↦ by
    fin_cases j <;> simp [p₂]; norm_num
  have hhalf_toReal : ((1 / 2 : ENNReal)).toReal = 1 / 2 := by norm_num
  have hhalf_sum : (2 : ENNReal)⁻¹ + 2⁻¹ = 1 := ENNReal.inv_two_add_inv_two
  have hP₀_prob : IsProbabilityMeasure P₀ := ⟨by
    simp only [P₀, μ₁, μ₂, add_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul, mul_one, one_div, hhalf_sum]⟩
  have hP₀_Tc : P₀ Tᶜ = 0 := by
    rw [add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' 0 hT_meas.compl, Measure.dirac_apply' p₂ hT_meas.compl]
    simp [h0T, hp₂T]
  have hP₀_T : P₀.real T = 1 := by
    rw [Measure.real, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply_of_mem h0T, Measure.dirac_apply_of_mem hp₂T]
    simp [one_div, hhalf_sum]
  have hint1 : ∫ t, firstMomentSymm S μ (1 / 10) t ∂P₀ =
      (1 / 2 : ℝ) • firstMomentSymm S μ (1 / 10) 0 +
        (1 / 2 : ℝ) • firstMomentSymm S μ (1 / 10) p₂ := by
    rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure (by norm_num))
        ((integrable_dirac (by simp)).smul_measure (by norm_num)),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac, hhalf_toReal]
  have hint2 : ∫ t, secondMomentSymm μ t ∂P₀ =
      (1 / 2 : ℝ) • secondMomentSymm μ 0 + (1 / 2 : ℝ) • secondMomentSymm μ p₂ := by
    rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure (by norm_num))
        ((integrable_dirac (by simp)).smul_measure (by norm_num)),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac, hhalf_toReal]
  have hM₁_pd : (∫ t, firstMomentSymm S μ (1 / 10) t ∂P₀).toMatrix.PosDef := by
    rw [hint1]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.SymmFrobenius.isHermitian_toMatrix _)
      fun w hw ↦ ?_
    rw [star_trivial]
    let M₁ := ((1 / 2 : ℝ) • firstMomentSymm S μ (1 / 10) 0 +
        (1 / 2 : ℝ) • firstMomentSymm S μ (1 / 10) p₂).toMatrix
    have hM1_00 : M₁ (.inl 0) (.inl 0) = 2 := by
      simp [M₁, toMatrix_firstMomentSymm_inl_inl, hS_eq, hb00]; norm_num
    have hM1_01 : M₁ (.inl 0) (.inl 1) = 1 / 2 := by
      simp [M₁, toMatrix_firstMomentSymm_inl_inl, hS_eq, hb01]; norm_num
    have hM1_10 : M₁ (.inl 1) (.inl 0) = 1 / 2 := by
      simp [M₁, toMatrix_firstMomentSymm_inl_inl, hS_eq, hb10]; norm_num
    have hM1_11 : M₁ (.inl 1) (.inl 1) = 1 := by
      simp [M₁, toMatrix_firstMomentSymm_inl_inl, hS_eq, hb11]; norm_num
    have hM1_0r : M₁ (.inl 0) (.inr ()) = 1 / 10 := by
      simp [M₁, toMatrix_firstMomentSymm_inl_inr, μ, p₂]; norm_num
    have hM1_r0 : M₁ (.inr ()) (.inl 0) = 1 / 10 := by
      simp [M₁, toMatrix_firstMomentSymm_inr_inl, μ, p₂]; norm_num
    have hM1_1r : M₁ (.inl 1) (.inr ()) = 0 := by
      simp [M₁, toMatrix_firstMomentSymm_inl_inr, μ, p₂]
    have hM1_r1 : M₁ (.inr ()) (.inl 1) = 0 := by
      simp [M₁, toMatrix_firstMomentSymm_inr_inl, μ, p₂]
    have hM1_rr : M₁ (.inr ()) (.inr ()) = 1 / 10 := by
      simp [M₁, toMatrix_firstMomentSymm_inr_inr]; norm_num
    have hquad : w ⬝ᵥ (M₁ *ᵥ w) =
        (w (.inl 0) + (1 / 2) * w (.inl 1)) ^ 2 + (3 / 4) * w (.inl 1) ^ 2 +
          (w (.inl 0) + (1 / 10) * w (.inr ())) ^ 2 + (9 / 100) * w (.inr ()) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_two,
        Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
      rw [hM1_00, hM1_01, hM1_10, hM1_11, hM1_0r, hM1_r0, hM1_1r, hM1_r1, hM1_rr]; ring
    change 0 < w ⬝ᵥ (M₁ *ᵥ w); rw [hquad]
    by_cases hw1 : w (.inl 1) = 0
    · by_cases hwr : w (.inr ()) = 0
      · have hw0 : w (.inl 0) ≠ 0 := fun hw0 ↦ hw <| funext fun i ↦ by
          rcases i with j | ⟨⟩
          · fin_cases j
            · exact hw0
            · exact hw1
          · exact hwr
        rw [hw1, hwr]; ring_nf; positivity
      · nlinarith [sq_pos_of_ne_zero hwr, sq_nonneg (w (.inl 0) + (1 / 2) * w (.inl 1)),
          sq_nonneg (w (.inl 1)), sq_nonneg (w (.inl 0) + (1 / 10) * w (.inr ()))]
    · nlinarith [sq_pos_of_ne_zero hw1, sq_nonneg (w (.inl 0) + (1 / 2) * w (.inl 1)),
        sq_nonneg (w (.inl 0) + (1 / 10) * w (.inr ())), sq_nonneg (w (.inr ()))]
  have hM₂_pd : ((∫ t, secondMomentSymm μ t ∂P₀) - (-(1 • S))).toMatrix.PosDef := by
    rw [hint2]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.SymmFrobenius.isHermitian_toMatrix _)
      fun v hv ↦ ?_
    rw [star_trivial]
    let M₂ := (((1 / 2 : ℝ) • secondMomentSymm μ 0 +
        (1 / 2 : ℝ) • secondMomentSymm μ p₂) - (-(1 • S))).toMatrix
    have hM2_00 : M₂ 0 0 = 99 / 50 := by
      simp [M₂, secondMomentSymm_eq_neg_posSecondMomentSymm, posSecondMomentSymm_def, hS_eq,
        hb00, μ, p₂]; norm_num
    have hM2_01 : M₂ 0 1 = 1 / 2 := by
      simp [M₂, secondMomentSymm_eq_neg_posSecondMomentSymm, posSecondMomentSymm_def, hS_eq,
        hb01, μ, p₂]
    have hM2_10 : M₂ 1 0 = 1 / 2 := by
      simp [M₂, secondMomentSymm_eq_neg_posSecondMomentSymm, posSecondMomentSymm_def, hS_eq,
        hb10, μ, p₂]
    have hM2_11 : M₂ 1 1 = 1 := by
      simp [M₂, secondMomentSymm_eq_neg_posSecondMomentSymm, posSecondMomentSymm_def, hS_eq,
        hb11, μ, p₂]
    have hquad : v ⬝ᵥ (M₂ *ᵥ v) = (173 / 100) * v 0 ^ 2 + ((1 / 2) * v 0 + v 1) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      rw [hM2_00, hM2_01, hM2_10, hM2_11]; ring
    change 0 < v ⬝ᵥ (M₂ *ᵥ v); rw [hquad]
    by_cases hv0 : v 0 = 0
    · have hv1 : v 1 ≠ 0 := fun hv1 ↦ hv <| funext fun j ↦ by fin_cases j <;> assumption
      rw [hv0]; ring_nf; positivity
    · nlinarith [sq_pos_of_ne_zero hv0, sq_nonneg ((1 / 2) * v 0 + v 1)]
  have hne_dirac : ∀ q, P₀ ≠ Measure.dirac q := fun q hq ↦ by
    have hp₂_ne0 : p₂ ≠ 0 := fun h ↦ by
      have h0 := congrFun (congrArg WithLp.ofLp h) 0; simp [p₂] at h0
    have hval0 : P₀.real {0} = 1 / 2 := by
      rw [Measure.real, add_apply, smul_apply, smul_apply,
        Measure.dirac_apply_of_mem (Set.mem_singleton 0),
        Measure.dirac_apply' p₂ (measurableSet_singleton 0)]
      simp [hp₂_ne0]
    rw [hq, Measure.real, Measure.dirac_apply' q (measurableSet_singleton 0)] at hval0
    by_cases hq0 : q = 0 <;> simp [hq0] at hval0
  exact ⟨P₀, ⟨inferInstance, hP₀_Tc,
    memLp_two_id_of_isBounded_of_compl_eq_zero (isCompact_hypercube _ _).isBounded P₀ hP₀_Tc,
    ProperCone.mem_psdCone_iff.mpr hM₁_pd.posSemidef,
    ProperCone.mem_psdCone_iff.mpr (by simpa only [one_smul] using hM₂_pd.posSemidef),
    fun i ↦ by fin_cases i <;> simp [hP₀_T]⟩, hP₀_prob, hne_dirac, hM₁_pd, by
      simpa only [one_smul] using hM₂_pd⟩

private lemma binCreating_uniform_lipschitz_m2 :
    ∃ L > 0,
      ∀ (Xc : Fin 1 → C(EuclideanSpace ℝ (Fin 2), ℝ)),
        Xc 0 (0 : EuclideanSpace ℝ (Fin 2)) ≤ 1 →
        ∀ (y : Fin 2 → ℝ) (Y₁ : Matrix.SymmFrobenius (Fin 2 ⊕ Unit))
          (Y₂ : Matrix.SymmFrobenius (Fin 2)),
          IsContinuousDualFeasible (scaledUnitCube 2 1) (1 / 10) ![1] Xc binSigmaSymm 0 (1 / 10) 1
            ![-1, 1] (fun _ ↦ ContinuousMap.const _ 1) y Y₁ Y₂ →
          LipschitzOnWith (Real.toNNReal L) (dualQuadPoly binSigmaSymm 0 (1 / 10) Y₁ Y₂)
            (scaledUnitCube 2 1) := by
  have hsqrt2_lt : Real.sqrt 2 < 2 := (Real.sqrt_lt' zero_lt_two).mpr (by norm_num)
  have hc_pos : 0 < (3 - Real.sqrt 2) / 2 := by linarith
  have hmin_c : min ((3 - Real.sqrt 2) / 2) (1 / 10) = 1 / 10 := min_eq_right (by linarith)
  have hL_pos : (0 : ℝ) < 18 + (9 / 10 / ((3 - Real.sqrt 2) / 2)) * (2 * Real.sqrt 2) := by
    positivity
  refine ⟨18 + (9 / 10 / ((3 - Real.sqrt 2) / 2)) * (2 * Real.sqrt 2), hL_pos,
    fun Xc hXc0 y Y₁ Y₂ hDual ↦ ?_⟩
  have hμT : (0 : EuclideanSpace ℝ (Fin 2)) ∈ scaledUnitCube 2 1 :=
    mem_scaledUnitCube_iff.mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩
  have hTc_mu : ∀ i : Fin 2,
      (![-1, 1] : Fin 2 → ℝ) i ≤
        signReal ((![-1, 1] : Fin 2 → ℝ) i) *
          (ContinuousMap.const _ (1 : ℝ)) (0 : EuclideanSpace ℝ (Fin 2)) := fun i ↦ by
    fin_cases i
    · change (-1 : ℝ) ≤ signReal (-1) * 1; rw [signReal_of_neg (by norm_num)]; norm_num
    · change (1 : ℝ) ≤ signReal 1 * 1; rw [signReal_of_pos zero_lt_one]; norm_num
  have hray_S : ∀ v : Fin 2 → ℝ,
      ((3 - Real.sqrt 2) / 2) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (binSigmaSymm.toMatrix *ᵥ v) :=
    rayleigh_binSigma_ge
  obtain ⟨-, htr₁_ub, htr₂_ub⟩ := trace_bounds_of_continuousDualFeasible (S := binSigmaSymm)
    hμT hc_pos hray_S (by norm_num : (0 : ℝ) < 1 / 10) zero_lt_one hTc_mu hDual
  have hsum_le : (∑ j : Fin 1, (![1] : Fin 1 → ℝ) j * Xc j 0) - 1 / 10 ≤ 9 / 10 := by
    rw [Fin.sum_univ_one]; change 1 * Xc 0 0 - 1 / 10 ≤ 9 / 10; linarith
  have htr₁_le : Y₁.toMatrix.trace ≤ 9 := by
    rw [hmin_c] at htr₁_ub
    exact htr₁_ub.trans ((div_le_div_of_nonneg_right hsum_le (by norm_num)).trans (by norm_num))
  have htr₂_le : Y₂.toMatrix.trace ≤ (9 / 10) / ((3 - Real.sqrt 2) / 2) := by
    rw [one_mul] at htr₂_ub; exact htr₂_ub.trans (div_le_div_of_nonneg_right hsum_le hc_pos.le)
  have hbd : ∀ t ∈ {s : EuclideanSpace ℝ (Fin 2) | ∀ j, 0 ≤ s.ofLp j ∧ s.ofLp j ≤ 1},
      ∀ j : Fin 2, |t.ofLp j - (0 : EuclideanSpace ℝ (Fin 2)).ofLp j| ≤ 1 := fun t ht j ↦ by
    rw [WithLp.ofLp_zero, Pi.zero_apply, sub_zero, abs_of_nonneg (ht j).1]; exact (ht j).2
  have hlip_gen := (lipschitzOnWith_quadPoly_general (m := 2) 1 1 binSigmaSymm 0 (1 / 10)
    hDual.1 hDual.2.1 hbd).2
  have hql_nn : 0 ≤ generalQuadLipConst 1 Y₁ Y₂ := by
    obtain ⟨h1, -⟩ := norm_le_trace_of_mem_psdCone hDual.1
    obtain ⟨h2, -⟩ := norm_le_trace_of_mem_psdCone hDual.2.1
    rw [generalQuadLipConst_def]; positivity
  have hql_le : generalQuadLipConst 1 Y₁ Y₂ ≤
      18 + (9 / 10 / ((3 - Real.sqrt 2) / 2)) * (2 * Real.sqrt 2) := by
    rw [generalQuadLipConst_def, one_mul, show ((2 : ℕ) : ℝ) = 2 from rfl]
    exact add_le_add ((mul_le_mul_of_nonneg_left htr₁_le zero_le_two).trans (by norm_num))
      (mul_le_mul_of_nonneg_right htr₂_le (by positivity))
  refine LipschitzOnWith.of_dist_le_mul fun t₁ ht₁ t₂ ht₂ ↦ ?_
  have hd := hlip_gen.dist_le_mul t₁ (mem_scaledUnitCube_iff.mp ht₁) t₂
    (mem_scaledUnitCube_iff.mp ht₂)
  rw [Real.coe_toNNReal _ hql_nn] at hd
  rw [Real.coe_toNNReal _ hL_pos.le]
  exact hd.trans (mul_le_mul_of_nonneg_right hql_le dist_nonneg)

/-- **Joint two-dimensional intended-domain non-vacuity witness for the bin-creating MISDP**
(`m = 2`, `T = [0, 1]^2`, `b = 1 / 10`, `epsMu = 1 / 10`, `epsSigma = 1`, `μ = 0`). -/
theorem binCreating_misdp_nonvacuous_witness_m2 :
    let T : Set (EuclideanSpace ℝ (Fin 2)) := scaledUnitCube 2 1
    let S : Matrix.SymmFrobenius (Fin 2) := binSigmaSymm
    let μ : EuclideanSpace ℝ (Fin 2) := 0
    let ε : Fin 2 → ℝ := ![-1, 1]
    let TSet : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)) := ![T, T]
    S.toMatrix.PosDef ∧
      (∀ v : Fin 2 → ℝ, ((3 - Real.sqrt 2) / 2) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (S.toMatrix *ᵥ v)) ∧
      binSigmaMinEigenvector ≠ 0 ∧
      binSigmaMinEigenvector ⬝ᵥ (S.toMatrix *ᵥ binSigmaMinEigenvector) =
        ((3 - Real.sqrt 2) / 2) * (binSigmaMinEigenvector ⬝ᵥ binSigmaMinEigenvector) ∧
      (∃ P₀ ∈ momentConfidenceAmbigSet T S μ (1 / 10) 1 ε TSet,
        IsProbabilityMeasure P₀ ∧ (∀ q, P₀ ≠ Measure.dirac q) ∧
        (∫ t, firstMomentSymm S μ (1 / 10) t ∂P₀).toMatrix.PosDef ∧
        ((∫ t, secondMomentSymm μ t ∂P₀) - (-(1 • S))).toMatrix.PosDef) ∧
      ∃ L > 0,
        (∀ (Xc : Fin 1 → C(EuclideanSpace ℝ (Fin 2), ℝ)), Xc 0 μ ≤ 1 →
          ∀ (y : Fin 2 → ℝ) (Y₁ : Matrix.SymmFrobenius (Fin 2 ⊕ Unit))
            (Y₂ : Matrix.SymmFrobenius (Fin 2)),
            IsContinuousDualFeasible T (1 / 10) ![1] Xc S μ (1 / 10) 1 ε
              (fun _ ↦ ContinuousMap.const _ 1) y Y₁ Y₂ →
            LipschitzOnWith (Real.toNNReal L) (dualQuadPoly S μ (1 / 10) Y₁ Y₂) T) ∧
        ∀ N : ℕ, ⌈L * Real.sqrt 2 / (9 / 10)⌉₊ + 1 ≤ N →
          let δ : ℝ := 1 / (N : ℝ)
          (N : ℝ) * δ = 1 ∧
          ∃ (xMinus xPlus : Fin 1 → EuclideanSpace ℝ (Fin 2))
            (bTilde : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ)
            (deltaMinus deltaPlus : Fin 1 → Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
            (y : Fin 2 → ℝ) (Y₁ : Matrix.SymmFrobenius (Fin 2 ⊕ Unit))
            (Y₂ : Matrix.SymmFrobenius (Fin 2)),
            IsCase2MISDPFeasible {p | p.1 0 ∈ T ∧ p.2 0 ∈ T} N (1 / 10) L δ ![1] S μ (1 / 10) 1
              ε TSet xMinus xPlus bTilde deltaMinus deltaPlus y Y₁ Y₂ ∧
            IsCase2Feasible {p | p.1 0 ∈ T ∧ p.2 0 ∈ T} (1 / 10)
              (momentConfidenceAmbigSet T S μ (1 / 10) 1 ε TSet) ![1] xMinus xPlus := by
  intro T S μ ε TSet
  have hT_meas : MeasurableSet T := measurableSet_hypercube _ _
  obtain ⟨L, hL_pos, hL_lip⟩ := binCreating_uniform_lipschitz_m2
  refine ⟨posDef_binSigma, rayleigh_binSigma_ge, binSigmaMinEigenvector_ne_zero,
    rayleigh_binSigmaMinEigenvector_eq, binCreating_slater_measure_witness, L, hL_pos, hL_lip,
    fun N hN ↦ ?_⟩
  intro δ
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hδ_pos : 0 < δ := div_pos zero_lt_one hN_pos
  have hNδ : (N : ℝ) * δ = 1 := mul_one_div_cancel hN_pos.ne'
  have hceil_le : L * Real.sqrt 2 / (9 / 10) ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
  have hδ_le : L * δ * Real.sqrt (2 : ℕ) ≤ 1 - 1 / 10 := by
    have h1 : L * Real.sqrt 2 ≤ (N : ℝ) * (9 / 10) :=
      (div_le_iff₀ (by norm_num : (0 : ℝ) < 9 / 10)).mp hceil_le
    have h2 : L * δ * Real.sqrt (2 : ℕ) = (L * Real.sqrt 2) / (N : ℝ) := by
      dsimp only [δ]; push_cast; ring
    rw [h2, div_le_iff₀ hN_pos]; linarith
  obtain ⟨bTilde, deltaMinus, deltaPlus, -, -, hMISDP⟩ :=
    exists_case2MISDPFeasible_fullCube_of_delta_le (m := 2) (N := N) hδ_pos hL_pos.le
      (by norm_num : (0 : ℝ) ≤ 1 / 10) hδ_le S μ (1 / 10) 1
  have hT_eq : scaledUnitCube 2 ((N : ℝ) * δ) = T := by rw [hNδ]
  have hMISDP' : IsCase2MISDPFeasible {p | p.1 0 ∈ T ∧ p.2 0 ∈ T} N (1 / 10) L δ ![1] S μ
      (1 / 10) 1 ε TSet (fun _ ↦ 0) (fun _ ↦ WithLp.toLp 2 fun _ ↦ (N : ℝ) * δ) bTilde
      deltaMinus deltaPlus ![0, 1 / 10] 0 0 := by simpa only [hT_eq] using hMISDP
  have hlip0 : LipschitzOnWith (Real.toNNReal L) (dualQuadPoly S μ (1 / 10) 0 0)
      (scaledUnitCube 2 ((N : ℝ) * δ)) :=
    LipschitzOnWith.of_dist_le_mul fun t₁ _ t₂ _ ↦ by
      rw [dualQuadPoly_def, dualQuadPoly_def, inner_zero_right, inner_zero_right,
        Real.coe_toNNReal L hL_pos.le]
      simp [mul_nonneg hL_pos.le (dist_nonneg (x := t₁) (y := t₂))]
  have hFeas := isCase2Feasible_of_isCase2MISDPFeasible_univ_conf hδ_pos hL_pos.le
    (fun i ↦ by fin_cases i <;> exact hT_meas)
    (fun i ↦ by fin_cases i <;> simp [TSet, hT_eq]) hlip0 hMISDP'
  rw [hT_eq] at hFeas
  exact ⟨hNδ, fun _ ↦ 0, fun _ ↦ WithLp.toLp 2 fun _ ↦ (N : ℝ) * δ, bTilde, deltaMinus,
    deltaPlus, ![0, 1 / 10], 0, 0, hMISDP', hFeas⟩

end Papers.arxiv_2310_05612

end
