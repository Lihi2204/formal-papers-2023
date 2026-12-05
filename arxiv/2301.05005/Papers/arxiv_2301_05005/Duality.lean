module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erik Christensen, "Bilinear forms, Schur
   multipliers, complete boundedness and duality", arXiv:2301.05005,
   https://arxiv.org/abs/2301.05005, DOI: https://doi.org/10.7146/math.scand.a-140205. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_05005.BilinearSchurT
public import Papers.arxiv_2301_05005.LinearBilinearFactorization
public import Papers.arxiv_2301_05005.UnitBalls

import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Matrix Unit-Ball Polarity, Haagerup Attainment, and Grothendieck Suprema

Formalizes the remaining duality, amplification-attainment, and Grothendieck constant results from
Section 3 of Erik Christensen's paper *Bilinear forms, Schur multipliers, complete boundedness and
duality* (`arXiv:2301.05005`, `main.tex`), proved strictly under
standard Lean axioms:

1. **Geometry and bipolarity of `unitBallCT`**: convexity, balancedness, absolute convexity,
   closedness, compactness, and bipolar equality for the bilinear-Schur unit ball `unitBallCT m n`.
2. **Unit-ball factorization characterizations**: explicit matrix factorization descriptions of
   `unitBallCF m n`, `unitBallCB m n`, and `unitBallCT m n` (with inner dimension `min m n` as well
   as unbounded inner dimension).
3. **Polar duality and dual variational norms**: entrywise conjugation isometry for the Schur
   multiplier norm, polar duality between `unitBallCB` and `unitBallCS` and between `unitBallCF`
   and `unitBallCT` (proved via Smith's column-space amplification theorem and column-normalized
   diagonal factorization), dual norm attainment formulas, and the duality deduction of
   `‖bilinT X‖ = (bilinT X).opCbNorm`.
4. **Minimal amplification level and Haagerup row-column attainment for `formB`**: equality
   `(formB X).cbNorm = ‖(formB X).matrixAmplify (min m n)‖` via one-row and one-column contraction
   matrices, and attained-maximum representation over families of length `min m n` satisfying
   `∑ s, a s * star (a s) ≤ 1` and `∑ s, star (b s) * b s ≤ 1`.
5. **Grothendieck inclusion and square-amplification suprema**: the polar inclusion
   `unitBallB m n ⊆ complexGrothendieckConst • unitBallCB m n` and the square-matrix amplification
   supremum formulas for `littleGrothendieckConst` and `complexGrothendieckConst`.

## Main declarations

- **Geometry of `unitBallCT`**: `absConvex_unitBallCT`, `zero_mem_unitBallCT`,
  `nonempty_unitBallCT`, `balanced_unitBallCT`, `convex_unitBallCT`, `isClosed_unitBallCT`,
  `isCompact_unitBallCT`, `bipolar_unitBallCT`.
- **Unit-ball factorizations**: `unitBallCF_eq_factorization`, `unitBallCB_eq_factorization`,
  `unitBallCT_eq_factorization`, `unitBallCT_eq_factorization_unbounded`.
- **Polarity and duality**: `l2OpNorm_map_star`, `schurMultiplierNorm_map_star`,
  `norm_schurS_map_star`, `cbNorm_schurS_map_star`, `polarSet_unitBallCB_eq_unitBallCS`,
  `unitBallCB_eq_polarSet_unitBallCS`, `unitBallCF_eq_polarSet_unitBallCT`,
  `polarSet_unitBallCF_eq_unitBallCT`, `unitBall_polar_duality`,
  `cbNorm_formB_eq_sSup_unitBallCS`, `cbNorm_opF_eq_sSup_unitBallCT`,
  `norm_traceInner_mul_diagonal_le_norm_bilinT`, `norm_bilinT_eq_opCbNorm_via_duality`.
- **Minimal amplification & Haagerup attainment**: `sum_mul_star_le_one_iff`,
  `sum_star_mul_le_one_iff`, `norm_sum_formB_le_norm_matrixAmplify`,
  `cbNorm_formB_eq_norm_matrixAmplify_min`, `isGreatest_haagerup_formB`,
  `cbNorm_formB_eq_sSup_haagerup`.
- **Grothendieck suprema**: `unitBallB_subset_smul_unitBallCB`,
  `littleGrothendieckConst_eq_iSup_div`, `complexGrothendieckConst_eq_iSup_div`,
  `littleGrothendieckConst_eq_sSup_nonzero`, `complexGrothendieckConst_eq_sSup_nonzero`,
  `hadamardTwo_duality_witness`.

## Source correspondence

- `main.tex`:
  - Eq.  (6th unit ball $\mathcal{CT}_{(m,n)}$ & bipolarity):
    `absConvex_unitBallCT`, `isCompact_unitBallCT`, `bipolar_unitBallCT`.
  - Proposition : `unitBallCF_eq_factorization`.
  - Proposition : `unitBallCB_eq_factorization`.
  - Proposition  & following Remark: `unitBallCT_eq_factorization`,
    `unitBallCT_eq_factorization_unbounded`.
  - Theorem  (`(\ref{PolB})`, `(\ref{PolCB})`, `(\ref{PolCF})`):
    `schurMultiplierNorm_map_star`, `unitBallCB_eq_polarSet_unitBallCS`,
    `polarSet_unitBallCB_eq_unitBallCS`, `unitBallCF_eq_polarSet_unitBallCT`,
    `polarSet_unitBallCF_eq_unitBallCT`, `unitBall_polar_duality`.
  - Corollary  (Section 3 duality proof):
    `norm_traceInner_mul_diagonal_le_norm_bilinT`, `norm_bilinT_eq_opCbNorm_via_duality`.
  - Corollary : `cbNorm_formB_eq_norm_matrixAmplify_min`.
  - Remark : `sum_mul_star_le_one_iff`, `sum_star_mul_le_one_iff`,
    `isGreatest_haagerup_formB`, `cbNorm_formB_eq_sSup_haagerup`.
  - Section 3 Grothendieck polar discussion & Theorem :
    `unitBallB_subset_smul_unitBallCB`, `littleGrothendieckConst_eq_iSup_div`,
    `complexGrothendieckConst_eq_iSup_div`, `littleGrothendieckConst_eq_sSup_nonzero`,
    `complexGrothendieckConst_eq_sSup_nonzero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_05005

open ContinuousMultilinearMap (BilinDom)
open scoped InnerProductSpace Matrix ComplexOrder Pointwise

noncomputable section

/-! ### Geometry, Compactness, and Bipolar Equality for `unitBallCT` -/

section GeometryUnitBallCT

private lemma bilinT_zero {m n : ℕ} : bilinT (0 : Matrix (Fin m) (Fin n) ℂ) = 0 := by
  ext v ξ r
  obtain ⟨a, b, rfl⟩ :
      ∃ (a : Fin m → ℂ) (b : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin m)),
        v = BilinDom.pair a b :=
    ⟨v 0, v 1, (BilinDom.pair_eta v).symm⟩
  rw [bilinT_pair]
  simp

private lemma bilinT_add {m n : ℕ} (X Y : Matrix (Fin m) (Fin n) ℂ) :
    bilinT (X + Y) = bilinT X + bilinT Y := by
  ext v ξ r
  obtain ⟨a, b, rfl⟩ :
      ∃ (a : Fin m → ℂ) (b : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin m)),
        v = BilinDom.pair a b :=
    ⟨v 0, v 1, (BilinDom.pair_eta v).symm⟩
  change (bilinT (X + Y) (BilinDom.pair a b) ξ).ofLp r =
    (bilinT X (BilinDom.pair a b) ξ).ofLp r +
      (bilinT Y (BilinDom.pair a b) ξ).ofLp r
  simp [bilinT_pair, Matrix.mul_apply, add_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul]

private lemma bilinT_smul {m n : ℕ} (c : ℂ) (X : Matrix (Fin m) (Fin n) ℂ) :
    bilinT (c • X) = c • bilinT X := by
  ext v ξ r
  obtain ⟨a, b, rfl⟩ :
      ∃ (a : Fin m → ℂ) (b : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin m)),
        v = BilinDom.pair a b :=
    ⟨v 0, v 1, (BilinDom.pair_eta v).symm⟩
  change (bilinT (c • X) (BilinDom.pair a b) ξ).ofLp r =
    c * (bilinT X (BilinDom.pair a b) ξ).ofLp r
  simp only [bilinT_pair, rectCLM_apply, Matrix.mul_apply, rowVec_apply, Matrix.hadamard_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma norm_entry_le_norm_bilinT {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ)
    (i : Fin m) (j : Fin n) : ‖X i j‖ ≤ ‖bilinT X‖ := by
  let a : Fin m → ℂ := Pi.single i 1
  let B : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin m) :=
    rectCLM (Matrix.single i j (1 : ℂ))
  let ξ : EuclideanSpace ℂ (Fin n) := PiLp.single 2 j 1
  have ha : ‖a‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun r ↦ by by_cases hr : r = i <;> simp [a, hr]
  have hB : ‖B‖ ≤ 1 := by
    rw [norm_rectCLM_eq_l2OpNorm, ← OperatorSpace.matrixNorm_self (𝕜 := ℂ),
      OperatorSpace.matrixNorm_single]
    simp
  have hξ : ‖ξ‖ = 1 := by simp [ξ]
  have heval : (bilinT X (BilinDom.pair a B) ξ).ofLp 0 = X i j := by
    simp only [bilinT_pair, rectCLM_apply, Matrix.mul_apply, rowVec_apply, Matrix.hadamard_apply,
      B, rectMat_rectCLM, a, ξ]
    rw [Finset.sum_eq_single j (fun j' _ hj' ↦ by simp [hj']) (by simp),
      Finset.sum_eq_single i (fun i' _ hi' ↦ by simp [Pi.single_eq_of_ne hi']) (by simp)]
    simp
  have h1 : ‖X i j‖ ≤ ‖bilinT X (BilinDom.pair a B)‖ := by
    calc
      ‖X i j‖ = ‖(bilinT X (BilinDom.pair a B) ξ).ofLp 0‖ := by rw [heval]
      _ ≤ ‖bilinT X (BilinDom.pair a B) ξ‖ := PiLp.norm_apply_le _ 0
      _ ≤ ‖bilinT X (BilinDom.pair a B)‖ * ‖ξ‖ := (bilinT X (BilinDom.pair a B)).le_opNorm ξ
      _ = ‖bilinT X (BilinDom.pair a B)‖ := by rw [hξ, mul_one]
  have h2 := (bilinT X).le_opNorm (BilinDom.pair a B)
  rw [Fin.prod_univ_two, BilinDom.pair_zero, BilinDom.pair_one] at h2
  exact h1.trans (h2.trans (mul_le_of_le_one_right (norm_nonneg _)
    ((mul_le_mul ha hB (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))))

/-- `unitBallCT m n` is balanced over `ℂ`. -/
lemma balanced_unitBallCT (m n : ℕ) : Balanced ℂ (unitBallCT m n) := by
  rintro c hc _ ⟨X, hX, rfl⟩
  rw [mem_unitBallCT_iff] at hX ⊢
  rw [bilinT_smul, ContinuousMultilinearMap.opCbNorm_smul]
  exact (mul_le_mul hc hX (bilinT X).opCbNorm_nonneg zero_le_one).trans_eq (one_mul 1)

/-- `unitBallCT m n` is convex over `ℝ`. -/
lemma convex_unitBallCT (m n : ℕ) : Convex ℝ (unitBallCT m n) := by
  intro X hX Y hY a b ha hb hab
  rw [mem_unitBallCT_iff] at hX hY ⊢
  change (bilinT ((a : ℂ) • X + (b : ℂ) • Y)).opCbNorm ≤ 1
  calc
    (bilinT ((a : ℂ) • X + (b : ℂ) • Y)).opCbNorm
        = (bilinT ((a : ℂ) • X) + bilinT ((b : ℂ) • Y)).opCbNorm := by rw [bilinT_add]
    _ ≤ (bilinT ((a : ℂ) • X)).opCbNorm + (bilinT ((b : ℂ) • Y)).opCbNorm :=
        ContinuousMultilinearMap.opCbNorm_add_le
          (isOpCompletelyBounded_bilinT _) (isOpCompletelyBounded_bilinT _)
    _ = a * (bilinT X).opCbNorm + b * (bilinT Y).opCbNorm := by
        rw [bilinT_smul, bilinT_smul, ContinuousMultilinearMap.opCbNorm_smul,
          ContinuousMultilinearMap.opCbNorm_smul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * 1 + b * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left hX ha) (mul_le_mul_of_nonneg_left hY hb)
    _ = 1 := by linarith

/-- `unitBallCT m n` is absolutely convex over `ℂ`. -/
lemma absConvex_unitBallCT (m n : ℕ) : AbsConvex ℂ (unitBallCT m n) := by
  refine ⟨balanced_unitBallCT m n, fun X hX Y hY a b ha hb hab ↦ ?_⟩
  have ha_eq : a = (a.re : ℂ) := Complex.ext rfl (Complex.nonneg_iff.mp ha).2.symm
  have hb_eq : b = (b.re : ℂ) := Complex.ext rfl (Complex.nonneg_iff.mp hb).2.symm
  rw [ha_eq, hb_eq]
  exact convex_unitBallCT m n hX hY (Complex.nonneg_iff.mp ha).1 (Complex.nonneg_iff.mp hb).1
    (by simpa using congrArg Complex.re hab)

/-- The zero matrix belongs to `unitBallCT m n`. -/
lemma zero_mem_unitBallCT (m n : ℕ) : (0 : Matrix (Fin m) (Fin n) ℂ) ∈ unitBallCT m n := by
  rw [mem_unitBallCT_iff]
  simp [bilinT_zero, ContinuousMultilinearMap.opCbNorm_zero]

/-- `unitBallCT m n` is nonempty. -/
lemma nonempty_unitBallCT (m n : ℕ) : (unitBallCT m n).Nonempty :=
  ⟨0, zero_mem_unitBallCT m n⟩

private lemma isClosed_sublevel_linear {m n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (L : Matrix (Fin m) (Fin n) ℂ →ₗ[ℂ] E) :
    IsClosed { X : Matrix (Fin m) (Fin n) ℂ | ‖L X‖ ≤ 1 } :=
  isClosed_le (continuous_norm.comp (LinearMap.continuous_of_finiteDimensional L))
    continuous_const

/-- `unitBallCT m n` is closed. -/
lemma isClosed_unitBallCT (m n : ℕ) : IsClosed (unitBallCT m n) := by
  have heq : unitBallCT m n = ⋂ k : ℕ, { X | ‖(bilinT X).opMatrixAmplify k‖ ≤ 1 } := by
    ext X
    simp only [mem_unitBallCT_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ContinuousMultilinearMap.opCbNorm_le_iff (isOpCompletelyBounded_bilinT X) zero_le_one
  rw [heq]
  exact isClosed_iInter fun k ↦ isClosed_sublevel_linear
    ({ toFun := fun X ↦ (bilinT X).opMatrixAmplify k
       map_add' := fun X Y ↦ by rw [bilinT_add, ContinuousMultilinearMap.opMatrixAmplify_add]
       map_smul' := fun c X ↦ by
         rw [bilinT_smul, ContinuousMultilinearMap.opMatrixAmplify_smul]; rfl } :
      Matrix (Fin m) (Fin n) ℂ →ₗ[ℂ]
        ContinuousMultilinearMap ℂ
          (fun r ↦ OpMatrix ℂ k k
            (BilinDom (Fin m → ℂ) (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin m)) r))
          (OpMatrix ℂ k k (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin 1))))

/-- `unitBallCT m n` is compact. -/
lemma isCompact_unitBallCT (m n : ℕ) : IsCompact (unitBallCT m n) := by
  let box : Set (Matrix (Fin m) (Fin n) ℂ) :=
    Set.pi Set.univ fun _ : Fin m ↦ Set.pi Set.univ fun _ : Fin n ↦ Metric.closedBall (0 : ℂ) 1
  have hbox : IsCompact box :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : ℂ) 1
  refine hbox.of_isClosed_subset (isClosed_unitBallCT m n) fun X hX i _ j _ ↦ ?_
  rw [mem_unitBallCT_iff] at hX
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_entry_le_norm_bilinT X i j).trans
    ((ContinuousMultilinearMap.norm_le_opCbNorm (isOpCompletelyBounded_bilinT X)).trans hX)

/-- Bipolar equality for `unitBallCT m n`. -/
lemma bipolar_unitBallCT (m n : ℕ) : polarSet (polarSet (unitBallCT m n)) = unitBallCT m n := by
  rw [bipolar_polarSet_eq_closure (absConvex_unitBallCT m n) (nonempty_unitBallCT m n),
    (isClosed_unitBallCT m n).closure_eq]

end GeometryUnitBallCT

/-! ### Unit-Ball Factorization Characterizations -/

section UnitBallFactorizations

/-- Factorization characterization of `unitBallCF m n` as products `C * diagonal ξ` satisfying
`Matrix.l2OpNorm C * ‖ξ‖ ≤ 1`. -/
theorem unitBallCF_eq_factorization (m n : ℕ) :
    unitBallCF m n =
      { X | ∃ (C : Matrix (Fin m) (Fin n) ℂ) (ξ : EuclideanSpace ℂ (Fin n)),
        X = C * Matrix.diagonal ξ.ofLp ∧ Matrix.l2OpNorm C * ‖ξ‖ ≤ 1 } := by
  ext X
  refine ⟨fun hX ↦ ?_, fun ⟨C, ξ, hEq, hle⟩ ↦ ?_⟩
  · rw [mem_unitBallCF_iff] at hX
    obtain ⟨ξ, C, -, -, hprod, hEq, -⟩ := exists_opF_factorization X
    exact ⟨C, ξ, hEq, hprod.trans_le hX⟩
  · rw [mem_unitBallCF_iff, hEq]
    exact (cbNorm_opF_mul_diagonal_le C ξ).trans hle

/-- Factorization characterization of `unitBallCB m n` as diagonal sandwiches
`(diagonal η)ᴴ * C * diagonal ξ` satisfying `‖η‖ * Matrix.l2OpNorm C * ‖ξ‖ ≤ 1`. -/
theorem unitBallCB_eq_factorization (m n : ℕ) :
    unitBallCB m n =
      { X | ∃ (C : Matrix (Fin m) (Fin n) ℂ)
        (η : EuclideanSpace ℂ (Fin m)) (ξ : EuclideanSpace ℂ (Fin n)),
        X = (Matrix.diagonal η.ofLp)ᴴ * C * Matrix.diagonal ξ.ofLp ∧
        ‖η‖ * Matrix.l2OpNorm C * ‖ξ‖ ≤ 1 } := by
  ext X
  refine ⟨fun hX ↦ ?_, fun ⟨C, η, ξ, hEq, hle⟩ ↦ ?_⟩
  · rw [mem_unitBallCB_iff] at hX
    obtain ⟨η, ξ, C, -, -, -, hprod, -, hEq, -⟩ := exists_formB_factorization X
    exact ⟨C, η, ξ, hEq, hprod.trans_le hX⟩
  · rw [mem_unitBallCB_iff, hEq]
    exact (cbNorm_formB_diagonal_mul_diagonal_le C η ξ).trans hle

/-- Factorization characterization of `unitBallCT m n` with inner dimension `min m n`. -/
theorem unitBallCT_eq_factorization (m n : ℕ) :
    unitBallCT m n =
      { X | ∃ (γ : EuclideanSpace ℂ (Fin m))
        (L : Matrix (Fin (min m n)) (Fin m) ℂ) (R : Matrix (Fin (min m n)) (Fin n) ℂ),
        X = Matrix.diagonal γ.ofLp * Lᴴ * R ∧
        ‖γ‖ ≤ 1 ∧ L.maxColEuclideanNorm ≤ 1 ∧ R.maxColEuclideanNorm ≤ 1 } := by
  ext X
  rw [mem_unitBallCT_iff, opCbNorm_bilinT_le_one_iff_exists_factorization]
  exact ⟨fun ⟨γ, L, R, hEq, hγ, hL, hR⟩ ↦ ⟨γ, L, R, hEq.symm, hγ, hL, hR⟩,
    fun ⟨γ, L, R, hEq, hγ, hL, hR⟩ ↦ ⟨γ, L, R, hEq.symm, hγ, hL, hR⟩⟩

/-- Unbounded-inner-dimension factorization characterization of `unitBallCT m n`. -/
theorem unitBallCT_eq_factorization_unbounded (m n : ℕ) :
    unitBallCT m n =
      { X | ∃ (l : ℕ) (γ : EuclideanSpace ℂ (Fin m))
        (L : Matrix (Fin l) (Fin m) ℂ) (R : Matrix (Fin l) (Fin n) ℂ),
        X = Matrix.diagonal γ.ofLp * Lᴴ * R ∧
        ‖γ‖ ≤ 1 ∧ L.maxColEuclideanNorm ≤ 1 ∧ R.maxColEuclideanNorm ≤ 1 } := by
  ext X
  rw [mem_unitBallCT_iff, opCbNorm_bilinT_le_one_iff_exists_any_dim]
  exact ⟨fun ⟨l, γ, L, R, hEq, hγ, hL, hR⟩ ↦ ⟨l, γ, L, R, hEq.symm, hγ, hL, hR⟩,
    fun ⟨l, γ, L, R, hEq, hγ, hL, hR⟩ ↦ ⟨l, γ, L, R, hEq.symm, hγ, hL, hR⟩⟩

end UnitBallFactorizations

/-! ### Polar Duality Between the Six Matrix Unit Balls -/

section PolarDuality

/-- Entrywise complex conjugation preserves `Matrix.l2OpNorm`. -/
lemma l2OpNorm_map_star {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) :
    Matrix.l2OpNorm (X.map star) = Matrix.l2OpNorm X := by
  rw [show X.map star = Xᴴᵀ from rfl, Matrix.l2OpNorm_transpose, Matrix.l2OpNorm_conjTranspose]

/-- Entrywise complex conjugation preserves `Matrix.schurMultiplierNorm`. -/
theorem schurMultiplierNorm_map_star {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) :
    (X.map star).schurMultiplierNorm = X.schurMultiplierNorm := by
  rw [show X.map star = Xᴴᵀ from rfl, Matrix.schurMultiplierNorm_transpose,
    Matrix.schurMultiplierNorm_conjTranspose]

/-- Entrywise complex conjugation preserves the operator norm of `schurS`. -/
lemma norm_schurS_map_star {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) :
    ‖schurS (X.map star)‖ = ‖schurS X‖ := by
  rw [norm_schurS_eq, norm_schurS_eq, schurMultiplierNorm_map_star]

/-- Entrywise complex conjugation preserves the completely bounded norm of `schurS`. -/
lemma cbNorm_schurS_map_star {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) :
    (schurS (X.map star)).cbNorm = (schurS X).cbNorm := by
  rw [cbNorm_schurS_eq, cbNorm_schurS_eq, schurMultiplierNorm_map_star]

private lemma norm_traceInner_conjTranspose_diag_mul_diag_le {m n : ℕ}
    (C X : Matrix (Fin m) (Fin n) ℂ) (η : EuclideanSpace ℂ (Fin m))
    (ξ : EuclideanSpace ℂ (Fin n)) :
    ‖traceInner ((Matrix.diagonal η.ofLp)ᴴ * C * Matrix.diagonal ξ.ofLp) X‖ ≤
      X.schurMultiplierNorm * (‖η‖ * Matrix.l2OpNorm C * ‖ξ‖) := by
  have htr :
      traceInner ((Matrix.diagonal η.ofLp)ᴴ * C * Matrix.diagonal ξ.ofLp) X =
        ⟪η, (X.map star ⊙ C).toEuclideanLin ξ⟫_ℂ := by
    rw [traceInner_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    exact trace_conjTranspose_mul_diag_mul_diag C X η.ofLp ξ.ofLp
  rw [htr]
  have hhad : Matrix.l2OpNorm (X.map star ⊙ C) ≤ X.schurMultiplierNorm * Matrix.l2OpNorm C := by
    rw [← schurMultiplierNorm_map_star X, Matrix.l2OpNorm_def, Matrix.l2OpNorm_def]
    open scoped Matrix.Norms.L2Operator in
    simpa only [Matrix.l2_opNorm_def] using
      Matrix.l2_opNorm_hadamard_le_schurMultiplierNorm_mul (X.map star) C
  have hact : ‖(X.map star ⊙ C).toEuclideanLin ξ‖ ≤ Matrix.l2OpNorm (X.map star ⊙ C) * ‖ξ‖ := by
    rw [Matrix.l2OpNorm_def]
    exact ((X.map star ⊙ C).toEuclideanRectCLM).le_opNorm ξ
  calc
    ‖⟪η, (X.map star ⊙ C).toEuclideanLin ξ⟫_ℂ‖
        ≤ ‖η‖ * ‖(X.map star ⊙ C).toEuclideanLin ξ‖ := norm_inner_le_norm _ _
    _ ≤ ‖η‖ * (Matrix.l2OpNorm (X.map star ⊙ C) * ‖ξ‖) :=
        mul_le_mul_of_nonneg_left hact (norm_nonneg η)
    _ ≤ ‖η‖ * ((X.schurMultiplierNorm * Matrix.l2OpNorm C) * ‖ξ‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hhad (norm_nonneg ξ))
          (norm_nonneg η)
    _ = X.schurMultiplierNorm * (‖η‖ * Matrix.l2OpNorm C * ‖ξ‖) := by ring

/-- Polar characterization of the Schur multiplier unit ball:
`polarSet (unitBallCB m n) = unitBallCS m n`. -/
theorem polarSet_unitBallCB_eq_unitBallCS (m n : ℕ) :
    polarSet (unitBallCB m n) = unitBallCS m n := by
  ext X
  refine ⟨fun hX ↦ ?_, fun hX Z hZ ↦ ?_⟩
  · rw [mem_unitBallCS_iff, cbNorm_schurS_eq, ← schurMultiplierNorm_map_star X]
    open scoped Matrix.Norms.L2Operator in
    refine (Matrix.schurMultiplierNorm_le_iff _).mpr fun C hC ↦ ?_
    have hC_l2 : Matrix.l2OpNorm C ≤ 1 := by
      rw [Matrix.l2OpNorm_def]
      simpa only [Matrix.l2_opNorm_def] using hC
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ ↦ ?_
    rw [one_mul]
    by_cases hξ0 : ξ = 0
    · simp [hξ0]
    · have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
      let ξ' : EuclideanSpace ℂ (Fin n) := ((‖ξ‖⁻¹ : ℝ) : ℂ) • ξ
      have hξ'_norm : ‖ξ'‖ = 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hξ_pos.le),
          inv_mul_cancel₀ hξ_pos.ne']
      let v : EuclideanSpace ℂ (Fin m) := (X.map star ⊙ C).toEuclideanRectCLM ξ'
      have hv_le : ‖v‖ ≤ 1 := by
        by_cases hv0 : v = 0
        · simp [hv0]
        · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
          let η : EuclideanSpace ℂ (Fin m) := ((‖v‖⁻¹ : ℝ) : ℂ) • v
          have hη_norm : ‖η‖ = 1 := by
            rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le),
              inv_mul_cancel₀ hv_pos.ne']
          let Z : Matrix (Fin m) (Fin n) ℂ :=
            (Matrix.diagonal η.ofLp)ᴴ * C * Matrix.diagonal ξ'.ofLp
          have hZ_mem : Z ∈ unitBallCB m n := by
            rw [mem_unitBallCB_iff]
            exact (cbNorm_formB_diagonal_mul_diagonal_le C η ξ').trans
              (by rw [hη_norm, hξ'_norm, one_mul, mul_one]; exact hC_l2)
          have hpol : ‖traceInner Z X‖ ≤ 1 := by
            rw [← traceInner_conj_symm X Z, norm_star]
            exact hX Z hZ_mem
          have htr : traceInner Z X = (‖v‖ : ℂ) := by
            have h1 : traceInner Z X = ⟪η, v⟫_ℂ := by
              rw [traceInner_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
              exact trace_conjTranspose_mul_diag_mul_diag C X η.ofLp ξ'.ofLp
            rw [h1]
            change ⟪((‖v‖⁻¹ : ℝ) : ℂ) • v, v⟫_ℂ = (‖v‖ : ℂ)
            rw [inner_smul_left, Complex.conj_ofReal,
              inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal]
            have hv_ne : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv_pos.ne'
            push_cast
            field_simp [hv_ne]
          rw [htr, Complex.norm_real, Real.norm_of_nonneg hv_pos.le] at hpol
          exact hpol
      have hscale : (X.map star ⊙ C).toEuclideanRectCLM ξ = (‖ξ‖ : ℂ) • v := by
        dsimp only [v, ξ']
        rw [map_smul, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hξ_pos.ne',
          Complex.ofReal_one, one_smul]
      rw [hscale, norm_smul, Complex.norm_real, Real.norm_of_nonneg hξ_pos.le]
      exact mul_le_of_le_one_right hξ_pos.le hv_le
  · rw [unitBallCB_eq_factorization] at hZ
    obtain ⟨C, η, ξ, rfl, hprod⟩ := hZ
    rw [mem_unitBallCS_iff, cbNorm_schurS_eq] at hX
    rw [← traceInner_conj_symm, norm_star]
    have hnn :=
      mul_nonneg (mul_nonneg (norm_nonneg η) (Matrix.l2OpNorm_nonneg C)) (norm_nonneg ξ)
    exact (norm_traceInner_conjTranspose_diag_mul_diag_le C X η ξ).trans
      ((mul_le_mul hX hprod hnn zero_le_one).trans_eq (one_mul 1))

/-- Polar duality between the completely bounded bilinear-form unit ball and the Schur-multiplier
unit ball: `unitBallCB m n = polarSet (unitBallCS m n)`. -/
theorem unitBallCB_eq_polarSet_unitBallCS (m n : ℕ) :
    unitBallCB m n = polarSet (unitBallCS m n) := by
  rw [← polarSet_unitBallCB_eq_unitBallCS, bipolar_unitBallCB]

private lemma unitBallCF_subset_polarSet_unitBallCT (m n : ℕ) :
    unitBallCF m n ⊆ polarSet (unitBallCT m n) := by
  intro X hX Y hY
  rw [mem_unitBallCF_iff] at hX
  obtain ⟨ξ, C, hξ, hC_eq, -, rfl, -⟩ := exists_opF_factorization X
  have hC : Matrix.l2OpNorm C ≤ 1 := hC_eq.trans_le hX
  rw [unitBallCT_eq_factorization] at hY
  obtain ⟨η, L, R, rfl, hη, hL, hR⟩ := hY
  let Z : Matrix (Fin m) (Fin n) ℂ := Lᴴ * R
  have hZ_schur : Z.schurMultiplierNorm ≤ 1 :=
    (schurMultiplierNorm_conjTranspose_mul_le L R).trans
      ((mul_le_mul hL hR R.maxColEuclideanNorm_nonneg zero_le_one).trans_eq (one_mul 1))
  have hY_eq : Matrix.diagonal η.ofLp * Lᴴ * R = Matrix.diagonal η.ofLp * Z := by
    rw [Matrix.mul_assoc]
  have htr : traceInner (C * Matrix.diagonal ξ.ofLp) (Matrix.diagonal η.ofLp * Lᴴ * R) =
      traceInner ((Matrix.diagonal η.ofLp)ᴴ * C * Matrix.diagonal ξ.ofLp) Z := by
    rw [hY_eq, traceInner_def, traceInner_def, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [htr]
  have hprod : ‖η‖ * Matrix.l2OpNorm C * ‖ξ‖ ≤ 1 :=
    (mul_le_mul (mul_le_mul hη hC (Matrix.l2OpNorm_nonneg C) zero_le_one) hξ
      (norm_nonneg ξ) (by norm_num)).trans_eq (by ring)
  have hnn :=
    mul_nonneg (mul_nonneg (norm_nonneg η) (Matrix.l2OpNorm_nonneg C)) (norm_nonneg ξ)
  exact (norm_traceInner_conjTranspose_diag_mul_diag_le C Z η ξ).trans
    ((mul_le_mul hZ_schur hprod hnn zero_le_one).trans_eq (one_mul 1))

private lemma polarSet_unitBallCT_subset_unitBallCF (m n : ℕ) :
    polarSet (unitBallCT m n) ⊆ unitBallCF m n := by
  intro X hX
  by_contra hnot
  rw [mem_unitBallCF_iff, not_le] at hnot
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have h0 : opF X = 0 := by ext a ξ i; exact Fin.elim0 i
    rw [h0, ContinuousLinearMap.cbNorm_zero] at hnot
    linarith
  · have hsmith := ContinuousLinearMap.cbNorm_eq_norm_opAmplify_col (opF X) (by
      rw [finrank_euclideanSpace_fin]; exact hm_pos)
    rw [finrank_euclideanSpace_fin] at hsmith
    rw [hsmith] at hnot
    have hexA : ∃ A₀ : OpMatrix ℂ m m (Fin n → ℂ), ‖A₀‖ < ‖(opF X).opAmplify m m A₀‖ := by
      by_contra hle
      push Not at hle
      have hbound : ‖(opF X).opAmplify m m‖ ≤ 1 :=
        ((opF X).opAmplify m m).opNorm_le_bound zero_le_one fun A₀ ↦ by simpa using hle A₀
      linarith
    obtain ⟨A₀, hA₀⟩ := hexA
    have hA₀_pos : 0 < ‖A₀‖ := by
      by_contra hle
      push Not at hle
      have h0 : A₀ = 0 := norm_le_zero_iff.mp hle
      simp [h0] at hA₀
    let A : OpMatrix ℂ m m (Fin n → ℂ) := ((‖A₀‖⁻¹ : ℝ) : ℂ) • A₀
    have hA_norm : ‖A‖ ≤ 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hA₀_pos.le),
        inv_mul_cancel₀ hA₀_pos.ne']
    have hA_amp : 1 < ‖(opF X).opAmplify m m A‖ := by
      dsimp only [A]
      rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hA₀_pos.le)]
      exact (one_lt_inv_mul₀ hA₀_pos).mpr hA₀
    let M_op := ContinuousLinearMap.blockCLM (A.toMatrix.map (opF X))
    have hM_gt : 1 < ‖M_op‖ := by
      rwa [OpMatrix.norm_def, ContinuousLinearMap.toMatrix_opAmplify,
        ContinuousLinearMap.matrixNorm_apply] at hA_amp
    have hexΛ : ∃ Λ₀ : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℂ (Fin 1)), ‖Λ₀‖ < ‖M_op Λ₀‖ := by
      by_contra hle
      push Not at hle
      have hbound : ‖M_op‖ ≤ 1 := M_op.opNorm_le_bound zero_le_one fun Λ₀ ↦ by simpa using hle Λ₀
      linarith
    obtain ⟨Λ₀, hΛ₀⟩ := hexΛ
    have hΛ₀_pos : 0 < ‖Λ₀‖ := by
      by_contra hle
      push Not at hle
      have h0 : Λ₀ = 0 := norm_le_zero_iff.mp hle
      simp [h0] at hΛ₀
    let Λ' : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℂ (Fin 1)) := ((‖Λ₀‖⁻¹ : ℝ) : ℂ) • Λ₀
    have hΛ'_norm : ‖Λ'‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hΛ₀_pos.le),
        inv_mul_cancel₀ hΛ₀_pos.ne']
    let Θ₀ := M_op Λ'
    have hΘ₀_gt : 1 < ‖Θ₀‖ := by
      dsimp only [Θ₀, Λ']
      rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hΛ₀_pos.le)]
      exact (one_lt_inv_mul₀ hΛ₀_pos).mpr hΛ₀
    have hΘ₀_pos : 0 < ‖Θ₀‖ := zero_lt_one.trans hΘ₀_gt
    let Θ : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℂ (Fin m)) := ((‖Θ₀‖⁻¹ : ℝ) : ℂ) • Θ₀
    have hΘ_norm : ‖Θ‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hΘ₀_pos.le),
        inv_mul_cancel₀ hΘ₀_pos.ne']
    have hdom : 1 < ‖⟪Θ, M_op Λ'⟫_ℂ‖ := by
      have heq : ⟪Θ, M_op Λ'⟫_ℂ = (‖Θ₀‖ : ℂ) := by
        change ⟪((‖Θ₀‖⁻¹ : ℝ) : ℂ) • Θ₀, Θ₀⟫_ℂ = (‖Θ₀‖ : ℂ)
        rw [inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K,
          RCLike.ofReal_eq_complex_ofReal]
        have hne : (‖Θ₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΘ₀_pos.ne'
        push_cast
        field_simp [hne]
      rw [heq, Complex.norm_real, Real.norm_of_nonneg hΘ₀_pos.le]
      exact hΘ₀_gt
    let lamVec : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 fun t ↦ (Λ'.ofLp t).ofLp 0
    have hlam_norm : ‖lamVec‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [← hΛ'_norm, EuclideanSpace.norm_sq_eq, PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    let bCol : Fin n → EuclideanSpace ℂ (Fin m) :=
      fun j ↦ rectCLM (A.toMatrix.map fun f ↦ f j) lamVec
    have hbCol_le (j : Fin n) : ‖bCol j‖ ≤ 1 := by
      have hproj : Matrix.l2OpNorm (A.toMatrix.map fun f ↦ f j) ≤ ‖A‖ := by
        rw [← OperatorSpace.matrixNorm_self (𝕜 := ℂ), OpMatrix.norm_def]
        exact Pi.matrixNorm_proj_le (𝕜 := ℂ) (E := fun _ ↦ ℂ) A.toMatrix j
      calc
        ‖bCol j‖ ≤ ‖rectCLM (A.toMatrix.map fun f ↦ f j)‖ * ‖lamVec‖ :=
            (rectCLM (A.toMatrix.map fun f ↦ f j)).le_opNorm lamVec
        _ = Matrix.l2OpNorm (A.toMatrix.map fun f ↦ f j) := by
            rw [norm_rectCLM_eq_l2OpNorm, hlam_norm, mul_one]
        _ ≤ 1 := hproj.trans hA_norm
    let R : Matrix (Fin m) (Fin n) ℂ := Matrix.of fun s j ↦ star ((bCol j).ofLp s)
    have hR_col : R.maxColEuclideanNorm ≤ 1 := by
      rw [Matrix.maxColEuclideanNorm_le_iff _ zero_le_one]
      intro j
      have hsq : ∑ s : Fin m, ‖R s j‖ ^ 2 = ‖bCol j‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun s _ ↦ by simp [R]
      rw [hsq, Real.sqrt_sq (norm_nonneg _)]
      exact hbCol_le j
    let T : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i s ↦ (Θ.ofLp s).ofLp i
    have hTh_frob : Real.sqrt (∑ s : Fin m, ∑ i : Fin m, ‖Tᴴ s i‖ ^ 2) = 1 := by
      have hsum : ∑ s : Fin m, ∑ i : Fin m, ‖Tᴴ s i‖ ^ 2 = 1 := by
        calc
          ∑ s : Fin m, ∑ i : Fin m, ‖Tᴴ s i‖ ^ 2
              = ∑ s : Fin m, ‖Θ.ofLp s‖ ^ 2 := by
                  refine Finset.sum_congr rfl fun s _ ↦ ?_
                  rw [EuclideanSpace.norm_sq_eq]
                  exact Finset.sum_congr rfl fun i _ ↦ by simp [T]
          _ = ‖Θ‖ ^ 2 := by rw [PiLp.norm_sq_eq_of_L2]
          _ = 1 := by rw [hΘ_norm, one_pow]
      rw [hsum, Real.sqrt_one]
    have hdual3 : ⟪Θ, M_op Λ'⟫_ℂ = traceInner X (T * R) := by
      rw [PiLp.inner_apply, traceInner_eq_sum]
      have hLHS :
          (∑ s : Fin m, ⟪Θ.ofLp s, (M_op Λ').ofLp s⟫_ℂ) =
            ∑ s : Fin m, ∑ i : Fin m,
              star ((Θ.ofLp s).ofLp i) *
                ∑ t : Fin m, (∑ j : Fin n, X i j * A.toMatrix s t j) * lamVec.ofLp t := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [RCLike.inner_apply, ← RCLike.star_def, mul_comm]
        refine congrArg (star ((Θ.ofLp s).ofLp i) * ·) ?_
        simp only [M_op, ContinuousLinearMap.blockCLM_apply, WithLp.ofLp_sum, Finset.sum_apply,
          Matrix.map_apply, opF_apply, rectCLM_apply, Matrix.of_apply, Fin.sum_univ_one]
        rfl
      rw [hLHS, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hrow :
          (∑ s : Fin m, star ((Θ.ofLp s).ofLp i) *
              ∑ t : Fin m, (∑ j : Fin n, X i j * A.toMatrix s t j) * lamVec.ofLp t) =
            ∑ j : Fin n, (∑ s : Fin m, star (T i s) * (bCol j).ofLp s) * X i j := by
        calc
          ∑ s : Fin m, star ((Θ.ofLp s).ofLp i) *
              ∑ t : Fin m, (∑ j : Fin n, X i j * A.toMatrix s t j) * lamVec.ofLp t
              = ∑ s : Fin m, ∑ j : Fin n,
                  star (T i s) * (∑ t : Fin m, A.toMatrix s t j * lamVec.ofLp t) * X i j := by
                refine Finset.sum_congr rfl fun s _ ↦ ?_
                have hTs : (Θ.ofLp s).ofLp i = T i s := rfl
                rw [hTs, Finset.mul_sum]
                simp_rw [Finset.sum_mul, Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [Finset.sum_mul]
                exact Finset.sum_congr rfl fun t _ ↦ by ring
          _ = ∑ j : Fin n, ∑ s : Fin m, star (T i s) * (bCol j).ofLp s * X i j := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
                simp [bCol, rectCLM_apply]
          _ = ∑ j : Fin n, (∑ s : Fin m, star (T i s) * (bCol j).ofLp s) * X i j :=
                Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
      rw [hrow]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      simp only [Matrix.mul_apply, R, Matrix.of_apply, star_sum, star_mul, star_star]
      exact Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
    obtain ⟨L, η₀, hL_col, -, -, hη₀_norm, hTh_fac⟩ :=
      exists_colNorm_diagonal_factorization Tᴴ hTh_frob
    let η : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 (star η₀)
    have hη_norm : ‖η‖ = 1 := by
      have hsq : ‖η‖ ^ 2 = ‖WithLp.toLp 2 η₀‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [η]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq |>.trans hη₀_norm
    have hT_eq : T = Matrix.diagonal η.ofLp * Lᴴ := by
      have h := congrArg Matrix.conjTranspose hTh_fac
      rwa [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul,
        Matrix.diagonal_conjTranspose] at h
    have hTR_mem : T * R ∈ unitBallCT m n := by
      rw [mem_unitBallCT_iff, hT_eq]
      exact (opCbNorm_bilinT_diagonal_conjTranspose_mul_le η L R).trans
        (by rw [hη_norm, hL_col, one_mul, one_mul]; exact hR_col)
    have hle := hX (T * R) hTR_mem
    rw [hdual3] at hdom
    linarith

/-- Polar duality between the completely bounded linear-operator unit ball and the bilinear-Schur
unit ball: `unitBallCF m n = polarSet (unitBallCT m n)`. -/
theorem unitBallCF_eq_polarSet_unitBallCT (m n : ℕ) :
    unitBallCF m n = polarSet (unitBallCT m n) :=
  Set.Subset.antisymm (unitBallCF_subset_polarSet_unitBallCT m n)
    (polarSet_unitBallCT_subset_unitBallCF m n)

/-- Dual form of polar duality between `unitBallCF` and `unitBallCT`:
`polarSet (unitBallCF m n) = unitBallCT m n`. -/
theorem polarSet_unitBallCF_eq_unitBallCT (m n : ℕ) :
    polarSet (unitBallCF m n) = unitBallCT m n := by
  rw [unitBallCF_eq_polarSet_unitBallCT, bipolar_unitBallCT]

/-- Combined polar duality across the three pairs of canonical `m × n` matrix unit balls. -/
theorem unitBall_polar_duality (m n : ℕ) :
    unitBallB m n = polarSet (unitBallS m n) ∧
    unitBallCB m n = polarSet (unitBallCS m n) ∧
    unitBallCF m n = polarSet (unitBallCT m n) :=
  ⟨unitBallB_eq_polarSet_unitBallS m n,
   unitBallCB_eq_polarSet_unitBallCS m n,
   unitBallCF_eq_polarSet_unitBallCT m n⟩

private lemma exists_unit_polar_duality (z : ℂ) : ∃ u : ℂ, ‖u‖ = 1 ∧ (‖z‖ : ℂ) * u = z := by
  refine ⟨if z = 0 then 1 else z / (‖z‖ : ℂ),
    by by_cases hz : z = 0 <;> simp [hz, Complex.norm_real], ?_⟩
  by_cases hz : z = 0
  · simp [hz]
  · simp [hz, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))]

private lemma exists_mem_polar_attaining_norm {m n : ℕ}
    {ν : Matrix (Fin m) (Fin n) ℂ → ℝ} {D : Set (Matrix (Fin m) (Fin n) ℂ)}
    (h0 : ∀ X, 0 ≤ ν X) (hsmul : ∀ (c : ℂ) X, ν (c • X) = ‖c‖ * ν X)
    (hpol : { X | ν X ≤ 1 } = polarSet D)
    (hD0 : (0 : Matrix (Fin m) (Fin n) ℂ) ∈ D)
    (hD_bal : Balanced ℂ D) (hD_comp : IsCompact D)
    (X : Matrix (Fin m) (Fin n) ℂ) :
    (∀ Y ∈ D, ‖traceInner X Y‖ ≤ ν X) ∧
    (∃ Y ∈ D, traceInner X Y = (ν X : ℂ) ∧ ‖traceInner X Y‖ = ν X) ∧
    ν X = sSup ((fun Y ↦ ‖traceInner X Y‖) '' D) := by
  have hle_all (Y : Matrix (Fin m) (Fin n) ℂ) (hY : Y ∈ D) : ‖traceInner X Y‖ ≤ ν X := by
    by_cases hν : ν X = 0
    · rw [hν]
      by_contra hpos
      push Not at hpos
      let c : ℝ := 2 / ‖traceInner X Y‖
      have hc_pos : 0 < c := div_pos zero_lt_two hpos
      have hmem : (c : ℂ) • X ∈ polarSet D := by
        rw [← hpol]
        change ν ((c : ℂ) • X) ≤ 1
        rw [hsmul, hν, mul_zero]
        exact zero_le_one
      have hbd := hmem Y hY
      rw [traceInner_smul_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le,
        div_mul_cancel₀ _ hpos.ne'] at hbd
      linarith
    · have hpos : 0 < ν X := lt_of_le_of_ne (h0 X) (Ne.symm hν)
      have hmem : (((ν X)⁻¹ : ℝ) : ℂ) • X ∈ polarSet D := by
        rw [← hpol]
        change ν ((((ν X)⁻¹ : ℝ) : ℂ) • X) ≤ 1
        rw [hsmul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
          inv_mul_cancel₀ hpos.ne']
      have hbd := hmem Y hY
      rw [traceInner_smul_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)] at hbd
      exact ((inv_mul_le_iff₀ hpos).mp hbd).trans_eq (mul_one _)
  let L : Matrix (Fin m) (Fin n) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun Y ↦ traceInner Y X
      map_add' := fun Y₁ Y₂ ↦ traceInner_add_left Y₁ Y₂ X
      map_smul' := fun c Y ↦ traceInner_smul_left c Y X }
  have hcont : Continuous fun Y : Matrix (Fin m) (Fin n) ℂ ↦ ‖traceInner X Y‖ := by
    have heq : (fun Y : Matrix (Fin m) (Fin n) ℂ ↦ ‖traceInner X Y‖) = norm ∘ ⇑L := by
      ext Y
      change ‖traceInner X Y‖ = ‖traceInner Y X‖
      rw [← traceInner_conj_symm, norm_star]
    rw [heq]
    exact continuous_norm.comp (LinearMap.continuous_of_finiteDimensional L)
  obtain ⟨Y₀, hY₀_mem, hY₀_max⟩ := hD_comp.exists_isMaxOn ⟨0, hD0⟩ hcont.continuousOn
  have hY₀_eq : ‖traceInner X Y₀‖ = ν X := by
    refine le_antisymm (hle_all Y₀ hY₀_mem) ?_
    by_contra hlt
    push Not at hlt
    let t : ℝ := (‖traceInner X Y₀‖ + ν X) / 2
    have ht_def : t = (‖traceInner X Y₀‖ + ν X) / 2 := rfl
    have ht_pos : 0 < t := by linarith [ht_def, norm_nonneg (traceInner X Y₀)]
    have hZ_pol : (((t⁻¹ : ℝ) : ℂ) • X) ∈ polarSet D := by
      intro Y hY
      rw [traceInner_smul_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le)]
      have hY_le : ‖traceInner X Y‖ ≤ ‖traceInner X Y₀‖ := hY₀_max hY
      exact (inv_mul_le_iff₀ ht_pos).mpr (by linarith [ht_def])
    rw [← hpol] at hZ_pol
    change ν (((t⁻¹ : ℝ) : ℂ) • X) ≤ 1 at hZ_pol
    rw [hsmul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le)] at hZ_pol
    have hν_le : ν X ≤ t := by
      have := mul_le_mul_of_nonneg_left hZ_pol ht_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul, mul_one] at this
    linarith [ht_def]
  obtain ⟨u, hu_norm, hu_eq⟩ := exists_unit_polar_duality (traceInner X Y₀)
  rw [hY₀_eq] at hu_eq
  let Y₁ : Matrix (Fin m) (Fin n) ℂ := u • Y₀
  have hY₁_mem : Y₁ ∈ D := hD_bal.smul_mem hu_norm.le hY₀_mem
  have hY₁_tr : traceInner X Y₁ = (ν X : ℂ) := by
    have hsmul_right : traceInner X (u • Y₀) = star u * traceInner X Y₀ := by
      simp only [traceInner_eq_sum, Matrix.smul_apply, smul_eq_mul, star_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hstar_u : star u * u = 1 := by
      rw [Complex.star_def, Complex.conj_mul', hu_norm]
      norm_num
    calc
      traceInner X Y₁ = star u * ((ν X : ℂ) * u) := by rw [hsmul_right, ← hu_eq]
      _ = (ν X : ℂ) * (star u * u) := by ring
      _ = (ν X : ℂ) := by rw [hstar_u, mul_one]
  have hY₁_norm : ‖traceInner X Y₁‖ = ν X := by
    rw [hY₁_tr, Complex.norm_real, Real.norm_of_nonneg (h0 X)]
  have hsup : ν X = sSup ((fun Y ↦ ‖traceInner X Y‖) '' D) := by
    refine le_antisymm ?_ ?_
    · rw [← hY₁_norm]
      exact le_csSup ⟨ν X, by rintro _ ⟨Y, hY, rfl⟩; exact hle_all Y hY⟩ ⟨Y₁, hY₁_mem, rfl⟩
    · refine csSup_le ⟨‖traceInner X 0‖, 0, hD0, rfl⟩ ?_
      rintro _ ⟨Y, hY, rfl⟩
      exact hle_all Y hY
  exact ⟨hle_all, ⟨Y₁, hY₁_mem, hY₁_tr, hY₁_norm⟩, hsup⟩

private lemma opF_smul_duality {m n : ℕ} (c : ℂ) (Z : Matrix (Fin m) (Fin n) ℂ) :
    opF (c • Z) = c • opF Z := by
  ext a ξ i
  simp only [opF_apply, smul_apply, PiLp.smul_apply, smul_eq_mul, rectCLM_apply,
    Matrix.of_apply, Matrix.smul_apply, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Attainment of `(formB X).cbNorm` on the Schur-multiplier unit ball `unitBallCS m n`: there
exists `Y ∈ unitBallCS m n` with `traceInner X Y = ((formB X).cbNorm : ℂ)`. -/
theorem exists_mem_unitBallCS_traceInner_eq_cbNorm_formB {m n : ℕ}
    (X : Matrix (Fin m) (Fin n) ℂ) :
    ∃ Y ∈ unitBallCS m n,
      traceInner X Y = ((formB X).cbNorm : ℂ) ∧ ‖traceInner X Y‖ = (formB X).cbNorm :=
  (exists_mem_polar_attaining_norm (fun Z ↦ (formB Z).cbNorm_nonneg)
    (fun c Z ↦ by rw [formB_smul, ContinuousMultilinearMap.cbNorm_smul])
    ((unitBallCB_def m n).symm.trans (unitBallCB_eq_polarSet_unitBallCS m n))
    (zero_mem_unitBallCS m n) (balanced_unitBallCS m n) (isCompact_unitBallCS m n) X).2.1

/-- Dual variational formula for `(formB X).cbNorm` over `unitBallCS m n`. -/
theorem cbNorm_formB_eq_sSup_unitBallCS {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) :
    (formB X).cbNorm = sSup ((fun Y ↦ ‖traceInner X Y‖) '' unitBallCS m n) :=
  (exists_mem_polar_attaining_norm (fun Z ↦ (formB Z).cbNorm_nonneg)
    (fun c Z ↦ by rw [formB_smul, ContinuousMultilinearMap.cbNorm_smul])
    ((unitBallCB_def m n).symm.trans (unitBallCB_eq_polarSet_unitBallCS m n))
    (zero_mem_unitBallCS m n) (balanced_unitBallCS m n) (isCompact_unitBallCS m n) X).2.2

/-- Attainment of `(opF X).cbNorm` on the bilinear-Schur unit ball `unitBallCT m n`. -/
theorem exists_mem_unitBallCT_traceInner_eq_cbNorm_opF {m n : ℕ}
    (X : Matrix (Fin m) (Fin n) ℂ) :
    ∃ Y ∈ unitBallCT m n,
      traceInner X Y = ((opF X).cbNorm : ℂ) ∧ ‖traceInner X Y‖ = (opF X).cbNorm :=
  (exists_mem_polar_attaining_norm (fun Z ↦ (opF Z).cbNorm_nonneg)
    (fun c Z ↦ by rw [opF_smul_duality, ContinuousLinearMap.cbNorm_smul])
    ((unitBallCF_def m n).symm.trans (unitBallCF_eq_polarSet_unitBallCT m n))
    (zero_mem_unitBallCT m n) (balanced_unitBallCT m n) (isCompact_unitBallCT m n) X).2.1

/-- Dual variational formula for `(opF X).cbNorm` over `unitBallCT m n`. -/
theorem cbNorm_opF_eq_sSup_unitBallCT {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) :
    (opF X).cbNorm = sSup ((fun Y ↦ ‖traceInner X Y‖) '' unitBallCT m n) :=
  (exists_mem_polar_attaining_norm (fun Z ↦ (opF Z).cbNorm_nonneg)
    (fun c Z ↦ by rw [opF_smul_duality, ContinuousLinearMap.cbNorm_smul])
    ((unitBallCF_def m n).symm.trans (unitBallCF_eq_polarSet_unitBallCT m n))
    (zero_mem_unitBallCT m n) (balanced_unitBallCT m n) (isCompact_unitBallCT m n) X).2.2

/-- Dual variational formula for `(bilinT X).opCbNorm` over `unitBallCF m n`. -/
theorem opCbNorm_bilinT_eq_sSup_unitBallCF {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) :
    (bilinT X).opCbNorm = sSup ((fun Y ↦ ‖traceInner X Y‖) '' unitBallCF m n) :=
  (exists_mem_polar_attaining_norm (fun Z ↦ (bilinT Z).opCbNorm_nonneg)
    (fun c Z ↦ by rw [bilinT_smul, ContinuousMultilinearMap.opCbNorm_smul])
    ((unitBallCT_def m n).symm.trans (polarSet_unitBallCF_eq_unitBallCT m n).symm)
    (zero_mem_unitBallCF m n) (balanced_unitBallCF m n) (isCompact_unitBallCF m n) X).2.2

/-- Trace-pairing lower bound for `‖bilinT X‖`: for any contraction `C` and unit-ball vector `ξ`,
`‖traceInner X (C * Matrix.diagonal ξ.ofLp)‖ ≤ ‖bilinT X‖`. -/
theorem norm_traceInner_mul_diagonal_le_norm_bilinT {m n : ℕ}
    (X C : Matrix (Fin m) (Fin n) ℂ) (ξ : EuclideanSpace ℂ (Fin n))
    (hC : Matrix.l2OpNorm C ≤ 1) (hξ : ‖ξ‖ ≤ 1) :
    ‖traceInner X (C * Matrix.diagonal ξ.ofLp)‖ ≤ ‖bilinT X‖ := by
  let a : Fin m → ℂ := fun _ ↦ 1
  let B : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin m) := rectCLM (C.map star)
  let ξbar : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 fun j ↦ star (ξ.ofLp j)
  have ha : ‖a‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp [a]
  have hB : ‖B‖ ≤ 1 := by rwa [norm_rectCLM_eq_l2OpNorm, l2OpNorm_map_star]
  have hξbar : ‖ξbar‖ ≤ 1 := by
    have heq : ‖ξbar‖ = ‖ξ‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by simp [EuclideanSpace.norm_sq_eq, ξbar])
    exact heq.trans_le hξ
  have heval : (bilinT X (BilinDom.pair a B) ξbar).ofLp 0 =
      traceInner X (C * Matrix.diagonal ξ.ofLp) := by
    rw [bilinT_pair, rectCLM_apply, traceInner_eq_sum]
    simp_rw [Matrix.mul_diagonal, star_mul]
    simp only [Matrix.mul_apply, rowVec_apply, Matrix.hadamard_apply, B, rectMat_rectCLM,
      Matrix.map_apply, a, one_mul, ξbar, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have h1 : ‖traceInner X (C * Matrix.diagonal ξ.ofLp)‖ ≤ ‖bilinT X (BilinDom.pair a B)‖ := by
    calc
      ‖traceInner X (C * Matrix.diagonal ξ.ofLp)‖
          = ‖(bilinT X (BilinDom.pair a B) ξbar).ofLp 0‖ := by rw [heval]
      _ ≤ ‖bilinT X (BilinDom.pair a B) ξbar‖ := PiLp.norm_apply_le _ 0
      _ ≤ ‖bilinT X (BilinDom.pair a B)‖ * ‖ξbar‖ := (bilinT X (BilinDom.pair a B)).le_opNorm ξbar
      _ ≤ ‖bilinT X (BilinDom.pair a B)‖ :=
          mul_le_of_le_one_right (norm_nonneg _) hξbar
  have h2 := (bilinT X).le_opNorm (BilinDom.pair a B)
  rw [Fin.prod_univ_two, BilinDom.pair_zero, BilinDom.pair_one] at h2
  exact h1.trans (h2.trans (mul_le_of_le_one_right (norm_nonneg _)
    ((mul_le_mul ha hB (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))))

/-- Polar-duality proof that the ordinary bilinear norm and completely bounded norm of `bilinT X`
coincide (`‖bilinT X‖ = (bilinT X).opCbNorm`). -/
theorem norm_bilinT_eq_opCbNorm_via_duality {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) :
    ‖bilinT X‖ = (bilinT X).opCbNorm := by
  refine le_antisymm (ContinuousMultilinearMap.norm_le_opCbNorm (isOpCompletelyBounded_bilinT X)) ?_
  rw [opCbNorm_bilinT_eq_sSup_unitBallCF]
  refine csSup_le ⟨‖traceInner X 0‖, 0, zero_mem_unitBallCF m n, rfl⟩ ?_
  rintro _ ⟨Y, hY, rfl⟩
  rw [mem_unitBallCF_iff] at hY
  obtain ⟨ξ, C, hξ, hC_eq, -, rfl, -⟩ := exists_opF_factorization Y
  exact norm_traceInner_mul_diagonal_le_norm_bilinT X C ξ (hC_eq.trans_le hY) hξ

end PolarDuality

/-! ### Minimal Amplification Level and Haagerup Row-Column Attainment for `formB` -/

section HaagerupAttainment

/-- Pointwise C⋆-order equivalence in `Fin m → ℂ` for row-bounded families:
`∑ s, a s * star (a s) ≤ 1` iff `∀ i, ∑ s, ‖a s i‖ ^ 2 ≤ 1`. -/
lemma sum_mul_star_le_one_iff {k m : ℕ} (a : Fin k → Fin m → ℂ) :
    ∑ s : Fin k, a s * star (a s) ≤ (1 : Fin m → ℂ) ↔
      ∀ i : Fin m, ∑ s : Fin k, ‖a s i‖ ^ 2 ≤ 1 := by
  change (∀ i : Fin m, (∑ s : Fin k, a s * star (a s)) i ≤ (1 : Fin m → ℂ) i) ↔ _
  refine forall_congr' fun i ↦ ?_
  have heq : (∑ s : Fin k, a s * star (a s)) i = (((∑ s : Fin k, ‖a s i‖ ^ 2 : ℝ)) : ℂ) := by
    simp only [Finset.sum_apply, Pi.mul_apply, Pi.star_apply, Complex.ofReal_sum,
      Complex.ofReal_pow, ← Complex.conj_mul', Complex.star_def, mul_comm]
  rw [heq, Pi.one_apply, Complex.le_def]
  simp only [Complex.ofReal_re, Complex.one_re, Complex.ofReal_im, Complex.one_im, and_true]

/-- Pointwise C⋆-order equivalence in `Fin n → ℂ` for column-bounded families:
`∑ s, star (b s) * b s ≤ 1` iff `∀ j, ∑ s, ‖b s j‖ ^ 2 ≤ 1`. -/
lemma sum_star_mul_le_one_iff {k n : ℕ} (b : Fin k → Fin n → ℂ) :
    ∑ s : Fin k, star (b s) * b s ≤ (1 : Fin n → ℂ) ↔
      ∀ j : Fin n, ∑ s : Fin k, ‖b s j‖ ^ 2 ≤ 1 := by
  change (∀ j : Fin n, (∑ s : Fin k, star (b s) * b s) j ≤ (1 : Fin n → ℂ) j) ↔ _
  refine forall_congr' fun j ↦ ?_
  have heq : (∑ s : Fin k, star (b s) * b s) j = (((∑ s : Fin k, ‖b s j‖ ^ 2 : ℝ)) : ℂ) := by
    simp only [Finset.sum_apply, Pi.mul_apply, Pi.star_apply, Complex.ofReal_sum,
      Complex.ofReal_pow, ← Complex.conj_mul', Complex.star_def]
  rw [heq, Pi.one_apply, Complex.le_def]
  simp only [Complex.ofReal_re, Complex.one_re, Complex.ofReal_im, Complex.one_im, and_true]

private lemma exists_oneRow_oneCol_contractions {m n k : ℕ} (hk : 0 < k)
    (X : Matrix (Fin m) (Fin n) ℂ) (a : Fin k → Fin m → ℂ) (b : Fin k → Fin n → ℂ)
    (ha : ∑ s : Fin k, a s * star (a s) ≤ 1) (hb : ∑ s : Fin k, star (b s) * b s ≤ 1) :
    ∃ (A : OpMatrix ℂ k k (Fin m → ℂ)) (B : OpMatrix ℂ k k (Fin n → ℂ)),
      ‖A‖ ≤ 1 ∧ ‖B‖ ≤ 1 ∧
      ‖(formB X).matrixAmplify k (BilinDom.pairOpMatrix ℂ k A B)‖ =
        ‖∑ s : Fin k, formB X (BilinDom.pair (a s) (b s))‖ := by
  let p0 : Fin k := ⟨0, hk⟩
  let A : OpMatrix ℂ k k (Fin m → ℂ) :=
    OpMatrix.ofMatrix (Matrix.of fun u v ↦ if u = p0 then a v else 0)
  let B : OpMatrix ℂ k k (Fin n → ℂ) :=
    OpMatrix.ofMatrix (Matrix.of fun v w ↦ if w = p0 then b v else 0)
  have ha' := (sum_mul_star_le_one_iff a).mp ha
  have hb' := (sum_star_mul_le_one_iff b).mp hb
  have hA : ‖A‖ ≤ 1 := by
    rw [OpMatrix.norm_def, OpMatrix.toMatrix_ofMatrix, Pi.matrixNorm_apply,
      ← NNReal.coe_one, NNReal.coe_le_coe]
    refine Finset.sup_le fun i _ ↦ ?_
    rw [← NNReal.coe_le_coe, OperatorSpace.coe_nnMatrixNorm, OperatorSpace.matrixNorm_self,
      Matrix.l2OpNorm_def, NNReal.coe_one]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul]
    let u_i : EuclideanSpace ℂ (Fin k) := WithLp.toLp 2 fun v ↦ star (a v i)
    have hu_i : ‖u_i‖ ≤ 1 := by
      rw [EuclideanSpace.norm_eq]
      refine (Real.sqrt_le_one).mpr ?_
      simpa [u_i] using ha' i
    let M := (Matrix.of fun u v : Fin k ↦ if u = p0 then a v else 0).map fun f ↦ f i
    have hx : ‖M.toEuclideanLin x‖ = ‖⟪u_i, x⟫_ℂ‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single p0]
      · have heq : (M.toEuclideanLin x).ofLp p0 = ⟪u_i, x⟫_ℂ := by
          simp only [M, u_i, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
            Matrix.of_apply, ↓reduceIte, PiLp.inner_apply, RCLike.inner_apply,
            ← RCLike.star_def, star_star, mul_comm]
        rw [heq]
      · intro p _ hp; simp [M, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, hp]
      · intro hp0; exact absurd (Finset.mem_univ p0) hp0
    change ‖M.toEuclideanLin x‖ ≤ ‖x‖
    rw [hx]
    exact (norm_inner_le_norm u_i x).trans (mul_le_of_le_one_left (norm_nonneg x) hu_i)
  have hB : ‖B‖ ≤ 1 := by
    rw [OpMatrix.norm_def, OpMatrix.toMatrix_ofMatrix, Pi.matrixNorm_apply,
      ← NNReal.coe_one, NNReal.coe_le_coe]
    refine Finset.sup_le fun j _ ↦ ?_
    rw [← NNReal.coe_le_coe, OperatorSpace.coe_nnMatrixNorm, OperatorSpace.matrixNorm_self,
      Matrix.l2OpNorm_def, NNReal.coe_one]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
    rw [one_mul]
    let v_j : EuclideanSpace ℂ (Fin k) := WithLp.toLp 2 fun v ↦ b v j
    have hv_j : ‖v_j‖ ≤ 1 := by
      rw [EuclideanSpace.norm_eq]
      exact (Real.sqrt_le_one).mpr (hb' j)
    let N := (Matrix.of fun v w : Fin k ↦ if w = p0 then b v else 0).map fun f ↦ f j
    have hy : ‖N.toEuclideanLin y‖ = ‖y.ofLp p0‖ * ‖v_j‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
      rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hv : (N.toEuclideanLin y).ofLp v = b v j * y.ofLp p0 := by
        simp only [N, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
          Matrix.of_apply]
        rw [Finset.sum_eq_single p0 (fun w _ hw ↦ by simp [hw]) (by simp)]
        simp
      rw [hv, norm_mul, mul_pow, mul_comm]
    change ‖N.toEuclideanLin y‖ ≤ ‖y‖
    rw [hy]
    exact (mul_le_mul (PiLp.norm_apply_le y p0) hv_j (norm_nonneg _) (norm_nonneg y)).trans_eq
      (mul_one _)
  have hmat :
      ((formB X).matrixAmplify k (BilinDom.pairOpMatrix ℂ k A B)).toMatrix =
        Matrix.single p0 p0 (∑ s : Fin k, formB X (BilinDom.pair (a s) (b s))) := by
    ext u w
    rw [ContinuousMultilinearMap.matrixAmplify_two_apply, Matrix.single_apply]
    split_ifs with h
    · rcases h with ⟨hu, hw⟩
      rw [← hu, ← hw]
      simp [A, B]
    · refine Finset.sum_eq_zero fun v _ ↦ ?_
      by_cases hu : u = p0
      · have hw : w ≠ p0 := fun hw ↦ h ⟨hu.symm, hw.symm⟩
        simp [A, B, hw, formB_pair]
      · simp [A, B, hu, formB_pair]
  have hnorm_amp :
      ‖(formB X).matrixAmplify k (BilinDom.pairOpMatrix ℂ k A B)‖ =
        ‖∑ s : Fin k, formB X (BilinDom.pair (a s) (b s))‖ := by
    rw [OpMatrix.norm_def, hmat, OperatorSpace.matrixNorm_single]
  exact ⟨A, B, hA, hB, hnorm_amp⟩

/-- Any row-bounded family `a : Fin k → Fin m → ℂ` and column-bounded family `b : Fin k → Fin n → ℂ`
satisfies `‖∑ s, formB X (BilinDom.pair (a s) (b s))‖ ≤ ‖(formB X).matrixAmplify k‖`. -/
theorem norm_sum_formB_le_norm_matrixAmplify {m n k : ℕ} (X : Matrix (Fin m) (Fin n) ℂ)
    (a : Fin k → Fin m → ℂ) (b : Fin k → Fin n → ℂ)
    (ha : ∑ s : Fin k, a s * star (a s) ≤ 1) (hb : ∑ s : Fin k, star (b s) * b s ≤ 1) :
    ‖∑ s : Fin k, formB X (BilinDom.pair (a s) (b s))‖ ≤ ‖(formB X).matrixAmplify k‖ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · obtain ⟨A, B, hA, hB, hamp⟩ := exists_oneRow_oneCol_contractions hk X a b ha hb
    rw [← hamp]
    have hle := ((formB X).matrixAmplify k).le_opNorm (BilinDom.pairOpMatrix ℂ k A B)
    rw [Fin.prod_univ_two, BilinDom.pairOpMatrix_zero, BilinDom.pairOpMatrix_one] at hle
    exact hle.trans (mul_le_of_le_one_right (norm_nonneg _)
      ((mul_le_mul hA hB (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)))

private lemma exists_haagerup_family_eq_cbNorm_formB {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) :
    ∃ (a : Fin (min m n) → Fin m → ℂ) (b : Fin (min m n) → Fin n → ℂ),
      ∑ s : Fin (min m n), a s * star (a s) ≤ 1 ∧
      ∑ s : Fin (min m n), star (b s) * b s ≤ 1 ∧
      ∑ s : Fin (min m n), formB X (BilinDom.pair (a s) (b s)) = ((formB X).cbNorm : ℂ) ∧
      ‖∑ s : Fin (min m n), formB X (BilinDom.pair (a s) (b s))‖ = (formB X).cbNorm := by
  obtain ⟨Y, hY_mem, hY_tr, hY_norm⟩ := exists_mem_unitBallCS_traceInner_eq_cbNorm_formB X
  rw [unitBallCS_eq_factorization] at hY_mem
  obtain ⟨L, R, rfl, hL, hR⟩ := hY_mem
  let a : Fin (min m n) → Fin m → ℂ := fun s i ↦ L s i
  let b : Fin (min m n) → Fin n → ℂ := fun s j ↦ star (R s j)
  have ha : ∑ s : Fin (min m n), a s * star (a s) ≤ 1 := by
    rw [sum_mul_star_le_one_iff]
    intro i
    exact (L.sum_norm_sq_col_le_maxColEuclideanNorm_sq i).trans
      (pow_le_one₀ L.maxColEuclideanNorm_nonneg hL)
  have hb : ∑ s : Fin (min m n), star (b s) * b s ≤ 1 := by
    rw [sum_star_mul_le_one_iff]
    intro j
    simpa only [b, norm_star] using
      (R.sum_norm_sq_col_le_maxColEuclideanNorm_sq j).trans
        (pow_le_one₀ R.maxColEuclideanNorm_nonneg hR)
  have hsum : ∑ s : Fin (min m n), formB X (BilinDom.pair (a s) (b s)) = traceInner X (Lᴴ * R) := by
    rw [traceInner_eq_sum]
    simp_rw [formB_pair, Matrix.mul_apply, Matrix.conjTranspose_apply, star_sum, star_mul,
      star_star, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact Finset.sum_congr rfl fun s _ ↦ by dsimp only [a, b]; ring
  exact ⟨a, b, ha, hb, hsum.trans hY_tr, by rw [hsum, hY_norm]⟩

/-- The completely bounded norm of the bilinear form `formB X` is attained at amplification level
`min m n`: `(formB X).cbNorm = ‖(formB X).matrixAmplify (min m n)‖`. -/
theorem cbNorm_formB_eq_norm_matrixAmplify_min {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) :
    (formB X).cbNorm = ‖(formB X).matrixAmplify (min m n)‖ := by
  refine le_antisymm ?_
    (ContinuousMultilinearMap.norm_matrixAmplify_le_cbNorm (isCompletelyBounded_formB X) (min m n))
  obtain ⟨a, b, ha, hb, -, hnorm⟩ := exists_haagerup_family_eq_cbNorm_formB X
  rw [← hnorm]
  exact norm_sum_formB_le_norm_matrixAmplify X a b ha hb

/-- When `0 < min m n`, there exist one-row and one-column contraction matrices `A` and `B` at
amplification level `min m n` attaining `‖(formB X).matrixAmplify (min m n) (pairOpMatrix A B)‖ =
(formB X).cbNorm`. -/
theorem exists_row_col_contractions_attaining_cbNorm_formB {m n : ℕ} (hl : 0 < min m n)
    (X : Matrix (Fin m) (Fin n) ℂ) :
    ∃ (A : OpMatrix ℂ (min m n) (min m n) (Fin m → ℂ))
      (B : OpMatrix ℂ (min m n) (min m n) (Fin n → ℂ)),
      ‖A‖ ≤ 1 ∧ ‖B‖ ≤ 1 ∧
      ‖(formB X).matrixAmplify (min m n) (BilinDom.pairOpMatrix ℂ (min m n) A B)‖ =
        (formB X).cbNorm := by
  obtain ⟨a, b, ha, hb, -, hnorm⟩ := exists_haagerup_family_eq_cbNorm_formB X
  obtain ⟨A, B, hA, hB, hamp⟩ := exists_oneRow_oneCol_contractions hl X a b ha hb
  exact ⟨A, B, hA, hB, hamp.trans hnorm⟩

/-- Haagerup row-column attained-maximum formula for `(formB X).cbNorm`: `(formB X).cbNorm` is the
greatest element of `{ ‖∑ s : Fin (min m n), formB X (pair (a s) (b s))‖ }` over families satisfying
`∑ s, a s * star (a s) ≤ 1` and `∑ s, star (b s) * b s ≤ 1`. -/
theorem isGreatest_haagerup_formB {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) :
    IsGreatest
      { r : ℝ | ∃ (a : Fin (min m n) → Fin m → ℂ) (b : Fin (min m n) → Fin n → ℂ),
        ∑ s : Fin (min m n), a s * star (a s) ≤ 1 ∧
        ∑ s : Fin (min m n), star (b s) * b s ≤ 1 ∧
        r = ‖∑ s : Fin (min m n), formB X (BilinDom.pair (a s) (b s))‖ }
      (formB X).cbNorm := by
  refine ⟨?_, ?_⟩
  · obtain ⟨a, b, ha, hb, -, hnorm⟩ := exists_haagerup_family_eq_cbNorm_formB X
    exact ⟨a, b, ha, hb, hnorm.symm⟩
  · rintro _ ⟨a, b, ha, hb, rfl⟩
    exact (norm_sum_formB_le_norm_matrixAmplify X a b ha hb).trans_eq
      (cbNorm_formB_eq_norm_matrixAmplify_min X).symm

/-- Supremum form of the Haagerup row-column formula for `(formB X).cbNorm`. -/
theorem cbNorm_formB_eq_sSup_haagerup {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) :
    (formB X).cbNorm =
      sSup { r : ℝ | ∃ (a : Fin (min m n) → Fin m → ℂ) (b : Fin (min m n) → Fin n → ℂ),
        ∑ s : Fin (min m n), a s * star (a s) ≤ 1 ∧
        ∑ s : Fin (min m n), star (b s) * b s ≤ 1 ∧
        r = ‖∑ s : Fin (min m n), formB X (BilinDom.pair (a s) (b s))‖ } :=
  (isGreatest_haagerup_formB X).csSup_eq.symm

end HaagerupAttainment

/-! ### Grothendieck Inclusion and Square-Amplification Suprema -/

section GrothendieckSuprema

/-- Grothendieck unit-ball inclusion: `unitBallB m n ⊆ complexGrothendieckConst • unitBallCB m n`.
-/
theorem unitBallB_subset_smul_unitBallCB (m n : ℕ) :
    unitBallB m n ⊆ (complexGrothendieckConst : ℝ) • unitBallCB m n := by
  intro X hX
  rw [mem_unitBallB_iff] at hX
  have hK_pos : 0 < complexGrothendieckConst := complexGrothendieckConst_pos
  have hmem : (complexGrothendieckConst⁻¹ : ℝ) • X ∈ unitBallCB m n := by
    rw [mem_unitBallCB_iff]
    change (formB (((complexGrothendieckConst⁻¹ : ℝ) : ℂ) • X)).cbNorm ≤ 1
    rw [formB_smul, ContinuousMultilinearMap.cbNorm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hK_pos.le)]
    exact (inv_mul_le_iff₀ hK_pos).mpr <|
      (cbNorm_formB_le X).trans (mul_le_mul_of_nonneg_left hX hK_pos.le)
  exact Set.mem_smul_set.mpr ⟨(complexGrothendieckConst⁻¹ : ℝ) • X, hmem,
    by rw [smul_smul, mul_inv_cancel₀ hK_pos.ne', one_smul]⟩

private lemma div_opAmplify_opF_le_littleGrothendieckConst {k : ℕ} (X : Matrix (Fin k) (Fin k) ℂ) :
    ‖(opF X).opAmplify k k‖ / ‖opF X‖ ≤ littleGrothendieckConst := by
  by_cases hX : ‖opF X‖ = 0
  · rw [hX, div_zero]
    exact littleGrothendieckConst_nonneg
  · have hpos : 0 < ‖opF X‖ := lt_of_le_of_ne (norm_nonneg (opF X)) (Ne.symm hX)
    exact (div_le_iff₀ hpos).mpr <|
      (ContinuousLinearMap.norm_opAmplify_le_cbNorm (isCompletelyBounded_opF X) k k).trans
        (cbNorm_opF_le X)

private lemma div_matrixAmplify_formB_le_complexGrothendieckConst {k : ℕ}
    (X : Matrix (Fin k) (Fin k) ℂ) :
    ‖(formB X).matrixAmplify k‖ / ‖formB X‖ ≤ complexGrothendieckConst := by
  by_cases hX : ‖formB X‖ = 0
  · rw [hX, div_zero]
    exact complexGrothendieckConst_nonneg
  · have hpos : 0 < ‖formB X‖ := lt_of_le_of_ne (norm_nonneg (formB X)) (Ne.symm hX)
    exact (div_le_iff₀ hpos).mpr <|
      (ContinuousMultilinearMap.norm_matrixAmplify_le_cbNorm (isCompletelyBounded_formB X) k).trans
        (cbNorm_formB_le X)

/-- Square-amplification supremum formula for the complex little Grothendieck constant
`littleGrothendieckConst` across all `k × k` complex matrices. -/
theorem littleGrothendieckConst_eq_iSup_div :
    littleGrothendieckConst =
      ⨆ (k : ℕ) (X : Matrix (Fin k) (Fin k) ℂ), ‖(opF X).opAmplify k k‖ / ‖opF X‖ := by
  let f : (k : ℕ) → Matrix (Fin k) (Fin k) ℂ → ℝ :=
    fun k X ↦ ‖(opF X).opAmplify k k‖ / ‖opF X‖
  have hbdd_in (k : ℕ) : BddAbove (Set.range (f k)) :=
    ⟨littleGrothendieckConst,
      by rintro _ ⟨X, rfl⟩; exact div_opAmplify_opF_le_littleGrothendieckConst X⟩
  have hle_in (k : ℕ) : (⨆ X : Matrix (Fin k) (Fin k) ℂ, f k X) ≤ littleGrothendieckConst :=
    ciSup_le fun X ↦ div_opAmplify_opF_le_littleGrothendieckConst X
  have hbdd_out : BddAbove (Set.range fun k : ℕ ↦ ⨆ X : Matrix (Fin k) (Fin k) ℂ, f k X) :=
    ⟨littleGrothendieckConst, by rintro _ ⟨k, rfl⟩; exact hle_in k⟩
  let Z₀ : Matrix (Fin 0) (Fin 0) ℂ := 0
  have hf0 : 0 ≤ f 0 Z₀ :=
    div_nonneg (norm_nonneg ((opF Z₀).opAmplify 0 0)) (norm_nonneg (opF Z₀))
  have h0_le : 0 ≤ ⨆ (k : ℕ) (X : Matrix (Fin k) (Fin k) ℂ), f k X :=
    hf0.trans ((le_ciSup (hbdd_in 0) Z₀).trans (le_ciSup hbdd_out 0))
  refine le_antisymm ?_ (ciSup_le hle_in)
  refine littleGrothendieckConst_le_of_forall_square_opAmplify_opF h0_le fun k Y ↦ ?_
  by_cases hY : ‖opF Y‖ = 0
  · calc
      ‖(opF Y).opAmplify k k‖ ≤ (k : ℝ) * (k : ℝ) * ‖opF Y‖ :=
        ContinuousLinearMap.norm_opAmplify_le_mul k k (opF Y)
      _ = (⨆ (k : ℕ) (X : Matrix (Fin k) (Fin k) ℂ), f k X) * ‖opF Y‖ := by
        rw [hY, mul_zero, mul_zero]
  · have hpos : 0 < ‖opF Y‖ := lt_of_le_of_ne (norm_nonneg (opF Y)) (Ne.symm hY)
    exact (div_le_iff₀ hpos).mp
      ((le_ciSup (hbdd_in k) Y).trans (le_ciSup hbdd_out k))

/-- Nonzero positive-dimension `sSup` form of the square-amplification formula for
`littleGrothendieckConst`, avoiding any `0 / 0` terms. -/
theorem littleGrothendieckConst_eq_sSup_nonzero :
    littleGrothendieckConst =
      sSup { r : ℝ | ∃ (k : ℕ) (_ : 0 < k) (X : Matrix (Fin k) (Fin k) ℂ),
        X ≠ 0 ∧ r = ‖(opF X).opAmplify k k‖ / ‖opF X‖ } := by
  let S : Set ℝ := { r : ℝ | ∃ (k : ℕ) (_ : 0 < k) (X : Matrix (Fin k) (Fin k) ℂ),
    X ≠ 0 ∧ r = ‖(opF X).opAmplify k k‖ / ‖opF X‖ }
  let X₁ : Matrix (Fin 1) (Fin 1) ℂ := 1
  have h1_ne : X₁ ≠ 0 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [X₁] at h00
  have hmem₁ : ‖(opF X₁).opAmplify 1 1‖ / ‖opF X₁‖ ∈ S := ⟨1, zero_lt_one, X₁, h1_ne, rfl⟩
  have hS_ne : S.Nonempty := ⟨_, hmem₁⟩
  have hS_bdd : BddAbove S := ⟨littleGrothendieckConst, by
    rintro _ ⟨k, _, X, _, rfl⟩; exact div_opAmplify_opF_le_littleGrothendieckConst X⟩
  have h0_le : 0 ≤ sSup S :=
    (div_nonneg (norm_nonneg ((opF X₁).opAmplify 1 1)) (norm_nonneg (opF X₁))).trans
      (le_csSup hS_bdd hmem₁)
  refine le_antisymm ?_ (csSup_le hS_ne fun _ ⟨_, _, X, _, hEq⟩ ↦
    hEq ▸ div_opAmplify_opF_le_littleGrothendieckConst X)
  refine littleGrothendieckConst_le_of_forall_square_opAmplify_opF h0_le fun k Y ↦ ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hY0 : ‖opF Y‖ = 0 := (norm_opF_eq_zero_iff Y).mpr (Subsingleton.elim _ _)
    rw [ContinuousLinearMap.norm_opAmplify_zero_left, hY0, mul_zero]
  · by_cases hY0 : Y = 0
    · have hY : ‖opF Y‖ = 0 := (norm_opF_eq_zero_iff Y).mpr hY0
      calc
        ‖(opF Y).opAmplify k k‖ ≤ (k : ℝ) * (k : ℝ) * ‖opF Y‖ :=
          ContinuousLinearMap.norm_opAmplify_le_mul k k (opF Y)
        _ = sSup S * ‖opF Y‖ := by rw [hY, mul_zero, mul_zero]
    · have hpos : 0 < ‖opF Y‖ := lt_of_le_of_ne (norm_nonneg (opF Y))
        (Ne.symm fun hz ↦ hY0 ((norm_opF_eq_zero_iff Y).mp hz))
      exact (div_le_iff₀ hpos).mp (le_csSup hS_bdd ⟨k, hk, Y, hY0, rfl⟩)

/-- Square-amplification supremum formula for the complex Grothendieck constant
`complexGrothendieckConst` across all `k × k` complex matrices. -/
theorem complexGrothendieckConst_eq_iSup_div :
    complexGrothendieckConst =
      ⨆ (k : ℕ) (X : Matrix (Fin k) (Fin k) ℂ), ‖(formB X).matrixAmplify k‖ / ‖formB X‖ := by
  let g : (k : ℕ) → Matrix (Fin k) (Fin k) ℂ → ℝ :=
    fun k X ↦ ‖(formB X).matrixAmplify k‖ / ‖formB X‖
  have hbdd_in (k : ℕ) : BddAbove (Set.range (g k)) :=
    ⟨complexGrothendieckConst, by
      rintro _ ⟨X, rfl⟩; exact div_matrixAmplify_formB_le_complexGrothendieckConst X⟩
  have hle_in (k : ℕ) : (⨆ X : Matrix (Fin k) (Fin k) ℂ, g k X) ≤ complexGrothendieckConst :=
    ciSup_le fun X ↦ div_matrixAmplify_formB_le_complexGrothendieckConst X
  have hbdd_out : BddAbove (Set.range fun k : ℕ ↦ ⨆ X : Matrix (Fin k) (Fin k) ℂ, g k X) :=
    ⟨complexGrothendieckConst, by rintro _ ⟨k, rfl⟩; exact hle_in k⟩
  let Z₀ : Matrix (Fin 0) (Fin 0) ℂ := 0
  have hg0 : 0 ≤ g 0 Z₀ :=
    div_nonneg (norm_nonneg ((formB Z₀).matrixAmplify 0)) (norm_nonneg (formB Z₀))
  have h0_le : 0 ≤ ⨆ (k : ℕ) (X : Matrix (Fin k) (Fin k) ℂ), g k X :=
    hg0.trans ((le_ciSup (hbdd_in 0) Z₀).trans (le_ciSup hbdd_out 0))
  refine le_antisymm ?_ (ciSup_le hle_in)
  refine complexGrothendieckConst_le_of_forall_square_matrixAmplify_formB h0_le fun k Y ↦ ?_
  by_cases hY : ‖formB Y‖ = 0
  · calc
      ‖(formB Y).matrixAmplify k‖ ≤ (k : ℝ) ^ (2 + 1) * ‖formB Y‖ :=
        ContinuousMultilinearMap.norm_matrixAmplify_le_pow (formB Y) k
      _ = (⨆ (k : ℕ) (X : Matrix (Fin k) (Fin k) ℂ), g k X) * ‖formB Y‖ := by
        rw [hY, mul_zero, mul_zero]
  · have hpos : 0 < ‖formB Y‖ := lt_of_le_of_ne (norm_nonneg (formB Y)) (Ne.symm hY)
    exact (div_le_iff₀ hpos).mp
      ((le_ciSup (hbdd_in k) Y).trans (le_ciSup hbdd_out k))

/-- Nonzero positive-dimension `sSup` form of the square-amplification formula for
`complexGrothendieckConst`, avoiding any `0 / 0` terms. -/
theorem complexGrothendieckConst_eq_sSup_nonzero :
    complexGrothendieckConst =
      sSup { r : ℝ | ∃ (k : ℕ) (_ : 0 < k) (X : Matrix (Fin k) (Fin k) ℂ),
        X ≠ 0 ∧ r = ‖(formB X).matrixAmplify k‖ / ‖formB X‖ } := by
  let S : Set ℝ := { r : ℝ | ∃ (k : ℕ) (_ : 0 < k) (X : Matrix (Fin k) (Fin k) ℂ),
    X ≠ 0 ∧ r = ‖(formB X).matrixAmplify k‖ / ‖formB X‖ }
  let X₁ : Matrix (Fin 1) (Fin 1) ℂ := 1
  have h1_ne : X₁ ≠ 0 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [X₁] at h00
  have hmem₁ : ‖(formB X₁).matrixAmplify 1‖ / ‖formB X₁‖ ∈ S := ⟨1, zero_lt_one, X₁, h1_ne, rfl⟩
  have hS_ne : S.Nonempty := ⟨_, hmem₁⟩
  have hS_bdd : BddAbove S := ⟨complexGrothendieckConst, by
    rintro _ ⟨k, _, X, _, rfl⟩; exact div_matrixAmplify_formB_le_complexGrothendieckConst X⟩
  have h0_le : 0 ≤ sSup S :=
    (div_nonneg (norm_nonneg ((formB X₁).matrixAmplify 1)) (norm_nonneg (formB X₁))).trans
      (le_csSup hS_bdd hmem₁)
  refine le_antisymm ?_ (csSup_le hS_ne fun _ ⟨_, _, X, _, hEq⟩ ↦
    hEq ▸ div_matrixAmplify_formB_le_complexGrothendieckConst X)
  refine complexGrothendieckConst_le_of_forall_square_matrixAmplify_formB h0_le fun k Y ↦ ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hY0 : ‖formB Y‖ = 0 := (norm_formB_eq_zero_iff Y).mpr (Subsingleton.elim _ _)
    rw [ContinuousMultilinearMap.norm_matrixAmplify_zero, hY0, mul_zero]
  · by_cases hY0 : Y = 0
    · have hY : ‖formB Y‖ = 0 := (norm_formB_eq_zero_iff Y).mpr hY0
      calc
        ‖(formB Y).matrixAmplify k‖ ≤ (k : ℝ) ^ (2 + 1) * ‖formB Y‖ :=
          ContinuousMultilinearMap.norm_matrixAmplify_le_pow (formB Y) k
        _ = sSup S * ‖formB Y‖ := by rw [hY, mul_zero, mul_zero]
    · have hpos : 0 < ‖formB Y‖ := lt_of_le_of_ne (norm_nonneg (formB Y))
        (Ne.symm fun hz ↦ hY0 ((norm_formB_eq_zero_iff Y).mp hz))
      exact (div_le_iff₀ hpos).mp (le_csSup hS_bdd ⟨k, hk, Y, hY0, rfl⟩)

end GrothendieckSuprema

/-! ### Concrete Full-Rank 2 × 2 Joint Non-Vacuity Witness -/

section JointWitness

/-- Concrete full-rank `2 × 2` Hadamard matrix `H = [[1, 1], [1, -1]]` simultaneously exercising
strictly positive norms, exact-rank factorizations, polar dualities, minimal amplification
attainment, and Haagerup row-column attainment. -/
theorem hadamardTwo_duality_witness :
    (let H : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -1 else 1
    H.rank = 2 ∧
      0 < ‖formB H‖ ∧
      0 < (formB H).cbNorm ∧
      (formB H).cbNorm = ‖(formB H).matrixAmplify 2‖ ∧
      ‖opF H‖ = 2 ∧
      1 < (opF H).cbNorm ∧
      (schurS H).cbNorm = Real.sqrt 2 ∧
      0 < ‖bilinT H‖ ∧
      ‖bilinT H‖ = (bilinT H).opCbNorm ∧
      H ∉ polarSet (unitBallCB 2 2) ∧
      H ∉ polarSet (unitBallCT 2 2) ∧
      ∃ (a b : Fin 2 → Fin 2 → ℂ),
        ∑ s : Fin 2, a s * star (a s) ≤ 1 ∧
        ∑ s : Fin 2, star (b s) * b s ≤ 1 ∧
        ‖∑ s : Fin 2, formB H (BilinDom.pair (a s) (b s))‖ = (formB H).cbNorm) := by
  let H : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -1 else 1
  obtain ⟨hB_pos, hF_norm, -, -, -, -, -⟩ := hadamardTwo_grothendieck_witness
  obtain ⟨hrank, hS_cb_eq, hS_norm, hS_gt, -⟩ := hadamardTwo_schur_factorization_check
  have hB_cb_pos : 0 < (formB H).cbNorm :=
    hB_pos.trans_le (ContinuousMultilinearMap.norm_le_cbNorm (isCompletelyBounded_formB H))
  have hB_amp : (formB H).cbNorm = ‖(formB H).matrixAmplify 2‖ :=
    cbNorm_formB_eq_norm_matrixAmplify_min H
  have hF_gt : 1 < (opF H).cbNorm := by
    have hle := ContinuousLinearMap.norm_le_cbNorm (isCompletelyBounded_opF H)
    linarith [hF_norm]
  have hT_pos : 0 < ‖bilinT H‖ := by
    have h1 : (1 : ℝ) ≤ ‖H 0 0‖ := by simp [H]
    exact zero_lt_one.trans_le (h1.trans (norm_entry_le_norm_bilinT H 0 0))
  have hnot_polCB : H ∉ polarSet (unitBallCB 2 2) := by
    rw [polarSet_unitBallCB_eq_unitBallCS, mem_unitBallCS_iff, not_le]
    exact hS_gt
  have hnot_polCT : H ∉ polarSet (unitBallCT 2 2) := by
    rw [← unitBallCF_eq_polarSet_unitBallCT, mem_unitBallCF_iff, not_le]
    exact hF_gt
  obtain ⟨a, b, ha, hb, hEq⟩ := (isGreatest_haagerup_formB H).1
  exact ⟨hrank, hB_pos, hB_cb_pos, hB_amp, hF_norm, hF_gt, hS_cb_eq.trans hS_norm, hT_pos,
    norm_bilinT_eq_opCbNorm H, hnot_polCB, hnot_polCT, a, b, ha, hb, hEq.symm⟩

end JointWitness

end

end Papers.arxiv_2301_05005
