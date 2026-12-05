module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daizhan Cheng, "From DK-STP to Non-square
   General Linear Algebras and General Linear Groups", arXiv:2305.19794 (v1),
   https://arxiv.org/abs/2305.19794. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2305_19794.AlgebraicLaws
public import Papers.arxiv_2305_19794.BlockBridge
public import Papers.arxiv_2305_19794.DimensionFreeAction
public import Papers.arxiv_2305_19794.DimensionFreeSpace
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Nat.Factorization.Basic
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# DK-STP Dynamics, Norms, Square Restriction, and Continuous-Time Systems

Formalizes Sections 5.2 and 5.4 of Daizhan Cheng, *From DK-STP to Non-square General Linear
Algebras and General Linear Groups*, `arXiv:2305.19794v1`
(`DKSTP-2.tex`, lines 1234–1508 and 1869–1967), under standard
Lean axioms.

## Main declarations

* `dkStpAction`, `rightDkStpAction`, `weightedDkStpAction`, `weightedRightDkStpAction`,
  `dkTrajectory`, `rightDkTrajectory`, `weightedDkTrajectory`, `weightedRightDkTrajectory`:
  DK-STP S-systems and `\mathbb{R}^m` invariance for all `t ≥ 1`.
* `dkRowNormFormula`, `dkOpRatio`, `dkOpRatio_unbounded_of_ne_zero`, `dkStpAction_vvNorm_le`,
  `dkStpAction_vvNorm_onesMat`, `dkStp_vvNorm_onesVec_lt`: DK-norm unboundedness over
  `\mathbb{R}^\infty`, sharp fixed-dimension bound, and strict inequality at `x = \mathbf{1}_n`.
* `IsDimBounded`, `tendsto_dim_mvTrajectory_atTop_of_not_dvd`, `isDimBounded_iff_dvd`: MV-STP
  dimension-boundedness dichotomy `m ∣ n`.
* `sqRestrict`, `rightSqRestrict`, `weightedSqRestrict`, `weightedRightSqRestrict`: square
  restrictions `\Pi_A`, `\overline{\Pi}_A`, `\Pi^w_A`, `\overline{\Pi}^w_A`, uniqueness, power
  laws, and explicit numerical example.
* `dkExpMap`, `dkExpSeries`, `dkExpSeries_eq_dkExpMap`, `hasDerivAt_dkExpMap`,
  `eq_dkExpMap_of_hasDerivAt`, `dkExpMap_split_second_order`, `dkExpMap_closed_form_decomp`,
  `dkExpMap_closed_form_of_isUnit`: continuous-time DK-STP exponential ODE, uniqueness, repaired
  closed-form decompositions, and erratum witnesses.

## Formalization Notes

* `Prop p7.2.1` (`(7.2.301)`): `vvStp (A i) x = Nat.lcm n p * vvInner ⟨n, A i⟩ ⟨p, x⟩` carries an
  input-dimension-dependent factor `Nat.lcm n p`, so `dkOpRatio` is unbounded over
  `\mathbb{R}^\infty` for every nonzero `A`; for fixed `p`, `dkStpAction_vvNorm_le` gives the
  sharp bound, and even for `p = n` equality can fail at `x = \mathbf{1}_n`.
* `Example e7.2.6`(ii): `\Phi_{4 \times 3}` (`bridgeRight 4 3`) is a `4 \times 3` all-ones
  matrix rather than the `3 \times 3` array printed in the source.
* `Prop p8.1` (`(8.2)`): holds on `\mathbb{R}^m`, whereas for `p ≠ m` the series `(8.2)` stays
  in `\mathbb{R}^p` while `dkStpVec A (x t) ∈ \mathbb{R}^m`, disagreeing even in `\Omega`.
* Eqs. `(8.5)`–`(8.6)`: the `i = 1` term omits the factor `t` on `x_1` (and on `\Pi_A \xi`), and
  `\eta_0 ∈ \mathrm{col}(\Pi_A)^\perp` does not imply `\Pi_A \eta_0 = 0` for non-symmetric
  `\Pi_A`.
-/

public section

namespace Papers.arxiv_2305_19794

open Matrix

/-! ### 1. DK-STP S-systems and `\mathbb{R}^m` invariance -/

section DkSystems

/-- Left unweighted DK-STP action `A \ttimes x ∈ \mathbb{R}^m` on `DimFreeVec`. -/
def dkStpAction (A : CalM) (x : DimFreeVec) : DimFreeVec := ⟨A.1.1, dkStpVec A.2 x.2⟩
/-- Definitional expansion of `dkStpAction`. -/
theorem dkStpAction_def (A : CalM) (x : DimFreeVec) :
    dkStpAction A x = ⟨A.1.1, dkStpVec A.2 x.2⟩ := by rfl
@[simp, grind =] theorem dkStpAction_fst (A : CalM) (x : DimFreeVec) :
    (dkStpAction A x).1 = A.1.1 := by rfl

/-- Right unweighted DK-STP action `A \btimes x ∈ \mathbb{R}^m` on `DimFreeVec`. -/
def rightDkStpAction (A : CalM) (x : DimFreeVec) : DimFreeVec := ⟨A.1.1, rightDkStpVec A.2 x.2⟩
/-- Definitional expansion of `rightDkStpAction`. -/
theorem rightDkStpAction_def (A : CalM) (x : DimFreeVec) :
    rightDkStpAction A x = ⟨A.1.1, rightDkStpVec A.2 x.2⟩ := by rfl
@[simp, grind =] theorem rightDkStpAction_fst (A : CalM) (x : DimFreeVec) :
    (rightDkStpAction A x).1 = A.1.1 := by rfl

/-- Left weighted DK-STP action `A \ttimes_w x ∈ \mathbb{R}^m` on `DimFreeVec`. -/
def weightedDkStpAction (w : WeightFamily ℝ) (A : CalM) (x : DimFreeVec) : DimFreeVec :=
  ⟨A.1.1, weightedDkStpVec w A.2 x.2⟩
/-- Definitional expansion of `weightedDkStpAction`. -/
theorem weightedDkStpAction_def (w : WeightFamily ℝ) (A : CalM) (x : DimFreeVec) :
    weightedDkStpAction w A x = ⟨A.1.1, weightedDkStpVec w A.2 x.2⟩ := by rfl
@[simp, grind =] theorem weightedDkStpAction_fst (w : WeightFamily ℝ) (A : CalM)
    (x : DimFreeVec) : (weightedDkStpAction w A x).1 = A.1.1 := by rfl

/-- Right weighted DK-STP action `A \btimes_w x ∈ \mathbb{R}^m` on `DimFreeVec`. -/
def weightedRightDkStpAction (w : WeightFamily ℝ) (A : CalM) (x : DimFreeVec) : DimFreeVec :=
  ⟨A.1.1, weightedRightDkStpVec w A.2 x.2⟩
/-- Definitional expansion of `weightedRightDkStpAction`. -/
theorem weightedRightDkStpAction_def (w : WeightFamily ℝ) (A : CalM) (x : DimFreeVec) :
    weightedRightDkStpAction w A x = ⟨A.1.1, weightedRightDkStpVec w A.2 x.2⟩ := by rfl
@[simp, grind =] theorem weightedRightDkStpAction_fst (w : WeightFamily ℝ) (A : CalM)
    (x : DimFreeVec) : (weightedRightDkStpAction w A x).1 = A.1.1 := by rfl

/-- All-ones specialization `weightedDkStpAction (onesWeightFamily ℝ) = dkStpAction`. -/
theorem dkStpAction_eq_weighted (A : CalM) (x : DimFreeVec) :
    dkStpAction A x = weightedDkStpAction (onesWeightFamily ℝ) A x := by
  rw [dkStpAction_def, weightedDkStpAction_def, dkStpVec_def]
/-- All-ones specialization `weightedRightDkStpAction (onesWeightFamily ℝ) = rightDkStpAction`. -/
theorem rightDkStpAction_eq_weighted (A : CalM) (x : DimFreeVec) :
    rightDkStpAction A x = weightedRightDkStpAction (onesWeightFamily ℝ) A x := by
  rw [rightDkStpAction_def, weightedRightDkStpAction_def, rightDkStpVec_def]

/-- Discrete left DK-STP S-system trajectory `x(t + 1) = A(t) \ttimes x(t)` (`(7.2.101)`). -/
def dkTrajectory (A : ℕ → CalM) (x₀ : DimFreeVec) : ℕ → DimFreeVec
  | 0 => x₀
  | t + 1 => dkStpAction (A t) (dkTrajectory A x₀ t)
@[simp] theorem dkTrajectory_zero (A : ℕ → CalM) (x₀ : DimFreeVec) :
    dkTrajectory A x₀ 0 = x₀ := by rfl
@[simp] theorem dkTrajectory_succ (A : ℕ → CalM) (x₀ : DimFreeVec) (t : ℕ) :
    dkTrajectory A x₀ (t + 1) = dkStpAction (A t) (dkTrajectory A x₀ t) := by rfl

/-- Discrete right DK-STP S-system trajectory `x(t + 1) = A(t) \btimes x(t)` (`(7.2.305)`). -/
def rightDkTrajectory (A : ℕ → CalM) (x₀ : DimFreeVec) : ℕ → DimFreeVec
  | 0 => x₀
  | t + 1 => rightDkStpAction (A t) (rightDkTrajectory A x₀ t)
@[simp] theorem rightDkTrajectory_zero (A : ℕ → CalM) (x₀ : DimFreeVec) :
    rightDkTrajectory A x₀ 0 = x₀ := by rfl
@[simp] theorem rightDkTrajectory_succ (A : ℕ → CalM) (x₀ : DimFreeVec) (t : ℕ) :
    rightDkTrajectory A x₀ (t + 1) = rightDkStpAction (A t) (rightDkTrajectory A x₀ t) := by rfl

/-- Discrete left weighted DK-STP trajectory `x(t + 1) = A(t) \ttimes_w x(t)` (`(7.2.306)`). -/
def weightedDkTrajectory (w : WeightFamily ℝ) (A : ℕ → CalM) (x₀ : DimFreeVec) :
    ℕ → DimFreeVec
  | 0 => x₀
  | t + 1 => weightedDkStpAction w (A t) (weightedDkTrajectory w A x₀ t)
@[simp] theorem weightedDkTrajectory_zero (w : WeightFamily ℝ) (A : ℕ → CalM) (x₀ : DimFreeVec) :
    weightedDkTrajectory w A x₀ 0 = x₀ := by rfl
@[simp] theorem weightedDkTrajectory_succ (w : WeightFamily ℝ) (A : ℕ → CalM)
    (x₀ : DimFreeVec) (t : ℕ) :
    weightedDkTrajectory w A x₀ (t + 1) =
      weightedDkStpAction w (A t) (weightedDkTrajectory w A x₀ t) := by rfl

/-- Discrete right weighted DK-STP trajectory `x(t + 1) = A(t) \btimes_w x(t)` (`(7.2.307)`). -/
def weightedRightDkTrajectory (w : WeightFamily ℝ) (A : ℕ → CalM) (x₀ : DimFreeVec) :
    ℕ → DimFreeVec
  | 0 => x₀
  | t + 1 => weightedRightDkStpAction w (A t) (weightedRightDkTrajectory w A x₀ t)
@[simp] theorem weightedRightDkTrajectory_zero (w : WeightFamily ℝ) (A : ℕ → CalM)
    (x₀ : DimFreeVec) : weightedRightDkTrajectory w A x₀ 0 = x₀ := by rfl
@[simp] theorem weightedRightDkTrajectory_succ (w : WeightFamily ℝ) (A : ℕ → CalM)
    (x₀ : DimFreeVec) (t : ℕ) :
    weightedRightDkTrajectory w A x₀ (t + 1) =
      weightedRightDkStpAction w (A t) (weightedRightDkTrajectory w A x₀ t) := by rfl

/-- `\mathbb{R}^m` invariance for constant-matrix DK-STP trajectories (`Prop p7.2.4`). -/
theorem dkTrajectory_dim_eq (A : CalM) (x₀ : DimFreeVec) {t : ℕ} (ht : 1 ≤ t) :
    (dkTrajectory (fun _ ↦ A) x₀ t).1 = A.1.1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  simp

/-- `\mathbb{R}^m` invariance for right DK-STP trajectories (`Remark r7.2.401`). -/
theorem rightDkTrajectory_dim_eq (A : CalM) (x₀ : DimFreeVec) {t : ℕ} (ht : 1 ≤ t) :
    (rightDkTrajectory (fun _ ↦ A) x₀ t).1 = A.1.1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  simp

/-- `\mathbb{R}^m` invariance for left weighted DK-STP trajectories (`Remark r7.2.401`). -/
theorem weightedDkTrajectory_dim_eq (w : WeightFamily ℝ) (A : CalM) (x₀ : DimFreeVec)
    {t : ℕ} (ht : 1 ≤ t) : (weightedDkTrajectory w (fun _ ↦ A) x₀ t).1 = A.1.1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  simp

/-- `\mathbb{R}^m` invariance for right weighted DK-STP trajectories (`Remark r7.2.401`). -/
theorem weightedRightDkTrajectory_dim_eq (w : WeightFamily ℝ) (A : CalM) (x₀ : DimFreeVec)
    {t : ℕ} (ht : 1 ≤ t) : (weightedRightDkTrajectory w (fun _ ↦ A) x₀ t).1 = A.1.1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  simp

end DkSystems

/-! ### 2. DK-norm, sharp fixed-dimension bound, and unboundedness erratum -/

section DkNorm

/-- Row-norm formula `\sqrt{\frac{1}{m}\sum_{i=1}^m \|\Row_i(A)\|_{\mathcal{V}}^2}`
(`(7.2.301)`). -/
noncomputable def dkRowNormFormula {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  Real.sqrt ((m : ℝ)⁻¹ * ∑ i : Fin m, (n : ℝ)⁻¹ * ∑ j : Fin n, A i j ^ 2)
/-- Definitional expansion of `dkRowNormFormula`. -/
theorem dkRowNormFormula_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    dkRowNormFormula A =
      Real.sqrt ((m : ℝ)⁻¹ * ∑ i : Fin m, (n : ℝ)⁻¹ * ∑ j : Fin n, A i j ^ 2) := by rfl

/-- Nonnegativity of `dkRowNormFormula`. -/
@[simp] theorem dkRowNormFormula_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ dkRowNormFormula A := Real.sqrt_nonneg _

/-- Agreement of `dkRowNormFormula` with the `\mathcal{V}`-norm average of rows. -/
theorem dkRowNormFormula_eq_vvNorm {m n : ℕ} (hn : 0 < n) (A : Matrix (Fin m) (Fin n) ℝ) :
    dkRowNormFormula A =
      Real.sqrt ((m : ℝ)⁻¹ * ∑ i : Fin m, vvNorm ⟨⟨n, hn⟩, A i⟩ ^ 2) := by
  rw [dkRowNormFormula_def]; congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sq_vvNorm, vvInner_self_eq, dotProduct]
  simp only [← sq]; rfl

/-- Operator norm ratio `\|A \ttimes x\|_{\mathcal{V}} / \|x\|_{\mathcal{V}}` (`(7.2.201)`). -/
noncomputable def dkOpRatio (A : CalM) (x : DimFreeVec) : ℝ :=
  vvNorm (dkStpAction A x) / vvNorm x
/-- Definitional expansion of `dkOpRatio`. -/
theorem dkOpRatio_def (A : CalM) (x : DimFreeVec) :
    dkOpRatio A x = vvNorm (dkStpAction A x) / vvNorm x := by rfl

/-- Scaling identity `A \ttimes (v ⊗ \mathbf{1}_k) = k • (A *ᵥ v)` for `v : Fin n → ℝ`. -/
theorem dkStpVec_vecKronecker_ones {m n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) :
    dkStpVec A (vecKronecker v (onesVec k ℝ)) = (k : ℝ) • (A *ᵥ v) := by
  have hlcm : Nat.lcm n (n * k) = n * k := Nat.lcm_eq_right (dvd_mul_right n k)
  have hd1 : Nat.lcm n (n * k) / n = k := by rw [hlcm, Nat.mul_div_right k hn]
  have hd2 : Nat.lcm n (n * k) / (n * k) = 1 := by
    rw [hlcm, Nat.div_self (Nat.mul_pos hn hk)]
  let e : Fin n × Fin k ≃ Fin (n * (Nat.lcm n (n * k) / n)) :=
    finProdFinEquiv.trans (finCongr (by rw [hd1]))
  ext i
  rw [dkStpVec_apply, dkStp_apply_eq_vvStp, vvStp_def, dotProduct, Pi.smul_apply, smul_eq_mul,
    mulVec, dotProduct]
  simp only [stpColMat_apply]
  have hsum : (∑ s : Fin (n * (Nat.lcm n (n * k) / n)),
      vecKronecker (A i) (onesVec (Nat.lcm n (n * k) / n) ℝ) s *
        (vecKronecker (vecKronecker v (onesVec k ℝ))
          (onesVec (Nat.lcm n (n * k) / (n * k)) ℝ) ∘
          Fin.cast (lcm_mul_div_eq n (n * k))) s) =
      ∑ p : Fin n × Fin k, A i p.1 * v p.1 := by
    refine (Fintype.sum_equiv e (fun p ↦ A i p.1 * v p.1) _ fun p ↦ ?_).symm
    rcases p with ⟨j, r⟩
    simp only [Function.comp_apply, vecKronecker_apply, finProdFinEquiv_symm_apply, onesVec_apply,
      mul_one]
    have hdiv : (finProdFinEquiv (j, r)).divNat = j := by
      have h := congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (j, r))
      rw [finProdFinEquiv_symm_apply] at h
      exact h
    have ha : (e (j, r)).divNat = j := by
      ext
      simp only [Fin.divNat, e, Equiv.trans_apply, finCongr_apply, Fin.val_cast, hd1]
      exact congrArg Fin.val hdiv
    have hb : (Fin.cast (lcm_mul_div_eq n (n * k)) (e (j, r))).divNat.divNat = j := by
      ext
      simp only [Fin.divNat, e, Equiv.trans_apply, finCongr_apply, Fin.val_cast, hd2, Nat.div_one]
      exact congrArg Fin.val hdiv
    rw [ha, hb]
  rw [hsum, Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

/-- Erratum witness (`Prop p7.2.1`, `(7.2.201)`): for every nonzero `A : CalM`, `dkOpRatio A` is
unbounded on `\mathbb{R}^\infty`. -/
theorem dkOpRatio_unbounded_of_ne_zero {A : CalM} (hA : A.2 ≠ 0) :
    ∀ C : ℝ, ∃ x : DimFreeVec, x.2 ≠ 0 ∧ C < dkOpRatio A x := by
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin A.1.1, A.2 i ≠ 0 := by
    by_contra hall; push Not at hall; exact hA (Matrix.ext fun i j ↦ congrFun (hall i) j)
  obtain ⟨j₀, hj₀⟩ : ∃ j : Fin A.1.2, A.2 i₀ j ≠ 0 := by
    by_contra hall; push Not at hall; exact hi₀ (funext hall)
  let v : Fin A.1.2 → ℝ := Pi.single j₀ 1
  have hv1 : v j₀ = 1 := by simp [v]
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    have h0 := congrFun hv0 j₀
    rw [hv1, Pi.zero_apply] at h0
    exact one_ne_zero h0
  have hAv_ne : A.2 *ᵥ v ≠ 0 := fun h0 ↦ by
    have hi : (A.2 *ᵥ v) i₀ = A.2 i₀ j₀ := by
      dsimp only [v]; rw [mulVec_single_one]; rfl
    rw [h0] at hi; exact hj₀ hi.symm
  let vVec : DimFreeVec := ⟨A.1.2, v⟩
  let AvVec : DimFreeVec := ⟨A.1.1, A.2 *ᵥ v⟩
  have hv_pos : 0 < vvNorm vVec := by
    refine lt_of_le_of_ne (vvNorm_nonneg _) fun h0 ↦ ?_
    have hsq : vvInner vVec vVec = 0 := by rw [← sq_vvNorm, ← h0]; norm_num
    exact hv_ne ((vvInner_self_eq_zero vVec).mp hsq)
  have hAv_pos : 0 < vvNorm AvVec := by
    refine lt_of_le_of_ne (vvNorm_nonneg _) fun h0 ↦ ?_
    have hsq : vvInner AvVec AvVec = 0 := by rw [← sq_vvNorm, ← h0]; norm_num
    exact hAv_ne ((vvInner_self_eq_zero AvVec).mp hsq)
  have hr_pos : 0 < vvNorm AvVec / vvNorm vVec := div_pos hAv_pos hv_pos
  intro C
  obtain ⟨K, hK⟩ := exists_nat_gt (C / (vvNorm AvVec / vvNorm vVec))
  let k : ℕ+ := ⟨max K 1, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right K 1)⟩
  let x : DimFreeVec := ⟨A.1.2 * k, vecKronecker v (onesVec k.1 ℝ)⟩
  have hnorm_x : vvNorm x = vvNorm vVec := by
    have heqv : dimFreeEquiv x vVec := dimFreeEquiv_vecKronecker_ones vVec k
    rw [vvNorm_def, vvNorm_def, vvInner_congr heqv heqv]
  refine ⟨x, fun hx0 ↦ ?_, ?_⟩
  · have h0 : vvNorm x = 0 := by
      rw [vvNorm_def, (vvInner_self_eq_zero x).mpr hx0, Real.sqrt_zero]
    exact hv_pos.ne' (hnorm_x.symm.trans h0)
  · have hact : dkStpAction A x = vecSmul (k.1 : ℝ) AvVec := by
      rw [dkStpAction_def, vecSmul_def]
      refine dimFreeVec_ext rfl fun i ↦ ?_
      exact congrFun (dkStpVec_vecKronecker_ones A.1.2.pos k.pos A.2 v) i
    have hnorm_act : vvNorm (dkStpAction A x) = (k.1 : ℝ) * vvNorm AvVec := by
      rw [hact, vvNorm_smul, abs_of_nonneg (Nat.cast_nonneg _)]
    have hratio : dkOpRatio A x = (k.1 : ℝ) * (vvNorm AvVec / vvNorm vVec) := by
      rw [dkOpRatio_def, hnorm_act, hnorm_x, mul_div_assoc]
    have hk_gt : C / (vvNorm AvVec / vvNorm vVec) < (k.1 : ℝ) :=
      lt_of_lt_of_le hK (Nat.cast_le.mpr (le_max_left K 1))
    rw [hratio]
    exact (div_lt_iff₀ hr_pos).mp hk_gt

/-- Scaling identity `vvStp u v = Nat.lcm n p * vvInner ⟨n, u⟩ ⟨p, v⟩`. -/
theorem vvStp_eq_lcm_mul_vvInner {n p : ℕ} (hn : 0 < n) (hp : 0 < p)
    (u : Fin n → ℝ) (v : Fin p → ℝ) :
    vvStp u v = (Nat.lcm n p : ℝ) * vvInner ⟨⟨n, hn⟩, u⟩ ⟨⟨p, hp⟩, v⟩ := by
  have hdef : vvInner ⟨⟨n, hn⟩, u⟩ ⟨⟨p, hp⟩, v⟩ = ((Nat.lcm n p : ℕ) : ℝ)⁻¹ * vvStp u v :=
    vvInner_def _ _
  rw [hdef]
  have hlcm : (Nat.lcm n p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.lcm_pos hn hp).ne'
  field_simp [hlcm]

/-- Sharp fixed-dimension norm bound (repair of `Prop p7.2.1`): for `x ∈ \mathbb{R}^p`,
`\|A \ttimes x\|_{\mathcal{V}} ≤ \mathrm{lcm}(n, p) \|A\|_{\ttimes} \|x\|_{\mathcal{V}}`. -/
theorem dkStpAction_vvNorm_le {m n p : ℕ} (hm : 0 < m) (hn : 0 < n) (hp : 0 < p)
    (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin p → ℝ) :
    vvNorm ⟨⟨m, hm⟩, dkStpVec A x⟩ ≤
      (Nat.lcm n p : ℝ) * dkRowNormFormula A * vvNorm ⟨⟨p, hp⟩, x⟩ := by
  let mP : ℕ+ := ⟨m, hm⟩
  let nP : ℕ+ := ⟨n, hn⟩
  let pP : ℕ+ := ⟨p, hp⟩
  let y : Fin m → ℝ := dkStpVec A x
  let L : ℝ := (Nat.lcm n p : ℝ)
  have hrow_sq : ∀ i : Fin m, y i ^ 2 ≤
      L ^ 2 * vvNorm ⟨nP, A i⟩ ^ 2 * vvNorm ⟨pP, x⟩ ^ 2 := fun i ↦ by
    have hyi : y i = L * vvInner ⟨nP, A i⟩ ⟨pP, x⟩ := by
      have h1 : y i = vvStp (A i) (fun k ↦ x k) := by
        dsimp only [y]; rw [dkStpVec_apply, dkStp_apply_eq_vvStp]; simp only [stpColMat_apply]
      rw [h1]
      exact vvStp_eq_lcm_mul_vvInner hn hp (A i) x
    have habs : |y i| ≤ L * vvNorm ⟨nP, A i⟩ * vvNorm ⟨pP, x⟩ := by
      rw [hyi, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_assoc]
      exact mul_le_mul_of_nonneg_left (abs_vvInner_le _ _) (Nat.cast_nonneg _)
    calc y i ^ 2 = |y i| ^ 2 := (sq_abs _).symm
      _ ≤ (L * vvNorm ⟨nP, A i⟩ * vvNorm ⟨pP, x⟩) ^ 2 :=
          sq_le_sq' (by linarith [abs_nonneg (y i)]) habs
      _ = L ^ 2 * vvNorm ⟨nP, A i⟩ ^ 2 * vvNorm ⟨pP, x⟩ ^ 2 := by ring
  have hsum_sq : vvInner ⟨mP, y⟩ ⟨mP, y⟩ ≤
      (L * dkRowNormFormula A * vvNorm ⟨pP, x⟩) ^ 2 := by
    rw [vvInner_self_eq, dotProduct, dkRowNormFormula_eq_vvNorm hn]
    have hnonneg : 0 ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, vvNorm ⟨nP, A i⟩ ^ 2 :=
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hsum : (m : ℝ)⁻¹ * ∑ i : Fin m, y i * y i ≤
        (m : ℝ)⁻¹ * ∑ i : Fin m,
          (L ^ 2 * vvNorm ⟨nP, A i⟩ ^ 2 * vvNorm ⟨pP, x⟩ ^ 2) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
        (inv_nonneg.mpr (Nat.cast_nonneg _))
      simpa only [sq] using hrow_sq i
    calc (m : ℝ)⁻¹ * ∑ i : Fin m, y i * y i
        ≤ (m : ℝ)⁻¹ * ∑ i : Fin m,
            (L ^ 2 * vvNorm ⟨nP, A i⟩ ^ 2 * vvNorm ⟨pP, x⟩ ^ 2) := hsum
      _ = L ^ 2 * ((m : ℝ)⁻¹ * ∑ i : Fin m, vvNorm ⟨nP, A i⟩ ^ 2) *
            vvNorm ⟨pP, x⟩ ^ 2 := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
      _ = (L * Real.sqrt ((m : ℝ)⁻¹ * ∑ i : Fin m, vvNorm ⟨nP, A i⟩ ^ 2) *
            vvNorm ⟨pP, x⟩) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hnonneg]
  rw [vvNorm_def]
  exact Real.sqrt_le_iff.mpr ⟨mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
    (vvNorm_nonneg _), hsum_sq⟩

/-- Sharpness of `dkStpAction_vvNorm_le` at `A = onesMat m n ℝ` and `x = onesVec p ℝ`. -/
theorem dkStpAction_vvNorm_onesMat {m n p : ℕ} (hm : 0 < m) (hn : 0 < n) (hp : 0 < p) :
    vvNorm ⟨⟨m, hm⟩, dkStpVec (onesMat m n ℝ) (onesVec p ℝ)⟩ =
      (Nat.lcm n p : ℝ) * dkRowNormFormula (onesMat m n ℝ) * vvNorm ⟨⟨p, hp⟩, onesVec p ℝ⟩ := by
  let mP : ℕ+ := ⟨m, hm⟩
  let pP : ℕ+ := ⟨p, hp⟩
  have h1 : dkStpVec (onesMat m n ℝ) (onesVec p ℝ) = fun _ ↦ (Nat.lcm n p : ℝ) := by
    ext i
    rw [dkStpVec_apply, dkStp_apply_eq_vvStp, vvStp_def, dotProduct]
    simp [onesMat_apply, vecKronecker_apply,
      Nat.mul_div_cancel' (Nat.dvd_lcm_left n p)]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hL : vvNorm ⟨mP, fun _ : Fin m ↦ (Nat.lcm n p : ℝ)⟩ = (Nat.lcm n p : ℝ) := by
    rw [vvNorm_def, vvInner_self_eq, dotProduct]
    change Real.sqrt ((m : ℝ)⁻¹ * ∑ _i : Fin m, (Nat.lcm n p : ℝ) * (Nat.lcm n p : ℝ)) = _
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hm_ne, one_mul, ← sq, Real.sqrt_sq (Nat.cast_nonneg _)]
  have hR : dkRowNormFormula (onesMat m n ℝ) = 1 := by
    rw [dkRowNormFormula_def]
    simp [onesMat_apply, hn_ne, hm_ne]
  have hX : vvNorm ⟨pP, onesVec p ℝ⟩ = 1 := by
    have hx_in : vvInner ⟨pP, onesVec p ℝ⟩ ⟨pP, onesVec p ℝ⟩ =
        (p : ℝ)⁻¹ * ∑ i : Fin p, onesVec p ℝ i * onesVec p ℝ i := by
      rw [vvInner_self_eq, dotProduct]; rfl
    rw [vvNorm_def, hx_in]
    simp only [onesVec_apply, mul_one, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      inv_mul_cancel₀ hp_ne, Real.sqrt_one]
  have hnorm_eq : vvNorm ⟨mP, dkStpVec (onesMat m n ℝ) (onesVec p ℝ)⟩ =
      vvNorm ⟨mP, fun _ : Fin m ↦ (Nat.lcm n p : ℝ)⟩ :=
    congrArg (fun v ↦ vvNorm ⟨mP, v⟩) h1
  rw [hnorm_eq, hL, hR]
  change (Nat.lcm n p : ℝ) = (Nat.lcm n p : ℝ) * 1 * vvNorm ⟨pP, onesVec p ℝ⟩
  rw [hX, mul_one, mul_one]

/-- Witness showing equality in `Prop p7.2.1` fails even at `p = n` and `x = \mathbf{1}_n`
for `A = !![1, -1]`. -/
theorem dkStp_vvNorm_onesVec_lt :
    let A : Matrix (Fin 1) (Fin 2) ℝ := !![1, -1]
    let x : Fin 2 → ℝ := onesVec 2 ℝ
    vvNorm ⟨1, dkStpVec A x⟩ = 0 ∧
      dkRowNormFormula A * vvNorm ⟨2, x⟩ = 1 ∧
      (Nat.lcm 2 2 : ℝ) * dkRowNormFormula A * vvNorm ⟨2, x⟩ = 2 := by
  intro A x
  have hvec : dkStpVec A x = 0 := by
    ext i; fin_cases i
    rw [dkStpVec_apply, dkStp_apply_eq_vvStp, vvStp_eq_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [A, x]
  have hv_y : vvNorm ⟨1, dkStpVec A x⟩ = 0 := by
    have h0 : (⟨1, dkStpVec A x⟩ : DimFreeVec) = ⟨1, 0⟩ :=
      dimFreeVec_ext rfl fun i ↦ congrFun hvec (Fin.cast rfl i)
    rw [h0, vvNorm_def, (vvInner_self_eq_zero ⟨1, 0⟩).mpr rfl, Real.sqrt_zero]
  have hv_x : vvNorm ⟨2, x⟩ = 1 := by
    rw [vvNorm_def, vvInner_self_eq, dotProduct]
    change Real.sqrt (((2 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 2, x i * x i) = 1
    rw [Fin.sum_univ_two]; norm_num [x, onesVec_apply]
  have hrow : dkRowNormFormula A = 1 := by
    rw [dkRowNormFormula_def, Fin.sum_univ_one, Fin.sum_univ_two]
    norm_num [A]
  refine ⟨hv_y, by rw [hrow, hv_x, mul_one], by rw [hrow, hv_x]; norm_num⟩

end DkNorm

/-! ### 3. MV-STP dimension-boundedness dichotomy (`Prop p7.2.3`) -/

section DimensionBoundedness

/-- Dimension-boundedness of `A : CalM` under the MV-STP S-system `x(t+1) = A \vec{\ltimes} x(t)`
(`Def d7.2.2`). -/
def IsDimBounded (A : CalM) : Prop :=
  ∀ x₀ : DimFreeVec, ∃ T₀ d : ℕ, ∀ t ≥ T₀, (mvTrajectory (fun _ ↦ A) x₀ t).1.1 = d
/-- Definitional expansion of `IsDimBounded`. -/
theorem isDimBounded_def (A : CalM) :
    IsDimBounded A ↔
      ∀ x₀ : DimFreeVec, ∃ T₀ d : ℕ, ∀ t ≥ T₀, (mvTrajectory (fun _ ↦ A) x₀ t).1.1 = d :=
  Iff.rfl

private lemma mvTrajectory_dim_succ (A : CalM) (x₀ : DimFreeVec) (t : ℕ) :
    (mvTrajectory (fun _ ↦ A) x₀ (t + 1)).1.1 =
      A.1.1.1 * (Nat.lcm A.1.2.1 (mvTrajectory (fun _ ↦ A) x₀ t).1.1 / A.1.2.1) := by
  rw [mvTrajectory_succ, mvStpAction_fst]

private lemma exists_prime_factorization_lt_of_not_dvd {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hnd : ¬ m ∣ n) : ∃ q : ℕ, q.Prime ∧ n.factorization q < m.factorization q := by
  have hle : ¬ m.factorization ≤ n.factorization := fun h ↦
    hnd ((Nat.factorization_le_iff_dvd hm hn).mp h)
  rw [Finsupp.le_def] at hle
  push Not at hle
  rcases hle with ⟨q, hq⟩
  have hm0 : m.factorization q ≠ 0 := Nat.ne_zero_of_lt hq
  have hmem : q ∈ m.factorization.support := Finsupp.mem_support_iff.mpr hm0
  rw [Nat.support_factorization] at hmem
  exact ⟨q, Nat.prime_of_mem_primeFactors hmem, hq⟩

/-- Divergence of trajectory dimension when `¬ (A.1.1.1 ∣ A.1.2.1)` (`Prop p7.2.3`). -/
theorem tendsto_dim_mvTrajectory_atTop_of_not_dvd (A : CalM) (hnd : ¬ A.1.1.1 ∣ A.1.2.1)
    (x₀ : DimFreeVec) :
    Filter.Tendsto (fun t ↦ (mvTrajectory (fun _ ↦ A) x₀ t).1.1) Filter.atTop Filter.atTop := by
  let m : ℕ := A.1.1.1
  let n : ℕ := A.1.2.1
  have hm_ne : m ≠ 0 := A.1.1.pos.ne'
  have hn_ne : n ≠ 0 := A.1.2.pos.ne'
  obtain ⟨q, hq, hq_lt⟩ := exists_prime_factorization_lt_of_not_dvd hm_ne hn_ne hnd
  let d : ℕ → ℕ := fun t ↦ (mvTrajectory (fun _ ↦ A) x₀ t).1.1
  have hd_ne : ∀ t, d t ≠ 0 := fun t ↦ (mvTrajectory (fun _ ↦ A) x₀ t).1.pos.ne'
  have hstep : ∀ t, (d t).factorization q + 1 ≤ (d (t + 1)).factorization q := fun t ↦ by
    have hd_eq : d (t + 1) = m * (Nat.lcm n (d t) / n) := mvTrajectory_dim_succ A x₀ t
    have hdvd : n ∣ Nat.lcm n (d t) := Nat.dvd_lcm_left n (d t)
    have hq_ne : Nat.lcm n (d t) / n ≠ 0 :=
      (Nat.div_pos (Nat.le_of_dvd (Nat.lcm_pos A.1.2.pos (mvTrajectory (fun _ ↦ A) x₀ t).1.pos)
        hdvd) A.1.2.pos).ne'
    have hfac : (d (t + 1)).factorization q =
        m.factorization q + (max (n.factorization q) ((d t).factorization q) -
          n.factorization q) := by
      rw [hd_eq, Nat.factorization_mul hm_ne hq_ne, Finsupp.coe_add, Pi.add_apply,
        Nat.factorization_div hdvd, Nat.factorization_lcm hn_ne (hd_ne t)]
      rfl
    rw [hfac]
    omega
  have hpow : ∀ t, t ≤ (d t).factorization q := fun t ↦ by
    induction t with
    | zero => exact Nat.zero_le _
    | succ t ih => exact Nat.le_trans (Nat.succ_le_succ ih) (hstep t)
  have hle_d : ∀ t, 2 ^ t ≤ d t := fun t ↦ by
    have h2 : 2 ≤ q := hq.two_le
    calc 2 ^ t ≤ q ^ t := Nat.pow_le_pow_left h2 t
      _ ≤ q ^ ((d t).factorization q) := Nat.pow_le_pow_right hq.pos (hpow t)
      _ ≤ d t := Nat.le_of_dvd (Nat.pos_of_ne_zero (hd_ne t)) (Nat.ordProj_dvd (d t) q)
  have ht2 : ∀ t : ℕ, t < 2 ^ t := fun t ↦ by
    induction t with
    | zero => decide
    | succ t ih => simp only [pow_succ]; omega
  rw [Filter.tendsto_atTop_atTop]
  intro B
  exact ⟨B, fun t ht ↦ le_trans ht (le_trans (ht2 t).le (hle_d t))⟩

/-- Dimension-boundedness when `A.1.1.1 ∣ A.1.2.1` (`Prop p7.2.3`). -/
theorem isDimBounded_of_dvd (A : CalM) (hdvd : A.1.1.1 ∣ A.1.2.1) : IsDimBounded A := by
  intro x₀
  let m : ℕ := A.1.1.1
  let n : ℕ := A.1.2.1
  have hm_pos : 0 < m := A.1.1.pos
  have hn_pos : 0 < n := A.1.2.pos
  rcases hdvd with ⟨k, hk⟩
  have hk_pos : 0 < k := by
    by_contra hk0
    have h0 : k = 0 := Nat.eq_zero_of_not_pos hk0
    rw [h0, mul_zero] at hk
    exact hn_pos.ne' hk
  let d : ℕ → ℕ := fun t ↦ (mvTrajectory (fun _ ↦ A) x₀ t).1.1
  have hmono : ∀ t, 1 ≤ t → d (t + 1) ≤ d t := fun t ht ↦ by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' ht
    obtain ⟨r, hr⟩ : ∃ r, d (s + 1) = m * r := ⟨_, mvTrajectory_dim_succ A x₀ s⟩
    have hr_pos : 0 < r := by
      by_contra hr0
      have h0 : r = 0 := Nat.eq_zero_of_not_pos hr0
      rw [h0, mul_zero] at hr
      exact (mvTrajectory (fun _ ↦ A) x₀ (s + 1)).1.pos.ne' hr
    have hdt : d (s + 1 + 1) = m * (Nat.lcm (m * k) (m * r) / (m * k)) := by
      have hsucc : d (s + 1 + 1) = m * (Nat.lcm n (d (s + 1)) / n) :=
        mvTrajectory_dim_succ A x₀ (s + 1)
      dsimp only [n] at hsucc
      rw [hk, hr] at hsucc
      exact hsucc
    rw [hdt, hr]
    refine Nat.mul_le_mul_left m ?_
    rw [Nat.lcm_mul_left, Nat.mul_div_mul_left _ _ hm_pos]
    exact Nat.div_le_of_le_mul (by
      rw [mul_comm]
      exact Nat.le_of_dvd (Nat.mul_pos hr_pos hk_pos)
        (Nat.lcm_dvd (dvd_mul_left k r) (dvd_mul_right r k)))
  have hle : ∀ T s, 1 ≤ T → d (T + s) ≤ d T := fun T s hT ↦ by
    induction s with
    | zero => exact le_rfl
    | succ s ih => exact le_trans (hmono (T + s) (le_trans hT (Nat.le_add_right T s))) ih
  classical
  have hex : ∃ v, ∃ t ≥ 1, d t = v := ⟨d 1, 1, le_rfl, rfl⟩
  let m₀ := Nat.find hex
  obtain ⟨T₀, hT₀, hT₀_eq⟩ := Nat.find_spec hex
  refine ⟨T₀, m₀, fun t ht ↦ ?_⟩
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht
  change d (T₀ + s) = m₀
  exact le_antisymm ((hle T₀ s hT₀).trans_eq hT₀_eq)
    (Nat.find_min' hex ⟨T₀ + s, le_trans hT₀ (Nat.le_add_right T₀ s), rfl⟩)

/-- Dichotomy for MV-STP dimension-boundedness (`Prop p7.2.3`): `IsDimBounded A ↔ m ∣ n`. -/
theorem isDimBounded_iff_dvd (A : CalM) : IsDimBounded A ↔ A.1.1.1 ∣ A.1.2.1 := by
  refine ⟨fun h ↦ ?_, isDimBounded_of_dvd A⟩
  by_contra hnd
  let x₀ : DimFreeVec := ⟨1, 0⟩
  obtain ⟨T₀, d, hd⟩ := h x₀
  have ht := tendsto_dim_mvTrajectory_atTop_of_not_dvd A hnd x₀
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (ht.eventually_gt_atTop d)
  have hlt := hN (max T₀ N) (le_max_right T₀ N)
  rw [hd (max T₀ N) (le_max_left T₀ N)] at hlt
  exact (lt_irrefl d) hlt

end DimensionBoundedness

/-! ### 4. Square restriction `\Pi_A` and numerical example -/

section SquareRestriction

section Defs
variable {R : Type*} [Semiring R] {m n : ℕ}
variable (w : WeightFamily R) (A : Matrix (Fin m) (Fin n) R)

/-- Weighted left square restriction `\Pi^w_A = A \Psi^w_{n \times m}` (`Remark r7.2.501`). -/
def weightedSqRestrict : Matrix (Fin m) (Fin m) R := A * weightedBridgeLeft w n m
/-- Definitional expansion of `weightedSqRestrict`. -/
theorem weightedSqRestrict_def :
    weightedSqRestrict w A = A * weightedBridgeLeft w n m := by rfl

/-- Left square restriction `\Pi_A = A \Psi_{n \times m}` (`Def d7.2.5`, `(7.2.5)`). -/
def sqRestrict : Matrix (Fin m) (Fin m) R := weightedSqRestrict (onesWeightFamily R) A
/-- Definitional expansion of `sqRestrict`. -/
theorem sqRestrict_def : sqRestrict A = A * bridgeLeft n m R := by
  rw [sqRestrict, weightedSqRestrict_def, bridgeLeft_def]

/-- Weighted right square restriction `\overline{\Pi}^w_A = A \Phi^w_{n \times m}`
(`Remark r7.2.501`). -/
def weightedRightSqRestrict : Matrix (Fin m) (Fin m) R := A * weightedBridgeRight w n m
/-- Definitional expansion of `weightedRightSqRestrict`. -/
theorem weightedRightSqRestrict_def :
    weightedRightSqRestrict w A = A * weightedBridgeRight w n m := by rfl

/-- Right square restriction `\overline{\Pi}_A = A \Phi_{n \times m}` (`Remark r7.2.501`). -/
def rightSqRestrict : Matrix (Fin m) (Fin m) R :=
  weightedRightSqRestrict (onesWeightFamily R) A
/-- Definitional expansion of `rightSqRestrict`. -/
theorem rightSqRestrict_def : rightSqRestrict A = A * bridgeRight n m R := by
  rw [rightSqRestrict, weightedRightSqRestrict_def, bridgeRight_def]
end Defs

section CommSemiringProps
variable {R : Type*} [CommSemiring R] {m n q : ℕ}
variable (w : WeightFamily R) (A : Matrix (Fin m) (Fin n) R)

@[simp, grind =] theorem weightedSqRestrict_eq_dkStp_one :
    weightedDkStp w A (1 : Matrix (Fin m) (Fin m) R) = weightedSqRestrict w A := by
  rw [weightedDkStp_eq_mul_weightedBridgeLeft_mul, Matrix.mul_one, weightedSqRestrict_def]

@[simp, grind =] theorem sqRestrict_eq_dkStp_one :
    dkStp A (1 : Matrix (Fin m) (Fin m) R) = sqRestrict A := by
  rw [dkStp_def, sqRestrict, weightedSqRestrict_eq_dkStp_one]

@[simp, grind =] theorem weightedRightSqRestrict_eq_dkStp_one :
    weightedRightDkStp w A (1 : Matrix (Fin m) (Fin m) R) = weightedRightSqRestrict w A := by
  rw [weightedRightDkStp_eq_mul_weightedBridgeRight_mul, Matrix.mul_one,
    weightedRightSqRestrict_def]

@[simp, grind =] theorem rightSqRestrict_eq_dkStp_one :
    rightDkStp A (1 : Matrix (Fin m) (Fin m) R) = rightSqRestrict A := by
  rw [rightDkStp_def, rightSqRestrict, weightedRightSqRestrict_eq_dkStp_one]

@[simp, grind =] theorem weightedSqRestrict_mulVec (x : Fin m → R) :
    weightedSqRestrict w A *ᵥ x = weightedDkStpVec w A x := by
  rw [weightedSqRestrict_def, weightedDkStpVec_eq_mulVec]

@[simp, grind =] theorem sqRestrict_mulVec (x : Fin m → R) :
    sqRestrict A *ᵥ x = dkStpVec A x := by
  rw [sqRestrict_def, dkStpVec_eq_mulVec]

@[simp, grind =] theorem weightedRightSqRestrict_mulVec (x : Fin m → R) :
    weightedRightSqRestrict w A *ᵥ x = weightedRightDkStpVec w A x := by
  rw [weightedRightSqRestrict_def, weightedRightDkStpVec_eq_mulVec]

@[simp, grind =] theorem rightSqRestrict_mulVec (x : Fin m → R) :
    rightSqRestrict A *ᵥ x = rightDkStpVec A x := by
  rw [rightSqRestrict_def, rightDkStpVec_eq_mulVec]

@[simp, grind =] theorem weightedSqRestrict_dkStp (B : Matrix (Fin m) (Fin q) R) :
    weightedSqRestrict w (weightedDkStp w A B) =
      weightedSqRestrict w A * weightedSqRestrict w B := by
  simp only [weightedSqRestrict_def, weightedDkStp_eq_mul_weightedBridgeLeft_mul, Matrix.mul_assoc]

@[simp, grind =] theorem sqRestrict_dkStp (B : Matrix (Fin m) (Fin q) R) :
    sqRestrict (dkStp A B) = sqRestrict A * sqRestrict B := by
  simp only [sqRestrict_def, dkStp_eq_mul_bridgeLeft_mul, Matrix.mul_assoc]

@[simp, grind =] theorem weightedRightSqRestrict_dkStp (B : Matrix (Fin m) (Fin q) R) :
    weightedRightSqRestrict w (weightedRightDkStp w A B) =
      weightedRightSqRestrict w A * weightedRightSqRestrict w B := by
  simp only [weightedRightSqRestrict_def, weightedRightDkStp_eq_mul_weightedBridgeRight_mul,
    Matrix.mul_assoc]

@[simp, grind =] theorem rightSqRestrict_dkStp (B : Matrix (Fin m) (Fin q) R) :
    rightSqRestrict (rightDkStp A B) = rightSqRestrict A * rightSqRestrict B := by
  simp only [rightSqRestrict_def, rightDkStp_eq_mul_bridgeRight_mul, Matrix.mul_assoc]

@[simp, grind =] theorem weightedSqRestrict_dkPow_succ (k : ℕ) :
    weightedSqRestrict w (weightedDkPow w A (k + 1)) = (weightedSqRestrict w A) ^ (k + 1) := by
  rw [weightedSqRestrict_def, weightedSqRestrict_def, weightedDkPow_succ_mul_bridge]

@[simp, grind =] theorem sqRestrict_dkPow_succ (k : ℕ) :
    sqRestrict (dkPow A (k + 1)) = (sqRestrict A) ^ (k + 1) := by
  rw [sqRestrict_def, sqRestrict_def, dkPow_succ_mul_bridge]

@[simp, grind =] theorem weightedRightSqRestrict_dkPow_succ (k : ℕ) :
    weightedRightSqRestrict w (weightedRightDkPow w A (k + 1)) =
      (weightedRightSqRestrict w A) ^ (k + 1) := by
  rw [weightedRightSqRestrict_def, weightedRightSqRestrict_def,
    weightedRightDkPow_succ_mul_bridge]

@[simp, grind =] theorem rightSqRestrict_dkPow_succ (k : ℕ) :
    rightSqRestrict (rightDkPow A (k + 1)) = (rightSqRestrict A) ^ (k + 1) := by
  rw [rightSqRestrict_def, rightSqRestrict_def, rightDkPow_succ_mul_bridge]

/-- Power identity `sqRestrict (dkPow A k) = (sqRestrict A) ^ k` for `1 ≤ k`. -/
theorem sqRestrict_dkPow {k : ℕ} (hk : 1 ≤ k) :
    sqRestrict (dkPow A k) = (sqRestrict A) ^ k := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk; exact sqRestrict_dkPow_succ A r

/-- Power identity for `weightedSqRestrict` (`1 ≤ k`). -/
theorem weightedSqRestrict_dkPow {k : ℕ} (hk : 1 ≤ k) :
    weightedSqRestrict w (weightedDkPow w A k) = (weightedSqRestrict w A) ^ k := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact weightedSqRestrict_dkPow_succ w A r

/-- Power identity for `rightSqRestrict` (`1 ≤ k`). -/
theorem rightSqRestrict_dkPow {k : ℕ} (hk : 1 ≤ k) :
    rightSqRestrict (rightDkPow A k) = (rightSqRestrict A) ^ k := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk; exact rightSqRestrict_dkPow_succ A r

/-- Power identity for `weightedRightSqRestrict` (`1 ≤ k`). -/
theorem weightedRightSqRestrict_dkPow {k : ℕ} (hk : 1 ≤ k) :
    weightedRightSqRestrict w (weightedRightDkPow w A k) =
      (weightedRightSqRestrict w A) ^ k := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact weightedRightSqRestrict_dkPow_succ w A r

/-- Uniqueness of `sqRestrict A` on `Fin m → R` (`Prop p7.2.5`). -/
theorem existsUnique_sqRestrict_mulVec :
    ∃! P : Matrix (Fin m) (Fin m) R, ∀ x : Fin m → R, dkStpVec A x = P *ᵥ x :=
  ⟨sqRestrict A, fun x ↦ (sqRestrict_mulVec A x).symm, fun _ hP ↦
    Matrix.ext_of_mulVec_single fun _ ↦ (hP _).symm.trans (sqRestrict_mulVec A _).symm⟩

/-- Uniqueness of `weightedSqRestrict w A` on `Fin m → R` (`Remark r7.2.501`). -/
theorem existsUnique_weightedSqRestrict_mulVec :
    ∃! P : Matrix (Fin m) (Fin m) R, ∀ x : Fin m → R, weightedDkStpVec w A x = P *ᵥ x :=
  ⟨weightedSqRestrict w A, fun x ↦ (weightedSqRestrict_mulVec w A x).symm, fun _ hP ↦
    Matrix.ext_of_mulVec_single fun _ ↦
      (hP _).symm.trans (weightedSqRestrict_mulVec w A _).symm⟩

/-- Uniqueness of `rightSqRestrict A` on `Fin m → R` (`Remark r7.2.501`). -/
theorem existsUnique_rightSqRestrict_mulVec :
    ∃! P : Matrix (Fin m) (Fin m) R, ∀ x : Fin m → R, rightDkStpVec A x = P *ᵥ x :=
  ⟨rightSqRestrict A, fun x ↦ (rightSqRestrict_mulVec A x).symm, fun _ hP ↦
    Matrix.ext_of_mulVec_single fun _ ↦ (hP _).symm.trans (rightSqRestrict_mulVec A _).symm⟩

/-- Uniqueness of `weightedRightSqRestrict w A` on `Fin m → R` (`Remark r7.2.501`). -/
theorem existsUnique_weightedRightSqRestrict_mulVec :
    ∃! P : Matrix (Fin m) (Fin m) R, ∀ x : Fin m → R, weightedRightDkStpVec w A x = P *ᵥ x :=
  ⟨weightedRightSqRestrict w A, fun x ↦ (weightedRightSqRestrict_mulVec w A x).symm, fun _ hP ↦
    Matrix.ext_of_mulVec_single fun _ ↦
      (hP _).symm.trans (weightedRightSqRestrict_mulVec w A _).symm⟩

end CommSemiringProps

section Example726
/-- Coefficient matrix `A ∈ \mathcal{M}_{3\times 4}` from `Example e7.2.6`. -/
def exampleMat726 : Matrix (Fin 3) (Fin 4) ℝ :=
  !![1, 2, -1, 4; 3, 1, 0, -2; 5, -2, 4, -1]

/-- Verification of `\Psi_{4\times 3}` in `Example e7.2.6`(i). -/
theorem example_7_2_6_bridgeLeft :
    bridgeLeft 4 3 ℝ = !![3, 0, 0; 1, 2, 0; 0, 2, 1; 0, 0, 3] := by
  have hnat : bridgeLeft 4 3 ℕ = !![3, 0, 0; 1, 2, 0; 0, 2, 1; 0, 0, 3] := by
    ext i j
    fin_cases i <;> fin_cases j <;> (rw [bridgeLeft_apply_eq_card]; decide)
  rw [← map_bridgeLeft (Nat.castRingHom ℝ) 4 3, hnat]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Verification of `\Pi_A` and `A \ttimes x` in `Example e7.2.6`(i). -/
theorem example_7_2_6_sqRestrict :
    sqRestrict exampleMat726 = !![5, 2, 11; 10, 2, -6; 13, 4, 1] ∧
      dkStpVec exampleMat726 ![2, -1, 3] = ![41, 0, 25] := by
  have hpi : sqRestrict exampleMat726 = !![5, 2, 11; 10, 2, -6; 13, 4, 1] := by
    rw [sqRestrict_def, example_7_2_6_bridgeLeft]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [exampleMat726, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  refine ⟨hpi, ?_⟩
  rw [← sqRestrict_mulVec, hpi]
  ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num

/-- Verification of `\Phi_{4\times 3}` in `Example e7.2.6`(ii) (`4 × 3` all-ones matrix,
correcting the `3 × 3` print typo) and `\overline{\Pi}_A`. -/
theorem example_7_2_6_rightSqRestrict :
    bridgeRight 4 3 ℝ = onesMat 4 3 ℝ ∧
      rightSqRestrict exampleMat726 = !![6, 6, 6; 2, 2, 2; 6, 6, 6] := by
  have hbr : bridgeRight 4 3 ℝ = onesMat 4 3 ℝ := by
    have h12 : (Nat.lcm 4 3 / 4) * 4 = 12 := by decide
    ext i j
    fin_cases i <;> fin_cases j <;>
      · rw [bridgeRight_def, weightedBridgeRight_apply, ← (finCongr h12.symm).sum_comp]
        simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, onesWeightFamily_vec,
          onesVec_apply, onesMat_apply]
        norm_num [Fin.modNat]
  refine ⟨hbr, ?_⟩
  rw [rightSqRestrict_def, hbr]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [exampleMat726, onesMat_apply, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

end Example726

end SquareRestriction

/-! ### 5. Continuous-time DK-STP ODEs, closed forms, and errata (Section 5.4) -/

section ContinuousSystems

/-- Continuous-time DK-STP flow `x(t) = \exp(t \Pi_A) x_0` on `\mathbb{R}^m`. -/
noncomputable def dkExpMap {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (t : ℝ)
    (x₀ : Fin m → ℝ) : Fin m → ℝ :=
  NormedSpace.exp (t • sqRestrict A) *ᵥ x₀
/-- Definitional expansion of `dkExpMap`. -/
theorem dkExpMap_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (t : ℝ) (x₀ : Fin m → ℝ) :
    dkExpMap A t x₀ = NormedSpace.exp (t • sqRestrict A) *ᵥ x₀ := by rfl

/-- Series form `x_0 + \sum_{k=1}^\infty \frac{t^k}{k!} (A^{<k>} \ttimes x_0)` (`(8.2)`). -/
noncomputable def dkExpSeries {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (t : ℝ)
    (x₀ : Fin m → ℝ) : Fin m → ℝ :=
  x₀ + ∑' k : ℕ, ((k + 1).factorial : ℝ)⁻¹ • (t ^ (k + 1) • dkStpVec (dkPow A (k + 1)) x₀)
/-- Definitional expansion of `dkExpSeries`. -/
theorem dkExpSeries_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (t : ℝ) (x₀ : Fin m → ℝ) :
    dkExpSeries A t x₀ = x₀ +
      ∑' k : ℕ, ((k + 1).factorial : ℝ)⁻¹ • (t ^ (k + 1) • dkStpVec (dkPow A (k + 1)) x₀) := by
  rfl

/-- Right DK-STP continuous-time flow `\exp(t \overline{\Pi}_A) x_0` (`Remark r8.2`(i)). -/
noncomputable def rightDkExpMap {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (t : ℝ)
    (x₀ : Fin m → ℝ) : Fin m → ℝ :=
  NormedSpace.exp (t • rightSqRestrict A) *ᵥ x₀

/-- Left weighted DK-STP continuous-time flow `\exp(t \Pi^w_A) x_0` (`Remark r8.2`(ii)). -/
noncomputable def weightedDkExpMap (w : WeightFamily ℝ) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (t : ℝ) (x₀ : Fin m → ℝ) : Fin m → ℝ :=
  NormedSpace.exp (t • weightedSqRestrict w A) *ᵥ x₀

/-- Right weighted DK-STP continuous-time flow `\exp(t \overline{\Pi}^w_A) x_0`
(`Remark r8.2`(iii)). -/
noncomputable def weightedRightDkExpMap (w : WeightFamily ℝ) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (t : ℝ) (x₀ : Fin m → ℝ) : Fin m → ℝ :=
  NormedSpace.exp (t • weightedRightSqRestrict w A) *ᵥ x₀

section MatrixNormHelpers
open scoped Matrix.Norms.Operator

private noncomputable def mulVecLeftCLM {m : ℕ} (v : Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℝ →L[ℝ] (Fin m → ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M *ᵥ v
      map_add' := fun M N ↦ add_mulVec M N v
      map_smul' := fun r M ↦ by simp [smul_mulVec] }
    ‖v‖ fun M ↦ (Matrix.linfty_opNorm_mulVec M v).trans_eq (mul_comm _ _)

private noncomputable def mulVecBilinCLM (m : ℕ) :
    Matrix (Fin m) (Fin m) ℝ →L[ℝ] (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) :=
  LinearMap.mkContinuous₂
    { toFun := fun M ↦
        { toFun := fun v ↦ M *ᵥ v
          map_add' := mulVec_add M
          map_smul' := fun r v ↦ by simp [mulVec_smul] }
      map_add' := fun M N ↦ by ext v i; simp [add_mulVec]
      map_smul' := fun r M ↦ by ext v i; simp [smul_mulVec] }
    1 fun M v ↦ by
      change ‖M *ᵥ v‖ ≤ 1 * ‖M‖ * ‖v‖
      rw [one_mul]
      exact Matrix.linfty_opNorm_mulVec M v

private lemma hasSum_exp_smul_mulVec {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ) (t : ℝ)
    (x₀ : Fin m → ℝ) :
    HasSum (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ • (t ^ k • (P ^ k *ᵥ x₀)))
      (NormedSpace.exp (t • P) *ᵥ x₀) := by
  have hexp : HasSum (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ • (t • P) ^ k)
      (NormedSpace.exp (t • P)) := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • P)
  have hL : HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹ • (t • P) ^ k) *ᵥ x₀)
      (NormedSpace.exp (t • P) *ᵥ x₀) :=
    hexp.map (mulVecLeftCLM x₀).toAddMonoidHom (mulVecLeftCLM x₀).continuous
  refine hL.congr fun k ↦ ?_
  simp only [smul_pow, smul_mulVec, smul_smul]

private lemma hasDerivAt_exp_smul_mulVec {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ)
    (x₀ : Fin m → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • P) *ᵥ x₀)
      (P *ᵥ (NormedSpace.exp (t • P) *ᵥ x₀)) t := by
  have hcomp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • P) *ᵥ x₀)
      ((P * NormedSpace.exp (t • P)) *ᵥ x₀) t :=
    (mulVecLeftCLM x₀).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_exp_smul_const' (𝕂 := ℝ) P t)
  rwa [← mulVec_mulVec] at hcomp

private lemma eq_exp_smul_mulVec_of_hasDerivAt {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ)
    {x : ℝ → Fin m → ℝ} {x₀ : Fin m → ℝ} (hx0 : x 0 = x₀)
    (hx : ∀ t : ℝ, HasDerivAt x (P *ᵥ x t) t) (t : ℝ) :
    x t = NormedSpace.exp (t • P) *ᵥ x₀ := by
  let y : ℝ → Fin m → ℝ := fun s ↦ NormedSpace.exp (s • (-P)) *ᵥ x s
  have hy : ∀ s : ℝ, HasDerivAt y 0 s := fun s ↦ by
    have hd : HasDerivAt y
        ((NormedSpace.exp (s • (-P)) * (-P)) *ᵥ x s +
          NormedSpace.exp (s • (-P)) *ᵥ (P *ᵥ x s)) s :=
      ((mulVecBilinCLM m).hasFDerivAt.comp_hasDerivAt s
        (hasDerivAt_exp_smul_const (𝕂 := ℝ) (-P) s)).clm_apply (hx s)
    rwa [Matrix.mul_neg, neg_mulVec, mulVec_mulVec, neg_add_cancel] at hd
  have hy_const : y t = y 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hy s).differentiableAt) (fun s ↦ (hy s).deriv) t 0
  have hy0 : y 0 = x₀ := by simp [y, hx0, NormedSpace.exp_zero]
  rw [hy0] at hy_const
  calc x t = (1 : Matrix (Fin m) (Fin m) ℝ) *ᵥ x t := by rw [one_mulVec]
    _ = (NormedSpace.exp (t • P) * NormedSpace.exp (-(t • P))) *ᵥ x t := by
        rw [Matrix.exp_mul_exp_neg]
    _ = NormedSpace.exp (t • P) *ᵥ y t := by simp only [y, smul_neg, mulVec_mulVec]
    _ = NormedSpace.exp (t • P) *ᵥ x₀ := by rw [hy_const]

end MatrixNormHelpers

/-- Exact equality between the series `(8.2)` and `dkExpMap` on `\mathbb{R}^m`. -/
theorem dkExpSeries_eq_dkExpMap {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (t : ℝ)
    (x₀ : Fin m → ℝ) : dkExpSeries A t x₀ = dkExpMap A t x₀ := by
  have hsum := hasSum_exp_smul_mulVec (sqRestrict A) t x₀
  have hshift := (hasSum_nat_add_iff' (f := fun k ↦ (k.factorial : ℝ)⁻¹ •
    (t ^ k • ((sqRestrict A) ^ k *ᵥ x₀))) 1).mpr hsum
  have h0 : ∑ k ∈ Finset.range 1, (k.factorial : ℝ)⁻¹ • (t ^ k • ((sqRestrict A) ^ k *ᵥ x₀)) =
      x₀ := by simp
  rw [h0] at hshift
  have htsum := hshift.tsum_eq
  rw [eq_sub_iff_add_eq'] at htsum
  rw [dkExpSeries_def, dkExpMap_def, ← htsum]
  congr 1; refine tsum_congr fun k ↦ ?_
  rw [← sqRestrict_mulVec, sqRestrict_dkPow_succ]

/-- Initial condition `dkExpMap A 0 x₀ = x₀`. -/
@[simp] theorem dkExpMap_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x₀ : Fin m → ℝ) :
    dkExpMap A 0 x₀ = x₀ := by
  rw [dkExpMap_def, zero_smul, NormedSpace.exp_zero, one_mulVec]

/-- Differential equation `\dot{x}(t) = A \ttimes x(t)` for `dkExpMap` on `\mathbb{R}^m`. -/
theorem hasDerivAt_dkExpMap {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x₀ : Fin m → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ dkExpMap A s x₀) (dkStpVec A (dkExpMap A t x₀)) t := by
  simp only [dkExpMap_def, ← sqRestrict_mulVec]
  exact hasDerivAt_exp_smul_mulVec (sqRestrict A) x₀ t

/-- Uniqueness of smooth solutions to `\dot{x}(t) = A \ttimes x(t)` on `\mathbb{R}^m`. -/
theorem eq_dkExpMap_of_hasDerivAt {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {x : ℝ → Fin m → ℝ}
    {x₀ : Fin m → ℝ} (hx0 : x 0 = x₀) (hx : ∀ t : ℝ, HasDerivAt x (dkStpVec A (x t)) t)
    (t : ℝ) : x t = dkExpMap A t x₀ := by
  rw [dkExpMap_def]
  exact eq_exp_smul_mulVec_of_hasDerivAt (sqRestrict A) hx0 (fun s ↦ by
    simpa only [← sqRestrict_mulVec] using hx s) t

/-- Differential equation for `rightDkExpMap` (`Remark r8.2`(i)). -/
theorem hasDerivAt_rightDkExpMap {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x₀ : Fin m → ℝ)
    (t : ℝ) :
    HasDerivAt (fun s ↦ rightDkExpMap A s x₀) (rightDkStpVec A (rightDkExpMap A t x₀)) t := by
  simp only [rightDkExpMap, ← rightSqRestrict_mulVec]
  exact hasDerivAt_exp_smul_mulVec (rightSqRestrict A) x₀ t

/-- Differential equation for `weightedDkExpMap` (`Remark r8.2`(ii)). -/
theorem hasDerivAt_weightedDkExpMap (w : WeightFamily ℝ) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (x₀ : Fin m → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ weightedDkExpMap w A s x₀)
      (weightedDkStpVec w A (weightedDkExpMap w A t x₀)) t := by
  simp only [weightedDkExpMap, ← weightedSqRestrict_mulVec]
  exact hasDerivAt_exp_smul_mulVec (weightedSqRestrict w A) x₀ t

/-- Differential equation for `weightedRightDkExpMap` (`Remark r8.2`(iii)). -/
theorem hasDerivAt_weightedRightDkExpMap (w : WeightFamily ℝ) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (x₀ : Fin m → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ weightedRightDkExpMap w A s x₀)
      (weightedRightDkStpVec w A (weightedRightDkExpMap w A t x₀)) t := by
  simp only [weightedRightDkExpMap, ← weightedRightSqRestrict_mulVec]
  exact hasDerivAt_exp_smul_mulVec (weightedRightSqRestrict w A) x₀ t

/-- Repaired second-order series split (`(8.5)`, restoring factor `t` on `x₁ = A \ttimes x_0`). -/
theorem dkExpMap_split_second_order {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (t : ℝ)
    (x₀ : Fin m → ℝ) :
    dkExpMap A t x₀ = x₀ + t • dkStpVec A x₀ +
      ∑' k : ℕ, ((k + 2).factorial : ℝ)⁻¹ •
        (t ^ (k + 2) • ((sqRestrict A) ^ (k + 1) *ᵥ dkStpVec A x₀)) := by
  have hsum := hasSum_exp_smul_mulVec (sqRestrict A) t x₀
  have hshift := (hasSum_nat_add_iff' (f := fun k ↦ (k.factorial : ℝ)⁻¹ •
    (t ^ k • ((sqRestrict A) ^ k *ᵥ x₀))) 2).mpr hsum
  have h01 : ∑ k ∈ Finset.range 2,
      (k.factorial : ℝ)⁻¹ • (t ^ k • ((sqRestrict A) ^ k *ᵥ x₀)) =
      x₀ + t • dkStpVec A x₀ := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [sqRestrict_mulVec]
  rw [h01] at hshift
  have htsum := hshift.tsum_eq
  rw [eq_sub_iff_add_eq'] at htsum
  rw [dkExpMap_def, ← htsum]
  congr 1; refine tsum_congr fun k ↦ ?_
  rw [pow_succ (sqRestrict A), ← mulVec_mulVec, sqRestrict_mulVec]

/-- Repaired closed-form decomposition (`(8.6)`) whenever `A \ttimes x_0 = \Pi_A \xi + \eta_0`
with `\Pi_A \eta_0 = 0`. -/
theorem dkExpMap_closed_form_decomp {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (t : ℝ)
    {x₀ ξ η₀ : Fin m → ℝ} (hx₁ : dkStpVec A x₀ = sqRestrict A *ᵥ ξ + η₀)
    (hη : sqRestrict A *ᵥ η₀ = 0) :
    dkExpMap A t x₀ = x₀ + t • η₀ - ξ + NormedSpace.exp (t • sqRestrict A) *ᵥ ξ := by
  let g : ℝ → Fin m → ℝ := fun s ↦ x₀ + s • η₀ - ξ + NormedSpace.exp (s • sqRestrict A) *ᵥ ξ
  have hg0 : g 0 = x₀ := by simp [g, NormedSpace.exp_zero]
  have hg : ∀ s : ℝ, HasDerivAt g (dkStpVec A (g s)) s := fun s ↦ by
    have hd1 : HasDerivAt (fun u : ℝ ↦ x₀ + u • η₀ - ξ) η₀ s := by
      have hsm := (hasDerivAt_id s).smul_const η₀
      simpa using ((hsm.const_add x₀).sub_const ξ)
    have hd2 : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • sqRestrict A) *ᵥ ξ)
        (sqRestrict A *ᵥ (NormedSpace.exp (s • sqRestrict A) *ᵥ ξ)) s :=
      hasDerivAt_exp_smul_mulVec (sqRestrict A) ξ s
    have hsum : HasDerivAt g
        (η₀ + sqRestrict A *ᵥ (NormedSpace.exp (s • sqRestrict A) *ᵥ ξ)) s := hd1.add hd2
    have hrhs : dkStpVec A (g s) =
        η₀ + sqRestrict A *ᵥ (NormedSpace.exp (s • sqRestrict A) *ᵥ ξ) := by
      rw [← sqRestrict_mulVec]
      dsimp only [g]
      simp only [sub_eq_add_neg, mulVec_add, mulVec_neg, mulVec_smul, sqRestrict_mulVec, hx₁, hη,
        smul_zero, add_zero]
      abel
    rwa [← hrhs] at hsum
  exact (eq_dkExpMap_of_hasDerivAt A hg0 hg t).symm

/-- Nonsingular closed-form formula (`(8.6)`): when `IsUnit (sqRestrict A)` and
`\xi = (\Pi_A)^{-1} (A \ttimes x_0)`, `dkExpMap A t x₀ = x₀ - ξ + \exp(t \Pi_A) \xi`. -/
theorem dkExpMap_closed_form_of_isUnit {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (t : ℝ)
    (x₀ : Fin m → ℝ) (hu : IsUnit (sqRestrict A)) :
    let x₁ := dkStpVec A x₀
    let ξ := (sqRestrict A)⁻¹ *ᵥ x₁
    dkExpMap A t x₀ = x₀ - ξ + NormedSpace.exp (t • sqRestrict A) *ᵥ ξ ∧
      dkExpMap A t x₀ =
        x₀ + (t • x₁ - ξ - t • (sqRestrict A *ᵥ ξ) + NormedSpace.exp (t • sqRestrict A) *ᵥ ξ) := by
  intro x₁ ξ
  have hξ : sqRestrict A *ᵥ ξ = x₁ := by
    dsimp only [ξ]
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),
      one_mulVec]
  have hmain := dkExpMap_closed_form_decomp A t (x₀ := x₀) (ξ := ξ) (η₀ := 0)
    (by simp [x₁, hξ]) (by simp)
  simp only [smul_zero, add_zero] at hmain
  refine ⟨hmain, hmain.trans ?_⟩
  rw [hξ]; abel

private lemma dkStpVec_one_one_two (c : ℝ) (v : Fin 2 → ℝ) :
    dkStpVec !![c] v = ![c * (v 0 + v 1)] := by
  ext i; fin_cases i
  rw [dkStpVec_apply, dkStp_apply_eq_vvStp, vvStp_def, dotProduct]
  have hlcm : 1 * (Nat.lcm 1 2 / 1) = 2 := by decide
  rw [← (finCongr hlcm.symm).sum_comp, Fin.sum_univ_two]
  simp [vecKronecker_apply, Fin.divNat]
  ring

/-- Erratum witness for `Prop p8.1` (`p ≠ m`): for `m = n = 1, p = 2`, `A = !![(1 : ℝ)]`,
`x₀ = ![1, 1]`, the series `(8.2)` defines `x(t) ∈ \mathbb{R}^2` whose derivative at `t = 1`
disagrees with `dkStpVec A (x 1) ∈ \mathbb{R}^1` in both dimension and `\Omega`. -/
theorem prop_8_1_dim_mismatch_erratum_witness :
    let A : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let x₀ : Fin 2 → ℝ := ![1, 1]
    let x : ℝ → Fin 2 → ℝ := fun t _ ↦ 1 + 2 * (Real.exp t - 1)
    x 0 = x₀ ∧
      (∀ k : ℕ, dkStpVec (dkPow A (k + 1)) x₀ = ![2]) ∧
      HasDerivAt x (fun _ : Fin 2 ↦ 2 * Real.exp 1) 1 ∧
      dkStpVec A (x 1) = ![4 * Real.exp 1 - 2] ∧
      Omega.mk ⟨2, fun _ ↦ 2 * Real.exp 1⟩ ≠ Omega.mk ⟨1, dkStpVec A (x 1)⟩ := by
  intro A x₀ x
  have hx0 : x 0 = x₀ := by
    ext i; fin_cases i <;> simp [x, x₀]
  have hpow : ∀ k : ℕ, dkPow A (k + 1) = A := fun k ↦ by
    induction k with
    | zero => exact dkPow_one A
    | succ k ih =>
      rw [dkPow_succ_succ, ih, dkStp_eq_mul]
      ext i j; fin_cases i; fin_cases j; simp [A]
  have hstp : ∀ k : ℕ, dkStpVec (dkPow A (k + 1)) x₀ = ![2] := fun k ↦ by
    rw [hpow k]
    have h := dkStpVec_one_one_two 1 x₀
    change dkStpVec A x₀ = _ at h
    rw [h]; ext i; fin_cases i; norm_num [x₀]
  have hderiv : HasDerivAt x (fun _ : Fin 2 ↦ 2 * Real.exp 1) 1 := by
    rw [hasDerivAt_pi]; intro _
    have hd := ((Real.hasDerivAt_exp 1).sub_const 1).const_mul (2 : ℝ) |>.const_add (1 : ℝ)
    simpa [x] using hd
  have hrhs : dkStpVec A (x 1) = ![4 * Real.exp 1 - 2] := by
    have h := dkStpVec_one_one_two 1 (x 1)
    change dkStpVec A (x 1) = _ at h
    rw [h]; ext i; fin_cases i; simp [x]; ring
  have hneq : Omega.mk ⟨2, fun _ ↦ 2 * Real.exp 1⟩ ≠ Omega.mk ⟨1, dkStpVec A (x 1)⟩ := by
    intro h
    have hmk : Omega.mk ⟨1, dkStpVec A (x 1)⟩ = Omega.mk ⟨1, ![4 * Real.exp 1 - 2]⟩ :=
      congrArg (fun v ↦ Omega.mk ⟨1, v⟩) hrhs
    rw [hmk] at h
    have hinn := congrArg (fun q ↦ @inner ℝ Omega _ q (Omega.mk ⟨1, ![1]⟩)) h
    have he1 : ∀ (c : ℝ), embedVec ⟨1, ![c]⟩ (one_dvd 2) = fun _ ↦ c := fun c ↦ funext fun i ↦ by
      refine (embedVec_apply ⟨1, ![c]⟩ (one_dvd 2) i).trans ?_
      exact congrArg (⟨1, ![c]⟩ : DimFreeVec).2
        (Fin.ext ((Nat.lt_one_iff.mp (Fin.isLt _)).trans (Fin.val_zero _).symm))
    have he2 : ∀ (c : ℝ), embedVec ⟨2, fun _ ↦ c⟩ (dvd_refl 2) = fun _ ↦ c := fun c ↦
      funext fun i ↦ embedVec_apply ⟨2, fun _ ↦ c⟩ (dvd_refl 2) i
    rw [Omega.inner_mk, Omega.inner_mk,
      vvInner_eq_embedVec _ _ (by decide : 0 < 2) (dvd_refl 2) (one_dvd 2),
      vvInner_eq_embedVec _ _ (by decide : 0 < 2) (one_dvd 2) (one_dvd 2),
      he2, he1, he1] at hinn
    simp only [dotProduct, Fin.sum_univ_two] at hinn
    linarith [Real.exp_one_gt_d9]
  exact ⟨hx0, hstp, hderiv, hrhs, hneq⟩

/-- Erratum witness for `(8.5)`: omitting factor `t` on `x₁` gives `e^2 - 1 ≠ e^2` at `t = 2`. -/
theorem eq_8_5_missing_t_erratum_witness :
    let A : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let x₀ : Fin 1 → ℝ := ![1]
    let x₁ : Fin 1 → ℝ := dkStpVec A x₀
    x₀ 0 + x₁ 0 + (Real.exp 2 - 1 - 2) ≠ dkExpMap A 2 x₀ 0 := by
  intro A x₀ x₁
  have hpi : sqRestrict A = 1 := by
    rw [sqRestrict_def, bridgeLeft_self 1 ℝ, Matrix.mul_one]
    ext i j; fin_cases i; fin_cases j; simp [A]
  have hexp : dkExpMap A 2 x₀ 0 = Real.exp 2 := by
    rw [dkExpMap_def, hpi]
    have hsm : (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) = diagonal (fun _ ↦ (2 : ℝ)) := by
      ext i j; fin_cases i; fin_cases j; simp
    rw [hsm, Matrix.exp_diagonal]
    simp [mulVec, dotProduct, ← Real.exp_eq_exp_ℝ, x₀]
  have hx1 : x₁ 0 = 1 := by
    simp [x₁, ← sqRestrict_mulVec, hpi, x₀]
  rw [hexp, hx1]
  dsimp only [x₀]
  simp only [Matrix.cons_val_zero]
  linarith

/-- Counterexample showing `\eta_0 ∈ \mathrm{col}(\Pi_A)^\perp` does not imply `\Pi_A \eta_0 = 0`
for non-symmetric `\Pi_A` (`(8.6)`). -/
theorem perp_col_not_ker_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    let η₀ : Fin 2 → ℝ := ![0, 1]
    (∀ u : Fin 2 → ℝ, (sqRestrict A *ᵥ u) ⬝ᵥ η₀ = 0) ∧ sqRestrict A *ᵥ η₀ ≠ 0 := by
  intro A η₀
  have hpi : sqRestrict A = A := by rw [sqRestrict_def, bridgeLeft_self 2 ℝ, Matrix.mul_one]
  refine ⟨fun u ↦ ?_, fun h0 ↦ ?_⟩
  · rw [hpi, dotProduct, Fin.sum_univ_two]
    simp [A, η₀, mulVec, dotProduct, Fin.sum_univ_two]
  · have hval := congrFun h0 0
    rw [hpi] at hval
    simp [A, η₀, mulVec, dotProduct, Fin.sum_univ_two] at hval

end ContinuousSystems

end Papers.arxiv_2305_19794
