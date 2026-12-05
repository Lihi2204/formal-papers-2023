module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yushen Huang, Ertai Luo, Stanley Bak, Yifan
   Sun, "On the Difficulty of Intersection Checking with Polynomial Zonotopes", arXiv:2305.09901
   (v1), https://arxiv.org/abs/2305.09901. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2305_09901/README.md. -/

public import Papers.arxiv_2305_09901.Refinement

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hausdorff Error Bound, Cyclical and Fair Splitting Contraction, and Convergence

Formalizes Section 5 of `arXiv:2305.09901v1` (`convergence_analysis.tex`): `matrixOneNorm`,
`PolynomialZonotope.hausdorffDist_zonotopeApprox_le`, `singlePowerPZ` and
Example 3 negative-branch sign erratum,
`PolynomialZonotope.contractionFactor`, `schedSplit`, `cycSplit`, `coordWeight`,
`matrixOneNorm_schedSplit_round_le`, `tendsto_hausdorffDist_cycSplit`, and `IsFairSchedule` /
`tendsto_hausdorffDist_schedSplit_of_isFair`. -/

@[expose] public section

open Finset

namespace Papers.arxiv_2305_09901

/-! ### Entry-Wise Matrix $1$-Norm -/

/-- Entry-wise matrix $1$-norm $\|A\|_1 = \sum_{j=1}^m \sum_{i=1}^n |A_{i,j}|$. -/
def matrixOneNorm {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) : ℝ := ∑ j : Fin m, ∑ i : Fin n, |A i j|

lemma matrixOneNorm_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    matrixOneNorm A = ∑ j : Fin m, ∑ i : Fin n, |A i j| := rfl

@[simp, grind =] lemma matrixOneNorm_apply {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    matrixOneNorm A = ∑ j : Fin m, ∑ i : Fin n, |A i j| := rfl

/-- The entry-wise matrix $1$-norm is nonnegative. -/
theorem matrixOneNorm_nonneg {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) : 0 ≤ matrixOneNorm A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-! ### $\ell_1$ Hausdorff Overapproximation Error Bound -/

namespace PolynomialZonotope

private lemma monomial_zero_of_exists {n r h q : ℕ} (pz : PolynomialZonotope n r h q)
    {i : Fin h} (hex : ∃ k : Fin r, pz.exp k i ≠ 0) : pz.monomial 0 i = 0 := by
  obtain ⟨k₀, hk₀⟩ := hex; rw [pz.monomial_def]
  exact Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp [zero_pow hk₀])

private lemma abs_mul_le_self_of_abs_le_one {a b : ℝ} (ha : |a| ≤ 1) : |a * b| ≤ |b| := by
  rw [abs_mul]; simpa using mul_le_mul_of_nonneg_right ha (abs_nonneg b)

private lemma exists_mem_toSetLp_dist_le {n r h q : ℕ} (pz : PolynomialZonotope n r h q)
    {yLp : PiLp 1 (fun _ : Fin n ↦ ℝ)} (hyLp : yLp ∈ pz.zonotopeApprox.toSetLp) :
    ∃ xLp ∈ pz.toSetLp, dist xLp yLp ≤ matrixOneNorm pz.depGen := by
  obtain ⟨γ, hγ, hy_eq⟩ := (pz.zonotopeApprox.mem_toSet_iff _).mp
    ((pz.zonotopeApprox.mem_toSetLp_iff yLp).mp hyLp)
  let β : Fin q → ℝ := fun j ↦ γ (Fin.castAdd h j)
  let xLp : PiLp 1 (fun _ : Fin n ↦ ℝ) := (WithLp.equiv 1 (Fin n → ℝ)).symm (pz.eval 0 β)
  refine ⟨xLp, (pz.mem_toSetLp_iff xLp).mpr
    (pz.eval_mem_toSet (fun _ ↦ ⟨by norm_num, by norm_num⟩) fun j ↦ hγ (Fin.castAdd h j)), ?_⟩
  rw [PiLp.dist_eq_of_L1]; simp only [Real.dist_eq]
  have hterm_le : ∀ (l : Fin n) (i : Fin h),
      |pz.monomial 0 i * pz.depGen l i -
        ((@ite ℝ (∀ k : Fin r, Even (pz.exp k i)) (Classical.propDecidable _)
          ((1 / 2 : ℝ) * pz.depGen l i) 0) +
        γ (Fin.natAdd q i) * pz.zonotopeApprox.gen l (Fin.natAdd q i))| ≤ |pz.depGen l i| := by
    intro l i; have hγl := (hγ (Fin.natAdd q i)).1; have hγu := (hγ (Fin.natAdd q i)).2
    by_cases heven : ∀ k : Fin r, Even (pz.exp k i)
    · simp only [pz.zonotopeApprox_gen, Fin.addCases_right, ite_eq_left heven]
      by_cases hzero : ∀ k : Fin r, pz.exp k i = 0
      · have hmon : pz.monomial 0 i = 1 :=
          (pz.monomial_def 0 i).symm ▸ Finset.prod_eq_one fun k _ ↦ by rw [hzero k, pow_zero]
        rw [hmon, show 1 * pz.depGen l i - (1 / 2 * pz.depGen l i + γ (Fin.natAdd q i) *
            (1 / 2 * pz.depGen l i)) = ((1 - γ (Fin.natAdd q i)) / 2) * pz.depGen l i by ring]
        exact abs_mul_le_self_of_abs_le_one (abs_le.mpr ⟨by linarith, by linarith⟩)
      · push Not at hzero
        rw [monomial_zero_of_exists pz hzero, show 0 * pz.depGen l i - (1 / 2 * pz.depGen l i +
            γ (Fin.natAdd q i) * (1 / 2 * pz.depGen l i)) =
            (-(1 + γ (Fin.natAdd q i)) / 2) * pz.depGen l i by ring]
        exact abs_mul_le_self_of_abs_le_one (abs_le.mpr ⟨by linarith, by linarith⟩)
    · simp only [pz.zonotopeApprox_gen, Fin.addCases_right, ite_eq_right heven]
      rw [monomial_zero_of_exists pz (by
          by_contra hall; push Not at hall; exact heven fun k ↦ ⟨0, (hall k).symm ▸ rfl⟩),
        show 0 * pz.depGen l i - (0 + γ (Fin.natAdd q i) * pz.depGen l i) =
          (-γ (Fin.natAdd q i)) * pz.depGen l i by ring]
      exact abs_mul_le_self_of_abs_le_one (by rw [abs_neg]; exact abs_le.mpr ⟨hγl, hγu⟩)
  have hcoord : ∀ l : Fin n, |xLp l - yLp l| ≤ ∑ i : Fin h, |pz.depGen l i| := fun l ↦ by
    rw [show xLp l = pz.eval 0 β l from rfl, show yLp l = pz.zonotopeApprox.eval γ l from
      (congrArg (fun f : Fin n → ℝ ↦ f l) hy_eq).symm, pz.eval_apply, Zonotope.eval_apply,
      pz.zonotopeApprox_center]
    simp only [Pi.add_apply, Finset.sum_apply, apply_ite (fun v : Fin n → ℝ ↦ v l),
      Pi.zero_apply, Pi.smul_apply, smul_eq_mul, depCol_apply]; rw [Fin.sum_univ_add]
    rw [show (∑ j : Fin q, γ (Fin.castAdd h j) * pz.zonotopeApprox.gen l (Fin.castAdd h j)) =
        ∑ j : Fin q, β j * pz.indepGen l j from Finset.sum_congr rfl fun j _ ↦ by simp [β]]
    generalize pz.center l = A; generalize (∑ j : Fin q, β j * pz.indepGen l j) = C
    rw [show ∀ x y z : ℝ, (A + x + C) - (A + y + (C + z)) = x - (y + z) from fun _ _ _ ↦ by ring,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hterm_le l i)
  exact (Finset.sum_le_sum fun l _ ↦ hcoord l).trans (by rw [Finset.sum_comm]; rfl)

/-- $\ell_1$ Hausdorff distance bound between a polynomial zonotope and its zonotope
overapproximation: $d_H(\mathcal{PZ}, \mathcal{Z}_{\mathrm{approx}}(\mathcal{PZ})) \le \|G_D\|_1$.
-/
theorem hausdorffDist_zonotopeApprox_le {n r h q : ℕ} (pz : PolynomialZonotope n r h q) :
    Metric.hausdorffDist pz.toSetLp pz.zonotopeApprox.toSetLp ≤ matrixOneNorm pz.depGen := by
  refine Metric.hausdorffDist_le_of_mem_dist (matrixOneNorm_nonneg pz.depGen)
    (fun x hx ↦ ⟨x, pz.toSetLp_subset_zonotopeApprox hx,
      by rw [dist_self]; exact matrixOneNorm_nonneg pz.depGen⟩) fun y hy ↦ ?_
  obtain ⟨x, hx, hxy⟩ := pz.exists_mem_toSetLp_dist_le hy; exact ⟨x, hx, by rwa [dist_comm]⟩

end PolynomialZonotope

/-! ### Single-Factor Power Example and Negative-Sign Counterexample -/

/-- One-dimensional sparse polynomial zonotope $\{\alpha_0^E \mid \alpha_0 \in [-1, 1]\}$. -/
def singlePowerPZ (E : ℕ) : PolynomialZonotope 1 1 1 0 where
  center := ![0]; depGen := Matrix.of fun _ _ ↦ 1
  indepGen := Matrix.of fun _ j ↦ Fin.elim0 j; exp := Matrix.of fun _ _ ↦ E

lemma singlePowerPZ_def (E : ℕ) : singlePowerPZ E = ⟨![0], Matrix.of fun _ _ ↦ 1,
    Matrix.of fun _ j ↦ Fin.elim0 j, Matrix.of fun _ _ ↦ E⟩ := rfl

@[simp, grind =] lemma singlePowerPZ_center (E : ℕ) : (singlePowerPZ E).center = ![0] := rfl
@[simp, grind =] lemma singlePowerPZ_depGen (E : ℕ) (l : Fin 1) (i : Fin 1) :
    (singlePowerPZ E).depGen l i = 1 := rfl
@[simp, grind =] lemma singlePowerPZ_indepGen (E : ℕ) (l : Fin 1) (j : Fin 0) :
    (singlePowerPZ E).indepGen l j = Fin.elim0 j := rfl
@[simp, grind =] lemma singlePowerPZ_exp (E : ℕ) (k : Fin 1) (i : Fin 1) :
    (singlePowerPZ E).exp k i = E := rfl

private lemma matrixOneNorm_singlePowerPZ_splitWithSign (E : ℕ) (hE : 1 ≤ E)
    {σ : ℝ} (hσ : |σ| = 1) :
    matrixOneNorm ((singlePowerPZ E).splitWithSign 0 σ).depGen = 1 - (1 / 2 : ℝ) ^ E := by
  rw [matrixOneNorm_apply]; let F : Fin 1 → ℕ → ℝ := fun _ ξ ↦
    if (∀ k : Fin 1, (if k = 0 then ξ else E) = 0) then 0 else (E.choose ξ : ℝ) / (2 : ℝ) ^ E
  rw [show (∑ idx : Fin ((singlePowerPZ E).splitTerms 0).length, ∑ l : Fin 1,
        |(((singlePowerPZ E).splitWithSign 0 σ).depGen l idx)|) =
      ∑ idx : Fin ((singlePowerPZ E).splitTerms 0).length,
        F ((singlePowerPZ E).splitTerms 0)[idx].1 ((singlePowerPZ E).splitTerms 0)[idx].2 from
      Finset.sum_congr rfl fun idx _ ↦ by
        rw [Fin.sum_univ_one]
        obtain ⟨k₀, hk₀⟩ := (singlePowerPZ E).exists_exp_ne_zero_of_splitWithSign 0 σ idx
        fin_cases k₀; rw [PolynomialZonotope.splitWithSign_exp] at hk₀; dsimp only [F]
        rw [ite_eq_right fun h ↦ hk₀ (h 0), PolynomialZonotope.splitWithSign_depGen]
        have hp1 : ((singlePowerPZ E).splitTerms 0)[idx].1 = 0 := Fin.eq_zero _
        simp only [hp1, singlePowerPZ_exp, singlePowerPZ_depGen, mul_one]
        rw [abs_div, abs_mul, abs_pow, hσ, one_pow, one_mul, Nat.abs_cast, abs_pow,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)],
    (singlePowerPZ E).sum_splitTerms_eq_of_zero 0 F (fun _ _ hz ↦ ite_eq_left hz),
    Fin.sum_univ_one]; dsimp only [F]; rw [singlePowerPZ_exp]
  have h0m : (0 : ℕ) ∈ Finset.range (E + 1) := Finset.mem_range.mpr (by omega)
  have hall : (∑ ξ ∈ Finset.range (E + 1), (E.choose ξ : ℝ) / (2 : ℝ) ^ E) = 1 := by
    rw [← Finset.sum_div, show (∑ ξ ∈ Finset.range (E + 1), (E.choose ξ : ℝ)) = (2 : ℝ) ^ E from
      by exact_mod_cast Nat.sum_range_choose E, div_self (by positivity)]
  rw [← Finset.add_sum_erase (Finset.range (E + 1)) _ h0m, ite_eq_left (fun k ↦ by
    fin_cases k; rfl), zero_add, Finset.sum_congr rfl fun ξ hξ ↦ ite_eq_right fun h ↦
    (Finset.mem_erase.mp hξ).1 (by simpa using h 0)]
  linarith [Finset.add_sum_erase (Finset.range (E + 1))
    (fun ξ ↦ (E.choose ξ : ℝ) / (2 : ℝ) ^ E) h0m,
    show (E.choose 0 : ℝ) / (2 : ℝ) ^ E = (1 / 2 : ℝ) ^ E by simp [one_div, inv_pow]]

/-- Dependent generator matrix $1$-norm after splitting `singlePowerPZ E` on the positive branch. -/
theorem matrixOneNorm_singlePowerPZ_splitLeft (E : ℕ) (hE : 1 ≤ E) :
    matrixOneNorm ((singlePowerPZ E).splitLeft 0).depGen = 1 - (1 / 2 : ℝ) ^ E :=
  matrixOneNorm_singlePowerPZ_splitWithSign E hE (by norm_num)

/-- Dependent generator matrix $1$-norm after splitting `singlePowerPZ E` on the negative branch. -/
theorem matrixOneNorm_singlePowerPZ_splitRight (E : ℕ) (hE : 1 ≤ E) :
    matrixOneNorm ((singlePowerPZ E).splitRight 0).depGen = 1 - (1 / 2 : ℝ) ^ E :=
  matrixOneNorm_singlePowerPZ_splitWithSign E hE (by norm_num)

/-- Corrected binomial expansion for the negative split branch
$\left(-\frac{1+\alpha}{2}\right)^E$. -/
theorem example3_minus_repaired (E : ℕ) (α : ℝ) : (-(1 + α) / 2) ^ E = (-1 : ℝ) ^ E / (2 : ℝ) ^ E +
      ((-1 : ℝ) ^ E / (2 : ℝ) ^ E) * ∑ j ∈ Finset.Icc 1 E, (E.choose j : ℝ) * α ^ j := by
  rw [show (-(1 + α) / 2 : ℝ) = ((-1 : ℝ) / 2) * (α + 1) by ring, mul_pow, div_pow, add_pow]
  rw [show (∑ m ∈ Finset.range (E + 1), α ^ m * (1 : ℝ) ^ (E - m) * (E.choose m : ℝ)) =
      1 + ∑ j ∈ Finset.Icc 1 E, (E.choose j : ℝ) * α ^ j from by
    rw [← Finset.add_sum_erase (Finset.range (E + 1)) _ (Finset.mem_range.mpr (Nat.succ_pos E))]
    simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one]; congr 1
    rw [show (Finset.range (E + 1)).erase 0 = Finset.Icc 1 E from
      Finset.ext fun m ↦ by simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Icc]; omega]
    exact Finset.sum_congr rfl fun j _ ↦ by ring]; ring

/-- Counterexample showing that the negative-branch formula in Example 3 fails for $E = 2$ and
$\alpha = 1$. -/
theorem example3_minus_sign_counterexample :
    let paperRHS : ℕ → ℝ → ℝ := fun E α ↦ -1 / (2 : ℝ) ^ E +
      (1 / (2 : ℝ) ^ E) * ∑ j ∈ Finset.Icc 1 E, (E.choose j : ℝ) * (-1 : ℝ) ^ j * α ^ j
    (-(1 + (1 : ℝ)) / 2) ^ 2 ≠ paperRHS 2 1 := by
  dsimp only; rw [show Finset.Icc 1 2 = {1, 2} by decide]; norm_num

/-- For $E = 2$, `(singlePowerPZ 2).splitRight 0` has center $1/4$ rather than $-1/4$. -/
theorem singlePowerPZ_two_splitRight_center : ((singlePowerPZ 2).splitRight 0).center = ![1 / 4] ∧
      ((singlePowerPZ 2).splitRight 0).center ≠ ![-1 / 4] := by
  have h0 : ((singlePowerPZ 2).splitRight 0).center 0 = 1 / 4 := by
    rw [PolynomialZonotope.splitRight_def, PolynomialZonotope.splitWithSign_center]
    simp only [Pi.add_apply, singlePowerPZ_center, Matrix.cons_val_zero, Finset.sum_apply,
      singlePowerPZ_exp, Fin.sum_univ_one, Finset.sum_range_succ, Nat.choose_zero_right,
      Nat.choose_one_right, Nat.choose_self]; norm_num
  refine ⟨by ext l; fin_cases l; exact h0,
    fun hne ↦ by have hbad := congrFun hne 0; rw [h0] at hbad; norm_num at hbad⟩

/-- For $E = 2$, `(singlePowerPZ 2).splitRight 0` has positive dependent generators $1/2$ and
$1/4$, with no entry equal to $-1/2$. -/
theorem singlePowerPZ_two_splitRight_depGen : ∃ i₀ i₁ : Fin ((singlePowerPZ 2).splitTerms 0).length,
      ((singlePowerPZ 2).splitRight 0).depGen 0 i₀ = 1 / 2 ∧
      ((singlePowerPZ 2).splitRight 0).depGen 0 i₁ = 1 / 4 ∧
      ∀ idx, ((singlePowerPZ 2).splitRight 0).depGen 0 idx ≠ -1 / 2 := by
  let i₀ : Fin ((singlePowerPZ 2).splitTerms 0).length := ⟨0, by decide⟩
  let i₁ : Fin ((singlePowerPZ 2).splitTerms 0).length := ⟨1, by decide⟩
  refine ⟨i₀, i₁,
    by rw [PolynomialZonotope.splitRight_def, PolynomialZonotope.splitWithSign_depGen,
      show ((singlePowerPZ 2).splitTerms 0)[i₀] = (0, 1) from rfl]; norm_num,
    by rw [PolynomialZonotope.splitRight_def, PolynomialZonotope.splitWithSign_depGen,
      show ((singlePowerPZ 2).splitTerms 0)[i₁] = (0, 2) from rfl]; norm_num, fun idx hbad ↦ ?_⟩
  have hpos : 0 ≤ ((singlePowerPZ 2).splitRight 0).depGen 0 idx := by
    rw [PolynomialZonotope.splitRight_def, PolynomialZonotope.splitWithSign_depGen]
    simp only [Fin.eq_zero ((singlePowerPZ 2).splitTerms 0)[idx].1,
      singlePowerPZ_exp, singlePowerPZ_depGen, mul_one]; positivity
  linarith

/-! ### Contraction Factor and General / Cyclical Splitting Trees -/

private lemma div_pow_lt {x a d : ℕ} (hx : x < 2 ^ (a + d)) : x / 2 ^ d < 2 ^ a :=
  Nat.div_lt_of_lt_mul (by rw [Nat.add_comm, pow_add] at hx; exact hx)

private lemma div_pow_sub_lt {x a b : ℕ} (hab : a ≤ b) (hx : x < 2 ^ b) :
    x / 2 ^ (b - a) < 2 ^ a := div_pow_lt (by rw [Nat.add_sub_cancel' hab]; exact hx)

namespace PolynomialZonotope

/-- Per-round contraction factor
$\rho = \max_{1 \le i \le h} \bigl(1 - (1/2)^{\sum_{k=1}^r E(k, i)}\bigr) \in [0, 1)$. -/
noncomputable def contractionFactor {n r h q : ℕ} (pz : PolynomialZonotope n r h q) : ℝ :=
  ((Finset.univ : Finset (Fin h)).sup fun i : Fin h ↦
    (1 : NNReal) - (1 / 2 : NNReal) ^ (∑ k : Fin r, pz.exp k i) : NNReal)

lemma contractionFactor_def {n r h q : ℕ} (pz : PolynomialZonotope n r h q) :
    pz.contractionFactor = ((Finset.univ : Finset (Fin h)).sup fun i : Fin h ↦
      (1 : NNReal) - (1 / 2 : NNReal) ^ (∑ k : Fin r, pz.exp k i) : NNReal) := rfl

/-- The contraction factor `pz.contractionFactor` is nonnegative. -/
theorem contractionFactor_nonneg {n r h q : ℕ} (pz : PolynomialZonotope n r h q) :
    0 ≤ pz.contractionFactor := NNReal.coe_nonneg _

/-- The contraction factor `pz.contractionFactor` is strictly less than $1$. -/
theorem contractionFactor_lt_one {n r h q : ℕ} (pz : PolynomialZonotope n r h q) :
    pz.contractionFactor < 1 := by
  rw [contractionFactor_def, ← NNReal.coe_one, NNReal.coe_lt_coe,
    Finset.sup_lt_iff (by norm_num : (0 : NNReal) < 1)]
  exact fun i _ ↦ tsub_lt_self zero_lt_one (by positivity)

private lemma le_contractionFactor {n r h q : ℕ} (pz : PolynomialZonotope n r h q) (i : Fin h) :
    1 - (1 / 2 : ℝ) ^ (∑ k : Fin r, pz.exp k i) ≤ pz.contractionFactor := by
  rw [show (1 - (1 / 2 : ℝ) ^ (∑ k : Fin r, pz.exp k i)) = (((1 : NNReal) -
      (1 / 2 : NNReal) ^ (∑ k : Fin r, pz.exp k i) : NNReal) : ℝ) by
    rw [NNReal.coe_sub (pow_le_one₀ (by norm_num) (by norm_num))]; simp]
  exact NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun i' : Fin h ↦
    (1 : NNReal) - (1 / 2 : NNReal) ^ (∑ k : Fin r, pz.exp k i')) (Finset.mem_univ i))

/-- Binary splitting tree along an arbitrary factor schedule `sched : ℕ → Fin r`. -/
noncomputable def schedSplit {n r h q : ℕ} (pz : PolynomialZonotope n r h q)
    (sched : ℕ → Fin r) : (s : ℕ) → Fin (2 ^ s) → Σ h' : ℕ, PolynomialZonotope n r h' q
  | 0, _ => ⟨h, pz⟩
  | s + 1, j =>
    let p := pz.schedSplit sched s
      ⟨j.1 / 2, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq j.2 (pow_succ' 2 s))⟩
    if j.1 % 2 = 0 then ⟨(p.2.splitTerms (sched s)).length, p.2.splitLeft (sched s)⟩
    else ⟨(p.2.splitTerms (sched s)).length, p.2.splitRight (sched s)⟩

/-- Cyclical splitting tree selecting factor `s % r` at depth `s`. -/
noncomputable def cycSplit {n r h q : ℕ} (pz : PolynomialZonotope n r h q) (hr : 0 < r) :
    (s : ℕ) → Fin (2 ^ s) → Σ h' : ℕ, PolynomialZonotope n r h' q :=
  pz.schedSplit (fun s ↦ ⟨s % r, Nat.mod_lt s hr⟩)

private lemma schedSplit_zero {n r h q : ℕ} (pz : PolynomialZonotope n r h q)
    (sched : ℕ → Fin r) (j : Fin (2 ^ 0)) : pz.schedSplit sched 0 j = ⟨h, pz⟩ := rfl

private lemma schedSplit_succ_left {n r h q : ℕ} (pz : PolynomialZonotope n r h q)
    (sched : ℕ → Fin r) (s : ℕ) (j : Fin (2 ^ (s + 1))) (i : Fin (2 ^ s))
    (hdiv : j.1 / 2 = i.1) (hj : j.1 % 2 = 0) : pz.schedSplit sched (s + 1) j =
      ⟨((pz.schedSplit sched s i).2.splitTerms (sched s)).length,
        (pz.schedSplit sched s i).2.splitLeft (sched s)⟩ := by
  rw [← (Fin.ext hdiv : (⟨j.1 / 2, div_pow_lt j.2⟩ : Fin (2 ^ s)) = i)]; exact ite_eq_left hj

private lemma schedSplit_succ_right {n r h q : ℕ} (pz : PolynomialZonotope n r h q)
    (sched : ℕ → Fin r) (s : ℕ) (j : Fin (2 ^ (s + 1))) (i : Fin (2 ^ s))
    (hdiv : j.1 / 2 = i.1) (hj : j.1 % 2 ≠ 0) : pz.schedSplit sched (s + 1) j =
      ⟨((pz.schedSplit sched s i).2.splitTerms (sched s)).length,
        (pz.schedSplit sched s i).2.splitRight (sched s)⟩ := by
  rw [← (Fin.ext hdiv : (⟨j.1 / 2, div_pow_lt j.2⟩ : Fin (2 ^ s)) = i)]; exact ite_eq_right hj

private lemma cycSplit_def {n r h q : ℕ} (pz : PolynomialZonotope n r h q) (hr : 0 < r) :
    pz.cycSplit hr = pz.schedSplit (fun s ↦ ⟨s % r, Nat.mod_lt s hr⟩) := rfl

/-- Exact union decomposition after `s` splits along any schedule `sched`. -/
theorem toSet_eq_iUnion_schedSplit {n r h q : ℕ} (pz : PolynomialZonotope n r h q)
    (sched : ℕ → Fin r) (s : ℕ) :
    pz.toSet = ⋃ j : Fin (2 ^ s), (pz.schedSplit sched s j).2.toSet := by
  induction s with
  | zero => ext x; simp only [Set.mem_iUnion]; exact ⟨fun hx ↦ ⟨0, hx⟩, fun ⟨_, hx⟩ ↦ hx⟩
  | succ s ih =>
    rw [ih]; ext x; simp only [Set.mem_iUnion]; constructor
    · rintro ⟨i, hx⟩; rw [toSet_eq_splitLeft_union_splitRight _ (sched s)] at hx
      rcases hx with hxL | hxR
      · refine ⟨⟨2 * i.1, by rw [pow_succ']; omega⟩, ?_⟩
        rwa [schedSplit_succ_left pz sched s _ i (Nat.mul_div_right i.1 (by norm_num))
          (by dsimp; omega)]
      · refine ⟨⟨2 * i.1 + 1, by rw [pow_succ']; omega⟩, ?_⟩
        rwa [schedSplit_succ_right pz sched s _ i
          (by dsimp; rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by norm_num)]; simp)
          (by dsimp; omega)]
    · rintro ⟨j, hx⟩; by_cases hmod : j.1 % 2 = 0
      · refine ⟨⟨j.1 / 2, div_pow_lt j.2⟩, ?_⟩
        rw [toSet_eq_splitLeft_union_splitRight _ (sched s)]
        exact Or.inl (by
          rwa [schedSplit_succ_left pz sched s j ⟨j.1 / 2, div_pow_lt j.2⟩ rfl hmod] at hx)
      · refine ⟨⟨j.1 / 2, div_pow_lt j.2⟩, ?_⟩
        rw [toSet_eq_splitLeft_union_splitRight _ (sched s)]
        exact Or.inr (by
          rwa [schedSplit_succ_right pz sched s j ⟨j.1 / 2, div_pow_lt j.2⟩ rfl hmod] at hx)

/-- Enclosure of `pz.toSetLp` in the union of the `2 ^ s` zonotope overapproximations after `s`
splits along any schedule `sched`. -/
theorem toSetLp_subset_iUnion_schedSplit_zonotopeApprox {n r h q : ℕ}
    (pz : PolynomialZonotope n r h q) (sched : ℕ → Fin r) (s : ℕ) :
    pz.toSetLp ⊆ ⋃ j : Fin (2 ^ s), (pz.schedSplit sched s j).2.zonotopeApprox.toSetLp := by
  simp only [toSetLp_def, pz.toSet_eq_iUnion_schedSplit sched s, Set.image_iUnion]
  exact Set.iUnion_mono fun j ↦ (pz.schedSplit sched s j).2.toSetLp_subset_zonotopeApprox

end PolynomialZonotope

/-! ### 1-D Binomial-Split Markov Kernel and Per-Round Contraction -/

/-- One-dimensional binomial-split Markov kernel starting at initial exponent `d : ℕ`. -/
noncomputable def coordWeight (d : ℕ) : ℕ → ℕ → ℝ
  | 0, e => if e = d then 1 else 0
  | m + 1, e => ∑ x ∈ Finset.range (d + 1),
      coordWeight d m x * (if e ≤ x then (x.choose e : ℝ) / (2 : ℝ) ^ x else 0)

private lemma coordWeight_zero (d e : ℕ) : coordWeight d 0 e = if e = d then 1 else 0 := rfl
private lemma coordWeight_succ (d m e : ℕ) : coordWeight d (m + 1) e = ∑ x ∈ Finset.range (d + 1),
      coordWeight d m x * (if e ≤ x then (x.choose e : ℝ) / (2 : ℝ) ^ x else 0) := rfl

private lemma coordWeight_nonneg (d m e : ℕ) : 0 ≤ coordWeight d m e := by
  induction m generalizing e with
  | zero => rw [coordWeight_zero]; split_ifs <;> norm_num
  | succ m ih => exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (ih x) (by split_ifs <;> positivity)

private lemma coordWeight_eq_zero_of_gt (d m e : ℕ) (he : d < e) : coordWeight d m e = 0 := by
  induction m generalizing e with
  | zero => rw [coordWeight_zero, ite_eq_right (by omega)]
  | succ m _ =>
    exact Finset.sum_eq_zero fun x hx ↦ by
      rw [ite_eq_right (by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx); omega), mul_zero]

private lemma sum_coordWeight (d m : ℕ) : ∑ e ∈ Finset.range (d + 1), coordWeight d m e = 1 := by
  induction m with
  | zero => simp [coordWeight_zero]
  | succ m ih =>
    simp_rw [coordWeight_succ]; rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun x hx ↦ ?_).trans ih
    rw [← Finset.mul_sum, ← Finset.sum_filter, show (Finset.range (d + 1)).filter (· ≤ x) =
        Finset.range (x + 1) from Finset.ext fun e ↦ by
          have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx); simp; omega, ← Finset.sum_div,
      show (∑ e ∈ Finset.range (x + 1), (x.choose e : ℝ)) = (2 : ℝ) ^ x from by
        exact_mod_cast Nat.sum_range_choose x, div_self (by positivity), mul_one]

private lemma pow_half_le_coordWeight_zero (d m : ℕ) (hm : 1 ≤ m) :
    (1 / 2 : ℝ) ^ d ≤ coordWeight d m 0 := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0); rw [coordWeight_succ]
  rw [show (1 / 2 : ℝ) ^ d = ∑ x ∈ Finset.range (d + 1), coordWeight d m' x * (1 / 2 : ℝ) ^ d
    from by rw [← Finset.sum_mul, sum_coordWeight, one_mul]]
  refine Finset.sum_le_sum fun x hx ↦ ?_
  have hxd : x ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
  rw [show (if 0 ≤ x then (x.choose 0 : ℝ) / (2 : ℝ) ^ x else 0) = (1 / 2 : ℝ) ^ x by
    simp [one_div, inv_pow]]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hxd) (coordWeight_nonneg d m' x)

private lemma sum_piFinset_prod : ∀ (r : ℕ) (t : Fin r → Finset ℕ) (g : Fin r → ℕ → ℝ),
      (∑ f ∈ Fintype.piFinset t, ∏ k : Fin r, g k (f k)) = ∏ k : Fin r, ∑ x ∈ t k, g k x
  | 0, t, g => by
    rw [show Fintype.piFinset t = {Fin.elim0} from Finset.ext fun f ↦ by
      simp only [Fintype.mem_piFinset, Finset.mem_singleton]
      exact ⟨fun _ ↦ Subsingleton.elim f Fin.elim0, fun h ↦ by subst h; exact fun k ↦ Fin.elim0 k⟩,
      Finset.sum_singleton, Fin.prod_univ_zero, Fin.prod_univ_zero]
  | r + 1, t, g => by
    let e : ℕ × (Fin r → ℕ) ≃ (Fin (r + 1) → ℕ) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2, invFun := fun f ↦ (f 0, fun k ↦ f k.succ),
        left_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (funext fun _ ↦ rfl),
        right_inv := fun _ ↦ funext fun k ↦ Fin.cases rfl (fun _ ↦ rfl) k }
    rw [← show ((t 0) ×ˢ Fintype.piFinset (fun k : Fin r ↦ t k.succ)).map e.toEmbedding =
        Fintype.piFinset t from Finset.ext fun f ↦ by
          simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_product,
            Fintype.mem_piFinset]
          exact ⟨fun ⟨⟨x, f'⟩, ⟨hx, hf'⟩, h⟩ ↦ h ▸ Fin.forall_fin_succ.mpr ⟨hx, hf'⟩,
            fun hf ↦ ⟨(f 0, fun k ↦ f k.succ), ⟨hf 0, fun k ↦ hf k.succ⟩,
              funext fun k ↦ Fin.cases rfl (fun _ ↦ rfl) k⟩⟩, Finset.sum_map]
    dsimp only [Equiv.coe_toEmbedding]
    simp_rw [show ∀ p : ℕ × (Fin r → ℕ), (∏ k : Fin (r + 1), g k (e p k)) =
      g 0 p.1 * ∏ k : Fin r, g k.succ (p.2 k) from fun ⟨_, _⟩ ↦ Fin.prod_univ_succ _]
    rw [Finset.sum_product]; simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul,
      sum_piFinset_prod r (fun k ↦ t k.succ) (fun k ↦ g k.succ), Fin.prod_univ_succ]

namespace PolynomialZonotope

private def castFin {a b : ℕ} (h : a = b) (i : Fin a) : Fin b := ⟨i.1, h ▸ i.2⟩

private lemma sigma_pz_exp_eq {n r q : ℕ} :
    ∀ {P Q : Σ h' : ℕ, PolynomialZonotope n r h' q} (hPQ : P = Q) (idx : Fin P.1) (k : Fin r),
      P.2.exp k idx = Q.2.exp k (castFin (congrArg Sigma.fst hPQ) idx)
  | _, _, rfl, _, _ => rfl

private lemma schedSplit_congr_step {n r h q : ℕ} (pz : PolynomialZonotope n r h q)
    (sched : ℕ → Fin r) {s₁ s₂ : ℕ} (hs : s₁ = s₂) (j₁ : Fin (2 ^ s₁)) :
    pz.schedSplit sched s₁ j₁ =
      pz.schedSplit sched s₂ (castFin (congrArg (2 ^ ·) hs) j₁) := by subst hs; rfl

private lemma div_two_mod_two_pow (x d : ℕ) : (x / 2) % 2 ^ d = (x % 2 ^ (d + 1)) / 2 := by
  have hx : x = 2 * (2 ^ d * (x / 2 ^ (d + 1))) + x % 2 ^ (d + 1) := by
    have h1 := (Nat.div_add_mod x (2 ^ (d + 1))).symm; nth_rw 1 [pow_succ'] at h1; linarith
  have hr : (x % 2 ^ (d + 1)) / 2 < 2 ^ d := div_pow_lt (Nat.mod_lt x (by positivity))
  have hdiv : x / 2 = 2 ^ d * (x / 2 ^ (d + 1)) + (x % 2 ^ (d + 1)) / 2 := by
    conv_lhs => rw [hx]; exact Nat.mul_add_div (by positivity) _ _
  rw [hdiv, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hr]

private lemma schedSplit_add {n r h q : ℕ} (pz : PolynomialZonotope n r h q)
    (sched : ℕ → Fin r) (a d : ℕ) (j : Fin (2 ^ (a + d))) :
    pz.schedSplit sched (a + d) j =
      (pz.schedSplit sched a ⟨j.1 / 2 ^ d, div_pow_lt j.2⟩).2.schedSplit
        (fun t ↦ sched (a + t)) d ⟨j.1 % 2 ^ d, Nat.mod_lt j.1 (by positivity)⟩ := by
  induction d with
  | zero =>
    rw [show (⟨j.1 / 2 ^ 0, div_pow_lt j.2⟩ : Fin (2 ^ a)) = j from Fin.ext (Nat.div_one j.1)]; rfl
  | succ d ih =>
    let jP : Fin (2 ^ (a + d)) :=
      ⟨j.1 / 2, div_pow_lt (a := a + d) (d := 1) (by rw [Nat.add_assoc]; exact j.2)⟩
    have hq : (⟨jP.1 / 2 ^ d, div_pow_lt jP.2⟩ : Fin (2 ^ a)) =
        ⟨j.1 / 2 ^ (d + 1), div_pow_lt j.2⟩ :=
      Fin.ext (by dsimp [jP]; rw [Nat.div_div_eq_div_mul, ← pow_succ'])
    let rem : Fin (2 ^ (d + 1)) := ⟨j.1 % 2 ^ (d + 1), Nat.mod_lt j.1 (by positivity)⟩
    let remP : Fin (2 ^ d) := ⟨rem.1 / 2, div_pow_lt rem.2⟩
    have hr : (⟨jP.1 % 2 ^ d, Nat.mod_lt jP.1 (by positivity)⟩ : Fin (2 ^ d)) = remP :=
      Fin.ext (div_two_mod_two_pow j.1 d)
    have hmod : rem.1 % 2 = j.1 % 2 := Nat.mod_mod_of_dvd j.1 ⟨2 ^ d, by rw [pow_succ']⟩
    rw [schedSplit_congr_step pz sched (Nat.add_assoc a d 1).symm j]
    by_cases hj2 : j.1 % 2 = 0
    · rw [schedSplit_succ_left pz sched (a + d) _ jP (by rfl) (by simpa [castFin] using hj2),
        ih jP, hq, hr, schedSplit_succ_left _ _ d rem remP rfl (by rw [hmod]; exact hj2)]
    · rw [schedSplit_succ_right pz sched (a + d) _ jP (by rfl) (by simpa [castFin] using hj2),
        ih jP, hq, hr, schedSplit_succ_right _ _ d rem remP rfl (by rw [hmod]; exact hj2)]

private noncomputable def colOneNorm {n r h q : ℕ} (pz : PolynomialZonotope n r h q)
    (i : Fin h) : ℝ := ∑ l : Fin n, |pz.depGen l i|

private lemma colOneNorm_nonneg {n r h q : ℕ} (pz : PolynomialZonotope n r h q) (i : Fin h) :
    0 ≤ colOneNorm pz i := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

private lemma matrixOneNorm_eq_sum_colOneNorm {n r h q : ℕ} (pz : PolynomialZonotope n r h q) :
    matrixOneNorm pz.depGen = ∑ i : Fin h, colOneNorm pz i := rfl

private lemma colOneNorm_splitWithSign {n r h q : ℕ} (pz : PolynomialZonotope n r h q)
    (s : Fin r) {σ : ℝ} (hσ : |σ| = 1) (idx : Fin (pz.splitTerms s).length) :
    colOneNorm (pz.splitWithSign s σ) idx =
      (((pz.exp s (pz.splitTerms s)[idx].1).choose (pz.splitTerms s)[idx].2 : ℝ) /
        (2 : ℝ) ^ (pz.exp s (pz.splitTerms s)[idx].1)) *
        colOneNorm pz (pz.splitTerms s)[idx].1 := by
  simp only [colOneNorm, splitWithSign_depGen, Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦
    by rw [abs_mul, abs_div, abs_mul, abs_pow, hσ, one_pow, one_mul, Nat.abs_cast, abs_pow,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]

private lemma matrixOneNorm_splitWithSign_le {n r h q : ℕ} (pz : PolynomialZonotope n r h q)
    (s : Fin r) {σ : ℝ} (hσ : |σ| = 1) :
    matrixOneNorm (pz.splitWithSign s σ).depGen ≤ matrixOneNorm pz.depGen := by
  rw [matrixOneNorm_eq_sum_colOneNorm, matrixOneNorm_eq_sum_colOneNorm]
  let F : Fin h → ℕ → ℝ := fun i ξ ↦ if (∀ k : Fin r, (if k = s then ξ else pz.exp k i) = 0) then 0
    else (((pz.exp s i).choose ξ : ℝ) / (2 : ℝ) ^ (pz.exp s i)) * colOneNorm pz i
  have hterm : (∑ idx : Fin (pz.splitTerms s).length, colOneNorm (pz.splitWithSign s σ) idx) =
      ∑ idx : Fin (pz.splitTerms s).length, F (pz.splitTerms s)[idx].1 (pz.splitTerms s)[idx].2 :=
    Finset.sum_congr rfl fun idx _ ↦ by
      obtain ⟨k₀, hk₀⟩ := pz.exists_exp_ne_zero_of_splitWithSign s σ idx
      rw [splitWithSign_exp] at hk₀; dsimp only [F]
      rw [ite_eq_right fun h ↦ hk₀ (h k₀), colOneNorm_splitWithSign pz s hσ idx]
  rw [hterm, pz.sum_splitTerms_eq_of_zero s F (fun _ _ hz ↦ ite_eq_left hz)]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  calc ∑ ξ ∈ Finset.range (pz.exp s i + 1), F i ξ
      ≤ ∑ ξ ∈ Finset.range (pz.exp s i + 1),
          (((pz.exp s i).choose ξ : ℝ) / (2 : ℝ) ^ (pz.exp s i)) * colOneNorm pz i :=
        Finset.sum_le_sum fun ξ _ ↦ by
          dsimp only [F]; split_ifs <;>
            [exact mul_nonneg (by positivity) (colOneNorm_nonneg pz i); exact le_rfl]
    _ = colOneNorm pz i := by
        rw [← Finset.sum_mul, ← Finset.sum_div, show (∑ ξ ∈ Finset.range (pz.exp s i + 1),
          ((pz.exp s i).choose ξ : ℝ)) = (2 : ℝ) ^ (pz.exp s i) from by
            exact_mod_cast Nat.sum_range_choose (pz.exp s i), div_self (by positivity), one_mul]

private lemma matrixOneNorm_schedSplit_le_zero {n r h q : ℕ} (pz : PolynomialZonotope n r h q)
    (sched : ℕ → Fin r) (d : ℕ) (j : Fin (2 ^ d)) :
    matrixOneNorm (pz.schedSplit sched d j).2.depGen ≤ matrixOneNorm pz.depGen := by
  induction d with
  | zero => rw [schedSplit_zero]
  | succ d ih =>
    let pIdx : Fin (2 ^ d) := ⟨j.1 / 2, div_pow_lt j.2⟩; refine le_trans ?_ (ih pIdx)
    by_cases hj : j.1 % 2 = 0
    · rw [schedSplit_succ_left pz sched d j pIdx rfl hj, splitLeft_def]
      exact matrixOneNorm_splitWithSign_le _ (sched d) (by norm_num)
    · rw [schedSplit_succ_right pz sched d j pIdx rfl hj, splitRight_def]
      exact matrixOneNorm_splitWithSign_le _ (sched d) (by norm_num)

/-- Monotonicity of the dependent generator matrix $1$-norm along any branch of `schedSplit`. -/
theorem matrixOneNorm_schedSplit_le_of_le {n r h q : ℕ} (pz : PolynomialZonotope n r h q)
    (sched : ℕ → Fin r) (a b : ℕ) (hab : a ≤ b) (j : Fin (2 ^ b)) :
    matrixOneNorm (pz.schedSplit sched b j).2.depGen ≤
      matrixOneNorm (pz.schedSplit sched a ⟨j.1 / 2 ^ (b - a),
        Nat.div_lt_of_lt_mul (by rw [← pow_add, Nat.sub_add_cancel hab]; exact j.2)⟩).2.depGen := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [congrArg (fun X : Σ h' : ℕ, PolynomialZonotope n r h' q ↦ matrixOneNorm X.2.depGen)
    (pz.schedSplit_add sched a d j), show (⟨j.1 / 2 ^ (a + d - a), Nat.div_lt_of_lt_mul
      (by rw [← pow_add, Nat.sub_add_cancel hab]; exact j.2)⟩ : Fin (2 ^ a)) =
      ⟨j.1 / 2 ^ d, div_pow_lt j.2⟩ from Fin.ext (by simp [show a + d - a = d by omega])]
  exact matrixOneNorm_schedSplit_le_zero _ (fun t ↦ sched (a + t)) d _

private lemma contractionFactor_splitWithSign_le {n r h q : ℕ}
    (pz : PolynomialZonotope n r h q) (s : Fin r) (σ : ℝ) :
    (pz.splitWithSign s σ).contractionFactor ≤ pz.contractionFactor := by
  rw [contractionFactor_def, contractionFactor_def, NNReal.coe_le_coe]
  refine Finset.sup_le fun idx _ ↦ ?_; obtain ⟨i, hi⟩ := pz.exists_col_le_of_splitWithSign s σ idx
  exact (tsub_le_tsub_left (pow_le_pow_of_le_one (by norm_num) (by norm_num)
    (Finset.sum_le_sum fun k _ ↦ hi k)) 1).trans (Finset.le_sup (f := fun i' : Fin h ↦
    (1 : NNReal) - (1 / 2 : NNReal) ^ (∑ k : Fin r, pz.exp k i')) (Finset.mem_univ i))

private lemma contractionFactor_schedSplit_le {n r h q : ℕ} (pz : PolynomialZonotope n r h q)
    (sched : ℕ → Fin r) (a : ℕ) (j : Fin (2 ^ a)) :
    (pz.schedSplit sched a j).2.contractionFactor ≤ pz.contractionFactor := by
  induction a with
  | zero => rw [schedSplit_zero]
  | succ a ih =>
    let pIdx : Fin (2 ^ a) := ⟨j.1 / 2, div_pow_lt j.2⟩; refine le_trans ?_ (ih pIdx)
    by_cases hj : j.1 % 2 = 0
    · rw [schedSplit_succ_left pz sched a j pIdx rfl hj]
      exact contractionFactor_splitWithSign_le _ (sched a) 1
    · rw [schedSplit_succ_right pz sched a j pIdx rfl hj]
      exact contractionFactor_splitWithSign_le _ (sched a) (-1)

private lemma exists_col_le_step {n r h q : ℕ} (pz : PolynomialZonotope n r h q)
    {P : Σ h' : ℕ, PolynomialZonotope n r h' q} (s : Fin r) (σ : ℝ) (idx : Fin P.1)
    (hP : P = ⟨(pz.splitTerms s).length, pz.splitWithSign s σ⟩) :
    ∃ i₁ : Fin h, ∀ k : Fin r, P.2.exp k idx ≤ pz.exp k i₁ := by
  obtain ⟨i₁, hi₁⟩ := exists_col_le_of_splitWithSign pz s σ (castFin (congrArg Sigma.fst hP) idx)
  exact ⟨i₁, fun k ↦ (sigma_pz_exp_eq hP idx k).le.trans (hi₁ k)⟩

private lemma exists_col_le_of_schedSplit {n r h q : ℕ} (pz : PolynomialZonotope n r h q)
    (sched : ℕ → Fin r) (d : ℕ) (j : Fin (2 ^ d)) (idx : Fin (pz.schedSplit sched d j).1) :
    ∃ i₀ : Fin h, ∀ k : Fin r, (pz.schedSplit sched d j).2.exp k idx ≤ pz.exp k i₀ := by
  induction d with
  | zero => have hj0 : j = 0 := Fin.eq_zero j; subst hj0; exact ⟨idx, fun _ ↦ le_rfl⟩
  | succ d ih =>
    let pIdx : Fin (2 ^ d) := ⟨j.1 / 2, div_pow_lt j.2⟩
    have hstep : ∃ i₁ : Fin (pz.schedSplit sched d pIdx).1, ∀ k : Fin r,
        (pz.schedSplit sched (d + 1) j).2.exp k idx ≤ (pz.schedSplit sched d pIdx).2.exp k i₁ := by
      by_cases hj : j.1 % 2 = 0
      · exact exists_col_le_step _ (sched d) 1 idx (schedSplit_succ_left pz sched d j pIdx rfl hj)
      · exact exists_col_le_step _ (sched d) (-1) idx
          (schedSplit_succ_right pz sched d j pIdx rfl hj)
    obtain ⟨i₁, hi₁⟩ := hstep; obtain ⟨i₀, hi₀⟩ := ih pIdx i₁
    exact ⟨i₀, fun k ↦ (hi₁ k).trans (hi₀ k)⟩

private def countHits {r : ℕ} (sched : ℕ → Fin r) : ℕ → Fin r → ℕ
  | 0, _ => 0
  | d + 1, k => if sched d = k then countHits sched d k + 1 else countHits sched d k

private lemma one_le_countHits_of_exists_lt {r : ℕ} (sched : ℕ → Fin r) (d : ℕ) (k : Fin r)
    (ht : ∃ t < d, sched t = k) : 1 ≤ countHits sched d k := by
  induction d with
  | zero => obtain ⟨t, ht0, _⟩ := ht; omega
  | succ d ih =>
    obtain ⟨t, htd, hstk⟩ := ht; dsimp only [countHits]; split_ifs with hd
    · omega
    · exact ih ⟨t, (Nat.lt_succ_iff_lt_or_eq.mp htd).resolve_right (fun h ↦ hd (h ▸ hstk)), hstk⟩

private noncomputable def branchWeight {n r h q : ℕ} (pz : PolynomialZonotope n r h q)
    (sched : ℕ → Fin r) (d : ℕ) (i₀ : Fin h) (e : Fin r → ℕ) : ℝ :=
  ∏ k : Fin r, coordWeight (pz.exp k i₀) (countHits sched d k) (e k)

private lemma branchWeight_eq_zero_of_not_mem_pi {n r h q : ℕ} (pz : PolynomialZonotope n r h q)
    (sched : ℕ → Fin r) (d : ℕ) (i₀ : Fin h) {e : Fin r → ℕ}
    (he : e ∉ Fintype.piFinset fun k : Fin r ↦ Finset.range (pz.exp k i₀ + 1)) :
    branchWeight pz sched d i₀ e = 0 := by
  rw [Fintype.mem_piFinset] at he; push Not at he; obtain ⟨k, hk⟩ := he
  rw [Finset.mem_range, not_lt] at hk; exact Finset.prod_eq_zero (Finset.mem_univ k)
    (coordWeight_eq_zero_of_gt (pz.exp k i₀) (countHits sched d k) (e k) hk)

private lemma finset_prod_le_prod {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private lemma sum_branchWeight_erase_zero_le {n r h q : ℕ} (pz : PolynomialZonotope n r h q)
    (sched : ℕ → Fin r) (d : ℕ) (hm : ∀ k : Fin r, 1 ≤ countHits sched d k) (i₀ : Fin h) :
    (∑ e ∈ (Fintype.piFinset fun k : Fin r ↦ Finset.range (pz.exp k i₀ + 1)).erase 0,
      branchWeight pz sched d i₀ e) ≤ pz.contractionFactor := by
  let B : Finset (Fin r → ℕ) := Fintype.piFinset fun k : Fin r ↦ Finset.range (pz.exp k i₀ + 1)
  have hsum_all : (∑ e ∈ B, branchWeight pz sched d i₀ e) = 1 := by
    simp only [B, branchWeight]; rw [sum_piFinset_prod]
    exact Finset.prod_eq_one fun k _ ↦ sum_coordWeight (pz.exp k i₀) (countHits sched d k)
  have h0_mem : (0 : Fin r → ℕ) ∈ B :=
    Fintype.mem_piFinset.mpr fun k ↦ Finset.mem_range.mpr (Nat.succ_pos (pz.exp k i₀))
  rw [show (∑ e ∈ B.erase 0, branchWeight pz sched d i₀ e) =
      1 - branchWeight pz sched d i₀ 0 from
    by linarith [Finset.add_sum_erase B (branchWeight pz sched d i₀) h0_mem]]
  have h0_ge : (1 / 2 : ℝ) ^ (∑ k : Fin r, pz.exp k i₀) ≤ branchWeight pz sched d i₀ 0 := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact finset_prod_le_prod Finset.univ _ _ (fun _ _ ↦ by positivity) fun k _ ↦
      pow_half_le_coordWeight_zero (pz.exp k i₀) (countHits sched d k) (hm k)
  linarith [pz.le_contractionFactor i₀]

private noncomputable def activeSum {n r h q : ℕ} (pz : PolynomialZonotope n r h q)
    (e : Fin r → ℕ) : ℝ := ∑ i : Fin h, if (fun k ↦ pz.exp k i) = e then colOneNorm pz i else 0

private noncomputable def stepTrans {r : ℕ} (s : Fin r) (e' e : Fin r → ℕ) : ℝ :=
  (if e s ≤ e' s then ((e' s).choose (e s) : ℝ) / (2 : ℝ) ^ (e' s) else 0) *
    (if ∀ k : Fin r, k ≠ s → e' k = e k then 1 else 0)

private lemma stepTrans_zero_eq_zero {r : ℕ} (s : Fin r) {e : Fin r → ℕ} (he : e ≠ 0) :
    stepTrans s 0 e = 0 := by
  by_cases h0 : e s ≤ 0 ∧ ∀ k : Fin r, k ≠ s → (0 : ℕ) = e k
  · exfalso; apply he; ext k; by_cases hk : k = s
    · subst hk; exact Nat.le_zero.mp h0.1
    · exact (h0.2 k hk).symm
  · dsimp only [stepTrans, Pi.zero_apply]; rcases not_and_or.mp h0 with h | h <;> simp [h]

private lemma stepTrans_eq_prod {r : ℕ} (s : Fin r) (e' e : Fin r → ℕ) :
    stepTrans s e' e = ∏ k : Fin r, if k = s then
      (if e s ≤ e' s then ((e' s).choose (e s) : ℝ) / (2 : ℝ) ^ (e' s) else 0)
    else (if e k = e' k then 1 else 0) := by
  dsimp only [stepTrans]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s), ite_eq_left rfl]; congr 1
  by_cases h : ∀ k : Fin r, k ≠ s → e' k = e k
  · rw [ite_eq_left h]; exact (Finset.prod_eq_one fun k hk ↦ by rw [ite_eq_right
      (Finset.ne_of_mem_erase hk), ite_eq_left (h k (Finset.ne_of_mem_erase hk)).symm]).symm
  · obtain ⟨k, hk⟩ := not_forall.mp h; obtain ⟨hks, hne⟩ := not_imp.mp hk; rw [ite_eq_right h]
    exact (Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hks, Finset.mem_univ k⟩)
      (by rw [ite_eq_right hks, ite_eq_right (Ne.symm hne)])).symm

private lemma activeSum_splitWithSign {n r h q : ℕ} (pz : PolynomialZonotope n r h q)
    (s : Fin r) {σ : ℝ} (hσ : |σ| = 1) {e : Fin r → ℕ} (he : e ≠ 0)
    (S : Finset (Fin r → ℕ)) (hS : ∀ i : Fin h, (fun k ↦ pz.exp k i) ∈ S) :
    activeSum (pz.splitWithSign s σ) e = ∑ e' ∈ S, activeSum pz e' * stepTrans s e' e := by
  let F : Fin h → ℕ → ℝ := fun i ξ ↦ if (fun k ↦ if k = s then ξ else pz.exp k i) = e then
    (((pz.exp s i).choose ξ : ℝ) / (2 : ℝ) ^ (pz.exp s i)) * colOneNorm pz i else 0
  rw [show activeSum (pz.splitWithSign s σ) e = ∑ idx : Fin (pz.splitTerms s).length,
      F (pz.splitTerms s)[idx].1 (pz.splitTerms s)[idx].2 from Finset.sum_congr rfl fun idx _ ↦ by
        dsimp only [F]; rw [show (fun k ↦ (pz.splitWithSign s σ).exp k idx) = fun k ↦
          if k = s then (pz.splitTerms s)[idx].2 else pz.exp k (pz.splitTerms s)[idx].1 from rfl]
        split_ifs <;> [exact colOneNorm_splitWithSign pz s hσ idx; rfl],
    pz.sum_splitTerms_eq_of_zero s F fun i ξ hz ↦ ite_eq_right fun h ↦
      he ((funext hz : (fun k ↦ if k = s then ξ else pz.exp k i) = 0) ▸ h).symm]
  have hinner : ∀ i : Fin h, (∑ ξ ∈ Finset.range (pz.exp s i + 1), F i ξ) =
      colOneNorm pz i * stepTrans s (fun k ↦ pz.exp k i) e := fun i ↦ by
    dsimp only [F, stepTrans]; by_cases hrest : ∀ k : Fin r, k ≠ s → pz.exp k i = e k
    · simp_rw [show ∀ ξ : ℕ, (fun k ↦ if k = s then ξ else pz.exp k i) = e ↔ ξ = e s from
        fun ξ ↦ ⟨fun h ↦ by simpa using congrFun h s,
          fun h ↦ funext fun k ↦ by by_cases hk : k = s <;> simp [hk, h, hrest]⟩]
      rw [Finset.sum_ite_eq' (Finset.range (pz.exp s i + 1)) (e s), ite_eq_left hrest, mul_one]
      by_cases hle : e s ≤ pz.exp s i
      · rw [ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)), ite_eq_left hle, mul_comm]
      · rw [ite_eq_right (by rw [Finset.mem_range]; omega), ite_eq_right hle, mul_zero]
    · rw [Finset.sum_eq_zero (fun ξ _ ↦ ite_eq_right fun h ↦ hrest fun k hk ↦ by
        simpa [hk] using congrFun h k), ite_eq_right hrest, mul_zero, mul_zero]
  rw [Finset.sum_congr rfl fun i _ ↦ hinner i]; symm; simp only [activeSum]
  simp_rw [Finset.sum_mul]; rw [Finset.sum_comm (s := S) (t := Finset.univ)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [show ∀ e' : Fin r → ℕ, (if (fun k ↦ pz.exp k i) = e' then colOneNorm pz i else 0) *
      stepTrans s e' e = if e' = (fun k ↦ pz.exp k i) then colOneNorm pz i * stepTrans s e' e
      else 0 from fun e' ↦ if h : (fun k ↦ pz.exp k i) = e' then by subst h; simp
        else by simp [h, Ne.symm h]]
  rw [Finset.sum_ite_eq' S (fun k ↦ pz.exp k i), ite_eq_left (hS i)]

private lemma sum_branchWeight_step {n r h q : ℕ} (pz₀ : PolynomialZonotope n r h q)
    (sched : ℕ → Fin r) (d : ℕ) (i₀ : Fin h) (e : Fin r → ℕ)
    (M : Fin r → ℕ) (hM : ∀ k : Fin r, pz₀.exp k i₀ ≤ M k) :
    (∑ e' ∈ Fintype.piFinset (fun k : Fin r ↦ Finset.range (M k + 1)),
      branchWeight pz₀ sched d i₀ e' * stepTrans (sched d) e' e) =
    branchWeight pz₀ sched (d + 1) i₀ e := by
  let g : Fin r → ℕ → ℝ := fun k x ↦ coordWeight (pz₀.exp k i₀) (countHits sched d k) x *
    if k = sched d then if e (sched d) ≤ x then (x.choose (e (sched d)) : ℝ) / (2 : ℝ) ^ x else 0
    else if e k = x then 1 else 0
  have hprod : ∀ e' : Fin r → ℕ,
      branchWeight pz₀ sched d i₀ e' * stepTrans (sched d) e' e = ∏ k : Fin r, g k (e' k) := by
    intro e'; dsimp only [branchWeight, g]; rw [stepTrans_eq_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ ↦ by by_cases hk : k = sched d <;> simp [hk]
  simp_rw [hprod, sum_piFinset_prod]; dsimp only [branchWeight]
  refine Finset.prod_congr rfl fun k _ ↦ ?_; have hexpM : pz₀.exp k i₀ ≤ M k := hM k
  by_cases hk : k = sched d
  · subst hk; dsimp only [g, countHits]; simp only [↓reduceIte]
    rw [(Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hexpM)) fun x _ hx ↦ by
      rw [Finset.mem_range, not_lt] at hx; rw [coordWeight_eq_zero_of_gt _ _ _ hx, zero_mul]).symm,
      ← coordWeight_succ]
  · dsimp only [g, countHits]; simp only [hk, Ne.symm hk, ↓reduceIte]
    simp_rw [show ∀ x : ℕ, coordWeight (pz₀.exp k i₀) (countHits sched d k) x *
        (if e k = x then (1 : ℝ) else 0) = if x = e k then coordWeight (pz₀.exp k i₀)
        (countHits sched d k) (e k) else 0 from fun x ↦
      if hx : x = e k then by subst hx; simp else by simp [hx, Ne.symm hx]]
    rw [Finset.sum_ite_eq' (Finset.range (M k + 1)) (e k)]
    by_cases hmem : e k ∈ Finset.range (M k + 1)
    · rw [ite_eq_left hmem]
    · rw [ite_eq_right hmem]; rw [Finset.mem_range, not_lt] at hmem
      exact (coordWeight_eq_zero_of_gt _ _ _ (lt_of_le_of_lt hexpM hmem)).symm

private lemma activeSum_schedSplit_eq {n r h q : ℕ} (pz₀ : PolynomialZonotope n r h q)
    (sched : ℕ → Fin r) (d : ℕ) (j : Fin (2 ^ d)) {e : Fin r → ℕ} (he : e ≠ 0) :
    activeSum (pz₀.schedSplit sched d j).2 e =
      ∑ i₀ : Fin h, branchWeight pz₀ sched d i₀ e * colOneNorm pz₀ i₀ := by
  induction d generalizing e with
  | zero =>
    have hj0 : j = 0 := Fin.eq_zero j; subst hj0
    simp only [activeSum, schedSplit_zero, branchWeight, countHits, coordWeight_zero]
    refine Finset.sum_congr rfl fun i₀ _ ↦ ?_
    by_cases h1 : (fun k ↦ pz₀.exp k i₀) = e
    · exact (ite_eq_left h1).trans
        (by rw [Finset.prod_eq_one fun k _ ↦ ite_eq_left (congrFun h1 k).symm, one_mul])
    · obtain ⟨k₀, hk₀⟩ : ∃ k : Fin r, e k ≠ pz₀.exp k i₀ := by
        by_contra hall; push Not at hall; exact h1 (funext fun k ↦ (hall k).symm)
      exact (ite_eq_right h1).trans
        (by rw [Finset.prod_eq_zero (Finset.mem_univ k₀) (ite_eq_right hk₀), zero_mul])
  | succ d ih =>
    let pIdx : Fin (2 ^ d) := ⟨j.1 / 2, div_pow_lt j.2⟩; let pz_d := (pz₀.schedSplit sched d pIdx).2
    let M : Fin r → ℕ := fun k ↦ Finset.univ.sup (fun i₀ : Fin h ↦ pz₀.exp k i₀)
    let S : Finset (Fin r → ℕ) := Fintype.piFinset fun k : Fin r ↦ Finset.range (M k + 1)
    have hS_pz : ∀ idx : Fin (pz₀.schedSplit sched d pIdx).1, (fun k ↦ pz_d.exp k idx) ∈ S :=
      fun idx ↦ Fintype.mem_piFinset.mpr fun k ↦ by
        obtain ⟨i₀, hi₀⟩ := pz₀.exists_col_le_of_schedSplit sched d pIdx idx
        exact Finset.mem_range.mpr
          (Nat.lt_succ_of_le ((hi₀ k).trans (Finset.le_sup (Finset.mem_univ i₀))))
    have hrep : ∀ e' ∈ S, activeSum pz_d e' * stepTrans (sched d) e' e =
        (∑ i₀ : Fin h, branchWeight pz₀ sched d i₀ e' * colOneNorm pz₀ i₀) *
          stepTrans (sched d) e' e := fun e' _ ↦ by
      by_cases he' : e' = 0
      · subst he'; rw [stepTrans_zero_eq_zero (sched d) he, mul_zero, mul_zero]
      · rw [ih pIdx he']
    rw [show activeSum (pz₀.schedSplit sched (d + 1) j).2 e =
        ∑ e' ∈ S, activeSum pz_d e' * stepTrans (sched d) e' e from by
        by_cases hj : j.1 % 2 = 0
        · rw [schedSplit_succ_left pz₀ sched d j pIdx rfl hj, splitLeft_def]
          exact activeSum_splitWithSign pz_d (sched d) (by norm_num) he S hS_pz
        · rw [schedSplit_succ_right pz₀ sched d j pIdx rfl hj, splitRight_def]
          exact activeSum_splitWithSign pz_d (sched d) (by norm_num) he S hS_pz,
      Finset.sum_congr rfl hrep]
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm (s := S) (t := Finset.univ)]
    refine Finset.sum_congr rfl fun i₀ _ ↦ ?_
    rw [show (∑ e' ∈ S, branchWeight pz₀ sched d i₀ e' * colOneNorm pz₀ i₀ *
        stepTrans (sched d) e' e) = (∑ e' ∈ S, branchWeight pz₀ sched d i₀ e' *
          stepTrans (sched d) e' e) * colOneNorm pz₀ i₀ from
      by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      sum_branchWeight_step pz₀ sched d i₀ e M]
    exact fun k ↦ Finset.le_sup (Finset.mem_univ i₀)

private lemma exists_exp_ne_zero_step {n r h q : ℕ} (pz : PolynomialZonotope n r h q)
    {P : Σ h' : ℕ, PolynomialZonotope n r h' q} (s : Fin r) (σ : ℝ) (idx : Fin P.1)
    (hP : P = ⟨(pz.splitTerms s).length, pz.splitWithSign s σ⟩) :
    ∃ k : Fin r, P.2.exp k idx ≠ 0 := by
  obtain ⟨k, hk⟩ := exists_exp_ne_zero_of_splitWithSign pz s σ (castFin (congrArg Sigma.fst hP) idx)
  exact ⟨k, fun h0 ↦ hk ((sigma_pz_exp_eq hP idx k).symm.trans h0)⟩

private lemma matrixOneNorm_schedSplit_round_zero {n r h q : ℕ} (pz₀ : PolynomialZonotope n r h q)
    (sched : ℕ → Fin r) (d : ℕ) (j : Fin (2 ^ d)) (hcov : ∀ k : Fin r, ∃ t < d, sched t = k) :
    matrixOneNorm (pz₀.schedSplit sched d j).2.depGen ≤
      pz₀.contractionFactor * matrixOneNorm pz₀.depGen := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero
    (by obtain ⟨t, htd, _⟩ := hcov (sched 0); omega : d ≠ 0)
  let pz_d := (pz₀.schedSplit sched (d' + 1) j).2
  let M : Fin r → ℕ := fun k ↦ Finset.univ.sup (fun i₀ : Fin h ↦ pz₀.exp k i₀)
  let S : Finset (Fin r → ℕ) := (Fintype.piFinset fun k : Fin r ↦ Finset.range (M k + 1)).erase 0
  have hmemS : ∀ idx : Fin (pz₀.schedSplit sched (d' + 1) j).1, (fun k ↦ pz_d.exp k idx) ∈ S :=
    fun idx ↦ Finset.mem_erase.mpr ⟨fun h0 ↦ by
      let pIdx : Fin (2 ^ d') := ⟨j.1 / 2, div_pow_lt (a := d') (d := 1) j.2⟩
      obtain ⟨k₀, hk₀⟩ : ∃ k : Fin r, pz_d.exp k idx ≠ 0 :=
        if hj : j.1 % 2 = 0 then exists_exp_ne_zero_step _ (sched d') 1 idx
          (schedSplit_succ_left pz₀ sched d' j pIdx rfl hj)
        else exists_exp_ne_zero_step _ (sched d') (-1) idx
          (schedSplit_succ_right pz₀ sched d' j pIdx rfl hj)
      exact hk₀ (congrFun h0 k₀), Fintype.mem_piFinset.mpr fun k ↦ by
        obtain ⟨i₀, hi₀⟩ := pz₀.exists_col_le_of_schedSplit sched (d' + 1) j idx
        exact Finset.mem_range.mpr
          (Nat.lt_succ_of_le ((hi₀ k).trans (Finset.le_sup (Finset.mem_univ i₀))))⟩
  rw [show matrixOneNorm pz_d.depGen = ∑ e ∈ S, activeSum pz_d e from by
      rw [matrixOneNorm_eq_sum_colOneNorm]; simp only [activeSum]
      rw [Finset.sum_comm (s := S) (t := Finset.univ)]; refine Finset.sum_congr rfl fun idx _ ↦ ?_
      simp_rw [show ∀ e : Fin r → ℕ, (if (fun k ↦ pz_d.exp k idx) = e then colOneNorm pz_d idx
        else 0) = if e = (fun k ↦ pz_d.exp k idx) then colOneNorm pz_d idx else 0 from fun e ↦
        if h : (fun k ↦ pz_d.exp k idx) = e then by subst h; simp else by simp [h, Ne.symm h]]
      rw [Finset.sum_ite_eq' S (fun k ↦ pz_d.exp k idx), ite_eq_left (hmemS idx)],
    show (∑ e ∈ S, activeSum pz_d e) = ∑ i₀ : Fin h,
        (∑ e ∈ S, branchWeight pz₀ sched (d' + 1) i₀ e) * colOneNorm pz₀ i₀ from by
      rw [Finset.sum_congr rfl fun e he ↦
          activeSum_schedSplit_eq pz₀ sched (d' + 1) j (Finset.mem_erase.mp he).1,
        Finset.sum_comm (s := S) (t := Finset.univ)]
      exact Finset.sum_congr rfl fun i₀ _ ↦ (Finset.sum_mul _ _ _).symm,
    matrixOneNorm_eq_sum_colOneNorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i₀ _ ↦ mul_le_mul_of_nonneg_right ?_ (colOneNorm_nonneg pz₀ i₀)
  let B : Finset (Fin r → ℕ) := Fintype.piFinset fun k : Fin r ↦ Finset.range (pz₀.exp k i₀ + 1)
  rw [show (∑ e ∈ S, branchWeight pz₀ sched (d' + 1) i₀ e) =
      ∑ e ∈ B.erase 0, branchWeight pz₀ sched (d' + 1) i₀ e from (Finset.sum_subset (fun e he ↦
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp he).1, Fintype.mem_piFinset.mpr fun k ↦
          Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp (Fintype.mem_piFinset.mp
            (Finset.mem_erase.mp he).2 k)) (Nat.add_le_add_right (Finset.le_sup
              (f := fun i ↦ pz₀.exp k i) (Finset.mem_univ i₀)) 1))⟩)
        fun e he hnB ↦ branchWeight_eq_zero_of_not_mem_pi pz₀ sched (d' + 1) i₀
          fun hB ↦ hnB (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp he).1, hB⟩)).symm]
  exact sum_branchWeight_erase_zero_le pz₀ sched (d' + 1)
    (fun k ↦ one_le_countHits_of_exists_lt sched (d' + 1) k (hcov k)) i₀

/-- Per-round norm contraction along any schedule `sched`. -/
theorem matrixOneNorm_schedSplit_round_le {n r h q : ℕ} (pz : PolynomialZonotope n r h q)
    (sched : ℕ → Fin r) (a d : ℕ) (j : Fin (2 ^ (a + d)))
    (hcov : ∀ k : Fin r, ∃ t < d, sched (a + t) = k) :
    matrixOneNorm (pz.schedSplit sched (a + d) j).2.depGen ≤
      pz.contractionFactor * matrixOneNorm (pz.schedSplit sched a ⟨j.1 / 2 ^ d, Nat.div_lt_of_lt_mul
          (Nat.lt_of_lt_of_eq j.2 (by rw [pow_add, Nat.mul_comm]))⟩).2.depGen := by
  let pIdx : Fin (2 ^ a) := ⟨j.1 / 2 ^ d, div_pow_lt j.2⟩
  let pz_a := (pz.schedSplit sched a pIdx).2
  rw [congrArg (fun X : Σ h' : ℕ, PolynomialZonotope n r h' q ↦ matrixOneNorm X.2.depGen)
    (pz.schedSplit_add sched a d j)]
  exact (matrixOneNorm_schedSplit_round_zero pz_a _ d
    ⟨j.1 % 2 ^ d, Nat.mod_lt j.1 (by positivity)⟩ hcov).trans (mul_le_mul_of_nonneg_right
    (pz.contractionFactor_schedSplit_le sched a pIdx) (matrixOneNorm_nonneg pz_a.depGen))

/-! ### Cyclical Splitting Contraction and Convergence -/

/-- Non-expansion of the dependent generator matrix $1$-norm before completing the first cycle
($s < r$) under cyclical splitting. -/
theorem matrixOneNorm_cycSplit_le_of_lt {n r h q : ℕ} (pz : PolynomialZonotope n r h q)
    (hr : 0 < r) (s : ℕ) (hs : s < r) (j : Fin (2 ^ s)) :
    matrixOneNorm (pz.cycSplit hr s j).2.depGen ≤ matrixOneNorm pz.depGen := by
  induction s with
  | zero => rw [cycSplit_def, schedSplit_zero]
  | succ s ih =>
    have ih' := ih (Nat.lt_of_succ_lt hs) ⟨j.1 / 2, div_pow_lt j.2⟩; rw [cycSplit_def] at ih' ⊢
    by_cases hj : j.1 % 2 = 0
    · rw [schedSplit_succ_left pz _ s j ⟨j.1 / 2, div_pow_lt j.2⟩ rfl hj, splitLeft_def]
      exact (matrixOneNorm_splitWithSign_le _ _ (by norm_num)).trans ih'
    · rw [schedSplit_succ_right pz _ s j ⟨j.1 / 2, div_pow_lt j.2⟩ rfl hj, splitRight_def]
      exact (matrixOneNorm_splitWithSign_le _ _ (by norm_num)).trans ih'

/-- Full-cycle contraction of the dependent generator matrix $1$-norm after $r$ cyclical splits. -/
theorem matrixOneNorm_cycSplit_r_le {n r h q : ℕ} (pz : PolynomialZonotope n r h q)
    (hr : 0 < r) (j : Fin (2 ^ r)) : matrixOneNorm (pz.cycSplit hr r j).2.depGen ≤
      pz.contractionFactor * matrixOneNorm pz.depGen := by
  rw [cycSplit_def]; let sched : ℕ → Fin r := fun t ↦ ⟨t % r, Nat.mod_lt t hr⟩
  let j' : Fin (2 ^ (0 + r)) := castFin (congrArg (2 ^ ·) (Nat.zero_add r).symm) j
  rw [congrArg (fun X : Σ h' : ℕ, PolynomialZonotope n r h' q ↦ matrixOneNorm X.2.depGen)
    (schedSplit_congr_step pz sched (Nat.zero_add r).symm j)]
  have h0 : (⟨j'.1 / 2 ^ r, div_pow_lt j'.2⟩ : Fin (2 ^ 0)) = 0 := Fin.eq_zero _
  simpa [h0, schedSplit_zero] using pz.matrixOneNorm_schedSplit_round_le sched 0 r j'
    fun k ↦ ⟨k.1, k.2, Fin.ext (by simp [sched, Nat.mod_eq_of_lt k.2])⟩

private lemma matrixOneNorm_cycSplit_r_mul_le {n r h q : ℕ} (pz : PolynomialZonotope n r h q)
    (hr : 0 < r) (m : ℕ) (j : Fin (2 ^ (r * m))) :
    matrixOneNorm (pz.cycSplit hr (r * m) j).2.depGen ≤
      pz.contractionFactor ^ m * matrixOneNorm pz.depGen := by
  induction m with
  | zero =>
    have hj0 : j = 0 := Fin.eq_zero j; subst hj0; simp only [pow_zero, one_mul]; exact le_rfl
  | succ m ih =>
    rw [cycSplit_def]
    exact (pz.matrixOneNorm_schedSplit_round_le (fun t ↦ ⟨t % r, Nat.mod_lt t hr⟩)
      (r * m) r j fun k ↦ ⟨k.1, k.2, Fin.ext (by simp [Nat.add_mod, Nat.mod_eq_of_lt k.2])⟩).trans
      ((mul_le_mul_of_nonneg_left (ih ⟨j.1 / 2 ^ r, div_pow_lt j.2⟩)
        pz.contractionFactor_nonneg).trans_eq (by ring))

/-- Multi-step contraction after `s` cyclical splits:
$\|G_D^{j,s}\|_1 \le \rho^{\lfloor s / r \rfloor} \|G_D\|_1$. -/
theorem matrixOneNorm_cycSplit_le {n r h q : ℕ} (pz : PolynomialZonotope n r h q)
    (hr : 0 < r) (s : ℕ) (j : Fin (2 ^ s)) : matrixOneNorm (pz.cycSplit hr s j).2.depGen ≤
      pz.contractionFactor ^ (s / r) * matrixOneNorm pz.depGen := by
  have hle : r * (s / r) ≤ s := Nat.mul_div_le s r; rw [cycSplit_def]
  exact (pz.matrixOneNorm_schedSplit_le_of_le (fun t ↦ ⟨t % r, Nat.mod_lt t hr⟩)
    (r * (s / r)) s hle j).trans (by simpa [cycSplit_def] using (pz.matrixOneNorm_cycSplit_r_mul_le
      hr (s / r) ⟨j.1 / 2 ^ (s - r * (s / r)), div_pow_sub_lt hle j.2⟩))

private lemma hausdorffDist_iUnion_schedSplit_le {n r h q : ℕ}
    (pz : PolynomialZonotope n r h q) (sched : ℕ → Fin r) (s : ℕ) {c : ℝ} (hc : 0 ≤ c)
    (hnorm : ∀ j : Fin (2 ^ s), matrixOneNorm (pz.schedSplit sched s j).2.depGen ≤ c) :
    Metric.hausdorffDist pz.toSetLp
      (⋃ j : Fin (2 ^ s), (pz.schedSplit sched s j).2.zonotopeApprox.toSetLp) ≤ c := by
  refine Metric.hausdorffDist_le_of_mem_dist hc
    (fun x hx ↦ ⟨x, pz.toSetLp_subset_iUnion_schedSplit_zonotopeApprox sched s hx, by simp [hc]⟩)
    fun y hy ↦ ?_
  rw [Set.mem_iUnion] at hy; obtain ⟨j, hyj⟩ := hy
  obtain ⟨x, hx, hdist⟩ := (pz.schedSplit sched s j).2.exists_mem_toSetLp_dist_le hyj
  rw [dist_comm] at hdist
  exact ⟨x, by simp only [toSetLp_def, pz.toSet_eq_iUnion_schedSplit sched s, Set.image_iUnion,
    Set.mem_iUnion]; exact ⟨j, hx⟩, hdist.trans (hnorm j)⟩

/-- Quantitative $\ell_1$ Hausdorff error bound after `s` cyclical splits. -/
theorem hausdorffDist_iUnion_cycSplit_le {n r h q : ℕ} (pz : PolynomialZonotope n r h q)
    (hr : 0 < r) (s : ℕ) : Metric.hausdorffDist pz.toSetLp
      (⋃ j : Fin (2 ^ s), (pz.cycSplit hr s j).2.zonotopeApprox.toSetLp) ≤
      pz.contractionFactor ^ (s / r) * matrixOneNorm pz.depGen := by
  rw [cycSplit_def]; exact pz.hausdorffDist_iUnion_schedSplit_le _ s (mul_nonneg
    (pow_nonneg pz.contractionFactor_nonneg _) (matrixOneNorm_nonneg pz.depGen))
    fun j ↦ pz.matrixOneNorm_cycSplit_le hr s j

/-- Convergence of cyclical overapproximate-and-split refinement as $s \to \infty$. -/
theorem tendsto_hausdorffDist_cycSplit {n r h q : ℕ} (pz : PolynomialZonotope n r h q)
    (hr : 0 < r) : Filter.Tendsto (fun s : ℕ ↦ Metric.hausdorffDist pz.toSetLp
      (⋃ j : Fin (2 ^ s), (pz.cycSplit hr s j).2.zonotopeApprox.toSetLp))
      Filter.atTop (nhds 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa [zero_mul] using
    ((tendsto_pow_atTop_nhds_zero_of_lt_one pz.contractionFactor_nonneg
      pz.contractionFactor_lt_one).comp (Filter.tendsto_atTop_atTop.mpr fun B ↦
        ⟨B * r, fun s hs ↦ (Nat.le_div_iff_mul_le hr).mpr hs⟩)).mul_const _)
    (fun _ ↦ Metric.hausdorffDist_nonneg) (pz.hausdorffDist_iUnion_cycSplit_le hr)

end PolynomialZonotope

/-! ### Fair-Splitting Convergence -/

/-- Fairness predicate for a splitting schedule `sched : ℕ → Fin r`. -/
def IsFairSchedule {r : ℕ} (sched : ℕ → Fin r) : Prop :=
  ∀ m : ℕ, ∀ k : Fin r, ∃ t, m ≤ t ∧ sched t = k

lemma isFairSchedule_def {r : ℕ} (sched : ℕ → Fin r) :
    IsFairSchedule sched = ∀ m : ℕ, ∀ k : Fin r, ∃ t, m ≤ t ∧ sched t = k := rfl

@[simp, grind =] lemma isFairSchedule_iff {r : ℕ} (sched : ℕ → Fin r) :
    IsFairSchedule sched ↔ ∀ m : ℕ, ∀ k : Fin r, ∃ t, m ≤ t ∧ sched t = k := Iff.rfl

private lemma exists_round_of_isFair {r : ℕ} (hr : 0 < r) {sched : ℕ → Fin r}
    (hfair : IsFairSchedule sched) (a : ℕ) :
    ∃ d : ℕ, 0 < d ∧ ∀ k : Fin r, ∃ t < d, sched (a + t) = k := by classical
  let f : Fin r → ℕ := fun k ↦ Classical.choose (hfair a k)
  have hf : ∀ k : Fin r, a ≤ f k ∧ sched (f k) = k := fun k ↦ Classical.choose_spec (hfair a k)
  refine ⟨(Finset.univ : Finset (Fin r)).sup' ⟨⟨0, hr⟩, Finset.mem_univ _⟩ (fun k ↦ f k - a + 1),
    Nat.lt_of_lt_of_le (Nat.succ_pos _) (Finset.le_sup' (fun k ↦ f k - a + 1)
      (Finset.mem_univ (⟨0, hr⟩ : Fin r))), fun k ↦ ⟨f k - a, Nat.lt_of_succ_le (Finset.le_sup'
        (fun k' ↦ f k' - a + 1) (Finset.mem_univ k)),
        by rw [Nat.add_sub_cancel' (hf k).1]; exact (hf k).2⟩⟩

private noncomputable def fairRoundStep {r : ℕ} (hr : 0 < r) {sched : ℕ → Fin r}
    (hfair : IsFairSchedule sched) : ℕ → ℕ
  | 0 => 0
  | m + 1 => fairRoundStep hr hfair m +
      Classical.choose (exists_round_of_isFair hr hfair (fairRoundStep hr hfair m))

private lemma matrixOneNorm_schedSplit_fairRoundStep_le {n r h q : ℕ}
    (pz : PolynomialZonotope n r h q) (hr : 0 < r) (sched : ℕ → Fin r)
    (hfair : IsFairSchedule sched) (m : ℕ) (j : Fin (2 ^ (fairRoundStep hr hfair m))) :
    matrixOneNorm (pz.schedSplit sched (fairRoundStep hr hfair m) j).2.depGen ≤
      pz.contractionFactor ^ m * matrixOneNorm pz.depGen := by
  induction m with
  | zero =>
    have hj0 : j = 0 := Fin.eq_zero j; subst hj0; simp only [pow_zero, one_mul]; exact le_rfl
  | succ m ih =>
    let a := fairRoundStep hr hfair m; let d := Classical.choose (exists_round_of_isFair hr hfair a)
    have hstep_eq : fairRoundStep hr hfair (m + 1) = a + d := rfl
    let j' : Fin (2 ^ (a + d)) := ⟨j.1, hstep_eq ▸ j.2⟩
    rw [congrArg (fun X : Σ h' : ℕ, PolynomialZonotope n r h' q ↦ matrixOneNorm X.2.depGen)
      (PolynomialZonotope.schedSplit_congr_step pz sched hstep_eq j)]
    have hround := pz.matrixOneNorm_schedSplit_round_le sched a d j'
      (Classical.choose_spec (exists_round_of_isFair hr hfair a)).2
    exact hround.trans ((mul_le_mul_of_nonneg_left (ih ⟨j'.1 / 2 ^ d, div_pow_lt j'.2⟩)
      pz.contractionFactor_nonneg).trans_eq (by ring))

/-- Convergence of overapproximate-and-split refinement under any fair splitting schedule. -/
theorem PolynomialZonotope.tendsto_hausdorffDist_schedSplit_of_isFair {n r h q : ℕ}
    (pz : PolynomialZonotope n r h q) (hr : 0 < r) (sched : ℕ → Fin r)
    (hfair : IsFairSchedule sched) : Filter.Tendsto (fun s : ℕ ↦ Metric.hausdorffDist pz.toSetLp
      (⋃ j : Fin (2 ^ s), (pz.schedSplit sched s j).2.zonotopeApprox.toSetLp))
      Filter.atTop (nhds 0) := by
  have hupper : Filter.Tendsto (fun m : ℕ ↦ pz.contractionFactor ^ m * matrixOneNorm pz.depGen)
      Filter.atTop (nhds 0) := by simpa [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one
    pz.contractionFactor_nonneg pz.contractionFactor_lt_one).mul_const _
  rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hupper ε hε
  have hc : 0 ≤ pz.contractionFactor ^ M * matrixOneNorm pz.depGen :=
    mul_nonneg (pow_nonneg pz.contractionFactor_nonneg M) (matrixOneNorm_nonneg pz.depGen)
  have hM_bound : pz.contractionFactor ^ M * matrixOneNorm pz.depGen < ε := by
    have hM' := hM M le_rfl; rw [Real.dist_eq, sub_zero, abs_of_nonneg hc] at hM'; exact hM'
  let S := fairRoundStep hr hfair M; refine ⟨S, fun s hs ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.hausdorffDist_nonneg]
  exact (pz.hausdorffDist_iUnion_schedSplit_le sched s hc fun j ↦
    (pz.matrixOneNorm_schedSplit_le_of_le sched S s hs j).trans
      (matrixOneNorm_schedSplit_fairRoundStep_le pz hr sched hfair M
        ⟨j.1 / 2 ^ (s - S), div_pow_sub_lt hs j.2⟩)).trans_lt hM_bound

end Papers.arxiv_2305_09901
