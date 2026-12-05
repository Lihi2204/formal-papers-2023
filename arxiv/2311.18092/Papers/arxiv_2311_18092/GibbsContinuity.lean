module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "Fully lifted
   interpolating comparisons of bilinearly indexed random processes", arXiv:2311.18092,
   https://arxiv.org/abs/2311.18092. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_18092.Reweighting

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Replica Gibbs Measure Normalization, Product-Space Bridges, and Continuity

Probability-simplex bounds and unit-sum normalizations of the reweighted replica Gibbs measures,
the full-product cascade-power density `cascadePowerProd` and its integral bridges to `gamma01`,
`gamma02`, and `gammaPair`, and continuity of `psiInterp` and the overlap functionals on
`Set.Icc 0 1` from `arXiv:2311.18092v1` (`nflgscompxy.tex`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2311_18092.gamma0_le_one`, `Papers.arxiv_2311_18092.gamma02Base_nonneg`,
  `Papers.arxiv_2311_18092.gamma02Base_le_one`, `Papers.arxiv_2311_18092.gamma01_nonneg`,
  `Papers.arxiv_2311_18092.gamma01_le_one`, `Papers.arxiv_2311_18092.sum_gamma01_eq_one`,
  `Papers.arxiv_2311_18092.gamma02_nonneg`, `Papers.arxiv_2311_18092.gamma02_le_one`,
  `Papers.arxiv_2311_18092.sum_gamma02_eq_one`, `Papers.arxiv_2311_18092.gammaPair_nonneg`,
  `Papers.arxiv_2311_18092.gammaPair_le_one`, `Papers.arxiv_2311_18092.sum_gammaPair_eq_one`:
  nonnegativity, unit upper bounds, and unit-mass normalization of all replica Gibbs weights.
- `Papers.arxiv_2311_18092.cascadePowerProd`,
  `Papers.arxiv_2311_18092.hasTailExpBound_cascadePowerProd`,
  `Papers.arxiv_2311_18092.cascadePowerProd_eq_prod_fin_succ`,
  `Papers.arxiv_2311_18092.cascadeWeight_eq_cascadePowerProd_mul_partitionZ`,
  `Papers.arxiv_2311_18092.expectOuter_rawChain_div_eq_integral_cascadePowerProd`,
  `Papers.arxiv_2311_18092.integral_cascadeWeightFrom_mul_invariant`,
  `Papers.arxiv_2311_18092.integral_cascadePowerProd_boltzmann`,
  `Papers.arxiv_2311_18092.integral_cascadePowerProd_sameRow`,
  `Papers.arxiv_2311_18092.integral_cascadePowerProd_twoReplica`: full-product cascade-power
  density and integral representations of the replica Gibbs expectations.
- `Papers.arxiv_2311_18092.continuousOn_psiInterp`,
  `Papers.arxiv_2311_18092.continuousOn_phi01Term`,
  `Papers.arxiv_2311_18092.continuousOn_phi02Term`,
  `Papers.arxiv_2311_18092.continuousOn_phiTerm`: continuity on `Set.Icc 0 1`.

## Source correspondence

- `arXiv:2311.18092v1` (`nflgscompxy.tex`): `\label{eq:genAanal19e}`–`\label{eq:genAanal19f}`,
  `\label{eq:lev2genAanal19d2}`–`\label{eq:lev2genAanal19f}`, `\label{eq:rthlev2genanal24}`–
  `\label{eq:rthlev2genanal26}`, `\label{eq:thm3eq5}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_18092

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal

local instance instFirstCountableMatrixGibbs {m n : ℕ} :
    FirstCountableTopology (Matrix (Fin m) (Fin n) ℝ) :=
  inferInstanceAs (FirstCountableTopology (Fin m → Fin n → ℝ))

local notation "Mat" m:max n:max => Matrix (Fin m) (Fin n) ℝ
local notation "Lev" m:max n:max r:max => Fin (r + 1) → LevelSample m n
local notation "CFn" m:max n:max r:max =>
  Matrix (Fin m) (Fin n) ℝ → (Fin (r + 1) → LevelSample m n) → ℝ
local notation "P3" m:max n:max r:max =>
  ℝ × Matrix (Fin m) (Fin n) ℝ × (Fin (r + 1) → LevelSample m n)

/-! ### 1. Gibbs bounds and unit-sum normalizations -/

private lemma le_one_of_sum_eq_one {ι : Type*} [Fintype ι] {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i)
    (h1 : ∑ i, f i = 1) (i : ι) : f i ≤ 1 :=
  (Finset.single_le_sum (fun j _ ↦ hf j) (Finset.mem_univ i)).trans_eq h1

/-- Pointwise nonnegativity of the base same-row two-replica Gibbs weight `gamma02Base`. -/
lemma gamma02Base_nonneg {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (β s t : ℝ) (G : Mat m n) (U : Lev m n r) (i₁ : I₁) (i₂ p₂ : I₂) :
    0 ≤ gamma02Base x y β s t G U i₁ i₂ p₂ := by
  rw [gamma02Base_def, innerPartition_def]
  exact mul_nonneg (gamma0_nonneg x y β s t G U i₁ i₂) (div_nonneg
    (boltzmannWeight_pos x y β t G U i₁ p₂).le
    (Finset.sum_nonneg fun _ _ ↦ (boltzmannWeight_pos x y β t G U i₁ _).le))

section GibbsNormalization
variable {I₁ I₂ : Type*} [Fintype I₁] [Nonempty I₁] [Fintype I₂] [Nonempty I₂] {n m r : ℕ}
  (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))

/-- Pointwise unit upper bound on the base Gibbs probability weight `gamma0`. -/
lemma gamma0_le_one (β s t : ℝ) (G : Mat m n) (U : Lev m n r) (i₁ : I₁) (i₂ : I₂) :
    gamma0 x y β s t G U i₁ i₂ ≤ 1 :=
  le_one_of_sum_eq_one (f := fun q' : I₁ × I₂ ↦ gamma0 x y β s t G U q'.1 q'.2)
    (fun q' ↦ gamma0_nonneg x y β s t G U q'.1 q'.2)
    (by rw [Fintype.sum_prod_type]; exact sum_gamma0_eq_one x y β s t G U) (i₁, i₂)

/-- Pointwise unit upper bound on the base same-row two-replica Gibbs weight `gamma02Base`. -/
lemma gamma02Base_le_one (β s t : ℝ) (G : Mat m n) (U : Lev m n r) (i₁ : I₁) (i₂ p₂ : I₂) :
    gamma02Base x y β s t G U i₁ i₂ p₂ ≤ 1 :=
  le_one_of_sum_eq_one (f := fun q' : I₁ × (I₂ × I₂) ↦
      gamma02Base x y β s t G U q'.1 q'.2.1 q'.2.2)
    (fun q' ↦ gamma02Base_nonneg x y β s t G U q'.1 q'.2.1 q'.2.2)
    (by simp only [Fintype.sum_prod_type]; exact sum_gamma02Base_eq_one x y β s t G U)
    (i₁, (i₂, p₂))

private lemma abs_gamma0_le_one (β s t : ℝ) (G : Mat m n) (U : Lev m n r) (i₁ : I₁) (i₂ : I₂) :
    |gamma0 x y β s t G U i₁ i₂| ≤ 1 := by
  rw [abs_of_nonneg (gamma0_nonneg x y β s t G U i₁ i₂)]; exact gamma0_le_one x y β s t G U i₁ i₂

private lemma abs_gamma02Base_le_one (β s t : ℝ) (G : Mat m n) (U : Lev m n r)
    (i₁ : I₁) (i₂ p₂ : I₂) : |gamma02Base x y β s t G U i₁ i₂ p₂| ≤ 1 := by
  rw [abs_of_nonneg (gamma02Base_nonneg x y β s t G U i₁ i₂ p₂)]
  exact gamma02Base_le_one x y β s t G U i₁ i₂ p₂

variable (p q mVec : Fin (r + 2) → ℝ) (β s t : ℝ)
local notation "ΦCh" => Papers.arxiv_2311_18092.phiChain x y p q mVec β s t

private lemma sum_phiChain_gamma0_eq_one (b : ℕ) (hb : b ≤ r) (G : Mat m n) (U : Lev m n r) :
    ∑ i₁ : I₁, ∑ i₂ : I₂, ΦCh 0 b hb (fun G' U' ↦ gamma0 x y β s t G' U' i₁ i₂) G U = 1 := by
  rw [← Fintype.sum_prod_type (f := fun q' : I₁ × I₂ ↦
    ΦCh 0 b hb (fun G' U' ↦ gamma0 x y β s t G' U' q'.1 q'.2) G U),
    ← phiChain_finset_sum x y p q mVec β s t 0 b hb Finset.univ
      (fun q' _ ↦ hasTailExpBound_gamma0 x y β s t q'.1 q'.2) G U]
  have h1 : (fun (G' : Mat m n) (U' : Lev m n r) ↦
      ∑ q' : I₁ × I₂, gamma0 x y β s t G' U' q'.1 q'.2) = fun _ _ ↦ 1 := by
    ext G' U'; rw [Fintype.sum_prod_type]; exact sum_gamma0_eq_one x y β s t G' U'
  rw [h1, phiChain_const]

private lemma abs_phiChain_gamma0_mul_le_one (b : ℕ) (hb : b ≤ r) (G : Mat m n) (U : Lev m n r)
    (i₁ p₁ : I₁) (i₂ p₂ : I₂) :
    |ΦCh 0 b hb (fun G'' U'' ↦ gamma0 x y β s t G'' U'' i₁ i₂) G U *
      ΦCh 0 b hb (fun G'' U'' ↦ gamma0 x y β s t G'' U'' p₁ p₂) G U| ≤ 1 := by
  rw [abs_mul]; exact (mul_le_mul
    (abs_phiChain_le_of_abs_le x y p q mVec β s t 0 b hb
      (fun G' U' ↦ abs_gamma0_le_one x y β s t G' U' i₁ i₂) G U)
    (abs_phiChain_le_of_abs_le x y p q mVec β s t 0 b hb
      (fun G' U' ↦ abs_gamma0_le_one x y β s t G' U' p₁ p₂) G U)
    (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- Pointwise nonnegativity of the reweighted single-replica Gibbs weight `gamma01`. -/
lemma gamma01_nonneg (G : Mat m n) (U : Lev m n r) (i₁ : I₁) (i₂ : I₂) :
    0 ≤ gamma01 x y p q mVec β s t G U i₁ i₂ := by
  rw [gamma01_def]; exact phiChain_nonneg x y p q mVec β s t 0 r le_rfl
    (fun G' U' ↦ gamma0_nonneg x y β s t G' U' i₁ i₂) G U

/-- Pointwise unit upper bound on the reweighted single-replica Gibbs weight `gamma01`. -/
lemma gamma01_le_one (G : Mat m n) (U : Lev m n r) (i₁ : I₁) (i₂ : I₂) :
    gamma01 x y p q mVec β s t G U i₁ i₂ ≤ 1 := by
  rw [gamma01_def]; exact (le_abs_self _).trans <| abs_phiChain_le_of_abs_le x y p q mVec β s t
    0 r le_rfl (fun G' U' ↦ abs_gamma0_le_one x y β s t G' U' i₁ i₂) G U

/-- Reweighted single-replica Gibbs measure `gamma01` sums to `1` over `(i₁, i₂) : I₁ × I₂`. -/
theorem sum_gamma01_eq_one (G : Mat m n) (U : Lev m n r) :
    ∑ i₁ : I₁, ∑ i₂ : I₂, gamma01 x y p q mVec β s t G U i₁ i₂ = 1 := by
  simp_rw [gamma01_def]; exact sum_phiChain_gamma0_eq_one x y p q mVec β s t r le_rfl G U

/-- Pointwise nonnegativity of the reweighted same-row two-replica Gibbs weight `gamma02`. -/
lemma gamma02_nonneg (G : Mat m n) (U : Lev m n r) (i₁ : I₁) (i₂ p₂ : I₂) :
    0 ≤ gamma02 x y p q mVec β s t G U i₁ i₂ p₂ := by
  rw [gamma02_def]; exact phiChain_nonneg x y p q mVec β s t 0 r le_rfl
    (fun G' U' ↦ gamma02Base_nonneg x y β s t G' U' i₁ i₂ p₂) G U

/-- Pointwise unit upper bound on the reweighted same-row two-replica Gibbs weight `gamma02`. -/
lemma gamma02_le_one (G : Mat m n) (U : Lev m n r) (i₁ : I₁) (i₂ p₂ : I₂) :
    gamma02 x y p q mVec β s t G U i₁ i₂ p₂ ≤ 1 := by
  rw [gamma02_def]; exact (le_abs_self _).trans <| abs_phiChain_le_of_abs_le x y p q mVec β s t
    0 r le_rfl (fun G' U' ↦ abs_gamma02Base_le_one x y β s t G' U' i₁ i₂ p₂) G U

/-- Reweighted same-row two-replica Gibbs measure `gamma02` sums to `1` over `I₁ × I₂ × I₂`. -/
theorem sum_gamma02_eq_one (G : Mat m n) (U : Lev m n r) :
    ∑ i₁ : I₁, ∑ i₂ : I₂, ∑ p₂ : I₂, gamma02 x y p q mVec β s t G U i₁ i₂ p₂ = 1 := by
  have hinner (i₁ : I₁) (i₂ : I₂) : ∑ p₂ : I₂, gamma02 x y p q mVec β s t G U i₁ i₂ p₂ =
      ΦCh 0 r le_rfl (fun G' U' ↦ ∑ p₂ : I₂, gamma02Base x y β s t G' U' i₁ i₂ p₂) G U := by
    simp_rw [gamma02_def]; exact (phiChain_finset_sum x y p q mVec β s t 0 r le_rfl Finset.univ
      (fun p₂ _ ↦ hasTailExpBound_gamma02Base x y β s t i₁ i₂ p₂) G U).symm
  have hrow (G' : Mat m n) (U' : Lev m n r) (i₁ : I₁) (i₂ : I₂) :
      ∑ p₂ : I₂, gamma02Base x y β s t G' U' i₁ i₂ p₂ = gamma0 x y β s t G' U' i₁ i₂ := by
    simp_rw [gamma02Base_def]; rw [← Finset.mul_sum, ← Finset.sum_div, ← innerPartition_def,
      div_self (innerPartition_pos x y β t G' U' i₁).ne', mul_one]
  simp_rw [hinner, hrow, ← gamma01_def]; exact sum_gamma01_eq_one x y p q mVec β s t G U

/-- Pointwise nonnegativity of the level-`c` two-replica Gibbs weight `gammaPair`. -/
lemma gammaPair_nonneg (c : Fin (r + 1)) (G : Mat m n) (U : Lev m n r) (i₁ p₁ : I₁) (i₂ p₂ : I₂) :
    0 ≤ gammaPair x y p q mVec β s t c G U i₁ p₁ i₂ p₂ := by
  rw [gammaPair_def]; exact phiChain_nonneg x y p q mVec β s t c.1 r le_rfl (fun G' U' ↦
    mul_nonneg (phiChain_nonneg x y p q mVec β s t 0 c.1 (Nat.le_of_lt_succ c.2)
        (fun G'' U'' ↦ gamma0_nonneg x y β s t G'' U'' i₁ i₂) G' U')
      (phiChain_nonneg x y p q mVec β s t 0 c.1 (Nat.le_of_lt_succ c.2)
        (fun G'' U'' ↦ gamma0_nonneg x y β s t G'' U'' p₁ p₂) G' U')) G U

/-- Pointwise unit upper bound on the level-`c` two-replica Gibbs weight `gammaPair`. -/
lemma gammaPair_le_one (c : Fin (r + 1)) (G : Mat m n) (U : Lev m n r) (i₁ p₁ : I₁) (i₂ p₂ : I₂) :
    gammaPair x y p q mVec β s t c G U i₁ p₁ i₂ p₂ ≤ 1 := by
  rw [gammaPair_def]
  exact (le_abs_self _).trans <| abs_phiChain_le_of_abs_le x y p q mVec β s t c.1 r le_rfl
    (fun G' U' ↦ abs_phiChain_gamma0_mul_le_one x y p q mVec β s t c.1
      (Nat.le_of_lt_succ c.2) G' U' i₁ p₁ i₂ p₂) G U

/-- Level-`c` two-replica Gibbs measure `gammaPair` sums to `1` over `I₁ × I₂ × I₁ × I₂`. -/
theorem sum_gammaPair_eq_one (c : Fin (r + 1)) (G : Mat m n) (U : Lev m n r) :
    ∑ i₁ : I₁, ∑ i₂ : I₂, ∑ p₁ : I₁, ∑ p₂ : I₂,
      gammaPair x y p q mVec β s t c G U i₁ p₁ i₂ p₂ = 1 := by
  let hc := Nat.le_of_lt_succ c.2
  let S (G' : Mat m n) (U' : Lev m n r) (i₁ : I₁) (i₂ : I₂) : ℝ :=
    ΦCh 0 c.1 hc (fun G'' U'' ↦ gamma0 x y β s t G'' U'' i₁ i₂) G' U'
  have hS_bd (i₁ : I₁) (i₂ : I₂) : HasTailExpBound 0 (fun G' U' ↦ S G' U' i₁ i₂) :=
    (hasTailExpBound_gamma0 x y β s t i₁ i₂).phiChain_zero x y p q mVec β s t 0 c.1 hc
  have hflat : ∑ i₁ : I₁, ∑ i₂ : I₂, ∑ p₁ : I₁, ∑ p₂ : I₂,
      gammaPair x y p q mVec β s t c G U i₁ p₁ i₂ p₂ =
      ∑ q' : (I₁ × I₂) × (I₁ × I₂),
        ΦCh c.1 r le_rfl (fun G' U' ↦ S G' U' q'.1.1 q'.1.2 * S G' U' q'.2.1 q'.2.2) G U := by
    simp_rw [gammaPair_def]; simp only [Fintype.sum_prod_type]; rfl
  rw [hflat, ← phiChain_finset_sum x y p q mVec β s t c.1 r le_rfl Finset.univ
    (fun q' _ ↦ (hS_bd q'.1.1 q'.1.2).mul (hS_bd q'.2.1 q'.2.2)) G U]
  have h1 : (fun (G' : Mat m n) (U' : Lev m n r) ↦ ∑ q' : (I₁ × I₂) × (I₁ × I₂),
      S G' U' q'.1.1 q'.1.2 * S G' U' q'.2.1 q'.2.2) = fun _ _ ↦ 1 := by
    ext G' U'
    simp only [Fintype.sum_prod_type, ← Finset.mul_sum, S,
      sum_phiChain_gamma0_eq_one x y p q mVec β s t c.1 hc, mul_one]
  rw [h1, phiChain_const]
end GibbsNormalization

/-! ### 2. Full-product cascade-power density and Gibbs integral bridges -/

/-- Full-product cascade-power density $\zeta_r^{-1} \prod_{v=0}^{r-1} \zeta_v^{m_{v+1}/m_v - 1}$
on `(G, U)`. -/
noncomputable def cascadePowerProd {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (p q mVec : Fin (r + 2) → ℝ) (β s t : ℝ) (G : Mat m n) (U : Lev m n r) : ℝ :=
  (zetaCascade x y p q mVec β s t r le_rfl G U)⁻¹ *
    ∏ v : Fin r, (zetaCascade x y p q mVec β s t v.1 v.2.le G U) ^
      (mVec v.castSucc.succ / mVec v.castSucc.castSucc - 1)

lemma cascadePowerProd_def {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (p q mVec : Fin (r + 2) → ℝ) (β s t : ℝ) (G : Mat m n) (U : Lev m n r) :
    cascadePowerProd x y p q mVec β s t G U =
      (zetaCascade x y p q mVec β s t r le_rfl G U)⁻¹ *
        ∏ v : Fin r, (zetaCascade x y p q mVec β s t v.1 v.2.le G U) ^
          (mVec v.castSucc.succ / mVec v.castSucc.castSucc - 1) := rfl

/-- When the terminal exponent vanishes (`mVec (Fin.last (r + 1)) = 0`), `cascadePowerProd` equals
the uniform product $\prod_{c=0}^r \zeta_c^{m_{c+1}/m_c - 1}$. -/
theorem cascadePowerProd_eq_prod_fin_succ {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (p q mVec : Fin (r + 2) → ℝ) (β s t : ℝ) (hm_last : mVec (Fin.last (r + 1)) = 0)
    (G : Mat m n) (U : Lev m n r) :
    cascadePowerProd x y p q mVec β s t G U =
      ∏ c : Fin (r + 1), (zetaCascade x y p q mVec β s t c.1 (Nat.le_of_lt_succ c.2) G U) ^
        (mVec c.succ / mVec c.castSucc - 1) := by
  rw [cascadePowerProd_def, Fin.prod_univ_castSucc]
  have hlast : (Fin.last r).succ = Fin.last (r + 1) := rfl
  simp only [Fin.val_castSucc, Fin.val_last, hlast, hm_last, zero_div, zero_sub, Real.rpow_neg_one]
  exact mul_comm _ _

private lemma prod_ratio_eq : ∀ (m' : ℕ) (g : ℕ → ℝ), (∀ k ≤ m', g k ≠ 0) →
    (∏ v : Fin m', g v.1 / g (v.1 + 1)) = g 0 / g m'
  | 0, g, hg => by simp [div_self (hg 0 le_rfl)]
  | m' + 1, g, hg => by
    rw [Fin.prod_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    rw [prod_ratio_eq m' g fun k hk ↦ hg k (Nat.le_succ_of_le hk),
      div_mul_div_cancel₀ (hg m' (Nat.le_succ m'))]

private lemma boltzmann_div_partitionZ_eq_gamma0 {I₁ I₂ : Type*} [Fintype I₁]
    [Fintype I₂] [Nonempty I₂] {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (β s t : ℝ) (G : Mat m n) (U : Lev m n r) (i₁ : I₁) (i₂ : I₂) :
    ((innerPartition x y β t G U i₁) ^ (s - 1) * boltzmannWeight x y β t G U i₁ i₂) /
        partitionZ x y β s t G U = gamma0 x y β s t G U i₁ i₂ := by
  have hC : innerPartition x y β t G U i₁ ≠ 0 := (innerPartition_pos x y β t G U i₁).ne'
  rw [gamma0_def, Real.rpow_sub_one hC s]; field_simp [hC]

section CascadePowerBridges
variable {I₁ I₂ : Type*} [Fintype I₁] [Nonempty I₁] [Fintype I₂] [Nonempty I₂] {n m r : ℕ}
  (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
  (p q mVec : Fin (r + 2) → ℝ) (β s t : ℝ)

local notation "ζC" => zetaCascade x y p q mVec β s t
local notation "ΦCh" => Papers.arxiv_2311_18092.phiChain x y p q mVec β s t
local notation "RCh" => Papers.arxiv_2311_18092.rawChain x y p q mVec β s t
local notation "CW" => Papers.arxiv_2311_18092.cascadeWeight x y p q mVec β s t
local notation "CWFrom" => Papers.arxiv_2311_18092.cascadeWeightFrom x y p q mVec β s t
local notation "CPP" => Papers.arxiv_2311_18092.cascadePowerProd x y p q mVec β s t

/-- Tail-exponential envelope bound `HasTailExpBound 0` for `cascadePowerProd`. -/
lemma hasTailExpBound_cascadePowerProd : HasTailExpBound 0 CPP := by
  have hinv := (hasTailExpBound_zetaCascade_rpow x y p q mVec β s t r le_rfl (-1)).mono
    (Nat.zero_le r)
  have hprod := HasTailExpBound.finset_prod Finset.univ fun v : Fin r ↦ fun _ ↦
    (hasTailExpBound_zetaCascade_rpow x y p q mVec β s t v.1 v.2.le
      (mVec v.castSucc.succ / mVec v.castSucc.castSucc - 1)).mono (Nat.zero_le v.1)
  convert hinv.mul hprod using 1; ext G U; rw [cascadePowerProd_def, Real.rpow_neg_one]

/-- Telescoping factorization `cascadeWeight = cascadePowerProd * partitionZ`. -/
theorem cascadeWeight_eq_cascadePowerProd_mul_partitionZ (G : Mat m n) (U : Lev m n r) :
    CW G U = CPP G U * partitionZ x y β s t G U := by
  let g : ℕ → ℝ := fun k ↦ if hk : k ≤ r then ζC k hk G U else 1
  have hg_eq (k : ℕ) (hk : k ≤ r) : ζC k hk G U = g k := by simp [g, hk]
  have hg_ne (k : ℕ) (hk : k ≤ r) : g k ≠ 0 := by
    rw [← hg_eq k hk]; exact (zetaCascade_pos x y p q mVec β s t k hk G U).ne'
  have hcw : CW G U = (∏ v : Fin r, (ζC v.1 v.2.le G U) ^
      (mVec v.castSucc.succ / mVec v.castSucc.castSucc - 1)) * ∏ v : Fin r, g v.1 / g (v.1 + 1) :=
    by
      rw [cascadeWeight_def, ← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun v _ ↦ ?_
      rw [Real.rpow_sub_one (zetaCascade_pos x y p q mVec β s t v.1 v.2.le G U).ne',
        hg_eq v.1 v.2.le, hg_eq (v.1 + 1) v.2]
      have hv := hg_ne v.1 v.2.le; field_simp
  rw [hcw, prod_ratio_eq r g hg_ne, cascadePowerProd_def, ← zetaCascade_zero x y p q mVec β s t
    (Nat.zero_le r) G U, hg_eq 0 (Nat.zero_le r), hg_eq r le_rfl]; ring

/-- Full-product integral representation of `expectOuter (rawChain ... 0 r F / zetaCascade ... r)`
against `cascadePowerProd`. -/
theorem expectOuter_rawChain_div_eq_integral_cascadePowerProd {F} (hFB : HasTailExpBound 0 F) :
    expectOuter p q (fun G U ↦ RCh 0 r le_rfl F G U / ζC r le_rfl G U) =
      ∫ ω, CPP ω.1 ω.2 * F ω.1 ω.2 ∂fullGaussianMeasure m n p q := by
  simpa only [cascadePowerProd_def] using
    expectOuter_rawChain_div_eq_integral_full x y p q mVec β s t hFB

/-- Partial Fubini collapse trading the bottom `k` factors of `cascadeWeight` for `phiChain 0 k`
against a `k`-level-invariant multiplier `S`. -/
theorem integral_cascadeWeightFrom_mul_invariant {k : ℕ} (hk : k ≤ r) {F S}
    (hFB : HasTailExpBound 0 F) (hSI : IsLevelInvariant k S) (hSB : HasTailExpBound 0 S) :
    ∫ ω, CW ω.1 ω.2 * F ω.1 ω.2 * S ω.1 ω.2 ∂fullGaussianMeasure m n p q =
      ∫ ω, CWFrom k ω.1 ω.2 * ΦCh 0 k hk F ω.1 ω.2 * S ω.1 ω.2 ∂fullGaussianMeasure m n p q := by
  induction k with
  | zero => simp only [cascadeWeightFrom_zero, phiChain_zero]
  | succ k ih =>
    have hk' : k ≤ r := Nat.le_of_succ_le hk; rw [ih hk' (hSI.mono (Nat.le_succ k))]
    let M : CFn m n r := fun G U ↦ CWFrom (k + 1) G U * S G U
    have hstep := (integral_full_phiOp_mul x y p q mVec β s t hk
      ((isLevelInvariant_cascadeWeightFrom x y p q mVec β s t (k + 1)).mul hSI)
      (((hasTailExpBound_cascadeWeightFrom x y p q mVec β s t (k + 1)).mono
        (Nat.zero_le _)).mul hSB)
      (hFB.phiChain_zero x y p q mVec β s t 0 k hk')).symm
    refine (integral_congr_ae (ae_of_all _ fun ω ↦ ?_)).trans
      (hstep.trans (integral_congr_ae (ae_of_all _ fun ω ↦ ?_)))
    · rw [cascadeWeightFrom_step x y p q mVec β s t hk ω.1 ω.2]; ring
    · dsimp only [M]; rw [← phiChain_succ_of_le x y p q mVec β s t (Nat.zero_le k) hk F]; ring

private lemma cascadePowerProd_mul_boltzmann_eq (G : Mat m n) (U : Lev m n r) (i₁ : I₁) (i₂ : I₂) :
    CPP G U * ((innerPartition x y β t G U i₁) ^ (s - 1) * boltzmannWeight x y β t G U i₁ i₂) =
      CW G U * gamma0 x y β s t G U i₁ i₂ := by
  have hZ : partitionZ x y β s t G U ≠ 0 := (partitionZ_pos x y β s t G U).ne'
  rw [cascadeWeight_eq_cascadePowerProd_mul_partitionZ,
    ← boltzmann_div_partitionZ_eq_gamma0 x y β s t G U i₁ i₂]; field_simp [hZ]

/-- Single-replica integral identity equating the `cascadePowerProd`-weighted Boltzmann moment
under `fullGaussianMeasure` to `expectOuter` of `gamma01`. -/
theorem integral_cascadePowerProd_boltzmann (i₁ : I₁) (i₂ : I₂) :
    ∫ ω, CPP ω.1 ω.2 *
        ((innerPartition x y β t ω.1 ω.2 i₁) ^ (s - 1) * boltzmannWeight x y β t ω.1 ω.2 i₁ i₂)
        ∂fullGaussianMeasure m n p q =
      expectOuter p q (fun G U ↦ gamma01 x y p q mVec β s t G U i₁ i₂) := by
  simp_rw [cascadePowerProd_mul_boltzmann_eq, gamma01_def]
  exact (expectOuter_phiChain_zero_eq_integral_full x y p q mVec β s t
    (hasTailExpBound_gamma0 x y β s t i₁ i₂)).symm

/-- Same-row two-replica integral identity equating the `cascadePowerProd`-weighted product of two
row-`i₁` Boltzmann factors under `fullGaussianMeasure` to `expectOuter` of `gamma02`. -/
theorem integral_cascadePowerProd_sameRow (i₁ : I₁) (i₂ p₂ : I₂) :
    ∫ ω, CPP ω.1 ω.2 *
        ((innerPartition x y β t ω.1 ω.2 i₁) ^ (s - 2) * boltzmannWeight x y β t ω.1 ω.2 i₁ i₂ *
          boltzmannWeight x y β t ω.1 ω.2 i₁ p₂) ∂fullGaussianMeasure m n p q =
      expectOuter p q (fun G U ↦ gamma02 x y p q mVec β s t G U i₁ i₂ p₂) := by
  simp_rw [gamma02_def]
  rw [expectOuter_phiChain_zero_eq_integral_full x y p q mVec β s t
    (hasTailExpBound_gamma02Base x y β s t i₁ i₂ p₂)]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_); dsimp only
  have hZ : partitionZ x y β s t ω.1 ω.2 ≠ 0 := (partitionZ_pos x y β s t ω.1 ω.2).ne'
  have hC : innerPartition x y β t ω.1 ω.2 i₁ ≠ 0 := (innerPartition_pos x y β t ω.1 ω.2 i₁).ne'
  rw [cascadeWeight_eq_cascadePowerProd_mul_partitionZ, gamma02Base_def, gamma0_def,
    show s - 2 = (s - 1) - 1 by ring, Real.rpow_sub_one hC (s - 1), Real.rpow_sub_one hC s]
  field_simp [hZ, hC]

/-- Two-replica level-`c` integral identity equating the `cascadePowerProd`-weighted product of a
first-replica Boltzmann factor and a level-`c` `rawChain / zetaCascade` second-replica factor to
`expectOuter` of `gammaPair`. -/
theorem integral_cascadePowerProd_twoReplica (c : Fin (r + 1)) (i₁ p₁ : I₁) (i₂ p₂ : I₂) :
    ∫ ω, CPP ω.1 ω.2 *
        ((innerPartition x y β t ω.1 ω.2 i₁) ^ (s - 1) * boltzmannWeight x y β t ω.1 ω.2 i₁ i₂) *
        (RCh 0 c.1 (Nat.le_of_lt_succ c.2)
            (fun G' U' ↦ (innerPartition x y β t G' U' p₁) ^ (s - 1) *
              boltzmannWeight x y β t G' U' p₁ p₂) ω.1 ω.2 /
          ζC c.1 (Nat.le_of_lt_succ c.2) ω.1 ω.2) ∂fullGaussianMeasure m n p q =
      expectOuter p q (fun G U ↦ gammaPair x y p q mVec β s t c G U i₁ p₁ i₂ p₂) := by
  let hc : c.1 ≤ r := Nat.le_of_lt_succ c.2
  let S : CFn m n r := ΦCh 0 c.1 hc (fun G'' U'' ↦ gamma0 x y β s t G'' U'' p₁ p₂)
  have hS_eq (G : Mat m n) (U : Lev m n r) :
      RCh 0 c.1 hc (fun G' U' ↦ (innerPartition x y β t G' U' p₁) ^ (s - 1) *
        boltzmannWeight x y β t G' U' p₁ p₂) G U / ζC c.1 hc G U = S G U := by
    rw [rawChain_div_zetaCascade x y p q mVec β s t (Nat.zero_le c.1) hc]
    dsimp only [S]; congr 1; ext G' U'; rw [zetaCascade_zero, boltzmann_div_partitionZ_eq_gamma0]
  have hSI : IsLevelInvariant c.1 S := isLevelInvariant_phiChain_zero x y p q mVec β s t c.1 hc _
  have hSB : HasTailExpBound 0 S :=
    (hasTailExpBound_gamma0 x y β s t p₁ p₂).phiChain_zero x y p q mVec β s t 0 c.1 hc
  simp_rw [cascadePowerProd_mul_boltzmann_eq, hS_eq, gammaPair_def]
  rw [integral_cascadeWeightFrom_mul_invariant x y p q mVec β s t hc
    (hasTailExpBound_gamma0 x y β s t i₁ i₂) hSI hSB,
    expectOuter_phiChain_eq_integral_full x y p q mVec β s t hc
      ((isLevelInvariant_phiChain_zero x y p q mVec β s t c.1 hc _).mul hSI)
      (((hasTailExpBound_gamma0 x y β s t i₁ i₂).phiChain_zero x y p q mVec β s t 0 c.1 hc).mul
        hSB)]
  exact integral_congr_ae (ae_of_all _ fun ω ↦ by dsimp only [S]; ring)
end CascadePowerBridges

/-! ### 3. Continuity on `Set.Icc 0 1` -/

private lemma continuous_update_last {m n r : ℕ} :
    Continuous (fun q' : ℝ × (Mat m n × LevelSample m n) ↦
      (q'.1, q'.2.1, Function.update (0 : Lev m n r) (Fin.last r) q'.2.2)) :=
  continuous_fst.prodMk <| (continuous_fst.comp continuous_snd).prodMk <|
    continuous_pi fun j ↦ by
      by_cases hj : j = Fin.last r
      · subst hj; simp only [Function.update_self]; exact continuous_snd.comp continuous_snd
      · simp only [Function.update_of_ne hj]; exact continuous_const

private lemma continuousOn_expectOuter_weighted_sum {m n r : ℕ} {ι : Type*} [Fintype ι]
    (p q : Fin (r + 2) → ℝ) (w : ι → ℝ → CFn m n r) (a : ι → ℝ)
    (hw_cont : ∀ i, Continuous (fun p' : P3 m n r ↦ w i p'.1 p'.2.1 p'.2.2))
    (hw0 : ∀ i t G U, 0 ≤ w i t G U) (hw1 : ∀ i t G U, w i t G U ≤ 1) :
    ContinuousOn (fun t ↦ expectOuter p q fun G U ↦ ∑ i : ι, w i t G U * a i) (Set.Icc 0 1) := by
  have hcont : Continuous (fun p' : P3 m n r ↦ ∑ i : ι, w i p'.1 p'.2.1 p'.2.2 * a i) := by fun_prop
  have hc := hcont.comp (continuous_update_last (m := m) (n := n) (r := r))
  simp_rw [expectOuter_def]
  refine continuousOn_of_dominated (bound := fun _ ↦ ∑ i : ι, |a i|)
    (fun t _ ↦ (hc.comp ((continuous_const (y := t)).prodMk continuous_id)).aestronglyMeasurable)
    (fun t _ ↦ ae_of_all _ fun ω ↦ ?_) (integrable_const _)
    (ae_of_all _ fun ω ↦ (hc.comp (continuous_id.prodMk continuous_const)).continuousOn)
  rw [Real.norm_eq_abs]
  exact (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i _ ↦ by
    rw [abs_mul, abs_of_nonneg (hw0 i t _ _)]
    exact (mul_le_mul_of_nonneg_right (hw1 i t _ _) (abs_nonneg _)).trans_eq (one_mul _)

private lemma continuous_boltzmannWeight {I₁ I₂ : Type*} {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (β : ℝ) (i₁ : I₁) (i₂ : I₂) :
    Continuous (fun p' : P3 m n r ↦ boltzmannWeight x y β p'.1 p'.2.1 p'.2.2 i₁ i₂) := by
  have := continuous_bilinearProcess (r := r) x y i₁ i₂; simp_rw [boltzmannWeight_def]; fun_prop

private lemma continuous_innerPartition {I₁ I₂ : Type*} [Fintype I₂] {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m)) (β : ℝ) (i₁ : I₁) :
    Continuous (fun p' : P3 m n r ↦ innerPartition x y β p'.1 p'.2.1 p'.2.2 i₁) := by
  have := fun i₂ ↦ continuous_boltzmannWeight (r := r) x y β i₁ i₂
  simp_rw [innerPartition_def]; fun_prop

section Continuity
variable {I₁ I₂ : Type*} [Fintype I₁] [Nonempty I₁] [Fintype I₂] [Nonempty I₂] {n m r : ℕ}
  (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))

private lemma continuous_gamma0 (β s : ℝ) (i₁ : I₁) (i₂ : I₂) :
    Continuous (fun p' : P3 m n r ↦ gamma0 x y β s p'.1 p'.2.1 p'.2.2 i₁ i₂) := by
  have hCs (j₁ : I₁) : Continuous (fun p' : P3 m n r ↦
      (innerPartition x y β p'.1 p'.2.1 p'.2.2 j₁) ^ s) :=
    Continuous.rpow_const (continuous_innerPartition x y β j₁)
      fun _ ↦ Or.inl (innerPartition_pos _ _ _ _ _ _ _).ne'
  have hZ : Continuous (fun p' : P3 m n r ↦ partitionZ x y β s p'.1 p'.2.1 p'.2.2) := by
    simp_rw [partitionZ_def]; fun_prop
  simp_rw [gamma0_def]
  exact ((hCs i₁).div hZ fun p' ↦ (partitionZ_pos x y β s p'.1 p'.2.1 p'.2.2).ne').mul
    ((continuous_boltzmannWeight x y β i₁ i₂).div (continuous_innerPartition x y β i₁)
      fun p' ↦ (innerPartition_pos x y β p'.1 p'.2.1 p'.2.2 i₁).ne')

private lemma continuous_gamma02Base (β s : ℝ) (i₁ : I₁) (i₂ p₂ : I₂) :
    Continuous (fun p' : P3 m n r ↦ gamma02Base x y β s p'.1 p'.2.1 p'.2.2 i₁ i₂ p₂) := by
  simp_rw [gamma02Base_def]
  exact (continuous_gamma0 x y β s i₁ i₂).mul
    ((continuous_boltzmannWeight x y β i₁ p₂).div (continuous_innerPartition x y β i₁)
      fun p' ↦ (innerPartition_pos x y β p'.1 p'.2.1 p'.2.2 i₁).ne')

variable (p q mVec : Fin (r + 2) → ℝ) (β s : ℝ)
local notation "ζCS" => zetaCascade x y p q mVec β s
local notation "ΦOpS" => Papers.arxiv_2311_18092.phiOp x y p q mVec β s
local notation "ΦChS" => Papers.arxiv_2311_18092.phiChain x y p q mVec β s

private lemma continuous_phiOp_of_bounded (k : ℕ) (hk : k < r) {M : ℝ}
    {F : ℝ → CFn m n r} (hcontF : Continuous (fun p' : P3 m n r ↦ F p'.1 p'.2.1 p'.2.2))
    (hbdF : ∀ t G U, |F t G U| ≤ M) :
    Continuous (fun p' : P3 m n r ↦ ΦOpS p'.1 k hk (F p'.1) p'.2.1 p'.2.2) := by
  let idx : Fin (r + 1) := ⟨k, Nat.lt_succ_of_lt hk⟩; let α : ℝ := mVec idx.succ / mVec idx.castSucc
  have hjoint : Continuous (fun q' : P3 m n r × LevelSample m n ↦
      ((ζCS q'.1.1 k hk.le q'.1.2.1 (Function.update q'.1.2.2 idx q'.2)) ^ α /
        ζCS q'.1.1 (k + 1) hk q'.1.2.1 q'.1.2.2) *
        F q'.1.1 q'.1.2.1 (Function.update q'.1.2.2 idx q'.2)) :=
    ((Continuous.rpow_const
      ((continuous_zetaCascade x y p q mVec β s k hk.le).comp (continuous_update_triple idx))
      fun _ ↦ Or.inl (zetaCascade_pos _ _ _ _ _ _ _ _ _ _ _ _).ne').div
      ((continuous_zetaCascade x y p q mVec β s (k + 1) hk).comp continuous_fst)
      fun _ ↦ (zetaCascade_pos _ _ _ _ _ _ _ _ _ _ _ _).ne').mul
      (hcontF.comp (continuous_update_triple idx))
  have hFun : (fun p' : P3 m n r ↦ ΦOpS p'.1 k hk (F p'.1) p'.2.1 p'.2.2) =
      fun p' ↦ ∫ uk : LevelSample m n,
        ((ζCS p'.1 k hk.le p'.2.1 (Function.update p'.2.2 idx uk)) ^ α /
          ζCS p'.1 (k + 1) hk p'.2.1 p'.2.2) *
          F p'.1 p'.2.1 (Function.update p'.2.2 idx uk) ∂(levelMeasure m n p q idx) := by
    ext p'; exact phiOp_def _ _ _ _ _ _ _ _ _ _ _ _ _
  rw [hFun, continuous_iff_continuousAt]; intro x₀
  obtain ⟨ck, Ck, Bk, hck, hCk, hBk, hzk⟩ :=
    zetaCascade_exp_bounds_Icc_gen x y p q mVec β s k hk.le (x₀.1 - 1) (x₀.1 + 1)
  obtain ⟨c1, _, B1, hc1, _, hB1, hz1⟩ :=
    zetaCascade_exp_bounds_Icc_gen x y p q mVec β s (k + 1) hk (x₀.1 - 1) (x₀.1 + 1)
  let C' : ℝ := max (ck ^ α) (Ck ^ α); let B' : ℝ := |α| * Bk
  have hC' : 0 < C' := lt_of_lt_of_le (Real.rpow_pos_of_pos hck α) (le_max_left _ _)
  have hB' : 0 ≤ B' := mul_nonneg (abs_nonneg α) hBk
  let L₀ : ℝ := tailL1Norm (k + 1) x₀.2.1 x₀.2.2 + 1
  let K₀ : ℝ := (C' / c1) * M * Real.exp ((B' + B1) * L₀)
  have hnhds : ∀ᶠ p' : P3 m n r in 𝓝 x₀,
      p'.1 ∈ Set.Icc (x₀.1 - 1) (x₀.1 + 1) ∧ tailL1Norm (k + 1) p'.2.1 p'.2.2 ≤ L₀ :=
    (continuous_fst.continuousAt.eventually (Icc_mem_nhds (by linarith) (by linarith))).and
      (((continuous_tailL1Norm (k + 1)).comp continuous_snd).continuousAt.eventually
        (Iic_mem_nhds (by simp [L₀])))
  refine continuousAt_of_dominated (bound := fun uk ↦ K₀ * Real.exp (B' * levelL1Norm uk))
    (Eventually.of_forall fun p' ↦
      (hjoint.comp ((continuous_const (y := p')).prodMk continuous_id)).aestronglyMeasurable)
    (hnhds.mono fun p' hp' ↦ ae_of_all _ fun uk ↦ ?_)
    ((integrable_exp_levelL1Norm p q idx B').const_mul K₀)
    (ae_of_all _ fun uk ↦ (hjoint.comp (continuous_id.prodMk continuous_const)).continuousAt)
  rw [Real.norm_eq_abs, abs_mul, abs_div,
    abs_of_pos (Real.rpow_pos_of_pos (zetaCascade_pos _ _ _ _ _ _ _ _ _ _ _ _) α),
    abs_of_pos (zetaCascade_pos _ _ _ _ _ _ _ _ _ _ _ _)]
  have hrp := (rpow_exp_bounds hck hCk (hzk p'.1 hp'.1 p'.2.1 (Function.update p'.2.2 idx uk)).1
    (hzk p'.1 hp'.1 p'.2.1 (Function.update p'.2.2 idx uk)).2 α).2
  rw [tailL1Norm_update_eq (rfl : idx.1 = k)] at hrp
  have hexp_num : (|α| * Bk) * (tailL1Norm (idx.1 + 1) p'.2.1 p'.2.2 + levelL1Norm uk) ≤
      B' * L₀ + B' * levelL1Norm uk := by
    dsimp only [B', idx]; linarith [mul_le_mul_of_nonneg_left hp'.2 hB']
  have hnum : (ζCS p'.1 k hk.le p'.2.1 (Function.update p'.2.2 idx uk)) ^ α ≤
      C' * Real.exp (B' * L₀ + B' * levelL1Norm uk) :=
    hrp.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_num) hC'.le)
  have hden : c1 * Real.exp (-B1 * L₀) ≤ ζCS p'.1 (k + 1) hk p'.2.1 p'.2.2 :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by linarith [mul_le_mul_of_nonneg_left hp'.2 hB1])) hc1.le).trans
      (hz1 p'.1 hp'.1 p'.2.1 p'.2.2).1
  have hdiv := div_le_div₀ (mul_nonneg hC'.le (Real.exp_pos _).le) hnum
    (mul_pos hc1 (Real.exp_pos _)) hden
  refine (mul_le_mul hdiv (hbdF p'.1 p'.2.1 _) (abs_nonneg _) (by positivity)).trans_eq ?_
  dsimp only [K₀]; rw [div_eq_mul_inv, mul_inv, ← Real.exp_neg, neg_mul, neg_neg]
  simp only [add_mul, Real.exp_add]; ring

private lemma continuous_phiChain_of_bounded (a b : ℕ) (hb : b ≤ r) {M : ℝ}
    {F : ℝ → CFn m n r} (hcontF : Continuous (fun p' : P3 m n r ↦ F p'.1 p'.2.1 p'.2.2))
    (hbdF : ∀ t G U, |F t G U| ≤ M) :
    Continuous (fun p' : P3 m n r ↦ ΦChS p'.1 a b hb (F p'.1) p'.2.1 p'.2.2) := by
  induction b with
  | zero => simpa only [phiChain_zero] using hcontF
  | succ b ih =>
    by_cases hab : a ≤ b
    · have hEq : (fun p' : P3 m n r ↦ ΦChS p'.1 a (b + 1) hb (F p'.1) p'.2.1 p'.2.2) =
          fun p' ↦ ΦOpS p'.1 b hb
            (ΦChS p'.1 a b (Nat.le_of_succ_le hb) (F p'.1)) p'.2.1 p'.2.2 := by
        ext p'; rw [phiChain_succ_of_le x y p q mVec β s p'.1 hab hb]
      rw [hEq]
      exact continuous_phiOp_of_bounded x y p q mVec β s b hb (ih (Nat.le_of_succ_le hb))
        fun t G U ↦
          abs_phiChain_le_of_abs_le x y p q mVec β s t a b (Nat.le_of_succ_le hb) (hbdF t) G U
    · have hEq : (fun p' : P3 m n r ↦ ΦChS p'.1 a (b + 1) hb (F p'.1) p'.2.1 p'.2.2) =
          fun p' ↦ F p'.1 p'.2.1 p'.2.2 := by
        ext p'; rw [phiChain_of_lt x y p q mVec β s p'.1 (Nat.gt_of_not_le hab) hb]
      rw [hEq]; exact hcontF

/-- Continuity of the fully lifted interpolating functional `psiInterp` on `Set.Icc 0 1`. -/
theorem continuousOn_psiInterp : ContinuousOn (psiInterp x y p q mVec β s) (Set.Icc 0 1) := by
  obtain ⟨c, C, B, hc, hC, hB, hb⟩ := zetaCascade_exp_bounds_Icc x y p q mVec β s r le_rfl
  let c₀ : ℝ := 1 / (β * |s| * Real.sqrt (n : ℝ) * mVec ⟨r, Nat.lt_add_of_pos_right zero_lt_two⟩)
  let M : ℝ := max |Real.log c| |Real.log C|
  let bound : Mat m n × LevelSample m n → ℝ := fun ω ↦
    (|c₀| * (M + 1)) * Real.exp (B * tailL1Norm r ω.1 (Function.update 0 (Fin.last r) ω.2))
  have hcont_joint : Continuous (fun q' : ℝ × (Mat m n × LevelSample m n) ↦
      c₀ * Real.log (ζCS q'.1 r le_rfl q'.2.1 (Function.update 0 (Fin.last r) q'.2.2))) :=
    continuous_const.mul <| Continuous.log
      ((continuous_zetaCascade x y p q mVec β s r le_rfl).comp continuous_update_last)
      fun _ ↦ (zetaCascade_pos _ _ _ _ _ _ _ _ _ _ _ _).ne'
  have hpsi : psiInterp x y p q mVec β s = fun t ↦
      ∫ ω : Mat m n × LevelSample m n,
        c₀ * Real.log (ζCS t r le_rfl ω.1 (Function.update 0 (Fin.last r) ω.2))
        ∂((matrixStdGaussian m n).prod (levelMeasure m n p q (Fin.last r))) := by
    ext t; rw [psiInterp_def, expectOuter_def]
  rw [hpsi]
  refine continuousOn_of_dominated (bound := bound)
    (fun t _ ↦
      (hcont_joint.comp ((continuous_const (y := t)).prodMk continuous_id)).aestronglyMeasurable)
    (fun t ht ↦ ae_of_all _ fun ω ↦ ?_)
    ((integrable_exp_tailL1Norm_outer p q r B).const_mul (|c₀| * (M + 1)))
    (ae_of_all _ fun ω ↦ (hcont_joint.comp (continuous_id.prodMk continuous_const)).continuousOn)
  rw [Real.norm_eq_abs, abs_mul]
  let Uω : Lev m n r := Function.update 0 (Fin.last r) ω.2; let L := tailL1Norm r ω.1 Uω
  have hL : 0 ≤ L := tailL1Norm_nonneg r ω.1 Uω
  have hlo : Real.log c - B * L ≤ Real.log (ζCS t r le_rfl ω.1 Uω) := by
    have h := Real.log_le_log (mul_pos hc (Real.exp_pos _)) (hb t ht ω.1 Uω).1
    rw [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp] at h; linarith
  have hhi : Real.log (ζCS t r le_rfl ω.1 Uω) ≤ Real.log C + B * L := by
    have h := Real.log_le_log (zetaCascade_pos x y p q mVec β s t r le_rfl ω.1 Uω)
      (hb t ht ω.1 Uω).2
    rw [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp] at h; linarith
  have habs : |Real.log (ζCS t r le_rfl ω.1 Uω)| ≤ M + B * L := by
    rw [abs_le]
    have hMc : |Real.log c| ≤ M := le_max_left _ _
    have hMC : |Real.log C| ≤ M := le_max_right _ _
    constructor <;> linarith [(abs_le.mp hMc).1, (abs_le.mp hMC).2]
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (le_max_left _ _)
  have hexp_ge : 1 ≤ Real.exp (B * L) := Real.one_le_exp (mul_nonneg hB hL)
  have hexp_lin : B * L ≤ Real.exp (B * L) := by linarith [Real.add_one_le_exp (B * L)]
  exact (mul_le_mul_of_nonneg_left (habs.trans (by nlinarith : M + B * L ≤
    (M + 1) * Real.exp (B * L))) (abs_nonneg _)).trans_eq (by dsimp only [bound, L, Uω]; ring)

/-- Continuity of the single-replica diagonal residual term `phi01Term` on `Set.Icc 0 1`. -/
theorem continuousOn_phi01Term : ContinuousOn (phi01Term x y p q mVec β s) (Set.Icc 0 1) := by
  have hFun : phi01Term x y p q mVec β s = fun t ↦ (1 - p 0) * (1 - q 0) *
      expectOuter p q fun G U ↦ ∑ q' : I₁ × I₂,
        gamma01 x y p q mVec β s t G U q'.1 q'.2 * (‖x q'.1‖ ^ 2 * ‖y q'.2‖ ^ 2) := by
    ext t; rw [phi01Term_def]; simp only [Fintype.sum_prod_type]
  rw [hFun]
  refine continuousOn_const.mul (continuousOn_expectOuter_weighted_sum p q _ _ (fun q' ↦ ?_)
    (fun q' t G U ↦ gamma01_nonneg x y p q mVec β s t G U q'.1 q'.2)
    (fun q' t G U ↦ gamma01_le_one x y p q mVec β s t G U q'.1 q'.2))
  simp_rw [gamma01_def]
  exact continuous_phiChain_of_bounded x y p q mVec β s 0 r le_rfl
    (continuous_gamma0 x y β s q'.1 q'.2) (fun t G U ↦ abs_gamma0_le_one x y β s t G U q'.1 q'.2)

/-- Continuity of the same-row two-replica residual term `phi02Term` on `Set.Icc 0 1`. -/
theorem continuousOn_phi02Term : ContinuousOn (phi02Term x y p q mVec β s) (Set.Icc 0 1) := by
  have hFun : phi02Term x y p q mVec β s = fun t ↦ -(s - 1) * (1 - p 0) *
      expectOuter p q fun G U ↦ ∑ q' : I₁ × (I₂ × I₂),
        gamma02 x y p q mVec β s t G U q'.1 q'.2.1 q'.2.2 *
          (‖x q'.1‖ ^ 2 * (q 0 * ‖y q'.2.1‖ * ‖y q'.2.2‖ - ⟪y q'.2.2, y q'.2.1⟫_ℝ)) := by
    ext t; rw [phi02Term_def]; simp only [Fintype.sum_prod_type]
  rw [hFun]
  refine continuousOn_const.mul (continuousOn_expectOuter_weighted_sum p q _ _ (fun q' ↦ ?_)
    (fun q' t G U ↦ gamma02_nonneg x y p q mVec β s t G U q'.1 q'.2.1 q'.2.2)
    (fun q' t G U ↦ gamma02_le_one x y p q mVec β s t G U q'.1 q'.2.1 q'.2.2))
  simp_rw [gamma02_def]
  exact continuous_phiChain_of_bounded x y p q mVec β s 0 r le_rfl
    (continuous_gamma02Base x y β s q'.1 q'.2.1 q'.2.2)
    (fun t G U ↦ abs_gamma02Base_le_one x y β s t G U q'.1 q'.2.1 q'.2.2)

/-- Continuity of the level-`c` two-replica overlap term `phiTerm` on `Set.Icc 0 1`. -/
theorem continuousOn_phiTerm (c : Fin (r + 1)) :
    ContinuousOn (fun t ↦ phiTerm x y p q mVec β s t c) (Set.Icc 0 1) := by
  have hFun : (fun t ↦ phiTerm x y p q mVec β s t c) = fun t ↦
      -s * (mVec c.castSucc - mVec c.succ) *
        expectOuter p q fun G U ↦ ∑ q' : (I₁ × I₂) × (I₁ × I₂),
          gammaPair x y p q mVec β s t c G U q'.1.1 q'.2.1 q'.1.2 q'.2.2 *
            ((p c.castSucc * ‖x q'.1.1‖ * ‖x q'.2.1‖ - ⟪x q'.2.1, x q'.1.1⟫_ℝ) *
              (q c.castSucc * ‖y q'.1.2‖ * ‖y q'.2.2‖ - ⟪y q'.2.2, y q'.1.2⟫_ℝ)) := by
    ext t; rw [phiTerm_def]; simp only [Fintype.sum_prod_type]
  rw [hFun]
  refine continuousOn_const.mul (continuousOn_expectOuter_weighted_sum p q _ _ (fun q' ↦ ?_)
    (fun q' t G U ↦ gammaPair_nonneg x y p q mVec β s t c G U q'.1.1 q'.2.1 q'.1.2 q'.2.2)
    (fun q' t G U ↦ gammaPair_le_one x y p q mVec β s t c G U q'.1.1 q'.2.1 q'.1.2 q'.2.2))
  let hc := Nat.le_of_lt_succ c.2
  have hS (i₁ : I₁) (i₂ : I₂) : Continuous (fun p' : P3 m n r ↦
      ΦChS p'.1 0 c.1 hc (fun G'' U'' ↦ gamma0 x y β s p'.1 G'' U'' i₁ i₂) p'.2.1 p'.2.2) :=
    continuous_phiChain_of_bounded x y p q mVec β s 0 c.1 hc
      (continuous_gamma0 x y β s i₁ i₂) (fun t G U ↦ abs_gamma0_le_one x y β s t G U i₁ i₂)
  simp_rw [gammaPair_def]
  exact continuous_phiChain_of_bounded x y p q mVec β s c.1 r le_rfl (M := 1)
    (F := fun t G' U' ↦
      ΦChS t 0 c.1 hc (fun G'' U'' ↦ gamma0 x y β s t G'' U'' q'.1.1 q'.1.2) G' U' *
        ΦChS t 0 c.1 hc (fun G'' U'' ↦ gamma0 x y β s t G'' U'' q'.2.1 q'.2.2) G' U')
    (by have := hS q'.1.1 q'.1.2; have := hS q'.2.1 q'.2.2; fun_prop) fun t G U ↦
      abs_phiChain_gamma0_mul_le_one x y p q mVec β s t c.1 hc G U q'.1.1 q'.2.1 q'.1.2 q'.2.2
end Continuity

end Papers.arxiv_2311_18092
