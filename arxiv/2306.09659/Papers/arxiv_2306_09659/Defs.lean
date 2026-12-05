module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xinyi Guan and Velibor V. Mišić, "Randomized Robust Price Optimization", arXiv:2306.09659 (v2),
https://arxiv.org/abs/2306.09659v2. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Core Definitions for Randomized Robust Price Optimization

This module establishes the foundational mathematical definitions and basic structural properties
for nominal, deterministic robust, and randomized robust price optimization:

1. **Demand parameter space (`DemandParams I`)**: tuples $(\alpha, \beta, \gamma)$ of intercept,
   own-price elasticity, and cross-price elasticity parameters for $I$ products, equipped with
   vector-space, topological, and Borel measurable structures via identification with the product
   space $(\mathrm{Fin}\ I \to \mathbb{R}) \times (\mathrm{Fin}\ I \to \mathbb{R}) \times
   (\mathrm{Fin}\ I \to \mathrm{Fin}\ I \to \mathbb{R})$.
2. **Parametric demand and revenue models**: linear, semi-log, and log-log demand and revenue
   functions, together with quadratic/power-law/exponential reformulations, positivity, joint
   continuity, and convexity in the demand parameters.
3. **Price optimization problem values**: nominal (NPO), deterministic robust (DRPO), randomized
   robust (RRPO), and discrete-price randomized robust (RRPO-D) optimal values, randomization-proof
   and randomization-receptive predicates, the fundamental inequality $Z^*_{\mathrm{DR}} \le
   Z^*_{\mathrm{RR}}$, exact equivalence between measure-valued RRPO and simplex-valued RRPO-D on
   finite price sets, and extremal-value identities for expected revenue.

## Main declarations

- `DemandParams`, `DemandParams.single`, `DemandParams.linearMatrix`,
  `DemandParams.toProd`, `DemandParams.ofProd`,
  `DemandParams.toProdLinearEquiv`, `DemandParams.toProdHomeomorph`: demand
  parameter carrier and algebraic/topological/Borel structures.
- `revenue`, `linearDemand`, `linearRevenue`, `semiLogDemand`,
  `semiLogRevenue`, `logLogDemand`, `logLogRevenue`: multi-product demand
  and revenue functions, with `linearRevenue_eq_dotProduct_add_quad`,
  `continuous_linearRevenue`, `linearRevenueLinearMap`,
  `convexOn_linearRevenue_param`,
  `semiLogRevenue_eq_sum_exp`, `continuous_semiLogRevenue`,
  `convexOn_semiLogRevenue_param`, `logLogRevenue_eq_rpow`,
  `logLogRevenue_eq_sum_exp`, `continuousOn_logLogRevenue`, and
  `convexOn_logLogRevenue_param`.
- `npoValue`, `drpoValue`, `drpoParamValue`, `expectedRev`,
  `diracProb`, `rrpoValueOver`, `rrpoValue`, `rrpoParamValue`,
  `rrpoDiscreteValue`, `rrpoDiscreteSetValue`, `IsRandomizationProof`,
  `IsRandomizationReceptive`: NPO, DRPO, RRPO, and RRPO-D objectives and classification.
- `drpoValue_le_rrpoValueOver`, `drpoValue_le_rrpoValue`,
  `drpoParamValue_le_rrpoParamValue`, `drpoParamValue_le_rrpoDiscreteValue`,
  `drpoValue_le_rrpoDiscreteSetValue`: randomized dominance inequalities.
- `simplexWeightOfProb`, `expectedRev_eq_sum_finset`,
  `discreteProbOfSimplexWeight`, `rrpoParamValue_finset_eq_rrpoDiscreteValue`,
  `rrpoValue_finset_eq_rrpoDiscreteSetValue`: finite-price equivalence between RRPO and
  RRPO-D.
- `expectedRev_le_sSup`, `sSup_expectedRev_eq_sSup_of_integrable`,
  `sSup_expectedRev_eq_sSup`: expected-revenue supremum bounds and attainment.

## Source correspondence

Formalizes Section 3 (`sec:problem_definition`, `subsec:problem_definition_NPO`,
`subsec:problem_definition_DRPO`, `subsec:problem_definition_RRPO`), the opening nomenclature of
Section 4 (`sec:benefits`), and the exponential/convexity reformulations used in Section 5
(`subsec:finitePcal_convexUcal_linear`, `subsec:finitePcal_convexUcal_semilog`,
`subsec:finitePcal_convexUcal_loglog`) of `arXiv:2306.09659v2`.

## Formalization notes

None for the definitions and identities in this module.
-/

@[expose] public section

namespace Papers.arxiv_2306_09659

open MeasureTheory

/-! ### Demand parameter space -/

/-- Parameter vector $(\alpha, \beta, \gamma)$ for an $I$-product parametric demand model
(linear, semi-log, or log-log). -/
@[ext]
structure DemandParams (I : ℕ) where
  /-- Intercept parameters $\alpha_i$ for each product $i$. -/
  alpha : Fin I → ℝ
  /-- Own-price sensitivity parameters $\beta_i$ for each product $i$. -/
  beta : Fin I → ℝ
  /-- Cross-price sensitivity parameters $\gamma_{i,j}$ (used for $j \ne i$). -/
  gamma : Fin I → Fin I → ℝ

namespace DemandParams

variable {I : ℕ}

/-- Single-product demand parameters with intercept `α`, own-price sensitivity `β`, and zero
cross-price sensitivity. -/
def single (α β : ℝ) : DemandParams 1 where
  alpha := fun _ ↦ α
  beta := fun _ ↦ β
  gamma := fun _ _ ↦ 0

@[simp]
lemma single_alpha (α β : ℝ) (i : Fin 1) : (single α β).alpha i = α := rfl

@[simp]
lemma single_beta (α β : ℝ) (i : Fin 1) : (single α β).beta i = β := rfl

@[simp]
lemma single_gamma (α β : ℝ) (i j : Fin 1) : (single α β).gamma i j = 0 := rfl

/-- The $I \times I$ linear-demand interaction matrix with $-\beta_i$ on the diagonal and
$\gamma_{i,j}$ off the diagonal. -/
def linearMatrix (u : DemandParams I) : Matrix (Fin I) (Fin I) ℝ :=
  Matrix.of fun i j ↦ if i = j then -u.beta i else u.gamma i j

/-- Definitional expansion of `DemandParams.linearMatrix`. -/
lemma linearMatrix_def (u : DemandParams I) :
    u.linearMatrix = Matrix.of fun i j ↦ if i = j then -u.beta i else u.gamma i j := rfl

@[simp]
lemma linearMatrix_apply (u : DemandParams I) (i j : Fin I) :
    u.linearMatrix i j = if i = j then -u.beta i else u.gamma i j := rfl

/-- Product-space coordinates `(u.alpha, u.beta, u.gamma)` of `u : DemandParams I`. -/
def toProd (u : DemandParams I) : (Fin I → ℝ) × (Fin I → ℝ) × (Fin I → Fin I → ℝ) :=
  (u.alpha, u.beta, u.gamma)

/-- Construct `DemandParams I` from product-space coordinates. -/
def ofProd (x : (Fin I → ℝ) × (Fin I → ℝ) × (Fin I → Fin I → ℝ)) : DemandParams I where
  alpha := x.1
  beta := x.2.1
  gamma := x.2.2

/-- Definitional expansion of `DemandParams.toProd`. -/
lemma toProd_def (u : DemandParams I) : u.toProd = (u.alpha, u.beta, u.gamma) := rfl

/-- Definitional expansion of `DemandParams.ofProd`. -/
lemma ofProd_def (x : (Fin I → ℝ) × (Fin I → ℝ) × (Fin I → Fin I → ℝ)) :
    ofProd x = ⟨x.1, x.2.1, x.2.2⟩ := rfl

@[simp]
lemma ofProd_toProd (u : DemandParams I) : ofProd u.toProd = u := rfl

@[simp]
lemma toProd_ofProd (x : (Fin I → ℝ) × (Fin I → ℝ) × (Fin I → Fin I → ℝ)) :
    (ofProd x).toProd = x := rfl

/-- `DemandParams.toProd` is injective. -/
theorem toProd_injective : Function.Injective (toProd (I := I)) :=
  Function.LeftInverse.injective ofProd_toProd

/-- Additive abelian group structure on `DemandParams I`, defined componentwise. -/
instance instAddCommGroup : AddCommGroup (DemandParams I) where
  zero := ⟨0, 0, 0⟩
  add u v := ⟨u.alpha + v.alpha, u.beta + v.beta, u.gamma + v.gamma⟩
  neg u := ⟨-u.alpha, -u.beta, -u.gamma⟩
  sub u v := ⟨u.alpha - v.alpha, u.beta - v.beta, u.gamma - v.gamma⟩
  nsmul n u := ⟨n • u.alpha, n • u.beta, n • u.gamma⟩
  zsmul z u := ⟨z • u.alpha, z • u.beta, z • u.gamma⟩
  add_assoc u v w := by ext <;> exact add_assoc _ _ _
  zero_add u := by ext <;> exact zero_add _
  add_zero u := by ext <;> exact add_zero _
  add_comm u v := by ext <;> exact add_comm _ _
  neg_add_cancel u := by ext <;> exact neg_add_cancel _
  sub_eq_add_neg u v := by ext <;> exact sub_eq_add_neg _ _
  nsmul_zero u := by ext <;> exact zero_nsmul _
  nsmul_succ n u := by
    ext i
    · change (n + 1) • u.alpha i = n • u.alpha i + u.alpha i
      rw [succ_nsmul]
    · change (n + 1) • u.beta i = n • u.beta i + u.beta i
      rw [succ_nsmul]
    · change (n + 1) • u.gamma i _ = n • u.gamma i _ + u.gamma i _
      rw [succ_nsmul]
  zsmul_zero' u := by ext <;> exact zero_zsmul _
  zsmul_succ' n u := by
    ext i
    · change ((n : ℤ) + 1) • u.alpha i = (n : ℤ) • u.alpha i + u.alpha i
      rw [add_zsmul, one_zsmul]
    · change ((n : ℤ) + 1) • u.beta i = (n : ℤ) • u.beta i + u.beta i
      rw [add_zsmul, one_zsmul]
    · change ((n : ℤ) + 1) • u.gamma i _ = (n : ℤ) • u.gamma i _ + u.gamma i _
      rw [add_zsmul, one_zsmul]
  zsmul_neg' n u := by
    ext i
    · change Int.negSucc n • u.alpha i = -(((n + 1 : ℕ) : ℤ) • u.alpha i)
      rw [negSucc_zsmul]; rfl
    · change Int.negSucc n • u.beta i = -(((n + 1 : ℕ) : ℤ) • u.beta i)
      rw [negSucc_zsmul]; rfl
    · change Int.negSucc n • u.gamma i _ = -(((n + 1 : ℕ) : ℤ) • u.gamma i _)
      rw [negSucc_zsmul]; rfl

/-- Real vector space structure on `DemandParams I`, defined componentwise. -/
instance instModule : Module ℝ (DemandParams I) where
  smul c u := ⟨c • u.alpha, c • u.beta, c • u.gamma⟩
  one_smul u := by
    ext i
    · change (1 : ℝ) • u.alpha i = u.alpha i; exact one_smul _ _
    · change (1 : ℝ) • u.beta i = u.beta i; exact one_smul _ _
    · change (1 : ℝ) • u.gamma i _ = u.gamma i _; exact one_smul _ _
  mul_smul a b u := by
    ext i
    · change (a * b) • u.alpha i = a • (b • u.alpha i); exact mul_smul _ _ _
    · change (a * b) • u.beta i = a • (b • u.beta i); exact mul_smul _ _ _
    · change (a * b) • u.gamma i _ = a • (b • u.gamma i _); exact mul_smul _ _ _
  smul_zero a := by
    ext i
    · change a • (0 : ℝ) = 0; exact smul_zero _
    · change a • (0 : ℝ) = 0; exact smul_zero _
    · change a • (0 : ℝ) = 0; exact smul_zero _
  smul_add a u v := by
    ext i
    · change a • (u.alpha i + v.alpha i) = a • u.alpha i + a • v.alpha i; exact smul_add _ _ _
    · change a • (u.beta i + v.beta i) = a • u.beta i + a • v.beta i; exact smul_add _ _ _
    · change a • (u.gamma i _ + v.gamma i _) = a • u.gamma i _ + a • v.gamma i _
      exact smul_add _ _ _
  add_smul a b u := by
    ext i
    · change (a + b) • u.alpha i = a • u.alpha i + b • u.alpha i; exact add_smul _ _ _
    · change (a + b) • u.beta i = a • u.beta i + b • u.beta i; exact add_smul _ _ _
    · change (a + b) • u.gamma i _ = a • u.gamma i _ + b • u.gamma i _; exact add_smul _ _ _
  zero_smul u := by
    ext i
    · change (0 : ℝ) • u.alpha i = 0; exact zero_smul _ _
    · change (0 : ℝ) • u.beta i = 0; exact zero_smul _ _
    · change (0 : ℝ) • u.gamma i _ = 0; exact zero_smul _ _

@[simp]
lemma zero_alpha : (0 : DemandParams I).alpha = 0 := rfl

@[simp]
lemma zero_beta : (0 : DemandParams I).beta = 0 := rfl

@[simp]
lemma zero_gamma : (0 : DemandParams I).gamma = 0 := rfl

@[simp]
lemma add_alpha (u v : DemandParams I) : (u + v).alpha = u.alpha + v.alpha := rfl

@[simp]
lemma add_beta (u v : DemandParams I) : (u + v).beta = u.beta + v.beta := rfl

@[simp]
lemma add_gamma (u v : DemandParams I) : (u + v).gamma = u.gamma + v.gamma := rfl

@[simp]
lemma neg_alpha (u : DemandParams I) : (-u).alpha = -u.alpha := rfl

@[simp]
lemma neg_beta (u : DemandParams I) : (-u).beta = -u.beta := rfl

@[simp]
lemma neg_gamma (u : DemandParams I) : (-u).gamma = -u.gamma := rfl

@[simp]
lemma sub_alpha (u v : DemandParams I) : (u - v).alpha = u.alpha - v.alpha := rfl

@[simp]
lemma sub_beta (u v : DemandParams I) : (u - v).beta = u.beta - v.beta := rfl

@[simp]
lemma sub_gamma (u v : DemandParams I) : (u - v).gamma = u.gamma - v.gamma := rfl

@[simp]
lemma smul_alpha (c : ℝ) (u : DemandParams I) : (c • u).alpha = c • u.alpha := rfl

@[simp]
lemma smul_beta (c : ℝ) (u : DemandParams I) : (c • u).beta = c • u.beta := rfl

@[simp]
lemma smul_gamma (c : ℝ) (u : DemandParams I) : (c • u).gamma = c • u.gamma := rfl

/-- Linear equivalence identifying `DemandParams I` with its coordinate product space. -/
def toProdLinearEquiv :
    DemandParams I ≃ₗ[ℝ] (Fin I → ℝ) × (Fin I → ℝ) × (Fin I → Fin I → ℝ) where
  toFun := toProd
  invFun := ofProd
  left_inv := ofProd_toProd
  right_inv := toProd_ofProd
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
lemma toProdLinearEquiv_apply (u : DemandParams I) :
    toProdLinearEquiv u = u.toProd := rfl

@[simp]
lemma toProdLinearEquiv_symm_apply (x : (Fin I → ℝ) × (Fin I → ℝ) × (Fin I → Fin I → ℝ)) :
    toProdLinearEquiv.symm x = ofProd x := rfl

/-- Product topology on `DemandParams I`, induced by `DemandParams.toProd`. -/
instance instTopologicalSpace : TopologicalSpace (DemandParams I) :=
  TopologicalSpace.induced toProd inferInstance

/-- Homeomorphism identifying `DemandParams I` with its coordinate product space. -/
def toProdHomeomorph :
    DemandParams I ≃ₜ (Fin I → ℝ) × (Fin I → ℝ) × (Fin I → Fin I → ℝ) where
  toFun := toProd
  invFun := ofProd
  left_inv := ofProd_toProd
  right_inv := toProd_ofProd
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

@[simp]
lemma toProdHomeomorph_apply (u : DemandParams I) :
    toProdHomeomorph u = u.toProd := rfl

@[simp]
lemma toProdHomeomorph_symm_apply (x : (Fin I → ℝ) × (Fin I → ℝ) × (Fin I → Fin I → ℝ)) :
    toProdHomeomorph.symm x = ofProd x := rfl

/-- `DemandParams.toProd` is continuous. -/
theorem continuous_toProd : Continuous (toProd (I := I)) :=
  toProdHomeomorph.continuous

/-- `DemandParams.ofProd` is continuous. -/
theorem continuous_ofProd : Continuous (ofProd (I := I)) :=
  toProdHomeomorph.symm.continuous

/-- The intercept projection `DemandParams.alpha` is continuous. -/
theorem continuous_alpha : Continuous (DemandParams.alpha (I := I)) :=
  continuous_fst.comp continuous_toProd

/-- The own-price elasticity projection `DemandParams.beta` is continuous. -/
theorem continuous_beta : Continuous (DemandParams.beta (I := I)) :=
  continuous_fst.comp (continuous_snd.comp continuous_toProd)

/-- The cross-price elasticity projection `DemandParams.gamma` is continuous. -/
theorem continuous_gamma : Continuous (DemandParams.gamma (I := I)) :=
  continuous_snd.comp (continuous_snd.comp continuous_toProd)

/-- `DemandParams I` is a topological additive group. -/
instance instIsTopologicalAddGroup : IsTopologicalAddGroup (DemandParams I) where
  continuous_add := by
    refine continuous_induced_rng.mpr ?_
    change Continuous (fun x : DemandParams I × DemandParams I ↦ x.1.toProd + x.2.toProd)
    exact (continuous_toProd.comp continuous_fst).add (continuous_toProd.comp continuous_snd)
  continuous_neg := by
    refine continuous_induced_rng.mpr ?_
    change Continuous (fun x : DemandParams I ↦ -x.toProd)
    exact continuous_toProd.neg

/-- Scalar multiplication by `ℝ` on `DemandParams I` is continuous. -/
instance instContinuousSMul : ContinuousSMul ℝ (DemandParams I) where
  continuous_smul := by
    refine continuous_induced_rng.mpr ?_
    change Continuous (fun x : ℝ × DemandParams I ↦ x.1 • x.2.toProd)
    exact continuous_fst.smul (continuous_toProd.comp continuous_snd)

/-- `DemandParams I` is a Hausdorff (`T2`) topological space. -/
instance instT2Space : T2Space (DemandParams I) :=
  toProdHomeomorph.isEmbedding.t2Space

/-- Borel measurable space structure on `DemandParams I`. -/
instance instMeasurableSpace : MeasurableSpace (DemandParams I) :=
  borel (DemandParams I)

/-- `DemandParams I` is a Borel space. -/
instance instBorelSpace : BorelSpace (DemandParams I) :=
  ⟨rfl⟩

end DemandParams

/-! ### Demand and revenue functions -/

section DemandAndRevenue

variable {I : ℕ}

/-- Total revenue $\sum_{i=1}^I p_i d_i(p)$ generated by price vector `p` under demand system
`d`. -/
def revenue (d : (Fin I → ℝ) → Fin I → ℝ) (p : Fin I → ℝ) : ℝ :=
  ∑ i : Fin I, p i * d p i

/-- Definitional expansion of `revenue`. -/
lemma revenue_def (d : (Fin I → ℝ) → Fin I → ℝ) (p : Fin I → ℝ) :
    revenue d p = ∑ i : Fin I, p i * d p i := rfl

/-- Linear demand function $d_i(p) = \alpha_i - \beta_i p_i + \sum_{j \ne i} \gamma_{i,j} p_j$. -/
def linearDemand (u : DemandParams I) (p : Fin I → ℝ) (i : Fin I) : ℝ :=
  u.alpha i - u.beta i * p i + ∑ j ∈ Finset.univ.erase i, u.gamma i j * p j

/-- Definitional expansion of `linearDemand`. -/
lemma linearDemand_def (u : DemandParams I) (p : Fin I → ℝ) (i : Fin I) :
    linearDemand u p i =
      u.alpha i - u.beta i * p i + ∑ j ∈ Finset.univ.erase i, u.gamma i j * p j := rfl

/-- Revenue function $R(p, u) = \sum_{i=1}^I p_i d_i(p)$ under the linear demand model. -/
def linearRevenue (u : DemandParams I) (p : Fin I → ℝ) : ℝ :=
  revenue (linearDemand u) p

/-- Definitional expansion of `linearRevenue`. -/
lemma linearRevenue_def (u : DemandParams I) (p : Fin I → ℝ) :
    linearRevenue u p = revenue (linearDemand u) p := rfl

/-- Explicit sum representation of `linearRevenue`. -/
theorem linearRevenue_eq_sum (u : DemandParams I) (p : Fin I → ℝ) :
    linearRevenue u p =
      ∑ i : Fin I,
        p i * (u.alpha i - u.beta i * p i + ∑ j ∈ Finset.univ.erase i, u.gamma i j * p j) := rfl

/-- Quadratic-form representation $R(p, u) = \alpha^\top p + p^\top M_{\beta,\gamma} p$ of linear
demand revenue, where $M_{\beta,\gamma}$ has $-\beta_i$ on the diagonal and $\gamma_{i,j}$ off the
diagonal. -/
theorem linearRevenue_eq_dotProduct_add_quad (u : DemandParams I) (p : Fin I → ℝ) :
    linearRevenue u p = dotProduct u.alpha p + dotProduct p (u.linearMatrix.mulVec p) := by
  have hmul : ∀ i : Fin I,
      u.linearMatrix.mulVec p i =
        -(u.beta i * p i) + ∑ j ∈ Finset.univ.erase i, u.gamma i j * p j := by
    intro i
    rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [DemandParams.linearMatrix_apply, ↓reduceIte, neg_mul]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    simp [hne]
  rw [linearRevenue_eq_sum, dotProduct, dotProduct, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hmul i]
  ring

/-- Single-product linear revenue formula $R(p) = \alpha p_0 - \beta p_0^2$. -/
theorem linearRevenue_single (α β : ℝ) (p : Fin 1 → ℝ) :
    linearRevenue (DemandParams.single α β) p = α * p 0 - β * (p 0) ^ 2 := by
  simp only [linearRevenue_eq_sum, Fin.sum_univ_one, DemandParams.single_alpha,
    DemandParams.single_beta, DemandParams.single_gamma, zero_mul, Finset.sum_const_zero, add_zero]
  ring

private lemma linearDemand_add (u v : DemandParams I) (p : Fin I → ℝ) (i : Fin I) :
    linearDemand (u + v) p i = linearDemand u p i + linearDemand v p i := by
  simp only [linearDemand_def, DemandParams.add_alpha, DemandParams.add_beta,
    DemandParams.add_gamma, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

private lemma linearDemand_smul (c : ℝ) (u : DemandParams I) (p : Fin I → ℝ) (i : Fin I) :
    linearDemand (c • u) p i = c * linearDemand u p i := by
  simp only [linearDemand_def, DemandParams.smul_alpha, DemandParams.smul_beta,
    DemandParams.smul_gamma, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  ring

private lemma continuous_linearDemand (i : Fin I) :
    Continuous (fun x : (Fin I → ℝ) × DemandParams I ↦ linearDemand x.2 x.1 i) := by
  unfold linearDemand
  have hα : Continuous (fun x : (Fin I → ℝ) × DemandParams I ↦ x.2.alpha i) :=
    (continuous_apply i).comp (DemandParams.continuous_alpha.comp continuous_snd)
  have hβ : Continuous (fun x : (Fin I → ℝ) × DemandParams I ↦ x.2.beta i) :=
    (continuous_apply i).comp (DemandParams.continuous_beta.comp continuous_snd)
  have hp : ∀ j : Fin I, Continuous (fun x : (Fin I → ℝ) × DemandParams I ↦ x.1 j) :=
    fun j ↦ (continuous_apply j).comp continuous_fst
  refine (hα.sub (hβ.mul (hp i))).add (continuous_finsetSum _ fun j _ ↦ ?_)
  have hγ : Continuous (fun x : (Fin I → ℝ) × DemandParams I ↦ x.2.gamma i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp
      (DemandParams.continuous_gamma.comp continuous_snd))
  exact hγ.mul (hp j)

/-- Linear revenue is jointly continuous in the price vector and demand parameters. -/
theorem continuous_linearRevenue :
    Continuous (fun x : (Fin I → ℝ) × DemandParams I ↦ linearRevenue x.2 x.1) := by
  refine continuous_finsetSum (Finset.univ : Finset (Fin I)) fun i _ ↦ ?_
  exact ((continuous_apply i).comp continuous_fst).mul (continuous_linearDemand i)

/-- Linear revenue is additive in the demand parameter vector `u` for any fixed price vector `p`. -/
lemma linearRevenue_add (u v : DemandParams I) (p : Fin I → ℝ) :
    linearRevenue (u + v) p = linearRevenue u p + linearRevenue v p := by
  simp only [linearRevenue_def, revenue_def, linearDemand_add, mul_add, Finset.sum_add_distrib]

/-- Linear revenue commutes with scalar multiplication in the demand parameter vector `u` for any
fixed price vector `p`. -/
lemma linearRevenue_smul (c : ℝ) (u : DemandParams I) (p : Fin I → ℝ) :
    linearRevenue (c • u) p = c * linearRevenue u p := by
  simp only [linearRevenue_def, revenue_def, linearDemand_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- For a fixed price vector `p`, `u ↦ linearRevenue u p` as an `ℝ`-linear map on
`DemandParams I`. -/
def linearRevenueLinearMap (p : Fin I → ℝ) : DemandParams I →ₗ[ℝ] ℝ where
  toFun u := linearRevenue u p
  map_add' u v := linearRevenue_add u v p
  map_smul' c u := by simpa using linearRevenue_smul c u p

/-- Definitional expansion of `linearRevenueLinearMap` on a demand parameter vector. -/
lemma linearRevenueLinearMap_def (p : Fin I → ℝ) (u : DemandParams I) :
    linearRevenueLinearMap p u = linearRevenue u p := rfl

@[simp, grind =]
lemma linearRevenueLinearMap_apply (p : Fin I → ℝ) (u : DemandParams I) :
    linearRevenueLinearMap p u = linearRevenue u p := rfl

/-- For fixed prices `p`, linear revenue is linear and hence convex in the demand parameters `u`. -/
theorem convexOn_linearRevenue_param (p : Fin I → ℝ) :
    ConvexOn ℝ Set.univ (fun u : DemandParams I ↦ linearRevenue u p) :=
  (linearRevenueLinearMap p).convexOn convex_univ

/-- Semi-log demand function
$d_i(p) = \exp(\alpha_i - \beta_i p_i + \sum_{j \ne i} \gamma_{i,j} p_j)$. -/
noncomputable def semiLogDemand (u : DemandParams I) (p : Fin I → ℝ) (i : Fin I) : ℝ :=
  Real.exp (u.alpha i - u.beta i * p i + ∑ j ∈ Finset.univ.erase i, u.gamma i j * p j)

/-- Definitional expansion of `semiLogDemand`. -/
lemma semiLogDemand_def (u : DemandParams I) (p : Fin I → ℝ) (i : Fin I) :
    semiLogDemand u p i =
      Real.exp (u.alpha i - u.beta i * p i + ∑ j ∈ Finset.univ.erase i, u.gamma i j * p j) := rfl

/-- Semi-log demand is strictly positive for all parameters and prices. -/
theorem semiLogDemand_pos (u : DemandParams I) (p : Fin I → ℝ) (i : Fin I) :
    0 < semiLogDemand u p i :=
  Real.exp_pos _

/-- Logarithm of semi-log demand recovers the linear predictor in prices. -/
theorem log_semiLogDemand (u : DemandParams I) (p : Fin I → ℝ) (i : Fin I) :
    Real.log (semiLogDemand u p i) =
      u.alpha i - u.beta i * p i + ∑ j ∈ Finset.univ.erase i, u.gamma i j * p j :=
  Real.log_exp _

/-- Revenue function $R(p, u) = \sum_{i=1}^I p_i d_i(p)$ under the semi-log demand model. -/
noncomputable def semiLogRevenue (u : DemandParams I) (p : Fin I → ℝ) : ℝ :=
  revenue (semiLogDemand u) p

/-- Definitional expansion of `semiLogRevenue`. -/
lemma semiLogRevenue_def (u : DemandParams I) (p : Fin I → ℝ) :
    semiLogRevenue u p = revenue (semiLogDemand u) p := rfl

/-- Semi-log revenue is nonnegative whenever all prices are nonnegative. -/
theorem semiLogRevenue_nonneg (u : DemandParams I) {p : Fin I → ℝ} (hp : ∀ i, 0 ≤ p i) :
    0 ≤ semiLogRevenue u p := by
  rw [semiLogRevenue_def, revenue_def]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp i) (semiLogDemand_pos u p i).le

/-- Semi-log revenue is strictly positive when there is at least one product and all prices are
strictly positive. -/
theorem semiLogRevenue_pos (hI : 0 < I) (u : DemandParams I) {p : Fin I → ℝ}
    (hp : ∀ i, 0 < p i) : 0 < semiLogRevenue u p := by
  rw [semiLogRevenue_def, revenue_def]
  have hne : (Finset.univ : Finset (Fin I)).Nonempty := ⟨⟨0, hI⟩, Finset.mem_univ _⟩
  exact Finset.sum_pos (fun i _ ↦ mul_pos (hp i) (semiLogDemand_pos u p i)) hne

/-- Sum-of-exponentials representation of semi-log revenue for strictly positive prices. -/
theorem semiLogRevenue_eq_sum_exp (u : DemandParams I) {p : Fin I → ℝ} (hp : ∀ i, 0 < p i) :
    semiLogRevenue u p =
      ∑ i : Fin I,
        Real.exp (u.alpha i + Real.log (p i) - u.beta i * p i +
          ∑ j ∈ Finset.univ.erase i, u.gamma i j * p j) := by
  rw [semiLogRevenue_def, revenue_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [semiLogDemand_def]
  calc
    p i * Real.exp (u.alpha i - u.beta i * p i + ∑ j ∈ Finset.univ.erase i, u.gamma i j * p j)
      = Real.exp (Real.log (p i)) *
          Real.exp (u.alpha i - u.beta i * p i + ∑ j ∈ Finset.univ.erase i, u.gamma i j * p j) := by
          rw [Real.exp_log (hp i)]
    _ = Real.exp (u.alpha i + Real.log (p i) - u.beta i * p i +
          ∑ j ∈ Finset.univ.erase i, u.gamma i j * p j) := by
          rw [← Real.exp_add]
          congr 1
          ring

/-- Single-product semi-log revenue formula $R(p) = p_0 e^{\alpha - \beta p_0}$. -/
theorem semiLogRevenue_single (α β : ℝ) (p : Fin 1 → ℝ) :
    semiLogRevenue (DemandParams.single α β) p = p 0 * Real.exp (α - β * p 0) := by
  simp only [semiLogRevenue_def, revenue_def, semiLogDemand_def, Fin.sum_univ_one,
    DemandParams.single_alpha, DemandParams.single_beta, DemandParams.single_gamma, zero_mul,
    Finset.sum_const_zero, add_zero]

/-- Semi-log revenue is jointly continuous in the price vector and demand parameters. -/
theorem continuous_semiLogRevenue :
    Continuous (fun x : (Fin I → ℝ) × DemandParams I ↦ semiLogRevenue x.2 x.1) := by
  refine continuous_finsetSum (Finset.univ : Finset (Fin I)) fun i _ ↦ ?_
  exact ((continuous_apply i).comp continuous_fst).mul
    (Real.continuous_exp.comp (continuous_linearDemand i))

private lemma convexOn_exp_linearDemand (q : Fin I → ℝ) (i : Fin I) :
    ConvexOn ℝ Set.univ (fun u : DemandParams I ↦ Real.exp (linearDemand u q i)) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  change Real.exp (linearDemand (a • u + b • v) q i) ≤
    a * Real.exp (linearDemand u q i) + b * Real.exp (linearDemand v q i)
  rw [linearDemand_add, linearDemand_smul, linearDemand_smul]
  exact convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

private lemma convexOn_finsetSum {s : Finset (Fin I)}
    {f : Fin I → DemandParams I → ℝ} (hf : ∀ i ∈ s, ConvexOn ℝ Set.univ (f i)) :
    ConvexOn ℝ Set.univ (fun u : DemandParams I ↦ ∑ i ∈ s, f i u) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  exact (hf i hi).2 (Set.mem_univ u) (Set.mem_univ v) ha hb hab

/-- For fixed nonnegative prices `p`, semi-log revenue is convex in the demand parameters `u`. -/
theorem convexOn_semiLogRevenue_param {p : Fin I → ℝ} (hp : ∀ i, 0 ≤ p i) :
    ConvexOn ℝ Set.univ (fun u : DemandParams I ↦ semiLogRevenue u p) := by
  have hsum : ConvexOn ℝ Set.univ
      (fun u : DemandParams I ↦ ∑ i : Fin I, p i • Real.exp (linearDemand u p i)) :=
    convexOn_finsetSum fun i _ ↦ (convexOn_exp_linearDemand p i).smul (hp i)
  refine hsum.congr fun u _ ↦ ?_
  rfl

/-- Log-log demand function
$d_i(p) = \exp(\alpha_i - \beta_i \log p_i + \sum_{j \ne i} \gamma_{i,j} \log p_j)$. -/
noncomputable def logLogDemand (u : DemandParams I) (p : Fin I → ℝ) (i : Fin I) : ℝ :=
  Real.exp (u.alpha i - u.beta i * Real.log (p i) +
    ∑ j ∈ Finset.univ.erase i, u.gamma i j * Real.log (p j))

/-- Definitional expansion of `logLogDemand`. -/
lemma logLogDemand_def (u : DemandParams I) (p : Fin I → ℝ) (i : Fin I) :
    logLogDemand u p i =
      Real.exp (u.alpha i - u.beta i * Real.log (p i) +
        ∑ j ∈ Finset.univ.erase i, u.gamma i j * Real.log (p j)) := rfl

/-- Log-log demand is strictly positive for all parameters and prices. -/
theorem logLogDemand_pos (u : DemandParams I) (p : Fin I → ℝ) (i : Fin I) :
    0 < logLogDemand u p i :=
  Real.exp_pos _

/-- Power-law representation of log-log demand for strictly positive prices:
$d_i(p) = e^{\alpha_i} p_i^{-\beta_i} \prod_{j \ne i} p_j^{\gamma_{i,j}}$. -/
theorem logLogDemand_eq_rpow (u : DemandParams I) {p : Fin I → ℝ} (hp : ∀ j, 0 < p j)
    (i : Fin I) :
    logLogDemand u p i =
      Real.exp (u.alpha i) * (p i) ^ (-u.beta i) *
        ∏ j ∈ Finset.univ.erase i, (p j) ^ (u.gamma i j) := by
  rw [logLogDemand_def, sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_sum,
    Real.rpow_def_of_pos (hp i)]
  congr 1
  · congr 1
    congr 1
    ring
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Real.rpow_def_of_pos (hp j), mul_comm]

/-- Revenue function $R(p, u) = \sum_{i=1}^I p_i d_i(p)$ under the log-log demand model. -/
noncomputable def logLogRevenue (u : DemandParams I) (p : Fin I → ℝ) : ℝ :=
  revenue (logLogDemand u) p

/-- Definitional expansion of `logLogRevenue`. -/
lemma logLogRevenue_def (u : DemandParams I) (p : Fin I → ℝ) :
    logLogRevenue u p = revenue (logLogDemand u) p := rfl

/-- Log-log revenue is nonnegative whenever all prices are nonnegative. -/
theorem logLogRevenue_nonneg (u : DemandParams I) {p : Fin I → ℝ} (hp : ∀ i, 0 ≤ p i) :
    0 ≤ logLogRevenue u p := by
  rw [logLogRevenue_def, revenue_def]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp i) (logLogDemand_pos u p i).le

/-- Log-log revenue is strictly positive when there is at least one product and all prices are
strictly positive. -/
theorem logLogRevenue_pos (hI : 0 < I) (u : DemandParams I) {p : Fin I → ℝ}
    (hp : ∀ i, 0 < p i) : 0 < logLogRevenue u p := by
  rw [logLogRevenue_def, revenue_def]
  have hne : (Finset.univ : Finset (Fin I)).Nonempty := ⟨⟨0, hI⟩, Finset.mem_univ _⟩
  exact Finset.sum_pos (fun i _ ↦ mul_pos (hp i) (logLogDemand_pos u p i)) hne

/-- Power-law representation of log-log revenue for strictly positive prices:
$R(p, u) = \sum_{i=1}^I e^{\alpha_i} p_i^{1 - \beta_i} \prod_{j \ne i} p_j^{\gamma_{i,j}}$. -/
theorem logLogRevenue_eq_rpow (u : DemandParams I) {p : Fin I → ℝ} (hp : ∀ i, 0 < p i) :
    logLogRevenue u p =
      ∑ i : Fin I,
        Real.exp (u.alpha i) * (p i) ^ (1 - u.beta i) *
          ∏ j ∈ Finset.univ.erase i, (p j) ^ (u.gamma i j) := by
  rw [logLogRevenue_def, revenue_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [logLogDemand_eq_rpow u hp i]
  have hpow : p i * (p i) ^ (-u.beta i) = (p i) ^ (1 - u.beta i) := by
    rw [sub_eq_add_neg, Real.rpow_add (hp i), Real.rpow_one]
  calc
    p i * (Real.exp (u.alpha i) * (p i) ^ (-u.beta i) *
        ∏ j ∈ Finset.univ.erase i, (p j) ^ (u.gamma i j))
      = Real.exp (u.alpha i) * (p i * (p i) ^ (-u.beta i)) *
          ∏ j ∈ Finset.univ.erase i, (p j) ^ (u.gamma i j) := by ring
    _ = Real.exp (u.alpha i) * (p i) ^ (1 - u.beta i) *
          ∏ j ∈ Finset.univ.erase i, (p j) ^ (u.gamma i j) := by rw [hpow]

/-- Sum-of-exponentials representation of log-log revenue for strictly positive prices. -/
theorem logLogRevenue_eq_sum_exp (u : DemandParams I) {p : Fin I → ℝ} (hp : ∀ i, 0 < p i) :
    logLogRevenue u p =
      ∑ i : Fin I,
        Real.exp (u.alpha i + Real.log (p i) - u.beta i * Real.log (p i) +
          ∑ j ∈ Finset.univ.erase i, u.gamma i j * Real.log (p j)) := by
  rw [logLogRevenue_def, revenue_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [logLogDemand_def]
  calc
    p i * Real.exp (u.alpha i - u.beta i * Real.log (p i) +
          ∑ j ∈ Finset.univ.erase i, u.gamma i j * Real.log (p j))
      = Real.exp (Real.log (p i)) *
          Real.exp (u.alpha i - u.beta i * Real.log (p i) +
            ∑ j ∈ Finset.univ.erase i, u.gamma i j * Real.log (p j)) := by
          rw [Real.exp_log (hp i)]
    _ = Real.exp (u.alpha i + Real.log (p i) - u.beta i * Real.log (p i) +
          ∑ j ∈ Finset.univ.erase i, u.gamma i j * Real.log (p j)) := by
          rw [← Real.exp_add]
          congr 1
          ring

/-- Single-product log-log revenue formula $R(p) = p_0 e^{\alpha - \beta \log p_0}$. -/
theorem logLogRevenue_single (α β : ℝ) (p : Fin 1 → ℝ) :
    logLogRevenue (DemandParams.single α β) p = p 0 * Real.exp (α - β * Real.log (p 0)) := by
  simp only [logLogRevenue_def, revenue_def, logLogDemand_def, Fin.sum_univ_one,
    DemandParams.single_alpha, DemandParams.single_beta, DemandParams.single_gamma, zero_mul,
    Finset.sum_const_zero, add_zero]

/-- Single-product log-log revenue power-law formula $R(p) = e^{\alpha} p_0^{1 - \beta}$ for
strictly positive prices. -/
theorem logLogRevenue_single_eq_rpow (α β : ℝ) {p : Fin 1 → ℝ} (hp : 0 < p 0) :
    logLogRevenue (DemandParams.single α β) p = Real.exp α * (p 0) ^ (1 - β) := by
  have hp' : ∀ i : Fin 1, 0 < p i := fun i ↦ by fin_cases i; exact hp
  rw [logLogRevenue_eq_rpow _ hp']
  simp

/-- Log-log revenue is jointly continuous on the strictly positive price orthant paired with any
demand parameters. -/
theorem continuousOn_logLogRevenue :
    ContinuousOn (fun x : (Fin I → ℝ) × DemandParams I ↦ logLogRevenue x.2 x.1)
      ({p : Fin I → ℝ | ∀ i, 0 < p i} ×ˢ Set.univ) := by
  have hlog : ContinuousOn
      (fun x : (Fin I → ℝ) × DemandParams I ↦ ((fun j ↦ Real.log (x.1 j)), x.2))
      ({p : Fin I → ℝ | ∀ i, 0 < p i} ×ˢ Set.univ) := by
    refine ContinuousOn.prodMk ?_ continuous_snd.continuousOn
    refine continuousOn_pi.mpr fun j ↦ ?_
    refine ContinuousOn.log ((continuous_apply j).comp continuous_fst).continuousOn ?_
    intro x hx
    exact ne_of_gt (hx.1 j)
  refine continuousOn_finsetSum (Finset.univ : Finset (Fin I)) fun i _ ↦ ?_
  refine ((continuous_apply i).comp continuous_fst).continuousOn.mul ?_
  exact (Real.continuous_exp.comp (continuous_linearDemand i)).comp_continuousOn hlog

/-- For fixed nonnegative prices `p`, log-log revenue is convex in the demand parameters `u`. -/
theorem convexOn_logLogRevenue_param {p : Fin I → ℝ} (hp : ∀ i, 0 ≤ p i) :
    ConvexOn ℝ Set.univ (fun u : DemandParams I ↦ logLogRevenue u p) := by
  have hsum : ConvexOn ℝ Set.univ
      (fun u : DemandParams I ↦
        ∑ i : Fin I, p i • Real.exp (linearDemand u (fun j ↦ Real.log (p j)) i)) :=
    convexOn_finsetSum fun i _ ↦ (convexOn_exp_linearDemand (fun j ↦ Real.log (p j)) i).smul (hp i)
  refine hsum.congr fun u _ ↦ ?_
  rfl

end DemandAndRevenue

/-! ### NPO, DRPO, RRPO, and RRPO-D optimization values -/

section OptimizationValues

/-- Optimal value $\sup_{p \in P} R(p)$ of the nominal price optimization (NPO) problem. -/
noncomputable def npoValue {E : Type*} (P : Set E) (R : E → ℝ) : ℝ :=
  sSup (R '' P)

/-- Definitional expansion of `npoValue`. -/
lemma npoValue_def {E : Type*} (P : Set E) (R : E → ℝ) :
    npoValue P R = sSup (R '' P) := rfl

/-- Optimal value $\sup_{p \in P} \inf_{R \in \mathcal{R}} R(p)$ of the deterministic robust
price optimization (DRPO) problem over a revenue-function uncertainty set `Rcal`. -/
noncomputable def drpoValue {E : Type*} (P : Set E) (Rcal : Set (E → ℝ)) : ℝ :=
  sSup ((fun p ↦ sInf ((fun R : E → ℝ ↦ R p) '' Rcal)) '' P)

/-- Definitional expansion of `drpoValue`. -/
lemma drpoValue_def {E : Type*} (P : Set E) (Rcal : Set (E → ℝ)) :
    drpoValue P Rcal = sSup ((fun p ↦ sInf ((fun R : E → ℝ ↦ R p) '' Rcal)) '' P) := rfl

/-- Optimal value $\sup_{p \in P} \inf_{u \in U} R(p, u)$ of the parametric deterministic robust
price optimization (DRPO) problem. -/
noncomputable def drpoParamValue {E Θ : Type*} (P : Set E) (U : Set Θ) (R : E → Θ → ℝ) : ℝ :=
  sSup ((fun p ↦ sInf ((fun u ↦ R p u) '' U)) '' P)

/-- Definitional expansion of `drpoParamValue`. -/
lemma drpoParamValue_def {E Θ : Type*} (P : Set E) (U : Set Θ) (R : E → Θ → ℝ) :
    drpoParamValue P U R = sSup ((fun p ↦ sInf ((fun u ↦ R p u) '' U)) '' P) := rfl

/-- Expected revenue $\int_P R(p) \, dF(p)$ under a probability distribution `F` supported on
`P`. -/
noncomputable def expectedRev {E : Type*} [MeasurableSpace E] {P : Set E}
    (F : ProbabilityMeasure P) (R : E → ℝ) : ℝ :=
  ∫ x : P, R x.1 ∂(F : Measure P)

/-- Definitional expansion of `expectedRev`. -/
lemma expectedRev_def {E : Type*} [MeasurableSpace E] {P : Set E}
    (F : ProbabilityMeasure P) (R : E → ℝ) :
    expectedRev F R = ∫ x : P, R x.1 ∂(F : Measure P) := rfl

/-- The Dirac probability measure concentrated at a price vector `p : P`. -/
noncomputable def diracProb {E : Type*} [MeasurableSpace E] {P : Set E} (p : P) :
    ProbabilityMeasure P :=
  ⟨Measure.dirac p, Measure.dirac.isProbabilityMeasure⟩

/-- Definitional expansion of `diracProb`. -/
lemma diracProb_def {E : Type*} [MeasurableSpace E] {P : Set E} (p : P) :
    diracProb p = ⟨Measure.dirac p, Measure.dirac.isProbabilityMeasure⟩ := rfl

/-- Optimal value $\sup_{F \in \mathcal{F}} \inf_{R \in \mathcal{R}} \int_P R(p)\, dF(p)$ of the
randomized robust price optimization problem restricted to a family `ℱ` of probability
distributions on `P`. -/
noncomputable def rrpoValueOver {E : Type*} [MeasurableSpace E] (P : Set E)
    (ℱ : Set (ProbabilityMeasure P)) (Rcal : Set (E → ℝ)) : ℝ :=
  sSup ((fun F : ProbabilityMeasure P ↦ sInf ((fun R : E → ℝ ↦ expectedRev F R) '' Rcal)) '' ℱ)

/-- Definitional expansion of `rrpoValueOver`. -/
lemma rrpoValueOver_def {E : Type*} [MeasurableSpace E] (P : Set E)
    (ℱ : Set (ProbabilityMeasure P)) (Rcal : Set (E → ℝ)) :
    rrpoValueOver P ℱ Rcal =
      sSup ((fun F : ProbabilityMeasure P ↦
        sInf ((fun R : E → ℝ ↦ expectedRev F R) '' Rcal)) '' ℱ) := rfl

/-- Optimal value $\sup_{F} \inf_{R \in \mathcal{R}} \int_P R(p)\, dF(p)$ of the randomized
robust price optimization (RRPO) problem over all probability measures on `P`. -/
noncomputable def rrpoValue {E : Type*} [MeasurableSpace E] (P : Set E) (Rcal : Set (E → ℝ)) : ℝ :=
  rrpoValueOver P Set.univ Rcal

/-- Definitional expansion of `rrpoValue`. -/
lemma rrpoValue_def {E : Type*} [MeasurableSpace E] (P : Set E) (Rcal : Set (E → ℝ)) :
    rrpoValue P Rcal = rrpoValueOver P Set.univ Rcal := rfl

/-- Optimal value $\sup_F \inf_{u \in U} \int_P R(p, u)\, dF(p)$ of the parametric randomized
robust price optimization (RRPO) problem. -/
noncomputable def rrpoParamValue {E Θ : Type*} [MeasurableSpace E] (P : Set E) (U : Set Θ)
    (R : E → Θ → ℝ) : ℝ :=
  sSup ((fun F : ProbabilityMeasure P ↦
    sInf ((fun u ↦ expectedRev F (fun p ↦ R p u)) '' U)) '' Set.univ)

/-- Definitional expansion of `rrpoParamValue`. -/
lemma rrpoParamValue_def {E Θ : Type*} [MeasurableSpace E] (P : Set E) (U : Set Θ)
    (R : E → Θ → ℝ) :
    rrpoParamValue P U R =
      sSup ((fun F : ProbabilityMeasure P ↦
        sInf ((fun u ↦ expectedRev F (fun p ↦ R p u)) '' U)) '' Set.univ) := rfl

/-- Optimal value $\sup_{\pi \in \Delta_P} \inf_{u \in U} \sum_{p \in P} R(p, u) \pi_p$ of the
parametric discrete-price randomized robust price optimization (RRPO-D) problem. -/
noncomputable def rrpoDiscreteValue {E Θ : Type*} (P : Finset E) (U : Set Θ)
    (R : E → Θ → ℝ) : ℝ :=
  sSup ((fun π : E → ℝ ↦ sInf ((fun u ↦ ∑ p ∈ P, R p u * π p) '' U)) ''
    {π | P.IsSimplexWeightOn π})

/-- Definitional expansion of `rrpoDiscreteValue`. -/
lemma rrpoDiscreteValue_def {E Θ : Type*} (P : Finset E) (U : Set Θ) (R : E → Θ → ℝ) :
    rrpoDiscreteValue P U R =
      sSup ((fun π : E → ℝ ↦ sInf ((fun u ↦ ∑ p ∈ P, R p u * π p) '' U)) ''
        {π | P.IsSimplexWeightOn π}) := rfl

/-- Optimal value $\sup_{\pi \in \Delta_P} \inf_{R \in \mathcal{R}} \sum_{p \in P} R(p) \pi_p$ of
the discrete-price randomized robust price optimization (RRPO-D) problem over a revenue-function
uncertainty set `Rcal`. -/
noncomputable def rrpoDiscreteSetValue {E : Type*} (P : Finset E) (Rcal : Set (E → ℝ)) : ℝ :=
  sSup ((fun π : E → ℝ ↦ sInf ((fun R : E → ℝ ↦ ∑ p ∈ P, R p * π p) '' Rcal)) ''
    {π | P.IsSimplexWeightOn π})

/-- Definitional expansion of `rrpoDiscreteSetValue`. -/
lemma rrpoDiscreteSetValue_def {E : Type*} (P : Finset E) (Rcal : Set (E → ℝ)) :
    rrpoDiscreteSetValue P Rcal =
      sSup ((fun π : E → ℝ ↦ sInf ((fun R : E → ℝ ↦ ∑ p ∈ P, R p * π p) '' Rcal)) ''
        {π | P.IsSimplexWeightOn π}) := rfl

/-- Predicate expressing that a robust price optimization problem is randomization-proof:
$Z^*_{\mathrm{RR}} = Z^*_{\mathrm{DR}}$. -/
def IsRandomizationProof (zDR zRR : ℝ) : Prop :=
  zRR = zDR

/-- Definitional expansion of `IsRandomizationProof`. -/
lemma isRandomizationProof_def (zDR zRR : ℝ) :
    IsRandomizationProof zDR zRR = (zRR = zDR) := rfl

/-- Unfolding equivalence characterizing `IsRandomizationProof`. -/
@[simp, grind =]
lemma isRandomizationProof_iff {zDR zRR : ℝ} :
    IsRandomizationProof zDR zRR ↔ zRR = zDR := Iff.rfl

/-- Predicate expressing that a robust price optimization problem is randomization-receptive:
$Z^*_{\mathrm{DR}} < Z^*_{\mathrm{RR}}$. -/
def IsRandomizationReceptive (zDR zRR : ℝ) : Prop :=
  zDR < zRR

/-- Definitional expansion of `IsRandomizationReceptive`. -/
lemma isRandomizationReceptive_def (zDR zRR : ℝ) :
    IsRandomizationReceptive zDR zRR = (zDR < zRR) := rfl

/-- Unfolding equivalence characterizing `IsRandomizationReceptive`. -/
@[simp, grind =]
lemma isRandomizationReceptive_iff {zDR zRR : ℝ} :
    IsRandomizationReceptive zDR zRR ↔ zDR < zRR := Iff.rfl

/-- Whenever $Z^*_{\mathrm{DR}} \le Z^*_{\mathrm{RR}}$, the instance is either randomization-proof
or randomization-receptive. -/
theorem isRandomizationProof_or_isRandomizationReceptive_of_le {zDR zRR : ℝ} (h : zDR ≤ zRR) :
    IsRandomizationProof zDR zRR ∨ IsRandomizationReceptive zDR zRR := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact Or.inl rfl
  · exact Or.inr hlt

/-! ### Basic relations between DRPO, RRPO, and RRPO-D -/

/-- Expected revenue under the Dirac probability measure at `p : P` equals `R p.1`. -/
@[simp]
theorem expectedRev_diracProb {E : Type*} [MeasurableSpace E] {P : Set E}
    [MeasurableSingletonClass P] (p : P) (R : E → ℝ) :
    expectedRev (diracProb p) R = R p.1 := by
  rw [expectedRev_def, diracProb_def, ProbabilityMeasure.coe_mk]
  exact integral_dirac (fun x : P ↦ R x.1) p

/-- Parametric DRPO equals set-based DRPO on the image family `{R(·, u) | u ∈ U}`. -/
theorem drpoParamValue_eq_drpoValue_image {E Θ : Type*} (P : Set E) (U : Set Θ)
    (R : E → Θ → ℝ) :
    drpoParamValue P U R = drpoValue P ((fun u p ↦ R p u) '' U) := by
  simp only [drpoParamValue_def, drpoValue_def, Set.image_image]

/-- Parametric RRPO equals set-based RRPO on the image family `{R(·, u) | u ∈ U}`. -/
theorem rrpoParamValue_eq_rrpoValue_image {E Θ : Type*} [MeasurableSpace E] (P : Set E)
    (U : Set Θ) (R : E → Θ → ℝ) :
    rrpoParamValue P U R = rrpoValue P ((fun u p ↦ R p u) '' U) := by
  simp only [rrpoParamValue_def, rrpoValue_def, rrpoValueOver_def, Set.image_image]

/-- Randomized robust optimal value over any distribution family `ℱ` containing all Dirac
distributions dominates the deterministic robust optimal value. -/
theorem drpoValue_le_rrpoValueOver {E : Type*} [MeasurableSpace E] {P : Set E}
    [MeasurableSingletonClass P] {ℱ : Set (ProbabilityMeasure P)} {Rcal : Set (E → ℝ)}
    (hP : P.Nonempty) (hdirac : ∀ p : P, diracProb p ∈ ℱ)
    (hBdd : BddAbove ((fun F : ProbabilityMeasure P ↦
      sInf ((fun R : E → ℝ ↦ expectedRev F R) '' Rcal)) '' ℱ)) :
    drpoValue P Rcal ≤ rrpoValueOver P ℱ Rcal := by
  rw [drpoValue_def, rrpoValueOver_def]
  refine csSup_le_csSup hBdd (hP.image _) ?_
  rintro y ⟨p, hp, rfl⟩
  refine ⟨diracProb ⟨p, hp⟩, hdirac ⟨p, hp⟩, ?_⟩
  have hset : ((fun R : E → ℝ ↦ R p) '' Rcal) =
      ((fun R : E → ℝ ↦ expectedRev (diracProb ⟨p, hp⟩) R) '' Rcal) := by
    ext r
    simp only [Set.mem_image, expectedRev_diracProb]
  exact congrArg sInf hset.symm

/-- The RRPO optimal value over all probability measures on `P` dominates the DRPO optimal
value. -/
theorem drpoValue_le_rrpoValue {E : Type*} [MeasurableSpace E] {P : Set E}
    [MeasurableSingletonClass P] {Rcal : Set (E → ℝ)} (hP : P.Nonempty)
    (hBdd : BddAbove ((fun F : ProbabilityMeasure P ↦
      sInf ((fun R : E → ℝ ↦ expectedRev F R) '' Rcal)) '' Set.univ)) :
    drpoValue P Rcal ≤ rrpoValue P Rcal :=
  drpoValue_le_rrpoValueOver hP (fun _ ↦ Set.mem_univ _) hBdd

/-- The parametric RRPO optimal value dominates the parametric DRPO optimal value. -/
theorem drpoParamValue_le_rrpoParamValue {E Θ : Type*} [MeasurableSpace E] {P : Set E}
    [MeasurableSingletonClass P] {U : Set Θ} {R : E → Θ → ℝ} (hP : P.Nonempty)
    (hBdd : BddAbove ((fun F : ProbabilityMeasure P ↦
      sInf ((fun u ↦ expectedRev F (fun p ↦ R p u)) '' U)) '' Set.univ)) :
    drpoParamValue P U R ≤ rrpoParamValue P U R := by
  rw [drpoParamValue_eq_drpoValue_image, rrpoParamValue_eq_rrpoValue_image]
  refine drpoValue_le_rrpoValue hP ?_
  simpa only [Set.image_image] using hBdd

/-- On a finite price set `P`, the worst-case expected revenue over simplex weights is always
bounded above. -/
theorem bddAbove_rrpoDiscreteSetValue {E : Type*} (P : Finset E) (Rcal : Set (E → ℝ)) :
    BddAbove ((fun π : E → ℝ ↦ sInf ((fun R : E → ℝ ↦ ∑ p ∈ P, R p * π p) '' Rcal)) ''
      {π | P.IsSimplexWeightOn π}) := by
  by_cases hP : P.Nonempty
  · by_cases hR : Rcal.Nonempty
    · rcases hR with ⟨R₀, hR₀⟩
      refine ⟨max 0 (P.sup' hP R₀), ?_⟩
      rintro _ ⟨π, hπ, rfl⟩
      by_cases hBdd : BddBelow ((fun R : E → ℝ ↦ ∑ p ∈ P, R p * π p) '' Rcal)
      · have hle : sInf ((fun R : E → ℝ ↦ ∑ p ∈ P, R p * π p) '' Rcal) ≤
            ∑ p ∈ P, R₀ p * π p := csInf_le hBdd ⟨R₀, hR₀, rfl⟩
        have hsum : ∑ p ∈ P, R₀ p * π p ≤ P.sup' hP R₀ := by
          calc
            ∑ p ∈ P, R₀ p * π p ≤ ∑ p ∈ P, P.sup' hP R₀ * π p :=
              Finset.sum_le_sum fun p hp ↦
                mul_le_mul_of_nonneg_right (Finset.le_sup' R₀ hp) (hπ.1 p hp)
            _ = P.sup' hP R₀ * ∑ p ∈ P, π p := (Finset.mul_sum P π _).symm
            _ = P.sup' hP R₀ := by rw [hπ.2, mul_one]
        exact (hle.trans hsum).trans (le_max_right _ _)
      · change sInf ((fun R : E → ℝ ↦ ∑ p ∈ P, R p * π p) '' Rcal) ≤ max 0 (P.sup' hP R₀)
        rw [Real.sInf_of_not_bddBelow hBdd]
        exact le_max_left _ _
    · rw [Set.not_nonempty_iff_eq_empty.mp hR]
      refine ⟨0, ?_⟩
      rintro _ ⟨π, _, rfl⟩
      simp
  · have hempty : {π : E → ℝ | P.IsSimplexWeightOn π} = ∅ := by
      ext π
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hπ
      exact hP hπ.nonempty
    rw [hempty, Set.image_empty]
    exact bddAbove_empty

/-- On a finite price set `P`, the parametric worst-case expected revenue over simplex weights is
always bounded above. -/
theorem bddAbove_rrpoDiscreteValue {E Θ : Type*} (P : Finset E) (U : Set Θ) (R : E → Θ → ℝ) :
    BddAbove ((fun π : E → ℝ ↦ sInf ((fun u ↦ ∑ p ∈ P, R p u * π p) '' U)) ''
      {π | P.IsSimplexWeightOn π}) := by
  simpa only [Set.image_image] using bddAbove_rrpoDiscreteSetValue P ((fun u p ↦ R p u) '' U)

/-- Set-based discrete RRPO-D dominates DRPO on any nonempty finite price set `P`. -/
theorem drpoValue_le_rrpoDiscreteSetValue {E : Type*} {P : Finset E} (hP : P.Nonempty)
    (Rcal : Set (E → ℝ)) :
    drpoValue (P : Set E) Rcal ≤ rrpoDiscreteSetValue P Rcal := by
  classical
  rw [drpoValue_def, rrpoDiscreteSetValue_def]
  have hne : ((fun p ↦ sInf ((fun R : E → ℝ ↦ R p) '' Rcal)) '' (P : Set E)).Nonempty :=
    (Finset.coe_nonempty.mpr hP).image _
  refine csSup_le_csSup (bddAbove_rrpoDiscreteSetValue P Rcal) hne ?_
  rintro _ ⟨p, hp, rfl⟩
  have hp' : p ∈ P := hp
  let π : E → ℝ := fun q ↦ if q = p then 1 else 0
  have hπ : P.IsSimplexWeightOn π := by
    refine ⟨fun q _ ↦ ?_, ?_⟩
    · dsimp [π]
      split_ifs <;> norm_num
    · simp [π, hp']
  refine ⟨π, hπ, ?_⟩
  have hset : ((fun R : E → ℝ ↦ R p) '' Rcal) =
      ((fun R : E → ℝ ↦ ∑ q ∈ P, R q * π q) '' Rcal) := by
    ext r
    simp only [Set.mem_image]
    constructor
    · rintro ⟨R, hR, rfl⟩
      refine ⟨R, hR, ?_⟩
      simp [π, hp']
    · rintro ⟨R, hR, rfl⟩
      refine ⟨R, hR, ?_⟩
      simp [π, hp']
  exact congrArg sInf hset.symm

/-- Parametric discrete RRPO-D dominates parametric DRPO on any nonempty finite price set `P`. -/
theorem drpoParamValue_le_rrpoDiscreteValue {E Θ : Type*} {P : Finset E} (hP : P.Nonempty)
    (U : Set Θ) (R : E → Θ → ℝ) :
    drpoParamValue (P : Set E) U R ≤ rrpoDiscreteValue P U R := by
  rw [drpoParamValue_eq_drpoValue_image]
  have h := drpoValue_le_rrpoDiscreteSetValue hP ((fun u p ↦ R p u) '' U)
  simpa only [rrpoDiscreteSetValue_def, rrpoDiscreteValue_def, Set.image_image] using h

/-! ### Equivalence of RRPO and RRPO-D on finite price sets -/

/-- The discrete simplex weight vector induced by a probability measure `F` on a finite price set
`P`, assigning `(F : Measure (P : Set E)).real {⟨p, hp⟩}` to each `p ∈ P` and `0` outside `P`. -/
noncomputable def simplexWeightOfProb {E : Type*} [MeasurableSpace E] {P : Finset E}
    (F : ProbabilityMeasure (P : Set E)) (p : E) : ℝ := by
  classical
  exact if hp : p ∈ P then (F : Measure (P : Set E)).real {⟨p, hp⟩} else 0

/-- Evaluation of `simplexWeightOfProb` at an element `p ∈ P`. -/
@[simp]
lemma simplexWeightOfProb_of_mem {E : Type*} [MeasurableSpace E] {P : Finset E}
    (F : ProbabilityMeasure (P : Set E)) {p : E} (hp : p ∈ P) :
    simplexWeightOfProb F p = (F : Measure (P : Set E)).real {⟨p, hp⟩} := by
  classical
  simp [simplexWeightOfProb, hp]

/-- Evaluation of `simplexWeightOfProb` outside `P`. -/
@[simp]
lemma simplexWeightOfProb_of_not_mem {E : Type*} [MeasurableSpace E] {P : Finset E}
    (F : ProbabilityMeasure (P : Set E)) {p : E} (hp : p ∉ P) :
    simplexWeightOfProb F p = 0 := by
  classical
  simp [simplexWeightOfProb, hp]

/-- The point-mass weights extracted from a probability measure on a finite set `P` lie in the
unit simplex $\Delta_P$. -/
theorem isSimplexWeightOn_simplexWeightOfProb {E : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] {P : Finset E} (F : ProbabilityMeasure (P : Set E)) :
    P.IsSimplexWeightOn (simplexWeightOfProb F) := by
  classical
  refine ⟨fun p hp ↦ ?_, ?_⟩
  · rw [simplexWeightOfProb_of_mem F hp]
    exact measureReal_nonneg
  · have hsum : ∑ p ∈ P, simplexWeightOfProb F p =
        ∑ x : (P : Set E), (F : Measure (P : Set E)).real {x} := by
      rw [← Finset.sum_attach P (simplexWeightOfProb F)]
      refine Finset.sum_bij (fun x _ ↦ (⟨x.1, x.2⟩ : (P : Set E)))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ b _ h ↦ Subtype.ext (congrArg Subtype.val h))
        (fun x _ ↦ ⟨⟨x.1, x.2⟩, Finset.mem_attach _ _, rfl⟩)
        (fun x _ ↦ simplexWeightOfProb_of_mem F x.2)
    rw [hsum]
    have hmeas : ∑ x : (P : Set E), (F : Measure (P : Set E)).real {x} =
        (F : Measure (P : Set E)).real (⋃ x ∈ (Finset.univ : Finset (P : Set E)), ({x} : Set _)) :=
      (measureReal_biUnion_finset
        (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
        (fun x _ ↦ measurableSet_singleton x)).symm
    rw [hmeas]
    have hunion : (⋃ x ∈ (Finset.univ : Finset (P : Set E)), ({x} : Set _)) = Set.univ := by
      ext x
      simp
    rw [hunion, probReal_univ]

/-- On a finite price set `P`, expected revenue under any probability measure `F` equals the
simplex-weighted sum $\sum_{p \in P} g(p) \pi_p$ with $\pi = \mathrm{simplexWeightOfProb}\ F$. -/
theorem expectedRev_eq_sum_finset {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    {P : Finset E} (F : ProbabilityMeasure (P : Set E)) (g : E → ℝ) :
    expectedRev F g = ∑ p ∈ P, g p * simplexWeightOfProb F p := by
  classical
  rw [expectedRev_def]
  have hint : ∫ x : (P : Set E), g x.1 ∂(F : Measure (P : Set E)) =
      ∑ x : (P : Set E), ((F : Measure (P : Set E)).real {x}) * g x.1 := by
    rw [integral_fintype (Integrable.of_finite (f := fun x : (P : Set E) ↦ g x.1))]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rfl
  rw [hint, ← Finset.sum_attach P (fun p ↦ g p * simplexWeightOfProb F p)]
  refine (Finset.sum_bij (fun x _ ↦ (⟨x.1, x.2⟩ : (P : Set E)))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun a _ b _ h ↦ Subtype.ext (congrArg Subtype.val h))
    (fun x _ ↦ ⟨⟨x.1, x.2⟩, Finset.mem_attach _ _, rfl⟩)
    (fun x _ ↦ ?_)).symm
  rw [simplexWeightOfProb_of_mem F x.2, mul_comm]

/-- The discrete probability measure on `(P : Set E)` constructed from a simplex weight vector
`π` satisfying `P.IsSimplexWeightOn π`. -/
noncomputable def discreteProbOfSimplexWeight {E : Type*} [MeasurableSpace E] {P : Finset E}
    {π : E → ℝ} (hπ : P.IsSimplexWeightOn π) : ProbabilityMeasure (P : Set E) := by
  classical
  refine ⟨∑ x : (P : Set E), ENNReal.ofReal (π x.1) • Measure.dirac x, ⟨?_⟩⟩
  simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hπ.1 x.1 x.2)]
  have hsum : ∑ x : (P : Set E), π x.1 = ∑ p ∈ P, π p := by
    rw [← Finset.sum_attach P π]
    refine (Finset.sum_bij (fun x _ ↦ (⟨x.1, x.2⟩ : (P : Set E)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ h ↦ Subtype.ext (congrArg Subtype.val h))
      (fun x _ ↦ ⟨⟨x.1, x.2⟩, Finset.mem_attach _ _, rfl⟩)
      (fun _ _ ↦ rfl)).symm
  rw [hsum, hπ.2, ENNReal.ofReal_one]

/-- Expected revenue under `discreteProbOfSimplexWeight hπ` equals the weighted finite sum
$\sum_{p \in P} g(p) \pi_p$. -/
theorem expectedRev_discreteProbOfSimplexWeight {E : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] {P : Finset E} {π : E → ℝ} (hπ : P.IsSimplexWeightOn π)
    (g : E → ℝ) :
    expectedRev (discreteProbOfSimplexWeight hπ) g = ∑ p ∈ P, g p * π p := by
  classical
  rw [expectedRev_def, discreteProbOfSimplexWeight, ProbabilityMeasure.coe_mk]
  have hint : ∀ x ∈ (Finset.univ : Finset (P : Set E)),
      Integrable (fun y : (P : Set E) ↦ g y.1)
        (ENNReal.ofReal (π x.1) • Measure.dirac x) := by
    intro x _
    have : IsFiniteMeasure (ENNReal.ofReal (π x.1) • Measure.dirac x) :=
      ⟨by
        rw [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
          Pi.one_apply, smul_eq_mul, mul_one]
        exact ENNReal.ofReal_lt_top⟩
    exact Integrable.of_finite
  rw [integral_finsetSum_measure hint]
  have hterm : ∑ x : (P : Set E),
      ∫ y : (P : Set E), g y.1 ∂(ENNReal.ofReal (π x.1) • Measure.dirac x) =
      ∑ x : (P : Set E), g x.1 * π x.1 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [integral_smul_measure, integral_dirac (fun y : (P : Set E) ↦ g y.1) x,
      ENNReal.toReal_ofReal (hπ.1 x.1 x.2), smul_eq_mul, mul_comm]
  rw [hterm, ← Finset.sum_attach P (fun p ↦ g p * π p)]
  refine (Finset.sum_bij (fun x _ ↦ (⟨x.1, x.2⟩ : (P : Set E)))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun a _ b _ h ↦ Subtype.ext (congrArg Subtype.val h))
    (fun x _ ↦ ⟨⟨x.1, x.2⟩, Finset.mem_attach _ _, rfl⟩)
    (fun _ _ ↦ rfl)).symm

/-- On a finite price set `P`, measure-valued set-based RRPO coincides with simplex-valued
RRPO-D. -/
theorem rrpoValue_finset_eq_rrpoDiscreteSetValue {E : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] (P : Finset E) (Rcal : Set (E → ℝ)) :
    rrpoValue (P : Set E) Rcal = rrpoDiscreteSetValue P Rcal := by
  rw [rrpoValue_def, rrpoValueOver_def, rrpoDiscreteSetValue_def]
  congr 1
  ext y
  simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨F, rfl⟩
    refine ⟨simplexWeightOfProb F, isSimplexWeightOn_simplexWeightOfProb F, ?_⟩
    congr 1
    ext r
    simp only [Set.mem_image, expectedRev_eq_sum_finset]
  · rintro ⟨π, hπ, rfl⟩
    refine ⟨discreteProbOfSimplexWeight hπ, ?_⟩
    congr 1
    ext r
    simp only [Set.mem_image, expectedRev_discreteProbOfSimplexWeight hπ]

/-- On a finite price set `P`, measure-valued parametric RRPO coincides with simplex-valued
parametric RRPO-D. -/
theorem rrpoParamValue_finset_eq_rrpoDiscreteValue {E Θ : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] (P : Finset E) (U : Set Θ) (R : E → Θ → ℝ) :
    rrpoParamValue (P : Set E) U R = rrpoDiscreteValue P U R := by
  rw [rrpoParamValue_eq_rrpoValue_image, rrpoValue_finset_eq_rrpoDiscreteSetValue]
  simp only [rrpoDiscreteSetValue_def, rrpoDiscreteValue_def, Set.image_image]

/-! ### Extremal bounds for expected revenue -/

/-- Expected revenue of an integrable function bounded above on `P` cannot exceed its supremum
over `P`. -/
theorem expectedRev_le_sSup {E : Type*} [MeasurableSpace E] {P : Set E}
    (F : ProbabilityMeasure P) {g : E → ℝ} (hBdd : BddAbove (g '' P))
    (hInt : Integrable (fun x : P ↦ g x.1) (F : Measure P)) :
    expectedRev F g ≤ sSup (g '' P) := by
  rw [expectedRev_def]
  have hle : ∀ x : P, g x.1 ≤ sSup (g '' P) := fun x ↦ le_csSup hBdd ⟨x.1, x.2, rfl⟩
  calc
    ∫ x : P, g x.1 ∂(F : Measure P)
      ≤ ∫ _ : P, sSup (g '' P) ∂(F : Measure P) :=
        integral_mono hInt (integrable_const _) hle
    _ = sSup (g '' P) := by
        rw [integral_const, probReal_univ, one_smul]

/-- Maximizing expected revenue over all probability measures on `P` equals maximizing deterministic
revenue over `P`, provided `g` is bounded above on `P` and integrable under every probability
measure on `P`. -/
theorem sSup_expectedRev_eq_sSup_of_integrable {E : Type*} [MeasurableSpace E] {P : Set E}
    [MeasurableSingletonClass P] (hP : P.Nonempty) {g : E → ℝ} (hBdd : BddAbove (g '' P))
    (hInt : ∀ F : ProbabilityMeasure P, Integrable (fun x : P ↦ g x.1) (F : Measure P)) :
    sSup ((fun F : ProbabilityMeasure P ↦ expectedRev F g) '' Set.univ) = sSup (g '' P) := by
  have hBddExp : BddAbove ((fun F : ProbabilityMeasure P ↦ expectedRev F g) '' Set.univ) := by
    refine ⟨sSup (g '' P), ?_⟩
    rintro _ ⟨F, _, rfl⟩
    exact expectedRev_le_sSup F hBdd (hInt F)
  rcases hP with ⟨p₀, hp₀⟩
  have hneExp : ((fun F : ProbabilityMeasure P ↦ expectedRev F g) '' Set.univ).Nonempty :=
    ⟨expectedRev (diracProb ⟨p₀, hp₀⟩) g, diracProb ⟨p₀, hp₀⟩, Set.mem_univ _, rfl⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le hneExp ?_
    rintro _ ⟨F, _, rfl⟩
    exact expectedRev_le_sSup F hBdd (hInt F)
  · refine csSup_le ⟨g p₀, p₀, hp₀, rfl⟩ ?_
    rintro _ ⟨p, hp, rfl⟩
    rw [← expectedRev_diracProb ⟨p, hp⟩ g]
    exact le_csSup hBddExp ⟨diracProb ⟨p, hp⟩, Set.mem_univ _, rfl⟩

/-- On a nonempty compact price set `P`, maximizing expected revenue of a continuous function `g`
over all probability measures on `P` equals its deterministic supremum on `P`. -/
theorem sSup_expectedRev_eq_sSup {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {P : Set E} [MeasurableSingletonClass P]
    (hP : P.Nonempty) (hPc : IsCompact P) {g : E → ℝ} (hg : ContinuousOn g P) :
    sSup ((fun F : ProbabilityMeasure P ↦ expectedRev F g) '' Set.univ) = sSup (g '' P) := by
  have hBdd : BddAbove (g '' P) := (hPc.image_of_continuousOn hg).bddAbove
  have hcont : Continuous (fun x : P ↦ g x.1) := hg.domRestrict
  have : CompactSpace P := isCompact_iff_compactSpace.mp hPc
  refine sSup_expectedRev_eq_sSup_of_integrable hP hBdd fun F ↦ ?_
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end OptimizationValues

end Papers.arxiv_2306_09659
