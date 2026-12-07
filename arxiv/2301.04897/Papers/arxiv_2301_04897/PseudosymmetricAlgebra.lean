module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Absos Ali Shaikh, Faizuddin Ahmed, Biswa
   Ranjan Datta, "Geometrical Properties of a Point-like Global Monopole Spacetime",
   arXiv:2301.04897 (v2), https://arxiv.org/abs/2301.04897v2. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_04897.Spacetime
public import Papers.arxiv_2301_04897.EinsteinAndTensors
public import PaperLib.Geometry.PseudoRiemannian.Conformal.WeylCurvature
public import PaperLib.Geometry.PseudoRiemannian.Pseudosymmetry
public import PaperLib.Geometry.PseudoRiemannian.RecurrentCurvature
public import PaperLib.Geometry.Riemannian.Pseudosymmetry

/-!
# Algebraic Pseudosymmetry Master Engine and Coordinate Displays `Z¹..Z⁸, H¹..H⁶`

Formalizes the algebraic endomorphism derivation engine for `(C, W, K, P)` and Tachibana tensors
`Q(g, ·)` and `Q(S, ·)` on PGM spacetime (`main.tex` Section 3, ll. 388–616, 675), Proposition
3.2(v) (semisymmetry `R · R = 0` and inherited Deszcz `0`-pseudosymmetry), Remark (iv) refutation
(`R · R = f • Q(S, R)` for all `f`), coordinate components of `Z¹..Z⁸` and `H¹..H⁶` (with
refutations of the `main.tex:480, 483, 485` typos in `Z⁵` and `main.tex:537` vs `539` in `Z⁸`),
and Propositions 3.3–3.5 (with `-I_R` sign refutations).
-/

public section

namespace Papers.arxiv_2301_04897

open Bundle CovariantDerivative LinearMap LinearMap.BilinForm Manifold Set TauCeti.Manifold
open LinearMap (BilinForm)
open scoped BigOperators ContDiff Manifold Topology

noncomputable section

/-! ### 1. Algebraic Master Derivation Engine (`pgmA00`, `pgmA11`, `pgmA01`) -/

private def pgmA00 (α : ℝ) (hα : α ≠ 0) (x : pgmOpen)
    (a b : TangentSpace 𝓘(ℝ, PgmModel) x) :
    TangentSpace 𝓘(ℝ, PgmModel) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, PgmModel) x :=
  (pgmMetric α hα x).toBilinForm.wedgeEndo (pgmProj0 x a) (pgmProj0 x b)

private def pgmA11 (α : ℝ) (hα : α ≠ 0) (x : pgmOpen)
    (a b : TangentSpace 𝓘(ℝ, PgmModel) x) :
    TangentSpace 𝓘(ℝ, PgmModel) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, PgmModel) x :=
  (pgmMetric α hα x).toBilinForm.wedgeEndo (pgmProj1 x a) (pgmProj1 x b)

private def pgmA01 (α : ℝ) (hα : α ≠ 0) (x : pgmOpen)
    (a b : TangentSpace 𝓘(ℝ, PgmModel) x) :
    TangentSpace 𝓘(ℝ, PgmModel) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, PgmModel) x :=
  (pgmMetric α hα x).toBilinForm.wedgeEndo (pgmProj0 x a) (pgmProj1 x b) +
    (pgmMetric α hα x).toBilinForm.wedgeEndo (pgmProj1 x a) (pgmProj0 x b)

private lemma wedgeEndo_pgmMetric_eq_add (α : ℝ) (hα : α ≠ 0) (x : pgmOpen)
    (a b : TangentSpace 𝓘(ℝ, PgmModel) x) :
    (pgmMetric α hα x).toBilinForm.wedgeEndo a b =
      pgmA00 α hα x a b + pgmA11 α hα x a b + pgmA01 α hα x a b := by
  conv_lhs => rw [← pgmProj0_add_pgmProj1_apply x a, ← pgmProj0_add_pgmProj1_apply x b]
  simp only [wedgeEndo_add_left, wedgeEndo_add_right, pgmA00, pgmA11, pgmA01]; abel

private lemma pgmA00_skew (α : ℝ) (hα : α ≠ 0) (x : pgmOpen)
    (a b u v : TangentSpace 𝓘(ℝ, PgmModel) x) :
    pgmMetric α hα x (pgmA00 α hα x a b u) v +
      pgmMetric α hα x u (pgmA00 α hα x a b v) = 0 :=
  ((pgmMetric α hα).symm x).wedgeEndo_skew (pgmProj0 x a) (pgmProj0 x b) u v

private lemma pgmA11_skew (α : ℝ) (hα : α ≠ 0) (x : pgmOpen)
    (a b u v : TangentSpace 𝓘(ℝ, PgmModel) x) :
    pgmMetric α hα x (pgmA11 α hα x a b u) v +
      pgmMetric α hα x u (pgmA11 α hα x a b v) = 0 :=
  ((pgmMetric α hα).symm x).wedgeEndo_skew (pgmProj1 x a) (pgmProj1 x b) u v

private lemma endoDeriv02_pgmA00_pgmBilin0 (α : ℝ) (hα : α ≠ 0) (x : pgmOpen)
    (a b : TangentSpace 𝓘(ℝ, PgmModel) x) :
    LinearMap.endoDeriv02 (pgmA00 α hα x a b) (pgmBilin0 α hα x) = 0 := by
  ext u v
  simp only [LinearMap.endoDeriv02_apply, pgmA00, wedgeEndo_apply, pgmBilin0_eq_coord,
    pgmMetric_apply, ContinuousLinearMap.toBilinForm_apply, pgmProj0_apply, map_sub, map_smul,
    map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply,
    pgmCoordForm_pgmCoordVec, Fin.reduceEq, ↓reduceIte, smul_eq_mul, LinearMap.zero_apply]
  ring

private lemma endoDeriv02_pgmA11_pgmBilin0 (α : ℝ) (hα : α ≠ 0) (x : pgmOpen)
    (a b : TangentSpace 𝓘(ℝ, PgmModel) x) :
    LinearMap.endoDeriv02 (pgmA11 α hα x a b) (pgmBilin0 α hα x) = 0 := by
  ext u v
  simp only [LinearMap.endoDeriv02_apply, pgmA11, wedgeEndo_apply, map_sub, map_smul,
    LinearMap.sub_apply, LinearMap.smul_apply, pgmBilin0_apply, pgmProj0_pgmProj1, map_zero,
    _root_.zero_apply, LinearMap.zero_apply, smul_zero, sub_self, neg_zero]

private lemma endoDeriv02_pgmA00_pgmBilin1 (α : ℝ) (hα : α ≠ 0) (x : pgmOpen)
    (a b : TangentSpace 𝓘(ℝ, PgmModel) x) :
    LinearMap.endoDeriv02 (pgmA00 α hα x a b) (pgmBilin1 α hα x) = 0 := by
  ext u v
  simp only [LinearMap.endoDeriv02_apply, pgmA00, wedgeEndo_apply, map_sub, map_smul,
    LinearMap.sub_apply, LinearMap.smul_apply, pgmBilin1_apply, pgmProj1_pgmProj0, map_zero,
    _root_.zero_apply, LinearMap.zero_apply, smul_zero, sub_self, neg_zero]

private lemma endoDeriv02_pgmA11_pgmBilin1 (α : ℝ) (hα : α ≠ 0) (x : pgmOpen)
    (a b : TangentSpace 𝓘(ℝ, PgmModel) x) :
    LinearMap.endoDeriv02 (pgmA11 α hα x a b) (pgmBilin1 α hα x) = 0 := by
  have hg : LinearMap.endoDeriv02 (pgmA11 α hα x a b) (pgmMetric α hα x).toBilinForm = 0 :=
    LinearMap.endoDeriv02_eq_zero_of_skew (pgmA11_skew α hα x a b)
  rw [← pgmBilin0_add_pgmBilin1 α hα x, LinearMap.endoDeriv02_add_right,
    endoDeriv02_pgmA11_pgmBilin0, zero_add] at hg
  exact hg

/-- Pointwise scalar evaluation of the lowered `(0, 4)` Weyl tensor on PGM spacetime. -/
theorem weylTensor_pgmMetric_apply (α : ℝ) (hα : α ≠ 0) (x : pgmOpen)
    (u₁ u₂ u₃ u₄ : TangentSpace 𝓘(ℝ, PgmModel) x) :
    (pgmMetric α hα).weylTensor (pgmMetric α hα).leviCivitaConnection x u₁ u₂ u₃ u₄ =
      ((1 - α ^ 2) / (6 * pgmR x ^ 2)) *
        (kulkarniNomizu (pgmBilin1 α hα x) (pgmBilin1 α hα x) u₁ u₂ u₃ u₄ +
          kulkarniNomizu (pgmBilin0 α hα x) (pgmBilin0 α hα x) u₁ u₂ u₃ u₄ -
          kulkarniNomizu (pgmBilin0 α hα x) (pgmBilin1 α hα x) u₁ u₂ u₃ u₄) := by
  simp only [ContMDiffNondegenerateMetric.weylTensor_apply,
    riemannTensor_pgmMetric_eq_kulkarniNomizu, schoutenTensor_pgmMetric,
    ← pgmBilin0_add_pgmBilin1 α hα x, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.sub_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, kulkarniNomizu_apply]
  ring

/-- Pointwise scalar evaluation of the lowered `(0, 4)` concircular tensor on PGM spacetime. -/
theorem concircularTensor_pgmMetric_apply (α : ℝ) (hα : α ≠ 0) (x : pgmOpen)
    (u₁ u₂ u₃ u₄ : TangentSpace 𝓘(ℝ, PgmModel) x) :
    (pgmMetric α hα).concircularTensor (pgmMetric α hα).leviCivitaConnection x u₁ u₂ u₃ u₄ =
      ((1 - α ^ 2) / (12 * pgmR x ^ 2)) *
        (5 * kulkarniNomizu (pgmBilin1 α hα x) (pgmBilin1 α hα x) u₁ u₂ u₃ u₄ -
          kulkarniNomizu (pgmBilin0 α hα x) (pgmBilin0 α hα x) u₁ u₂ u₃ u₄ -
          2 * kulkarniNomizu (pgmBilin0 α hα x) (pgmBilin1 α hα x) u₁ u₂ u₃ u₄) := by
  have hfin : Module.finrank ℝ (TangentSpace 𝓘(ℝ, PgmModel) x) = 4 := by
    rw [Module.finrank_eq_card_basis (pgmCoordBasis x), Fintype.card_fin]
  simp only [ContMDiffNondegenerateMetric.concircularTensor_apply,
    riemannTensor_pgmMetric_eq_kulkarniNomizu, scalarCurvature_pgmMetric, hfin,
    ← pgmBilin0_add_pgmBilin1 α hα x, LinearMap.smul_apply, LinearMap.add_apply,
    smul_eq_mul, kulkarniNomizu_apply]
  ring

private lemma endoDeriv04_kulkarniNomizu_eq_zero_of (x : pgmOpen)
    {A : TangentSpace 𝓘(ℝ, PgmModel) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, PgmModel) x}
    {h k : BilinForm ℝ (TangentSpace 𝓘(ℝ, PgmModel) x)}
    (hh : LinearMap.endoDeriv02 A h = 0) (hk : LinearMap.endoDeriv02 A k = 0) :
    LinearMap.endoDeriv04 A (kulkarniNomizu h k) = 0 := by
  have h0 (a b) : -h (A a) b - h a (A b) = 0 := by
    simpa only [LinearMap.endoDeriv02_apply, LinearMap.zero_apply] using LinearMap.congr_fun₂ hh a b
  have k0 (a b) : -k (A a) b - k a (A b) = 0 := by
    simpa only [LinearMap.endoDeriv02_apply, LinearMap.zero_apply] using LinearMap.congr_fun₂ hk a b
  ext u₁ u₂ u₃ u₄
  simp only [LinearMap.endoDeriv04_apply, LinearMap.zero_apply, kulkarniNomizu_apply]
  linear_combination k u₂ u₃ * h0 u₁ u₄ + h u₁ u₄ * k0 u₂ u₃ +
    k u₁ u₄ * h0 u₂ u₃ + h u₂ u₃ * k0 u₁ u₄ -
    k u₂ u₄ * h0 u₁ u₃ - h u₁ u₃ * k0 u₂ u₄ -
    k u₁ u₃ * h0 u₂ u₄ - h u₂ u₄ * k0 u₁ u₃

private lemma endoDeriv04_kulkarniNomizu_eval (x : pgmOpen)
    {A : TangentSpace 𝓘(ℝ, PgmModel) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, PgmModel) x}
    {h k : BilinForm ℝ (TangentSpace 𝓘(ℝ, PgmModel) x)}
    (hh : LinearMap.endoDeriv02 A h = 0) (hk : LinearMap.endoDeriv02 A k = 0)
    (u₁ u₂ u₃ u₄ : TangentSpace 𝓘(ℝ, PgmModel) x) :
    -(kulkarniNomizu h k (A u₁) u₂ u₃ u₄) - kulkarniNomizu h k u₁ (A u₂) u₃ u₄ -
      kulkarniNomizu h k u₁ u₂ (A u₃) u₄ - kulkarniNomizu h k u₁ u₂ u₃ (A u₄) = 0 := by
  have heq := endoDeriv04_kulkarniNomizu_eq_zero_of x hh hk
  simpa only [LinearMap.endoDeriv04_apply, LinearMap.zero_apply] using LinearMap.congr_fun
    (LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun heq u₁) u₂) u₃) u₄

private lemma endoDeriv04_riemann_eq_zero_of (α : ℝ) (hα : α ≠ 0) (x : pgmOpen)
    {A : TangentSpace 𝓘(ℝ, PgmModel) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, PgmModel) x}
    (h1 : LinearMap.endoDeriv02 A (pgmBilin1 α hα x) = 0) :
    LinearMap.endoDeriv04 A
      ((pgmMetric α hα).riemannTensor (pgmMetric α hα).leviCivitaConnection x) = 0 := by
  rw [riemannTensor_pgmMetric_eq_kulkarniNomizu, LinearMap.endoDeriv04_smul_right,
    endoDeriv04_kulkarniNomizu_eq_zero_of x h1 h1, smul_zero]

private lemma endoDeriv04_weyl_eq_zero_of (α : ℝ) (hα : α ≠ 0) (x : pgmOpen)
    {A : TangentSpace 𝓘(ℝ, PgmModel) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, PgmModel) x}
    (h0 : LinearMap.endoDeriv02 A (pgmBilin0 α hα x) = 0)
    (h1 : LinearMap.endoDeriv02 A (pgmBilin1 α hα x) = 0) :
    LinearMap.endoDeriv04 A
      ((pgmMetric α hα).weylTensor (pgmMetric α hα).leviCivitaConnection x) = 0 := by
  ext u₁ u₂ u₃ u₄
  simp only [LinearMap.endoDeriv04_apply, LinearMap.zero_apply, weylTensor_pgmMetric_apply]
  linear_combination ((1 - α ^ 2) / (6 * pgmR x ^ 2)) *
    (endoDeriv04_kulkarniNomizu_eval x h1 h1 u₁ u₂ u₃ u₄ +
      endoDeriv04_kulkarniNomizu_eval x h0 h0 u₁ u₂ u₃ u₄ -
      endoDeriv04_kulkarniNomizu_eval x h0 h1 u₁ u₂ u₃ u₄)

private lemma endoDeriv04_concircular_eq_zero_of (α : ℝ) (hα : α ≠ 0) (x : pgmOpen)
    {A : TangentSpace 𝓘(ℝ, PgmModel) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, PgmModel) x}
    (h0 : LinearMap.endoDeriv02 A (pgmBilin0 α hα x) = 0)
    (h1 : LinearMap.endoDeriv02 A (pgmBilin1 α hα x) = 0) :
    LinearMap.endoDeriv04 A
      ((pgmMetric α hα).concircularTensor (pgmMetric α hα).leviCivitaConnection x) = 0 := by
  ext u₁ u₂ u₃ u₄
  simp only [LinearMap.endoDeriv04_apply, LinearMap.zero_apply, concircularTensor_pgmMetric_apply]
  linear_combination ((1 - α ^ 2) / (12 * pgmR x ^ 2)) *
    (5 * endoDeriv04_kulkarniNomizu_eval x h1 h1 u₁ u₂ u₃ u₄ -
      endoDeriv04_kulkarniNomizu_eval x h0 h0 u₁ u₂ u₃ u₄ -
      2 * endoDeriv04_kulkarniNomizu_eval x h0 h1 u₁ u₂ u₃ u₄)

private lemma endoDeriv04_conharmonic_eq_zero_of (α : ℝ) (hα : α ≠ 0) (x : pgmOpen)
    {A : TangentSpace 𝓘(ℝ, PgmModel) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, PgmModel) x}
    (h0 : LinearMap.endoDeriv02 A (pgmBilin0 α hα x) = 0)
    (h1 : LinearMap.endoDeriv02 A (pgmBilin1 α hα x) = 0) :
    LinearMap.endoDeriv04 A
      ((pgmMetric α hα).conharmonicTensor (pgmMetric α hα).leviCivitaConnection x) = 0 := by
  rw [conharmonicTensor_pgmMetric, LinearMap.endoDeriv04_smul_right,
    endoDeriv04_kulkarniNomizu_eq_zero_of x h0 h1, smul_zero]

private lemma endoDeriv04_projective_eq_zero_of (α : ℝ) (hα : α ≠ 0) (x : pgmOpen)
    {A : TangentSpace 𝓘(ℝ, PgmModel) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, PgmModel) x}
    (h0 : LinearMap.endoDeriv02 A (pgmBilin0 α hα x) = 0)
    (h1 : LinearMap.endoDeriv02 A (pgmBilin1 α hα x) = 0) :
    LinearMap.endoDeriv04 A
      ((pgmMetric α hα).projectiveTensor (pgmMetric α hα).leviCivitaConnection x) = 0 := by
  let g := pgmMetric α hα
  let cov := g.leviCivitaConnection
  have hg : LinearMap.endoDeriv02 A (g x).toBilinForm = 0 := by
    rw [← pgmBilin0_add_pgmBilin1 α hα x, LinearMap.endoDeriv02_add_right, h0, h1, add_zero]
  have hS : LinearMap.endoDeriv02 A (cov.ricciTensor x) = 0 := by
    rw [ricciTensor_pgmMetric_eq, LinearMap.endoDeriv02_smul_right, h1, smul_zero]
  have hR : LinearMap.endoDeriv04 A (g.riemannTensor cov x) = 0 :=
    endoDeriv04_riemann_eq_zero_of α hα x h1
  have hdim : ((Module.finrank ℝ PgmModel : ℝ) - 1)⁻¹ = 1 / 3 := by
    rw [Module.finrank_eq_card_basis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis,
      Fintype.card_fin]
    norm_num
  ext u₁ u₂ u₃ u₄
  have hr0 := LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun
    (LinearMap.congr_fun hR u₁) u₂) u₃) u₄
  have hs23 := LinearMap.congr_fun₂ hS u₂ u₃
  have hs13 := LinearMap.congr_fun₂ hS u₁ u₃
  have hg14 := LinearMap.congr_fun₂ hg u₁ u₄
  have hg24 := LinearMap.congr_fun₂ hg u₂ u₄
  simp only [LinearMap.endoDeriv04_apply, LinearMap.endoDeriv02_apply, LinearMap.zero_apply,
    ContinuousLinearMap.toBilinForm_apply] at hr0 hs23 hs13 hg14 hg24 ⊢
  simp only [ContMDiffNondegenerateMetric.projectiveTensor_apply, hdim]
  linear_combination hr0 - (1 / 3 : ℝ) * (hs23 * g x u₁ u₄ + cov.ricciTensor x u₂ u₃ * hg14 -
    hs13 * g x u₂ u₄ - cov.ricciTensor x u₁ u₃ * hg24)

private lemma pgmMetric_pgmA00_apply (α : ℝ) (hα : α ≠ 0) (x : pgmOpen)
    (a b u v : TangentSpace 𝓘(ℝ, PgmModel) x) :
    2 * pgmMetric α hα x (pgmA00 α hα x a b u) v =
      kulkarniNomizu (pgmBilin0 α hα x) (pgmBilin0 α hα x) a b u v := by
  simp only [pgmA00, wedgeEndo_apply, kulkarniNomizu_apply, ContinuousLinearMap.toBilinForm_apply,
    pgmMetric_apply, pgmBilin0_eq_coord, pgmProj0_apply, map_sub, map_smul, map_add,
    LinearMap.smul_apply, LinearMap.add_apply, _root_.sub_apply, _root_.smul_apply,
    _root_.add_apply, pgmCoordForm_pgmCoordVec, Fin.reduceEq, ↓reduceIte, smul_eq_mul]
  ring

private lemma pgmMetric_pgmA11_apply (α : ℝ) (hα : α ≠ 0) (x : pgmOpen)
    (a b u v : TangentSpace 𝓘(ℝ, PgmModel) x) :
    2 * pgmMetric α hα x (pgmA11 α hα x a b u) v =
      kulkarniNomizu (pgmBilin1 α hα x) (pgmBilin1 α hα x) a b u v := by
  simp only [pgmA11, wedgeEndo_apply, kulkarniNomizu_apply, ContinuousLinearMap.toBilinForm_apply,
    pgmMetric_apply, pgmBilin1_eq_coord, pgmProj1_apply, map_sub, map_smul, map_add,
    LinearMap.smul_apply, LinearMap.add_apply, _root_.sub_apply, _root_.smul_apply,
    _root_.add_apply, pgmCoordForm_pgmCoordVec, Fin.reduceEq, ↓reduceIte, smul_eq_mul]
  ring

private lemma pgmMetric_pgmA01_apply (α : ℝ) (hα : α ≠ 0) (x : pgmOpen)
    (a b u v : TangentSpace 𝓘(ℝ, PgmModel) x) :
    pgmMetric α hα x (pgmA01 α hα x a b u) v =
      kulkarniNomizu (pgmBilin0 α hα x) (pgmBilin1 α hα x) a b u v := by
  simp only [pgmA01, LinearMap.add_apply, wedgeEndo_apply, kulkarniNomizu_apply,
    ContinuousLinearMap.toBilinForm_apply, pgmMetric_apply, pgmBilin0_eq_coord,
    pgmBilin1_eq_coord, pgmProj0_apply, pgmProj1_apply, map_add, map_sub, map_smul,
    LinearMap.smul_apply, _root_.sub_apply, _root_.smul_apply, _root_.add_apply,
    pgmCoordForm_pgmCoordVec, Fin.reduceEq, ↓reduceIte, smul_eq_mul]
  ring

private lemma weylEndo_pgmMetric_eq (α : ℝ) (hα : α ≠ 0) (x : pgmOpen)
    (a b : TangentSpace 𝓘(ℝ, PgmModel) x) :
    (pgmMetric α hα).weylEndo (pgmMetric α hα).leviCivitaConnection x a b =
      ((1 - α ^ 2) / (6 * pgmR x ^ 2)) •
        ((2 : ℝ) • pgmA11 α hα x a b + (2 : ℝ) • pgmA00 α hα x a b - pgmA01 α hα x a b) := by
  ext u; rw [← sub_eq_zero]; refine ((pgmMetric α hα).nondegenerate x).1 _ fun v ↦ ?_
  rw [ContinuousLinearMap.toBilinForm_apply, map_sub, _root_.sub_apply,
    ContMDiffNondegenerateMetric.apply_weylEndo_eq_weylTensor, weylTensor_pgmMetric_apply]
  simp only [map_smul, map_add, map_sub, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.sub_apply, _root_.smul_apply, _root_.add_apply, _root_.sub_apply, smul_eq_mul]
  linear_combination -((1 - α ^ 2) / (6 * pgmR x ^ 2)) *
    (pgmMetric_pgmA11_apply α hα x a b u v + pgmMetric_pgmA00_apply α hα x a b u v -
      pgmMetric_pgmA01_apply α hα x a b u v)

private lemma concircularEndo_pgmMetric_eq (α : ℝ) (hα : α ≠ 0) (x : pgmOpen)
    (a b : TangentSpace 𝓘(ℝ, PgmModel) x) :
    (pgmMetric α hα).concircularEndo (pgmMetric α hα).leviCivitaConnection x a b =
      ((1 - α ^ 2) / (6 * pgmR x ^ 2)) •
        ((5 : ℝ) • pgmA11 α hα x a b - pgmA00 α hα x a b - pgmA01 α hα x a b) := by
  ext u; rw [← sub_eq_zero]; refine ((pgmMetric α hα).nondegenerate x).1 _ fun v ↦ ?_
  rw [ContinuousLinearMap.toBilinForm_apply, map_sub, _root_.sub_apply,
    ContMDiffNondegenerateMetric.apply_concircularEndo_eq_concircularTensor,
    concircularTensor_pgmMetric_apply]
  simp only [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
    _root_.smul_apply, _root_.sub_apply, smul_eq_mul]
  linear_combination -((1 - α ^ 2) / (12 * pgmR x ^ 2)) *
    (5 * pgmMetric_pgmA11_apply α hα x a b u v - pgmMetric_pgmA00_apply α hα x a b u v -
      2 * pgmMetric_pgmA01_apply α hα x a b u v)

private lemma conharmonicEndo_pgmMetric_eq (α : ℝ) (hα : α ≠ 0) (x : pgmOpen)
    (a b : TangentSpace 𝓘(ℝ, PgmModel) x) :
    (pgmMetric α hα).conharmonicEndo (pgmMetric α hα).leviCivitaConnection x a b =
      -((1 - α ^ 2) / (2 * pgmR x ^ 2)) • pgmA01 α hα x a b := by
  ext u; rw [← sub_eq_zero]; refine ((pgmMetric α hα).nondegenerate x).1 _ fun v ↦ ?_
  rw [ContinuousLinearMap.toBilinForm_apply, map_sub, _root_.sub_apply,
    ContMDiffNondegenerateMetric.apply_conharmonicEndo_eq_conharmonicTensor,
    conharmonicTensor_pgmMetric]
  simp only [map_smul, LinearMap.smul_apply, _root_.smul_apply, smul_eq_mul]
  linear_combination ((1 - α ^ 2) / (2 * pgmR x ^ 2)) * pgmMetric_pgmA01_apply α hα x a b u v

private lemma projectiveCurvature_pgmMetric_eq (α : ℝ) (hα : α ≠ 0) (x : pgmOpen)
    (a b : TangentSpace 𝓘(ℝ, PgmModel) x) :
    (pgmMetric α hα).leviCivitaConnection.projectiveCurvature x a b =
      ((1 - α ^ 2) / pgmR x ^ 2) • pgmA11 α hα x a b -
        (1 / 3 : ℝ) • LinearMap.BilinForm.wedgeEndo
          ((pgmMetric α hα).leviCivitaConnection.ricciTensor x) a b := by
  have hdim : ((Module.finrank ℝ PgmModel : ℝ) - 1)⁻¹ = 1 / 3 := by
    rw [Module.finrank_eq_card_basis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis,
      Fintype.card_fin]
    norm_num
  ext w
  simp only [CovariantDerivative.projectiveCurvature_apply, hdim, curvatureTensor_pgmMetric_eq,
    LinearMap.sub_apply, LinearMap.smul_apply, wedgeEndo_apply, pgmA11]

private lemma endoDeriv04_weyl_alg {V : Type*} [AddCommGroup V] [Module ℝ V]
    {A0 A1 A01 : V →ₗ[ℝ] V} {Z : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    (h0 : LinearMap.endoDeriv04 A0 Z = 0) (h1 : LinearMap.endoDeriv04 A1 Z = 0) (c : ℝ) :
    LinearMap.endoDeriv04 (c • ((2 : ℝ) • A1 + (2 : ℝ) • A0 - A01)) Z =
      (-c) • LinearMap.endoDeriv04 (A0 + A1 + A01) Z := by
  have hL : c • ((2 : ℝ) • A1 + (2 : ℝ) • A0 - A01) =
      (2 * c) • A1 + (2 * c) • A0 + (-c) • A01 := by
    ext v; simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply]; module
  simp only [hL, LinearMap.endoDeriv04_add_left, LinearMap.endoDeriv04_smul_left, h0, h1,
    smul_zero, zero_add]

private lemma endoDeriv04_concirc_alg {V : Type*} [AddCommGroup V] [Module ℝ V]
    {A0 A1 A01 : V →ₗ[ℝ] V} {Z : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    (h0 : LinearMap.endoDeriv04 A0 Z = 0) (h1 : LinearMap.endoDeriv04 A1 Z = 0) (c : ℝ) :
    LinearMap.endoDeriv04 (c • ((5 : ℝ) • A1 - A0 - A01)) Z =
      (-c) • LinearMap.endoDeriv04 (A0 + A1 + A01) Z := by
  have hL : c • ((5 : ℝ) • A1 - A0 - A01) = (5 * c) • A1 + (-c) • A0 + (-c) • A01 := by
    ext v; simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply]; module
  simp only [hL, LinearMap.endoDeriv04_add_left, LinearMap.endoDeriv04_smul_left, h0, h1,
    smul_zero, zero_add]

private lemma endoDeriv04_conharm_alg {V : Type*} [AddCommGroup V] [Module ℝ V]
    {A0 A1 A01 : V →ₗ[ℝ] V} {Z : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    (h0 : LinearMap.endoDeriv04 A0 Z = 0) (h1 : LinearMap.endoDeriv04 A1 Z = 0) (c : ℝ) :
    LinearMap.endoDeriv04 (-c • A01) Z = (-c) • LinearMap.endoDeriv04 (A0 + A1 + A01) Z := by
  simp only [LinearMap.endoDeriv04_add_left, LinearMap.endoDeriv04_smul_left, h0, h1, zero_add]

private lemma endoDeriv04_proj_alg {V : Type*} [AddCommGroup V] [Module ℝ V]
    {A1 AS : V →ₗ[ℝ] V} {Z : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    (h1 : LinearMap.endoDeriv04 A1 Z = 0) (c : ℝ) :
    LinearMap.endoDeriv04 (c • A1 - (1 / 3 : ℝ) • AS) Z =
      -(1 / 3 : ℝ) • LinearMap.endoDeriv04 AS Z := by
  have hL : c • A1 - (1 / 3 : ℝ) • AS = c • A1 + (-(1 / 3 : ℝ)) • AS := by
    ext v; simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply]; module
  simp only [hL, LinearMap.endoDeriv04_add_left, LinearMap.endoDeriv04_smul_left, h1, smul_zero,
    zero_add]

private lemma endoDeriv02_weyl_alg {V : Type*} [AddCommGroup V] [Module ℝ V]
    {A0 A1 A01 : V →ₗ[ℝ] V} {S : BilinForm ℝ V}
    (h0 : LinearMap.endoDeriv02 A0 S = 0) (h1 : LinearMap.endoDeriv02 A1 S = 0) (c : ℝ) :
    LinearMap.endoDeriv02 (c • ((2 : ℝ) • A1 + (2 : ℝ) • A0 - A01)) S =
      (-c) • LinearMap.endoDeriv02 (A0 + A1 + A01) S := by
  simp only [LinearMap.endoDeriv02_add_left, LinearMap.endoDeriv02_sub_left,
    LinearMap.endoDeriv02_smul_left, h0, h1, smul_zero, add_zero, zero_add]
  ext; simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.zero_apply, smul_eq_mul]
  ring

private lemma endoDeriv02_concirc_alg {V : Type*} [AddCommGroup V] [Module ℝ V]
    {A0 A1 A01 : V →ₗ[ℝ] V} {S : BilinForm ℝ V}
    (h0 : LinearMap.endoDeriv02 A0 S = 0) (h1 : LinearMap.endoDeriv02 A1 S = 0) (c : ℝ) :
    LinearMap.endoDeriv02 (c • ((5 : ℝ) • A1 - A0 - A01)) S =
      (-c) • LinearMap.endoDeriv02 (A0 + A1 + A01) S := by
  simp only [LinearMap.endoDeriv02_add_left, LinearMap.endoDeriv02_sub_left,
    LinearMap.endoDeriv02_smul_left, h0, h1, smul_zero, zero_add]
  ext; simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.zero_apply, smul_eq_mul]
  ring

private lemma endoDeriv02_conharm_alg {V : Type*} [AddCommGroup V] [Module ℝ V]
    {A0 A1 A01 : V →ₗ[ℝ] V} {S : BilinForm ℝ V}
    (h0 : LinearMap.endoDeriv02 A0 S = 0) (h1 : LinearMap.endoDeriv02 A1 S = 0) (c : ℝ) :
    LinearMap.endoDeriv02 (-c • A01) S = (-c) • LinearMap.endoDeriv02 (A0 + A1 + A01) S := by
  simp only [LinearMap.endoDeriv02_add_left, LinearMap.endoDeriv02_smul_left, h0, h1, zero_add]

private lemma endoDeriv02_proj_alg {V : Type*} [AddCommGroup V] [Module ℝ V]
    {A1 AS : V →ₗ[ℝ] V} {S : BilinForm ℝ V}
    (h1 : LinearMap.endoDeriv02 A1 S = 0) (c : ℝ) :
    LinearMap.endoDeriv02 (c • A1 - (1 / 3 : ℝ) • AS) S =
      -(1 / 3 : ℝ) • LinearMap.endoDeriv02 AS S := by
  simp only [LinearMap.endoDeriv02_sub_left, LinearMap.endoDeriv02_smul_left, h1, smul_zero]
  ext; simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.zero_apply, smul_eq_mul]
  ring

private lemma endoDeriv04_master_C_W_K (α : ℝ) (hα : α ≠ 0) (x : pgmOpen)
    (Z : TangentSpace 𝓘(ℝ, PgmModel) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, PgmModel) x →ₗ[ℝ]
      TangentSpace 𝓘(ℝ, PgmModel) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, PgmModel) x →ₗ[ℝ] ℝ)
    (h0 : ∀ a b, LinearMap.endoDeriv04 (pgmA00 α hα x a b) Z = 0)
    (h1 : ∀ a b, LinearMap.endoDeriv04 (pgmA11 α hα x a b) Z = 0) :
    (pgmMetric α hα x).toBilinForm.IsPseudosymmetric04
        ((pgmMetric α hα).weylEndo (pgmMetric α hα).leviCivitaConnection x)
        Z ((-1 + α ^ 2) / (6 * pgmR x ^ 2)) ∧
      (pgmMetric α hα x).toBilinForm.IsPseudosymmetric04
        ((pgmMetric α hα).concircularEndo (pgmMetric α hα).leviCivitaConnection x)
        Z ((-1 + α ^ 2) / (6 * pgmR x ^ 2)) ∧
      (pgmMetric α hα x).toBilinForm.IsPseudosymmetric04
        ((pgmMetric α hα).conharmonicEndo (pgmMetric α hα).leviCivitaConnection x)
        Z ((-1 + α ^ 2) / (2 * pgmR x ^ 2)) := by
  simp only [isPseudosymmetric04_iff]
  refine ⟨fun a b ↦ ?_, fun a b ↦ ?_, fun a b ↦ ?_⟩
  · rw [weylEndo_pgmMetric_eq, endoDeriv04_weyl_alg (h0 a b) (h1 a b),
      ← wedgeEndo_pgmMetric_eq_add, ← tachibana04_def]
    congr 1; ring
  · rw [concircularEndo_pgmMetric_eq, endoDeriv04_concirc_alg (h0 a b) (h1 a b),
      ← wedgeEndo_pgmMetric_eq_add, ← tachibana04_def]
    congr 1; ring
  · rw [conharmonicEndo_pgmMetric_eq, endoDeriv04_conharm_alg (h0 a b) (h1 a b),
      ← wedgeEndo_pgmMetric_eq_add, ← tachibana04_def]
    congr 1; ring

private lemma endoDeriv02_master_C_W_K_ricci (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) :
    let g := pgmMetric α hα
    let cov := g.leviCivitaConnection
    (g x).toBilinForm.IsPseudosymmetric02 (g.weylEndo cov x) (cov.ricciTensor x)
        ((-1 + α ^ 2) / (6 * pgmR x ^ 2)) ∧
      (g x).toBilinForm.IsPseudosymmetric02 (g.concircularEndo cov x) (cov.ricciTensor x)
        ((-1 + α ^ 2) / (6 * pgmR x ^ 2)) ∧
      (g x).toBilinForm.IsPseudosymmetric02 (g.conharmonicEndo cov x) (cov.ricciTensor x)
        ((-1 + α ^ 2) / (2 * pgmR x ^ 2)) := by
  dsimp only
  have h0 (a b : TangentSpace 𝓘(ℝ, PgmModel) x) :
      LinearMap.endoDeriv02 (pgmA00 α hα x a b)
        ((pgmMetric α hα).leviCivitaConnection.ricciTensor x) = 0 := by
    rw [ricciTensor_pgmMetric_eq, LinearMap.endoDeriv02_smul_right,
      endoDeriv02_pgmA00_pgmBilin1, smul_zero]
  have h1 (a b : TangentSpace 𝓘(ℝ, PgmModel) x) :
      LinearMap.endoDeriv02 (pgmA11 α hα x a b)
        ((pgmMetric α hα).leviCivitaConnection.ricciTensor x) = 0 := by
    rw [ricciTensor_pgmMetric_eq, LinearMap.endoDeriv02_smul_right,
      endoDeriv02_pgmA11_pgmBilin1, smul_zero]
  simp only [isPseudosymmetric02_iff]
  refine ⟨fun a b ↦ ?_, fun a b ↦ ?_, fun a b ↦ ?_⟩
  · rw [weylEndo_pgmMetric_eq, endoDeriv02_weyl_alg (h0 a b) (h1 a b),
      ← wedgeEndo_pgmMetric_eq_add, ← tachibana02_def]
    congr 1; ring
  · rw [concircularEndo_pgmMetric_eq, endoDeriv02_concirc_alg (h0 a b) (h1 a b),
      ← wedgeEndo_pgmMetric_eq_add, ← tachibana02_def]
    congr 1; ring
  · rw [conharmonicEndo_pgmMetric_eq, endoDeriv02_conharm_alg (h0 a b) (h1 a b),
      ← wedgeEndo_pgmMetric_eq_add, ← tachibana02_def]
    congr 1; ring

private lemma endoDeriv04_master_P (α : ℝ) (hα : α ≠ 0) (x : pgmOpen)
    (Z : TangentSpace 𝓘(ℝ, PgmModel) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, PgmModel) x →ₗ[ℝ]
      TangentSpace 𝓘(ℝ, PgmModel) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, PgmModel) x →ₗ[ℝ] ℝ)
    (h1 : ∀ a b, LinearMap.endoDeriv04 (pgmA11 α hα x a b) Z = 0) :
    BilinForm.IsPseudosymmetric04 ((pgmMetric α hα).leviCivitaConnection.ricciTensor x)
      ((pgmMetric α hα).leviCivitaConnection.projectiveCurvature x) Z (-(1 / 3 : ℝ)) := by
  rw [isPseudosymmetric04_iff]; intro a b
  rw [projectiveCurvature_pgmMetric_eq, endoDeriv04_proj_alg (h1 a b), ← tachibana04_def]

/-! ### 2. Master Pseudosymmetry Theorems, Semisymmetry, and Remark (iv) Refutation -/

/-- Master pseudosymmetry for `(C, W, K)` acting on `Rm` (`main.tex:442`, `497`, `556`,
`577`, `587`, `598`, `I_R` signs). -/
theorem isPseudosymmetric04_endo_riemann_pgmMetric (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) :
    let g := pgmMetric α hα
    let cov := g.leviCivitaConnection
    let R := g.riemannTensor cov x
    (g x).toBilinForm.IsPseudosymmetric04 (g.weylEndo cov x) R
        ((-1 + α ^ 2) / (6 * pgmR x ^ 2)) ∧
      (g x).toBilinForm.IsPseudosymmetric04 (g.concircularEndo cov x) R
        ((-1 + α ^ 2) / (6 * pgmR x ^ 2)) ∧
      (g x).toBilinForm.IsPseudosymmetric04 (g.conharmonicEndo cov x) R
        ((-1 + α ^ 2) / (2 * pgmR x ^ 2)) :=
  endoDeriv04_master_C_W_K α hα x _
    (fun a b ↦ endoDeriv04_riemann_eq_zero_of α hα x (endoDeriv02_pgmA00_pgmBilin1 α hα x a b))
    (fun a b ↦ endoDeriv04_riemann_eq_zero_of α hα x (endoDeriv02_pgmA11_pgmBilin1 α hα x a b))

/-- Master pseudosymmetry for `(C, W, K)` acting on `Ric` (`Thm 3.1(i)(a),(ii)(a),(iii)(a)`). -/
theorem isPseudosymmetric02_endo_ricci_pgmMetric (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) :
    let g := pgmMetric α hα
    let cov := g.leviCivitaConnection
    let S := cov.ricciTensor x
    (g x).toBilinForm.IsPseudosymmetric02 (g.weylEndo cov x) S
        ((-1 + α ^ 2) / (6 * pgmR x ^ 2)) ∧
      (g x).toBilinForm.IsPseudosymmetric02 (g.concircularEndo cov x) S
        ((-1 + α ^ 2) / (6 * pgmR x ^ 2)) ∧
      (g x).toBilinForm.IsPseudosymmetric02 (g.conharmonicEndo cov x) S
        ((-1 + α ^ 2) / (2 * pgmR x ^ 2)) :=
  endoDeriv02_master_C_W_K_ricci α hα x

/-- Master pseudosymmetry for `(C, W, K)` acting on `C` (`main.tex:442`, `Thm 3.1(i)-(iii)(b)`). -/
theorem isPseudosymmetric04_endo_weyl_pgmMetric (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) :
    let g := pgmMetric α hα
    let cov := g.leviCivitaConnection
    let C := g.weylTensor cov x
    (g x).toBilinForm.IsPseudosymmetric04 (g.weylEndo cov x) C
        ((-1 + α ^ 2) / (6 * pgmR x ^ 2)) ∧
      (g x).toBilinForm.IsPseudosymmetric04 (g.concircularEndo cov x) C
        ((-1 + α ^ 2) / (6 * pgmR x ^ 2)) ∧
      (g x).toBilinForm.IsPseudosymmetric04 (g.conharmonicEndo cov x) C
        ((-1 + α ^ 2) / (2 * pgmR x ^ 2)) :=
  endoDeriv04_master_C_W_K α hα x _
    (fun a b ↦ endoDeriv04_weyl_eq_zero_of α hα x
      (endoDeriv02_pgmA00_pgmBilin0 α hα x a b) (endoDeriv02_pgmA00_pgmBilin1 α hα x a b))
    (fun a b ↦ endoDeriv04_weyl_eq_zero_of α hα x
      (endoDeriv02_pgmA11_pgmBilin0 α hα x a b) (endoDeriv02_pgmA11_pgmBilin1 α hα x a b))

/-- Master pseudosymmetry for `(C, W, K)` acting on `W` (`Thm 3.1(i)-(iii)(c)`). -/
theorem isPseudosymmetric04_endo_concircular_pgmMetric (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) :
    let g := pgmMetric α hα
    let cov := g.leviCivitaConnection
    let W := g.concircularTensor cov x
    (g x).toBilinForm.IsPseudosymmetric04 (g.weylEndo cov x) W
        ((-1 + α ^ 2) / (6 * pgmR x ^ 2)) ∧
      (g x).toBilinForm.IsPseudosymmetric04 (g.concircularEndo cov x) W
        ((-1 + α ^ 2) / (6 * pgmR x ^ 2)) ∧
      (g x).toBilinForm.IsPseudosymmetric04 (g.conharmonicEndo cov x) W
        ((-1 + α ^ 2) / (2 * pgmR x ^ 2)) :=
  endoDeriv04_master_C_W_K α hα x _
    (fun a b ↦ endoDeriv04_concircular_eq_zero_of α hα x
      (endoDeriv02_pgmA00_pgmBilin0 α hα x a b) (endoDeriv02_pgmA00_pgmBilin1 α hα x a b))
    (fun a b ↦ endoDeriv04_concircular_eq_zero_of α hα x
      (endoDeriv02_pgmA11_pgmBilin0 α hα x a b) (endoDeriv02_pgmA11_pgmBilin1 α hα x a b))

/-- Master pseudosymmetry for `(C, W, K)` acting on `P` (`Thm 3.1(i)-(iii)(d)`). -/
theorem isPseudosymmetric04_endo_projective_pgmMetric (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) :
    let g := pgmMetric α hα
    let cov := g.leviCivitaConnection
    let P := g.projectiveTensor cov x
    (g x).toBilinForm.IsPseudosymmetric04 (g.weylEndo cov x) P
        ((-1 + α ^ 2) / (6 * pgmR x ^ 2)) ∧
      (g x).toBilinForm.IsPseudosymmetric04 (g.concircularEndo cov x) P
        ((-1 + α ^ 2) / (6 * pgmR x ^ 2)) ∧
      (g x).toBilinForm.IsPseudosymmetric04 (g.conharmonicEndo cov x) P
        ((-1 + α ^ 2) / (2 * pgmR x ^ 2)) :=
  endoDeriv04_master_C_W_K α hα x _
    (fun a b ↦ endoDeriv04_projective_eq_zero_of α hα x
      (endoDeriv02_pgmA00_pgmBilin0 α hα x a b) (endoDeriv02_pgmA00_pgmBilin1 α hα x a b))
    (fun a b ↦ endoDeriv04_projective_eq_zero_of α hα x
      (endoDeriv02_pgmA11_pgmBilin0 α hα x a b) (endoDeriv02_pgmA11_pgmBilin1 α hα x a b))

/-- Master pseudosymmetry for `(C, W, K)` acting on `K` (`Thm 3.1(i)-(iii)(e)`). -/
theorem isPseudosymmetric04_endo_conharmonic_pgmMetric (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) :
    let g := pgmMetric α hα
    let cov := g.leviCivitaConnection
    let K := g.conharmonicTensor cov x
    (g x).toBilinForm.IsPseudosymmetric04 (g.weylEndo cov x) K
        ((-1 + α ^ 2) / (6 * pgmR x ^ 2)) ∧
      (g x).toBilinForm.IsPseudosymmetric04 (g.concircularEndo cov x) K
        ((-1 + α ^ 2) / (6 * pgmR x ^ 2)) ∧
      (g x).toBilinForm.IsPseudosymmetric04 (g.conharmonicEndo cov x) K
        ((-1 + α ^ 2) / (2 * pgmR x ^ 2)) :=
  endoDeriv04_master_C_W_K α hα x _
    (fun a b ↦ endoDeriv04_conharmonic_eq_zero_of α hα x
      (endoDeriv02_pgmA00_pgmBilin0 α hα x a b) (endoDeriv02_pgmA00_pgmBilin1 α hα x a b))
    (fun a b ↦ endoDeriv04_conharmonic_eq_zero_of α hα x
      (endoDeriv02_pgmA11_pgmBilin0 α hα x a b) (endoDeriv02_pgmA11_pgmBilin1 α hα x a b))

/-- Master Ricci-generalized pseudosymmetry for `P` acting on `Rm, C, W, K, P` and `Ric`
(`Props 3.3–3.5`, `Thm 3.1(iv)`): `P · ζ = -(1 / 3) Q(S, ζ)`. -/
theorem isPseudosymmetric04_projectiveCurvature_all_pgmMetric (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) :
    let g := pgmMetric α hα
    let cov := g.leviCivitaConnection
    let P := cov.projectiveCurvature x
    let S := cov.ricciTensor x
    BilinForm.IsPseudosymmetric04 S P (g.riemannTensor cov x) (-(1 / 3 : ℝ)) ∧
      BilinForm.IsPseudosymmetric04 S P (g.weylTensor cov x) (-(1 / 3 : ℝ)) ∧
      BilinForm.IsPseudosymmetric04 S P (g.concircularTensor cov x) (-(1 / 3 : ℝ)) ∧
      BilinForm.IsPseudosymmetric04 S P (g.conharmonicTensor cov x) (-(1 / 3 : ℝ)) ∧
      BilinForm.IsPseudosymmetric04 S P (g.projectiveTensor cov x) (-(1 / 3 : ℝ)) ∧
      BilinForm.IsPseudosymmetric02 S P S (-(1 / 3 : ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact endoDeriv04_master_P α hα x _
      (fun a b ↦ endoDeriv04_riemann_eq_zero_of α hα x (endoDeriv02_pgmA11_pgmBilin1 α hα x a b))
  · exact endoDeriv04_master_P α hα x _
      (fun a b ↦ endoDeriv04_weyl_eq_zero_of α hα x
        (endoDeriv02_pgmA11_pgmBilin0 α hα x a b) (endoDeriv02_pgmA11_pgmBilin1 α hα x a b))
  · exact endoDeriv04_master_P α hα x _
      (fun a b ↦ endoDeriv04_concircular_eq_zero_of α hα x
        (endoDeriv02_pgmA11_pgmBilin0 α hα x a b) (endoDeriv02_pgmA11_pgmBilin1 α hα x a b))
  · exact endoDeriv04_master_P α hα x _
      (fun a b ↦ endoDeriv04_conharmonic_eq_zero_of α hα x
        (endoDeriv02_pgmA11_pgmBilin0 α hα x a b) (endoDeriv02_pgmA11_pgmBilin1 α hα x a b))
  · exact endoDeriv04_master_P α hα x _
      (fun a b ↦ endoDeriv04_projective_eq_zero_of α hα x
        (endoDeriv02_pgmA11_pgmBilin0 α hα x a b) (endoDeriv02_pgmA11_pgmBilin1 α hα x a b))
  · rw [isPseudosymmetric02_iff]; intro a b
    have hS : LinearMap.endoDeriv02 (pgmA11 α hα x a b)
        ((pgmMetric α hα).leviCivitaConnection.ricciTensor x) = 0 := by
      rw [ricciTensor_pgmMetric_eq, LinearMap.endoDeriv02_smul_right,
        endoDeriv02_pgmA11_pgmBilin1, smul_zero]
    have hT : BilinForm.tachibana02 ((pgmMetric α hα).leviCivitaConnection.ricciTensor x)
        ((pgmMetric α hα).leviCivitaConnection.ricciTensor x) a b = 0 :=
      tachibana02_self_right ⟨(pgmMetric α hα).isLeviCivitaConnection_leviCivitaConnection
        |>.isMetricCompatible.ricciTensor_comm
          (pgmMetric α hα).isLeviCivitaConnection_leviCivitaConnection.torsion x⟩ a b
    rw [projectiveCurvature_pgmMetric_eq, endoDeriv02_proj_alg hS, ← tachibana02_def, hT]

private lemma isPseudosymmetric13_curvature_pgmMetric_zero (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) :
    (pgmMetric α hα x).toBilinForm.IsPseudosymmetric13
      ((pgmMetric α hα).leviCivitaConnection.curvatureTensor x)
      ((pgmMetric α hα).leviCivitaConnection.curvatureTensor x) 0 := by
  have h04 : (pgmMetric α hα x).toBilinForm.IsPseudosymmetric04
      ((pgmMetric α hα).leviCivitaConnection.curvatureTensor x)
      ((pgmMetric α hα).riemannTensor (pgmMetric α hα).leviCivitaConnection x) 0 := by
    rw [isPseudosymmetric04_iff]; intro a b
    rw [curvatureTensor_pgmMetric_eq, LinearMap.endoDeriv04_smul_left]
    change _ • LinearMap.endoDeriv04 (pgmA11 α hα x a b) _ = _
    rw [endoDeriv04_riemann_eq_zero_of α hα x (endoDeriv02_pgmA11_pgmBilin1 α hα x a b),
      smul_zero, zero_smul]
  refine ((pgmMetric α hα).isPseudosymmetric04_riemannTensor_iff
    (pgmMetric α hα).leviCivitaConnection x (fun a b u v ↦ ?_) 0).mp h04
  exact add_eq_zero_iff_eq_neg.mpr ((pgmMetric α hα).isLeviCivitaConnection_leviCivitaConnection
    |>.isMetricCompatible.apply_curvatureTensor_eq_neg x a b u v)

/-- Proposition 3.2(v): PGM spacetime is curvature semisymmetric (`R · R = 0`). -/
theorem isCurvatureSemiSymmetric_pgmMetric (α : ℝ) (hα : α ≠ 0) :
    (pgmMetric α hα).leviCivitaConnection.IsCurvatureSemiSymmetric := by
  rw [CovariantDerivative.isCurvatureSemiSymmetric_iff]; intro x
  rw [CovariantDerivative.isCurvatureSemiSymmetricAt_iff]; intro a b
  have h13 := (isPseudosymmetric13_iff ..).mp (isPseudosymmetric13_curvature_pgmMetric_zero α hα x)
    a b
  rwa [zero_smul] at h13

/-- Proposition 3.2(v): inherited Ricci, conformal, concircular, conharmonic, and projective
semisymmetry and Deszcz `0`-pseudosymmetry on PGM spacetime. -/
theorem isSemiAndZeroPseudosymmetric_all_pgmMetric (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) :
    let g := pgmMetric α hα
    let cov := g.leviCivitaConnection
    let J := cov.curvatureTensor x
    (g x).toBilinForm.IsPseudosymmetric04 J (g.riemannTensor cov x) 0 ∧
      (g x).toBilinForm.IsPseudosymmetric02 J (cov.ricciTensor x) 0 ∧
      (g x).toBilinForm.IsPseudosymmetric04 J (g.weylTensor cov x) 0 ∧
      (g x).toBilinForm.IsPseudosymmetric04 J (g.concircularTensor cov x) 0 ∧
      (g x).toBilinForm.IsPseudosymmetric04 J (g.conharmonicTensor cov x) 0 ∧
      (g x).toBilinForm.IsPseudosymmetric04 J (g.projectiveTensor cov x) 0 := by
  intro g cov J
  have h13 := isPseudosymmetric13_curvature_pgmMetric_zero α hα x
  have hJ : ∀ a b u v, g x (J a b u) v + g x u (J a b v) = 0 := fun a b u v ↦
    add_eq_zero_iff_eq_neg.mpr (g.isLeviCivitaConnection_leviCivitaConnection
      |>.isMetricCompatible.apply_curvatureTensor_eq_neg x a b u v)
  exact ⟨(g.isPseudosymmetric04_riemannTensor_iff cov x hJ 0).mpr h13,
    h13.isPseudosymmetric02_of_trace (cov.ricciTensor x) (cov.ricciTensor_apply x),
    g.isPseudosymmetric04_weylTensor cov x hJ h13,
    g.isPseudosymmetric04_concircularTensor cov x hJ h13,
    g.isPseudosymmetric04_conharmonicTensor cov x hJ h13,
    g.isPseudosymmetric04_projectiveTensor cov x hJ h13⟩

/-- The Tachibana tensor `Q(S, R)` vanishes identically on PGM spacetime. -/
theorem tachibana04_ricci_riemann_pgmMetric_eq_zero (α : ℝ) (hα : α ≠ 0) (x : pgmOpen)
    (a b : TangentSpace 𝓘(ℝ, PgmModel) x) :
    BilinForm.tachibana04 ((pgmMetric α hα).leviCivitaConnection.ricciTensor x)
      ((pgmMetric α hα).riemannTensor (pgmMetric α hα).leviCivitaConnection x) a b = 0 := by
  have h0 := tachibana04_kulkarniNomizu_self (pgmBilin1_isSymm α hα x) a b
  ext u₁ u₂ u₃ u₄
  have h0' := LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun
    (LinearMap.congr_fun h0 u₁) u₂) u₃) u₄
  simp only [tachibana04_apply, ricciTensor_pgmMetric_eq,
    riemannTensor_pgmMetric_eq_kulkarniNomizu, LinearMap.smul_apply, LinearMap.zero_apply,
    smul_eq_mul] at h0' ⊢
  linear_combination (((1 - α ^ 2) / pgmR x ^ 2) * (((1 - α ^ 2) / pgmR x ^ 2) / 2)) * h0'

/-- Refutation of Remark (iv) (`main.tex:675`): since both `R · R = 0` and `Q(S, R) = 0`, the
condition `R · R = f • Q(S, R)` holds on PGM spacetime for EVERY function `f : pgmOpen → ℝ`. -/
theorem isPseudosymmetric04_ricci_curvature_riemann_pgmMetric (α : ℝ) (hα : α ≠ 0)
    (f : pgmOpen → ℝ) (x : pgmOpen) :
    BilinForm.IsPseudosymmetric04 ((pgmMetric α hα).leviCivitaConnection.ricciTensor x)
      ((pgmMetric α hα).leviCivitaConnection.curvatureTensor x)
      ((pgmMetric α hα).riemannTensor (pgmMetric α hα).leviCivitaConnection x) (f x) := by
  rw [isPseudosymmetric04_iff]; intro a b
  have hR0 : LinearMap.endoDeriv04
      ((pgmMetric α hα).leviCivitaConnection.curvatureTensor x a b)
      ((pgmMetric α hα).riemannTensor (pgmMetric α hα).leviCivitaConnection x) = 0 := by
    have h0 := (isPseudosymmetric04_iff ..).mp
      (isSemiAndZeroPseudosymmetric_all_pgmMetric α hα x).1 a b
    rwa [zero_smul] at h0
  ext u₁ u₂ u₃ u₄
  simp only [LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul, hR0,
    tachibana04_ricci_riemann_pgmMetric_eq_zero, mul_zero]

/-! ### 3. Coordinate Displays `H¹..H⁶` and `Z¹..Z⁸`, Typo Refutations, and Propositions 3.3–3.5 -/

private lemma tachibana04_swap_apply {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ν : BilinForm ℝ V) (Z : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (a b u v w z : V) :
    ν.tachibana04 Z a b u v w z = -(ν.tachibana04 Z b a u v w z) := by
  simp only [tachibana04_apply]; ring

private lemma pgmMetric_toSection_apply (α : ℝ) (hα : α ≠ 0) (x : pgmOpen)
    (u v : TangentSpace 𝓘(ℝ, PgmModel) x) :
    ((pgmMetric α hα).toContMDiffSection x) u v = pgmMetric α hα x u v := rfl

private lemma pgmMetric_coord (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) (i j : Fin 4) :
    pgmMetric α hα x (pgmCoordVec i x) (pgmCoordVec j x) =
      if i = j then
        if i = 0 then -1 else if i = 1 then 1 / α ^ 2 else if i = 2 then pgmR x ^ 2
        else pgmR x ^ 2 * Real.sin (pgmTheta x) ^ 2
      else 0 := by
  rw [pgmMetric_pgmCoordVec]; fin_cases i <;> simp

private lemma pgmBilin0_coord (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) (i j : Fin 4) :
    pgmBilin0 α hα x (pgmCoordVec i x) (pgmCoordVec j x) =
      if i = j then if i = 0 then -1 else if i = 1 then 1 / α ^ 2 else 0 else 0 := by
  rw [pgmBilin0_eq_coord, pgmCoordForm_pgmCoordVec, pgmCoordForm_pgmCoordVec]
  fin_cases i <;> fin_cases j <;> simp

private lemma pgmBilin1_coord (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) (i j : Fin 4) :
    pgmBilin1 α hα x (pgmCoordVec i x) (pgmCoordVec j x) =
      if i = j then
        if i = 0 then 0 else if i = 1 then 0 else if i = 2 then pgmR x ^ 2
        else pgmR x ^ 2 * Real.sin (pgmTheta x) ^ 2
      else 0 := by
  rw [pgmBilin1_eq_coord, pgmCoordForm_pgmCoordVec, pgmCoordForm_pgmCoordVec]
  fin_cases i <;> fin_cases j <;> simp

private lemma ricciTensor_coord (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) (i j : Fin 4) :
    (pgmMetric α hα).leviCivitaConnection.ricciTensor x (pgmCoordVec i x) (pgmCoordVec j x) =
      if i = j then
        if i = 0 then 0 else if i = 1 then 0 else if i = 2 then 1 - α ^ 2
        else (1 - α ^ 2) * Real.sin (pgmTheta x) ^ 2
      else 0 := by
  rw [ricciTensor_pgmMetric_eq, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul,
    pgmBilin1_coord]
  have hr := pgmR_ne_zero x
  fin_cases i <;> fin_cases j <;> simp <;> field_simp [hr]

/-- Coordinate components of `H¹ = Q(g, R)` (`main.tex:423–424`, `-I_R` opposite sign). -/
theorem tachibana04_metric_riemann_pgmCoordVec (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) :
    let g := pgmMetric α hα
    let H1 := (g x).toBilinForm.tachibana04 (g.riemannTensor g.leviCivitaConnection x)
    let e := fun i ↦ pgmCoordVec i x
    H1 (e 0) (e 2) (e 0) (e 3) (e 2) (e 3) =
        -pgmR x ^ 2 * (-1 + α ^ 2) * Real.sin (pgmTheta x) ^ 2 ∧
      H1 (e 0) (e 3) (e 0) (e 2) (e 2) (e 3) =
        pgmR x ^ 2 * (-1 + α ^ 2) * Real.sin (pgmTheta x) ^ 2 ∧
      H1 (e 1) (e 2) (e 1) (e 3) (e 2) (e 3) =
        pgmR x ^ 2 * (-1 + α ^ 2) * Real.sin (pgmTheta x) ^ 2 / α ^ 2 ∧
      H1 (e 1) (e 3) (e 1) (e 2) (e 2) (e 3) =
        -(pgmR x ^ 2 * (-1 + α ^ 2) * Real.sin (pgmTheta x) ^ 2 / α ^ 2) := by
  have hr := pgmR_ne_zero x
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp only [tachibana04_apply, ContinuousLinearMap.toBilinForm_apply, pgmMetric_toSection_apply,
      pgmMetric_coord, riemannTensor_pgmMetric_eq_kulkarniNomizu, kulkarniNomizu_apply,
      LinearMap.smul_apply, smul_eq_mul, pgmBilin1_coord, Fin.reduceEq, ↓reduceIte]
    field_simp [hα, hr]; ring

/-- Coordinate components of `H² = Q(g, C)` (`main.tex:427–430`, `-I_R` opposite sign). -/
theorem tachibana04_metric_weyl_pgmCoordVec (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) :
    let g := pgmMetric α hα
    let H2 := (g x).toBilinForm.tachibana04 (g.weylTensor g.leviCivitaConnection x)
    let e := fun i ↦ pgmCoordVec i x
    H2 (e 0) (e 2) (e 0) (e 1) (e 1) (e 2) = -(1 / 2 - 1 / (2 * α ^ 2)) ∧
      H2 (e 1) (e 2) (e 0) (e 1) (e 0) (e 2) = 1 / 2 - 1 / (2 * α ^ 2) ∧
      H2 (e 0) (e 2) (e 0) (e 3) (e 2) (e 3) =
        -(pgmR x ^ 2 * (-1 + α ^ 2) * Real.sin (pgmTheta x) ^ 2 / 2) ∧
      H2 (e 0) (e 3) (e 0) (e 2) (e 2) (e 3) =
        pgmR x ^ 2 * (-1 + α ^ 2) * Real.sin (pgmTheta x) ^ 2 / 2 ∧
      H2 (e 0) (e 3) (e 0) (e 1) (e 1) (e 3) =
        -((-1 + α ^ 2) * Real.sin (pgmTheta x) ^ 2 / (2 * α ^ 2)) ∧
      H2 (e 1) (e 3) (e 0) (e 1) (e 0) (e 3) =
        (-1 + α ^ 2) * Real.sin (pgmTheta x) ^ 2 / (2 * α ^ 2) ∧
      H2 (e 1) (e 2) (e 1) (e 3) (e 2) (e 3) =
        pgmR x ^ 2 * (-1 + α ^ 2) * Real.sin (pgmTheta x) ^ 2 / (2 * α ^ 2) ∧
      H2 (e 1) (e 3) (e 1) (e 2) (e 2) (e 3) =
        -(pgmR x ^ 2 * (-1 + α ^ 2) * Real.sin (pgmTheta x) ^ 2 / (2 * α ^ 2)) := by
  have hr := pgmR_ne_zero x
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [tachibana04_apply, ContinuousLinearMap.toBilinForm_apply, pgmMetric_toSection_apply,
      pgmMetric_coord, weylTensor_pgmMetric_apply, kulkarniNomizu_apply, pgmBilin0_coord,
      pgmBilin1_coord, Fin.reduceEq, ↓reduceIte]
    field_simp [hα, hr]; ring

/-- Coordinate components of `H³ = Q(S, C)` matching `main.tex:433–436`. -/
theorem tachibana04_ricci_weyl_pgmCoordVec (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) :
    let g := pgmMetric α hα
    let cov := g.leviCivitaConnection
    let H3 := BilinForm.tachibana04 (cov.ricciTensor x) (g.weylTensor cov x)
    let e := fun i ↦ pgmCoordVec i x
    H3 (e 0) (e 2) (e 0) (e 1) (e 1) (e 2) = (-1 + α ^ 2) ^ 2 / (3 * pgmR x ^ 2 * α ^ 2) ∧
      H3 (e 1) (e 2) (e 0) (e 1) (e 0) (e 2) = -((-1 + α ^ 2) ^ 2 / (3 * pgmR x ^ 2 * α ^ 2)) ∧
      H3 (e 0) (e 2) (e 0) (e 3) (e 2) (e 3) = (-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / 6 ∧
      H3 (e 0) (e 3) (e 0) (e 2) (e 2) (e 3) = -((-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / 6) ∧
      H3 (e 0) (e 3) (e 0) (e 1) (e 1) (e 3) =
        (-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / (3 * pgmR x ^ 2 * α ^ 2) ∧
      H3 (e 1) (e 3) (e 0) (e 1) (e 0) (e 3) =
        -((-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / (3 * pgmR x ^ 2 * α ^ 2)) ∧
      H3 (e 1) (e 2) (e 1) (e 3) (e 2) (e 3) =
        -((-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / (6 * α ^ 2)) ∧
      H3 (e 1) (e 3) (e 1) (e 2) (e 2) (e 3) =
        (-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / (6 * α ^ 2) := by
  have hr := pgmR_ne_zero x
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [tachibana04_apply, ricciTensor_coord, weylTensor_pgmMetric_apply,
      kulkarniNomizu_apply, pgmBilin0_coord, pgmBilin1_coord, Fin.reduceEq, ↓reduceIte]
    field_simp [hα, hr]; ring

/-- Coordinate components of `H⁴ = Q(S, W)` matching `main.tex:489–492`. -/
theorem tachibana04_ricci_concircular_pgmCoordVec (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) :
    let g := pgmMetric α hα
    let cov := g.leviCivitaConnection
    let H4 := BilinForm.tachibana04 (cov.ricciTensor x) (g.concircularTensor cov x)
    let e := fun i ↦ pgmCoordVec i x
    H4 (e 0) (e 2) (e 0) (e 1) (e 1) (e 2) = -((-1 + α ^ 2) ^ 2 / (6 * pgmR x ^ 2 * α ^ 2)) ∧
      H4 (e 1) (e 2) (e 0) (e 1) (e 0) (e 2) = (-1 + α ^ 2) ^ 2 / (6 * pgmR x ^ 2 * α ^ 2) ∧
      H4 (e 0) (e 2) (e 0) (e 3) (e 2) (e 3) = (-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / 6 ∧
      H4 (e 0) (e 3) (e 0) (e 2) (e 2) (e 3) = -((-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / 6) ∧
      H4 (e 0) (e 3) (e 0) (e 1) (e 1) (e 3) =
        -((-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / (6 * pgmR x ^ 2 * α ^ 2)) ∧
      H4 (e 1) (e 3) (e 0) (e 1) (e 0) (e 3) =
        (-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / (6 * pgmR x ^ 2 * α ^ 2) ∧
      H4 (e 1) (e 2) (e 1) (e 3) (e 2) (e 3) =
        -((-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / (6 * α ^ 2)) ∧
      H4 (e 1) (e 3) (e 1) (e 2) (e 2) (e 3) =
        (-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / (6 * α ^ 2) := by
  have hr := pgmR_ne_zero x
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [tachibana04_apply, ricciTensor_coord, concircularTensor_pgmMetric_apply,
      kulkarniNomizu_apply, pgmBilin0_coord, pgmBilin1_coord, Fin.reduceEq, ↓reduceIte]
    field_simp [hα, hr]; ring

/-- Coordinate components of `H⁵ = Q(S, K)` matching `main.tex:542–543`. -/
theorem tachibana04_ricci_conharmonic_pgmCoordVec (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) :
    let g := pgmMetric α hα
    let cov := g.leviCivitaConnection
    let H5 := BilinForm.tachibana04 (cov.ricciTensor x) (g.conharmonicTensor cov x)
    let e := fun i ↦ pgmCoordVec i x
    H5 (e 0) (e 2) (e 0) (e 3) (e 2) (e 3) = (-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / 2 ∧
      H5 (e 0) (e 3) (e 0) (e 2) (e 2) (e 3) = -((-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / 2) ∧
      H5 (e 1) (e 2) (e 1) (e 3) (e 2) (e 3) =
        -((-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / (2 * α ^ 2)) ∧
      H5 (e 1) (e 3) (e 1) (e 2) (e 2) (e 3) =
        (-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / (2 * α ^ 2) := by
  have hr := pgmR_ne_zero x
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp only [tachibana04_apply, ricciTensor_coord, conharmonicTensor_pgmMetric,
      LinearMap.smul_apply, smul_eq_mul, kulkarniNomizu_apply, pgmBilin0_coord, pgmBilin1_coord,
      Fin.reduceEq, ↓reduceIte]
    field_simp [hα, hr]; ring

/-- Coordinate components of `H⁶ = Q(S, P)` matching `main.tex:546–551`. -/
theorem tachibana04_ricci_projective_pgmCoordVec (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) :
    let g := pgmMetric α hα
    let cov := g.leviCivitaConnection
    let H6 := BilinForm.tachibana04 (cov.ricciTensor x) (g.projectiveTensor cov x)
    let e := fun i ↦ pgmCoordVec i x
    (H6 (e 0) (e 2) (e 0) (e 2) (e 2) (e 2) = -((-1 + α ^ 2) ^ 2 / 3) ∧
      H6 (e 0) (e 2) (e 0) (e 3) (e 3) (e 2) = -((-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / 3) ∧
      H6 (e 0) (e 2) (e 2) (e 3) (e 3) (e 0) = -((-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / 3) ∧
      H6 (e 0) (e 3) (e 0) (e 2) (e 2) (e 3) = -((-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / 3) ∧
      H6 (e 0) (e 3) (e 2) (e 3) (e 2) (e 0) = (-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / 3 ∧
      H6 (e 0) (e 3) (e 0) (e 3) (e 3) (e 3) =
        -((-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 4 / 3)) ∧
    (H6 (e 1) (e 2) (e 1) (e 2) (e 2) (e 2) = (-1 + α ^ 2) ^ 2 / (3 * α ^ 2) ∧
      H6 (e 1) (e 2) (e 1) (e 3) (e 3) (e 2) =
        (-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / (3 * α ^ 2) ∧
      H6 (e 1) (e 2) (e 2) (e 3) (e 3) (e 1) =
        (-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / (3 * α ^ 2) ∧
      H6 (e 1) (e 3) (e 1) (e 2) (e 2) (e 3) =
        (-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / (3 * α ^ 2) ∧
      H6 (e 1) (e 3) (e 2) (e 3) (e 2) (e 1) =
        -((-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / (3 * α ^ 2)) ∧
      H6 (e 1) (e 3) (e 1) (e 3) (e 3) (e 3) =
        (-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 4 / (3 * α ^ 2)) := by
  have hr := pgmR_ne_zero x
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
  · simp only [tachibana04_apply, ricciTensor_coord, projectiveTensor_pgmMetric_apply,
      pgmBilin0_coord, pgmBilin1_coord, Fin.reduceEq, ↓reduceIte]
    field_simp [hα, hr]; ring

private lemma endoDeriv04_endo_riemann_coord_of (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) (L : ℝ)
    (hL : L ≠ 0)
    {I : TangentSpace 𝓘(ℝ, PgmModel) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, PgmModel) x →ₗ[ℝ]
      TangentSpace 𝓘(ℝ, PgmModel) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, PgmModel) x}
    (hps : (pgmMetric α hα x).toBilinForm.IsPseudosymmetric04 I
      ((pgmMetric α hα).riemannTensor (pgmMetric α hα).leviCivitaConnection x)
      ((-1 + α ^ 2) / (L * pgmR x ^ 2))) :
    let g := pgmMetric α hα
    let cov := g.leviCivitaConnection
    let Z := fun a b ↦ LinearMap.endoDeriv04 (I a b) (g.riemannTensor cov x)
    let e := fun i ↦ pgmCoordVec i x
    Z (e 0) (e 2) (e 0) (e 3) (e 2) (e 3) = -((-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / L) ∧
      Z (e 0) (e 3) (e 0) (e 2) (e 2) (e 3) = (-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / L ∧
      Z (e 1) (e 2) (e 1) (e 3) (e 2) (e 3) =
        (-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / (L * α ^ 2) ∧
      Z (e 1) (e 3) (e 1) (e 2) (e 2) (e 3) =
        -((-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / (L * α ^ 2)) := by
  have hr := pgmR_ne_zero x
  have hp := (isPseudosymmetric04_iff ..).mp hps
  rcases tachibana04_metric_riemann_pgmCoordVec α hα x with ⟨h1, h2, h3, h4⟩
  simp only [hp _ _, LinearMap.smul_apply, smul_eq_mul, h1, h2, h3, h4]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp [hα, hr, hL]

/-- Coordinate components of `Z¹ = C · R` matching `main.tex:403–404`. -/
theorem endoDeriv04_weylEndo_riemann_pgmCoordVec (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) :
    let g := pgmMetric α hα
    let cov := g.leviCivitaConnection
    let Z1 := fun a b ↦ LinearMap.endoDeriv04 (g.weylEndo cov x a b) (g.riemannTensor cov x)
    let e := fun i ↦ pgmCoordVec i x
    Z1 (e 0) (e 2) (e 0) (e 3) (e 2) (e 3) = -((-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / 6) ∧
      Z1 (e 0) (e 3) (e 0) (e 2) (e 2) (e 3) = (-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / 6 ∧
      Z1 (e 1) (e 2) (e 1) (e 3) (e 2) (e 3) =
        (-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / (6 * α ^ 2) ∧
      Z1 (e 1) (e 3) (e 1) (e 2) (e 2) (e 3) =
        -((-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / (6 * α ^ 2)) :=
  endoDeriv04_endo_riemann_coord_of α hα x 6 (by norm_num)
    (isPseudosymmetric04_endo_riemann_pgmMetric α hα x).1

/-- Coordinate components of `Z² = C · C` matching `main.tex:407–410`. -/
theorem endoDeriv04_weylEndo_weyl_pgmCoordVec (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) :
    let g := pgmMetric α hα
    let cov := g.leviCivitaConnection
    let Z2 := fun a b ↦ LinearMap.endoDeriv04 (g.weylEndo cov x a b) (g.weylTensor cov x)
    let e := fun i ↦ pgmCoordVec i x
    Z2 (e 0) (e 2) (e 0) (e 1) (e 1) (e 2) = -((-1 + α ^ 2) ^ 2 / (12 * pgmR x ^ 2 * α ^ 2)) ∧
      Z2 (e 1) (e 2) (e 0) (e 1) (e 0) (e 2) = (-1 + α ^ 2) ^ 2 / (12 * pgmR x ^ 2 * α ^ 2) ∧
      Z2 (e 0) (e 2) (e 0) (e 3) (e 2) (e 3) =
        -((-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / 12) ∧
      Z2 (e 0) (e 3) (e 0) (e 2) (e 2) (e 3) = (-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / 12 ∧
      Z2 (e 0) (e 3) (e 0) (e 1) (e 1) (e 3) =
        -((-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / (12 * pgmR x ^ 2 * α ^ 2)) ∧
      Z2 (e 1) (e 3) (e 0) (e 1) (e 0) (e 3) =
        (-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / (12 * pgmR x ^ 2 * α ^ 2) ∧
      Z2 (e 1) (e 2) (e 1) (e 3) (e 2) (e 3) =
        (-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / (12 * α ^ 2) ∧
      Z2 (e 1) (e 3) (e 1) (e 2) (e 2) (e 3) =
        -((-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / (12 * α ^ 2)) := by
  have hr := pgmR_ne_zero x
  have hps := (isPseudosymmetric04_iff ..).mp (isPseudosymmetric04_endo_weyl_pgmMetric α hα x).1
  rcases tachibana04_metric_weyl_pgmCoordVec α hα x with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  simp only [hps _ _, LinearMap.smul_apply, smul_eq_mul, h1, h2, h3, h4, h5, h6, h7, h8]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp [hα, hr] <;> ring

/-- Coordinate components of `Z³ = P · C` matching `main.tex:413–420`. -/
theorem endoDeriv04_projectiveCurvature_weyl_pgmCoordVec (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) :
    let g := pgmMetric α hα
    let cov := g.leviCivitaConnection
    let Z3 := fun a b ↦ LinearMap.endoDeriv04 (cov.projectiveCurvature x a b) (g.weylTensor cov x)
    let e := fun i ↦ pgmCoordVec i x
    (Z3 (e 0) (e 2) (e 0) (e 1) (e 1) (e 2) = -((-1 + α ^ 2) ^ 2 / (9 * pgmR x ^ 2 * α ^ 2)) ∧
      Z3 (e 1) (e 2) (e 0) (e 1) (e 0) (e 2) = (-1 + α ^ 2) ^ 2 / (9 * pgmR x ^ 2 * α ^ 2) ∧
      Z3 (e 0) (e 2) (e 0) (e 3) (e 2) (e 3) =
        -((-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / 18) ∧
      Z3 (e 0) (e 3) (e 0) (e 2) (e 2) (e 3) =
        (-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / 18 ∧
      Z3 (e 0) (e 3) (e 0) (e 1) (e 1) (e 3) =
        -((-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / (9 * pgmR x ^ 2 * α ^ 2)) ∧
      Z3 (e 1) (e 3) (e 0) (e 1) (e 0) (e 3) =
        (-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / (9 * pgmR x ^ 2 * α ^ 2) ∧
      Z3 (e 1) (e 2) (e 1) (e 3) (e 2) (e 3) =
        (-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / (18 * α ^ 2) ∧
      Z3 (e 1) (e 3) (e 1) (e 2) (e 2) (e 3) =
        -((-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / (18 * α ^ 2))) ∧
    (Z3 (e 2) (e 0) (e 0) (e 1) (e 1) (e 2) = (-1 + α ^ 2) ^ 2 / (9 * pgmR x ^ 2 * α ^ 2) ∧
      Z3 (e 2) (e 1) (e 0) (e 1) (e 0) (e 2) = -((-1 + α ^ 2) ^ 2 / (9 * pgmR x ^ 2 * α ^ 2)) ∧
      Z3 (e 2) (e 0) (e 0) (e 3) (e 2) (e 3) =
        (-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / 18 ∧
      Z3 (e 2) (e 1) (e 1) (e 3) (e 2) (e 3) =
        -((-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / (18 * α ^ 2)) ∧
      Z3 (e 3) (e 0) (e 0) (e 1) (e 1) (e 3) =
        (-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / (9 * pgmR x ^ 2 * α ^ 2) ∧
      Z3 (e 3) (e 1) (e 0) (e 1) (e 0) (e 3) =
        -((-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / (9 * pgmR x ^ 2 * α ^ 2)) ∧
      Z3 (e 3) (e 0) (e 0) (e 2) (e 2) (e 3) =
        -((-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / 18) ∧
      Z3 (e 3) (e 1) (e 1) (e 2) (e 2) (e 3) =
        (-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / (18 * α ^ 2)) := by
  have hr := pgmR_ne_zero x
  have hps := (isPseudosymmetric04_iff ..).mp
    (isPseudosymmetric04_projectiveCurvature_all_pgmMetric α hα x).2.1
  rcases tachibana04_ricci_weyl_pgmCoordVec α hα x with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  have hsw := tachibana04_swap_apply ((pgmMetric α hα).leviCivitaConnection.ricciTensor x)
    ((pgmMetric α hα).weylTensor (pgmMetric α hα).leviCivitaConnection x)
  refine ⟨?_, ?_⟩
  · simp only [hps _ _, LinearMap.smul_apply, smul_eq_mul, h1, h2, h3, h4, h5, h6, h7, h8]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp [hα, hr] <;> ring
  · simp only [hps _ _, LinearMap.smul_apply, smul_eq_mul, hsw (pgmCoordVec 2 x) (pgmCoordVec 0 x),
      hsw (pgmCoordVec 2 x) (pgmCoordVec 1 x), hsw (pgmCoordVec 3 x) (pgmCoordVec 0 x),
      hsw (pgmCoordVec 3 x) (pgmCoordVec 1 x), h1, h2, h3, h4, h5, h6, h7, h8]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp [hα, hr] <;> ring

/-- Coordinate components of `Z⁴ = W · R` matching `main.tex:474–475`. -/
theorem endoDeriv04_concircularEndo_riemann_pgmCoordVec (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) :
    let g := pgmMetric α hα
    let cov := g.leviCivitaConnection
    let Z4 := fun a b ↦ LinearMap.endoDeriv04 (g.concircularEndo cov x a b) (g.riemannTensor cov x)
    let e := fun i ↦ pgmCoordVec i x
    Z4 (e 0) (e 2) (e 0) (e 3) (e 2) (e 3) = -((-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / 6) ∧
      Z4 (e 0) (e 3) (e 0) (e 2) (e 2) (e 3) = (-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / 6 ∧
      Z4 (e 1) (e 2) (e 1) (e 3) (e 2) (e 3) =
        (-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / (6 * α ^ 2) ∧
      Z4 (e 1) (e 3) (e 1) (e 2) (e 2) (e 3) =
        -((-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / (6 * α ^ 2)) :=
  endoDeriv04_endo_riemann_coord_of α hα x 6 (by norm_num)
    (isPseudosymmetric04_endo_riemann_pgmMetric α hα x).2.1

/-- Coordinate components of `Z⁵ = P · W`, repairing the sign and index typos in
`main.tex:480, 483, 485`. -/
theorem endoDeriv04_projectiveCurvature_concircular_pgmCoordVec (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) :
    let g := pgmMetric α hα
    let cov := g.leviCivitaConnection
    let Z5 := fun a b ↦ LinearMap.endoDeriv04
      (cov.projectiveCurvature x a b) (g.concircularTensor cov x)
    let e := fun i ↦ pgmCoordVec i x
    (Z5 (e 0) (e 2) (e 0) (e 1) (e 1) (e 2) = (-1 + α ^ 2) ^ 2 / (18 * pgmR x ^ 2 * α ^ 2) ∧
      Z5 (e 2) (e 1) (e 0) (e 1) (e 0) (e 2) = (-1 + α ^ 2) ^ 2 / (18 * pgmR x ^ 2 * α ^ 2) ∧
      Z5 (e 0) (e 2) (e 0) (e 3) (e 2) (e 3) =
        -((-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / 18) ∧
      Z5 (e 3) (e 0) (e 0) (e 2) (e 2) (e 3) =
        -((-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / 18) ∧
      Z5 (e 0) (e 3) (e 0) (e 1) (e 1) (e 3) =
        (-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / (18 * pgmR x ^ 2 * α ^ 2) ∧
      Z5 (e 3) (e 1) (e 0) (e 1) (e 0) (e 3) =
        (-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / (18 * pgmR x ^ 2 * α ^ 2) ∧
      Z5 (e 0) (e 3) (e 0) (e 2) (e 2) (e 3) =
        (-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / 18 ∧
      Z5 (e 2) (e 0) (e 0) (e 3) (e 2) (e 3) =
        (-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / 18) ∧
    (Z5 (e 1) (e 2) (e 0) (e 1) (e 0) (e 2) = -((-1 + α ^ 2) ^ 2 / (18 * pgmR x ^ 2 * α ^ 2)) ∧
      Z5 (e 2) (e 0) (e 0) (e 1) (e 1) (e 2) = -((-1 + α ^ 2) ^ 2 / (18 * pgmR x ^ 2 * α ^ 2)) ∧
      Z5 (e 1) (e 2) (e 1) (e 3) (e 2) (e 3) =
        (-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / (18 * α ^ 2) ∧
      Z5 (e 3) (e 1) (e 1) (e 2) (e 2) (e 3) =
        (-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / (18 * α ^ 2) ∧
      Z5 (e 1) (e 3) (e 0) (e 1) (e 0) (e 3) =
        -((-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / (18 * pgmR x ^ 2 * α ^ 2)) ∧
      Z5 (e 3) (e 0) (e 0) (e 1) (e 1) (e 3) =
        -((-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / (18 * pgmR x ^ 2 * α ^ 2)) ∧
      Z5 (e 1) (e 2) (e 1) (e 2) (e 2) (e 3) = 0 ∧
      Z5 (e 1) (e 3) (e 1) (e 2) (e 2) (e 3) =
        -((-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / (18 * α ^ 2)) ∧
      Z5 (e 2) (e 1) (e 1) (e 3) (e 2) (e 3) =
        -((-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / (18 * α ^ 2))) := by
  have hr := pgmR_ne_zero x
  have hps := (isPseudosymmetric04_iff ..).mp
    (isPseudosymmetric04_projectiveCurvature_all_pgmMetric α hα x).2.2.1
  rcases tachibana04_ricci_concircular_pgmCoordVec α hα x with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  have hsw := tachibana04_swap_apply ((pgmMetric α hα).leviCivitaConnection.ricciTensor x)
    ((pgmMetric α hα).concircularTensor (pgmMetric α hα).leviCivitaConnection x)
  have h0 : BilinForm.tachibana04 ((pgmMetric α hα).leviCivitaConnection.ricciTensor x)
      ((pgmMetric α hα).concircularTensor (pgmMetric α hα).leviCivitaConnection x)
      (pgmCoordVec 1 x) (pgmCoordVec 2 x) (pgmCoordVec 1 x) (pgmCoordVec 2 x) (pgmCoordVec 2 x)
      (pgmCoordVec 3 x) = 0 := by
    simp only [tachibana04_apply, ricciTensor_coord, concircularTensor_pgmMetric_apply,
      kulkarniNomizu_apply, pgmBilin0_coord, pgmBilin1_coord, Fin.reduceEq, ↓reduceIte]
    ring
  refine ⟨?_, ?_⟩
  · simp only [hps _ _, LinearMap.smul_apply, smul_eq_mul, hsw (pgmCoordVec 2 x) (pgmCoordVec 1 x),
      hsw (pgmCoordVec 3 x) (pgmCoordVec 0 x), hsw (pgmCoordVec 3 x) (pgmCoordVec 1 x),
      hsw (pgmCoordVec 2 x) (pgmCoordVec 0 x), h1, h2, h3, h4, h5, h6]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp [hα, hr] <;> ring
  · simp only [hps _ _, LinearMap.smul_apply, smul_eq_mul, hsw (pgmCoordVec 2 x) (pgmCoordVec 0 x),
      hsw (pgmCoordVec 3 x) (pgmCoordVec 1 x), hsw (pgmCoordVec 3 x) (pgmCoordVec 0 x),
      hsw (pgmCoordVec 2 x) (pgmCoordVec 1 x), h1, h2, h5, h6, h7, h8, h0]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp [hα, hr] <;> ring

/-- Refutations of the three `Z⁵` typos in `main.tex:480, 483, 485`: when `α² ≠ 1`,
(1) `Z⁵_{1224,14} = +Z⁵_{1214,42} ≠ -Z⁵_{1214,42}`,
(2) `Z⁵_{2434,23} = +Z⁵_{2334,42} ≠ -Z⁵_{2334,42}`, and
(3) `Z⁵_{2334,23} = 0 ≠ Z⁵_{2434,32}` (whereas `Z⁵_{2334,24} = Z⁵_{2434,32}`). -/
theorem endoDeriv04_projectiveCurvature_concircular_Z5_typos {α : ℝ} (hα : α ≠ 0)
    (hα1 : α ^ 2 ≠ 1) (x : pgmOpen) :
    let cov := (pgmMetric α hα).leviCivitaConnection
    let Z5 := fun a b ↦ LinearMap.endoDeriv04 (cov.projectiveCurvature x a b)
      ((pgmMetric α hα).concircularTensor cov x)
    Z5 (pgmCoordVec 0 x) (pgmCoordVec 3 x) (pgmCoordVec 0 x) (pgmCoordVec 1 x)
        (pgmCoordVec 1 x) (pgmCoordVec 3 x) ≠
      -(Z5 (pgmCoordVec 3 x) (pgmCoordVec 1 x) (pgmCoordVec 0 x) (pgmCoordVec 1 x)
        (pgmCoordVec 0 x) (pgmCoordVec 3 x)) ∧
      Z5 (pgmCoordVec 1 x) (pgmCoordVec 2 x) (pgmCoordVec 1 x) (pgmCoordVec 3 x)
          (pgmCoordVec 2 x) (pgmCoordVec 3 x) ≠
        -(Z5 (pgmCoordVec 3 x) (pgmCoordVec 1 x) (pgmCoordVec 1 x) (pgmCoordVec 2 x)
          (pgmCoordVec 2 x) (pgmCoordVec 3 x)) ∧
      Z5 (pgmCoordVec 1 x) (pgmCoordVec 2 x) (pgmCoordVec 1 x) (pgmCoordVec 2 x)
          (pgmCoordVec 2 x) (pgmCoordVec 3 x) ≠
        Z5 (pgmCoordVec 2 x) (pgmCoordVec 1 x) (pgmCoordVec 1 x) (pgmCoordVec 3 x)
          (pgmCoordVec 2 x) (pgmCoordVec 3 x) := by
  have hZ := endoDeriv04_projectiveCurvature_concircular_pgmCoordVec α hα x
  dsimp only at hZ
  have h1 : -1 + α ^ 2 ≠ 0 := fun h ↦ hα1 (by linarith)
  have hnz : (-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / (18 * α ^ 2) ≠ 0 :=
    div_ne_zero (mul_ne_zero (pow_ne_zero 2 h1) (pow_ne_zero 2 (sin_pgmTheta_ne_zero x)))
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 hα))
  have hnzR : (-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / (18 * pgmR x ^ 2 * α ^ 2) ≠ 0 :=
    div_ne_zero (mul_ne_zero (pow_ne_zero 2 h1) (pow_ne_zero 2 (sin_pgmTheta_ne_zero x)))
      (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 (pgmR_ne_zero x)))
        (pow_ne_zero 2 hα))
  refine ⟨?_, ?_, ?_⟩
  · rw [hZ.1.2.2.2.2.1, hZ.1.2.2.2.2.2.1]; intro h; apply hnzR; linarith
  · rw [hZ.2.2.2.1, hZ.2.2.2.2.1]; intro h; apply hnz; linarith
  · rw [hZ.2.2.2.2.2.2.2.1, hZ.2.2.2.2.2.2.2.2.2]; intro h; apply hnz; linarith

/-- Coordinate components of `Z⁶ = K · R` matching `main.tex:522–523`. -/
theorem endoDeriv04_conharmonicEndo_riemann_pgmCoordVec (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) :
    let g := pgmMetric α hα
    let cov := g.leviCivitaConnection
    let Z6 := fun a b ↦ LinearMap.endoDeriv04 (g.conharmonicEndo cov x a b) (g.riemannTensor cov x)
    let e := fun i ↦ pgmCoordVec i x
    Z6 (e 0) (e 2) (e 0) (e 3) (e 2) (e 3) = -((-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / 2) ∧
      Z6 (e 0) (e 3) (e 0) (e 2) (e 2) (e 3) = (-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / 2 ∧
      Z6 (e 1) (e 2) (e 1) (e 3) (e 2) (e 3) =
        (-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / (2 * α ^ 2) ∧
      Z6 (e 1) (e 3) (e 1) (e 2) (e 2) (e 3) =
        -((-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / (2 * α ^ 2)) :=
  endoDeriv04_endo_riemann_coord_of α hα x 2 (by norm_num)
    (isPseudosymmetric04_endo_riemann_pgmMetric α hα x).2.2

/-- Coordinate components of `Z⁷ = P · K` matching `main.tex:526–529`. -/
theorem endoDeriv04_projectiveCurvature_conharmonic_pgmCoordVec (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) :
    let g := pgmMetric α hα
    let cov := g.leviCivitaConnection
    let Z7 := fun a b ↦ LinearMap.endoDeriv04
      (cov.projectiveCurvature x a b) (g.conharmonicTensor cov x)
    let e := fun i ↦ pgmCoordVec i x
    Z7 (e 0) (e 2) (e 0) (e 3) (e 2) (e 3) = -((-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / 6) ∧
      Z7 (e 0) (e 3) (e 0) (e 2) (e 2) (e 3) = (-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / 6 ∧
      Z7 (e 1) (e 2) (e 1) (e 3) (e 2) (e 3) =
        (-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / (6 * α ^ 2) ∧
      Z7 (e 1) (e 3) (e 1) (e 2) (e 2) (e 3) =
        -((-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / (6 * α ^ 2)) ∧
      Z7 (e 2) (e 0) (e 0) (e 3) (e 2) (e 3) = (-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / 6 ∧
      Z7 (e 3) (e 0) (e 0) (e 2) (e 2) (e 3) =
        -((-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / 6) ∧
      Z7 (e 2) (e 1) (e 1) (e 3) (e 2) (e 3) =
        -((-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / (6 * α ^ 2)) ∧
      Z7 (e 3) (e 1) (e 1) (e 2) (e 2) (e 3) =
        (-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / (6 * α ^ 2) := by
  have hps := (isPseudosymmetric04_iff ..).mp
    (isPseudosymmetric04_projectiveCurvature_all_pgmMetric α hα x).2.2.2.1
  rcases tachibana04_ricci_conharmonic_pgmCoordVec α hα x with ⟨h1, h2, h3, h4⟩
  have hsw := tachibana04_swap_apply ((pgmMetric α hα).leviCivitaConnection.ricciTensor x)
    ((pgmMetric α hα).conharmonicTensor (pgmMetric α hα).leviCivitaConnection x)
  simp only [hps _ _, LinearMap.smul_apply, smul_eq_mul, hsw (pgmCoordVec 2 x) (pgmCoordVec 0 x),
    hsw (pgmCoordVec 3 x) (pgmCoordVec 0 x), hsw (pgmCoordVec 2 x) (pgmCoordVec 1 x),
    hsw (pgmCoordVec 3 x) (pgmCoordVec 1 x), h1, h2, h3, h4]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp [hα] <;> ring

/-- Coordinate components of `Z⁸ = P · P`, matching `main.tex:532–539` with the corrected
index distinction `Z⁸_{3432,24} = +(-1 + α²)² sin² θ / (9 α²)` vs
`Z⁸_{3432,42} = -(-1 + α²)² sin² θ / (9 α²)`. -/
theorem endoDeriv04_projectiveCurvature_projective_pgmCoordVec (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) :
    let g := pgmMetric α hα
    let cov := g.leviCivitaConnection
    let Z8 := fun a b ↦ LinearMap.endoDeriv04
      (cov.projectiveCurvature x a b) (g.projectiveTensor cov x)
    let e := fun i ↦ pgmCoordVec i x
    (Z8 (e 0) (e 2) (e 0) (e 2) (e 2) (e 2) = (-1 + α ^ 2) ^ 2 / 9 ∧
      Z8 (e 2) (e 0) (e 0) (e 2) (e 2) (e 2) = -((-1 + α ^ 2) ^ 2 / 9) ∧
      Z8 (e 0) (e 2) (e 0) (e 3) (e 3) (e 2) = (-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / 9 ∧
      Z8 (e 0) (e 2) (e 2) (e 3) (e 3) (e 0) = (-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / 9 ∧
      Z8 (e 0) (e 3) (e 0) (e 2) (e 2) (e 3) = (-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / 9 ∧
      Z8 (e 3) (e 0) (e 2) (e 3) (e 2) (e 0) = (-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / 9 ∧
      Z8 (e 0) (e 3) (e 0) (e 3) (e 3) (e 3) = (-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 4 / 9 ∧
      Z8 (e 3) (e 0) (e 0) (e 3) (e 3) (e 3) = -((-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 4 / 9) ∧
      Z8 (e 0) (e 3) (e 2) (e 3) (e 2) (e 0) = -((-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / 9) ∧
      Z8 (e 2) (e 0) (e 0) (e 3) (e 3) (e 2) = -((-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / 9) ∧
      Z8 (e 2) (e 0) (e 2) (e 3) (e 3) (e 0) = -((-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / 9) ∧
      Z8 (e 3) (e 0) (e 0) (e 2) (e 2) (e 3) =
        -((-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / 9)) ∧
    (Z8 (e 1) (e 2) (e 1) (e 2) (e 2) (e 2) = -((-1 + α ^ 2) ^ 2 / (9 * α ^ 2)) ∧
      Z8 (e 2) (e 1) (e 1) (e 2) (e 2) (e 2) = (-1 + α ^ 2) ^ 2 / (9 * α ^ 2) ∧
      Z8 (e 1) (e 2) (e 1) (e 3) (e 3) (e 2) =
        -((-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / (9 * α ^ 2)) ∧
      Z8 (e 1) (e 2) (e 2) (e 3) (e 3) (e 1) =
        -((-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / (9 * α ^ 2)) ∧
      Z8 (e 1) (e 3) (e 1) (e 2) (e 2) (e 3) =
        -((-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / (9 * α ^ 2)) ∧
      Z8 (e 3) (e 1) (e 2) (e 3) (e 2) (e 1) =
        -((-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / (9 * α ^ 2)) ∧
      Z8 (e 1) (e 3) (e 1) (e 3) (e 3) (e 3) =
        -((-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 4 / (9 * α ^ 2)) ∧
      Z8 (e 3) (e 1) (e 1) (e 3) (e 3) (e 3) =
        (-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 4 / (9 * α ^ 2) ∧
      Z8 (e 1) (e 3) (e 2) (e 3) (e 2) (e 1) =
        (-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / (9 * α ^ 2) ∧
      Z8 (e 2) (e 1) (e 1) (e 3) (e 3) (e 2) =
        (-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / (9 * α ^ 2) ∧
      Z8 (e 2) (e 1) (e 2) (e 3) (e 3) (e 1) =
        (-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / (9 * α ^ 2) ∧
      Z8 (e 3) (e 1) (e 1) (e 2) (e 2) (e 3) =
        (-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / (9 * α ^ 2)) := by
  have hps := (isPseudosymmetric04_iff ..).mp
    (isPseudosymmetric04_projectiveCurvature_all_pgmMetric α hα x).2.2.2.2.1
  have hsw := tachibana04_swap_apply ((pgmMetric α hα).leviCivitaConnection.ricciTensor x)
    ((pgmMetric α hα).projectiveTensor (pgmMetric α hα).leviCivitaConnection x)
  refine ⟨?_, ?_⟩
  · rcases (tachibana04_ricci_projective_pgmCoordVec α hα x).1 with ⟨h1, h2, h3, h4, h5, h6⟩
    simp only [hps _ _, LinearMap.smul_apply, smul_eq_mul, hsw (pgmCoordVec 2 x) (pgmCoordVec 0 x),
      hsw (pgmCoordVec 3 x) (pgmCoordVec 0 x), h1, h2, h3, h4, h5, h6]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  · rcases (tachibana04_ricci_projective_pgmCoordVec α hα x).2 with ⟨h1, h2, h3, h4, h5, h6⟩
    simp only [hps _ _, LinearMap.smul_apply, smul_eq_mul, hsw (pgmCoordVec 2 x) (pgmCoordVec 1 x),
      hsw (pgmCoordVec 3 x) (pgmCoordVec 1 x), h1, h2, h3, h4, h5, h6]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp [hα] <;> ring

/-- Refutation of the `Z⁸` index contradiction between `main.tex:537` and `539`: when `α² ≠ 1`,
`Z⁸_{3432,24} = +(-1 + α²)² sin² θ / (9 α²) ≠ Z⁸_{2443,23}`, whereas `Z⁸_{3432,42} = Z⁸_{2443,23}`.
-/
theorem endoDeriv04_projectiveCurvature_projective_Z8_typo {α : ℝ} (hα : α ≠ 0) (hα1 : α ^ 2 ≠ 1)
    (x : pgmOpen) :
    let cov := (pgmMetric α hα).leviCivitaConnection
    let Z8 := fun a b ↦ LinearMap.endoDeriv04 (cov.projectiveCurvature x a b)
      ((pgmMetric α hα).projectiveTensor cov x)
    Z8 (pgmCoordVec 1 x) (pgmCoordVec 3 x) (pgmCoordVec 2 x) (pgmCoordVec 3 x)
        (pgmCoordVec 2 x) (pgmCoordVec 1 x) ≠
      Z8 (pgmCoordVec 1 x) (pgmCoordVec 2 x) (pgmCoordVec 1 x) (pgmCoordVec 3 x)
        (pgmCoordVec 3 x) (pgmCoordVec 2 x) ∧
      Z8 (pgmCoordVec 3 x) (pgmCoordVec 1 x) (pgmCoordVec 2 x) (pgmCoordVec 3 x)
          (pgmCoordVec 2 x) (pgmCoordVec 1 x) =
        Z8 (pgmCoordVec 1 x) (pgmCoordVec 2 x) (pgmCoordVec 1 x) (pgmCoordVec 3 x)
          (pgmCoordVec 3 x) (pgmCoordVec 2 x) := by
  have hZ := endoDeriv04_projectiveCurvature_projective_pgmCoordVec α hα x
  dsimp only at hZ
  have h1 : -1 + α ^ 2 ≠ 0 := fun h ↦ hα1 (by linarith)
  have hnz : (-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / (9 * α ^ 2) ≠ 0 :=
    div_ne_zero (mul_ne_zero (pow_ne_zero 2 h1) (pow_ne_zero 2 (sin_pgmTheta_ne_zero x)))
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 hα))
  refine ⟨?_, by rw [hZ.2.2.2.2.2.2.1, hZ.2.2.2.1]⟩
  rw [hZ.2.2.2.2.2.2.2.2.2.1, hZ.2.2.2.1]
  intro h; apply hnz; linarith

private lemma sign_refute_04_of {α L : ℝ} (hα : α ≠ 0) (hα1 : α ^ 2 ≠ 1) (x : pgmOpen)
    (hL : 0 < L)
    {I : TangentSpace 𝓘(ℝ, PgmModel) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, PgmModel) x →ₗ[ℝ]
      TangentSpace 𝓘(ℝ, PgmModel) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, PgmModel) x}
    {Z : TangentSpace 𝓘(ℝ, PgmModel) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, PgmModel) x →ₗ[ℝ]
      TangentSpace 𝓘(ℝ, PgmModel) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, PgmModel) x →ₗ[ℝ] ℝ}
    {a b b₁ b₂ b₃ b₄ : Fin 4}
    (hZ : LinearMap.endoDeriv04 (I (pgmCoordVec a x) (pgmCoordVec b x)) Z (pgmCoordVec b₁ x)
        (pgmCoordVec b₂ x) (pgmCoordVec b₃ x) (pgmCoordVec b₄ x) =
      (-1 + α ^ 2) / (L * pgmR x ^ 2) * (pgmMetric α hα x).toBilinForm.tachibana04 Z
        (pgmCoordVec a x) (pgmCoordVec b x) (pgmCoordVec b₁ x) (pgmCoordVec b₂ x)
        (pgmCoordVec b₃ x) (pgmCoordVec b₄ x))
    (hQ : (pgmMetric α hα x).toBilinForm.tachibana04 Z (pgmCoordVec a x) (pgmCoordVec b x)
        (pgmCoordVec b₁ x) (pgmCoordVec b₂ x) (pgmCoordVec b₃ x) (pgmCoordVec b₄ x) ≠ 0)
    (h : (pgmMetric α hα x).toBilinForm.IsPseudosymmetric04 I Z
      (-((-1 + α ^ 2) / (L * pgmR x ^ 2)))) : False := by
  have hev := LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun
    ((isPseudosymmetric04_iff ..).mp h (pgmCoordVec a x) (pgmCoordVec b x))
    (pgmCoordVec b₁ x)) (pgmCoordVec b₂ x)) (pgmCoordVec b₃ x)) (pgmCoordVec b₄ x)
  simp only [LinearMap.smul_apply, smul_eq_mul] at hev
  rw [hZ] at hev
  have hfac : (-1 + α ^ 2) / (L * pgmR x ^ 2) = -((-1 + α ^ 2) / (L * pgmR x ^ 2)) :=
    mul_right_cancel₀ hQ hev
  have h1 : -1 + α ^ 2 ≠ 0 := fun h0 ↦ hα1 (by linarith)
  have hz : (-1 + α ^ 2) / (L * pgmR x ^ 2) = 0 := by linarith
  exact (div_ne_zero h1 (mul_ne_zero hL.ne' (pow_ne_zero 2 (pgmR_ne_zero x)))) hz

/-- Refutation of `-I_R` sign in Propositions 3.3–3.5 (`main.tex:442, 497, 556`): for `α² ≠ 1`,
the negated factors `-((-1 + α²) / (6 r²))` (for `C · R`, `C · C`, `W · R`) and
`-((-1 + α²) / (2 r²))` (for `K · R`) are false under `I_R`. -/
theorem not_isPseudosymmetric04_props_33_to_35_paper_sign {α : ℝ} (hα : α ≠ 0) (hα1 : α ^ 2 ≠ 1)
    (x : pgmOpen) :
    let g := pgmMetric α hα
    let cov := g.leviCivitaConnection
    ¬ (g x).toBilinForm.IsPseudosymmetric04 (g.weylEndo cov x) (g.riemannTensor cov x)
        (-((-1 + α ^ 2) / (6 * pgmR x ^ 2))) ∧
      ¬ (g x).toBilinForm.IsPseudosymmetric04 (g.weylEndo cov x) (g.weylTensor cov x)
        (-((-1 + α ^ 2) / (6 * pgmR x ^ 2))) ∧
      ¬ (g x).toBilinForm.IsPseudosymmetric04 (g.concircularEndo cov x) (g.riemannTensor cov x)
        (-((-1 + α ^ 2) / (6 * pgmR x ^ 2))) ∧
      ¬ (g x).toBilinForm.IsPseudosymmetric04 (g.conharmonicEndo cov x) (g.riemannTensor cov x)
        (-((-1 + α ^ 2) / (2 * pgmR x ^ 2))) := by
  have h1 : -1 + α ^ 2 ≠ 0 := fun h ↦ hα1 (by linarith)
  have hQ1 : (pgmMetric α hα x).toBilinForm.tachibana04
      ((pgmMetric α hα).riemannTensor (pgmMetric α hα).leviCivitaConnection x)
      (pgmCoordVec 0 x) (pgmCoordVec 2 x) (pgmCoordVec 0 x) (pgmCoordVec 3 x)
      (pgmCoordVec 2 x) (pgmCoordVec 3 x) ≠ 0 := by
    rw [(tachibana04_metric_riemann_pgmCoordVec α hα x).1]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 (pgmR_ne_zero x))) h1)
      (pow_ne_zero 2 (sin_pgmTheta_ne_zero x))
  have hQ2 : (pgmMetric α hα x).toBilinForm.tachibana04
      ((pgmMetric α hα).weylTensor (pgmMetric α hα).leviCivitaConnection x)
      (pgmCoordVec 0 x) (pgmCoordVec 2 x) (pgmCoordVec 0 x) (pgmCoordVec 3 x)
      (pgmCoordVec 2 x) (pgmCoordVec 3 x) ≠ 0 := by
    rw [(tachibana04_metric_weyl_pgmCoordVec α hα x).2.2.1]
    exact neg_ne_zero.mpr (div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (pgmR_ne_zero x))
      h1) (pow_ne_zero 2 (sin_pgmTheta_ne_zero x))) (by norm_num))
  refine ⟨fun h ↦ sign_refute_04_of hα hα1 x (by norm_num) ?_ hQ1 h,
    fun h ↦ sign_refute_04_of hα hα1 x (by norm_num) ?_ hQ2 h,
    fun h ↦ sign_refute_04_of hα hα1 x (by norm_num) ?_ hQ1 h,
    fun h ↦ sign_refute_04_of hα hα1 x (by norm_num) ?_ hQ1 h⟩
  · simpa [LinearMap.smul_apply, smul_eq_mul] using LinearMap.congr_fun (LinearMap.congr_fun
      (LinearMap.congr_fun (LinearMap.congr_fun ((isPseudosymmetric04_iff ..).mp
        (isPseudosymmetric04_endo_riemann_pgmMetric α hα x).1 (pgmCoordVec 0 x) (pgmCoordVec 2 x))
        (pgmCoordVec 0 x)) (pgmCoordVec 3 x)) (pgmCoordVec 2 x)) (pgmCoordVec 3 x)
  · simpa [LinearMap.smul_apply, smul_eq_mul] using LinearMap.congr_fun (LinearMap.congr_fun
      (LinearMap.congr_fun (LinearMap.congr_fun ((isPseudosymmetric04_iff ..).mp
        (isPseudosymmetric04_endo_weyl_pgmMetric α hα x).1 (pgmCoordVec 0 x) (pgmCoordVec 2 x))
        (pgmCoordVec 0 x)) (pgmCoordVec 3 x)) (pgmCoordVec 2 x)) (pgmCoordVec 3 x)
  · simpa [LinearMap.smul_apply, smul_eq_mul] using LinearMap.congr_fun (LinearMap.congr_fun
      (LinearMap.congr_fun (LinearMap.congr_fun ((isPseudosymmetric04_iff ..).mp
        (isPseudosymmetric04_endo_riemann_pgmMetric α hα x).2.1 (pgmCoordVec 0 x)
          (pgmCoordVec 2 x))
        (pgmCoordVec 0 x)) (pgmCoordVec 3 x)) (pgmCoordVec 2 x)) (pgmCoordVec 3 x)
  · simpa [LinearMap.smul_apply, smul_eq_mul] using LinearMap.congr_fun (LinearMap.congr_fun
      (LinearMap.congr_fun (LinearMap.congr_fun ((isPseudosymmetric04_iff ..).mp
        (isPseudosymmetric04_endo_riemann_pgmMetric α hα x).2.2 (pgmCoordVec 0 x)
          (pgmCoordVec 2 x))
        (pgmCoordVec 0 x)) (pgmCoordVec 3 x)) (pgmCoordVec 2 x)) (pgmCoordVec 3 x)

/-- Refutation of `-I_R` sign in `C · R = -((-1 + α²) / (6 r²)) Q(g, R)` (Prop 3.3). -/
theorem not_isPseudosymmetric04_weylEndo_riemann_paper_sign {α : ℝ} (hα : α ≠ 0) (hα1 : α ^ 2 ≠ 1)
    (x : pgmOpen) :
    let g := pgmMetric α hα
    let cov := g.leviCivitaConnection
    ¬ (g x).toBilinForm.IsPseudosymmetric04 (g.weylEndo cov x) (g.riemannTensor cov x)
        (-((-1 + α ^ 2) / (6 * pgmR x ^ 2))) :=
  (not_isPseudosymmetric04_props_33_to_35_paper_sign hα hα1 x).1

/-- Refutation of `-I_R` sign in `C · C = -((-1 + α²) / (6 r²)) Q(g, C)` (Prop 3.3). -/
theorem not_isPseudosymmetric04_weylEndo_weyl_paper_sign {α : ℝ} (hα : α ≠ 0) (hα1 : α ^ 2 ≠ 1)
    (x : pgmOpen) :
    let g := pgmMetric α hα
    let cov := g.leviCivitaConnection
    ¬ (g x).toBilinForm.IsPseudosymmetric04 (g.weylEndo cov x) (g.weylTensor cov x)
        (-((-1 + α ^ 2) / (6 * pgmR x ^ 2))) :=
  (not_isPseudosymmetric04_props_33_to_35_paper_sign hα hα1 x).2.1

/-- Refutation of `-I_R` sign in `W · R = -((-1 + α²) / (6 r²)) Q(g, R)` (Prop 3.4). -/
theorem not_isPseudosymmetric04_concircularEndo_riemann_paper_sign {α : ℝ} (hα : α ≠ 0)
    (hα1 : α ^ 2 ≠ 1) (x : pgmOpen) :
    let g := pgmMetric α hα
    let cov := g.leviCivitaConnection
    ¬ (g x).toBilinForm.IsPseudosymmetric04 (g.concircularEndo cov x) (g.riemannTensor cov x)
        (-((-1 + α ^ 2) / (6 * pgmR x ^ 2))) :=
  (not_isPseudosymmetric04_props_33_to_35_paper_sign hα hα1 x).2.2.1

/-- Refutation of `-I_R` sign in `K · R = -((-1 + α²) / (2 r²)) Q(g, R)` (Prop 3.5). -/
theorem not_isPseudosymmetric04_conharmonicEndo_riemann_paper_sign {α : ℝ} (hα : α ≠ 0)
    (hα1 : α ^ 2 ≠ 1) (x : pgmOpen) :
    let g := pgmMetric α hα
    let cov := g.leviCivitaConnection
    ¬ (g x).toBilinForm.IsPseudosymmetric04 (g.conharmonicEndo cov x) (g.riemannTensor cov x)
        (-((-1 + α ^ 2) / (2 * pgmR x ^ 2))) :=
  (not_isPseudosymmetric04_props_33_to_35_paper_sign hα hα1 x).2.2.2

end
end Papers.arxiv_2301_04897
