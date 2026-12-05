module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Krieg, Peter Kritzer, "Homogeneous
   algorithms and solvable problems on cones", arXiv:2311.15767,
   https://arxiv.org/abs/2311.15767, DOI: https://doi.org/10.1016/j.jco.2024.101840. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_15767.HomogeneousSettings

public import PaperLib.Topology.MetricSpace.LipschitzSeminorm

/-!
# Example 2: Lipschitz Space on `[0, 1]` and Bisection Root-Finding

Formalization of the Lipschitz function space `LipIcc01` and Example 2 (`ex_bisection`, `L851-888`
and Figure `ex.pdf`) from David Krieg and Peter Kritzer, *Homogeneous algorithms and solvable
problems on cones* (`arXiv:2311.15767`):

1. **Lipschitz space `LipIcc01`**: Lipschitz-continuous real functions on `[0, 1]` equipped with
   `‖f‖ = max ‖f‖_∞ (lipConst f)`, its unit ball `unitBallLip`, and standard point-evaluation
   functionals `standardInfoLip`.
2. **Example 2 (`ex_bisection`)**: deterministic bisection `bisectRoot f ∈ [0, 1/2]` solving
   `f(z) = (f(0) + f(1/2)) / 2` and solution operator `bisectSolOp f = f(bisectRoot f + 1/2)`.
   This satisfies `(1)`, `(2')` (homogeneous and nonlinear), and `(3)`. An adaptive `Alg (n + 1)`
   achieves worst-case error at most `2⁻¹ ^ n`. We formalize both the literal counterexample to the
   interval-gap claim at `L871` (`x_j = (j + 1) / (2 * (n + 1))`) and the unconditional `1 / (8n)`
   non-adaptive lower bound for every `n ≥ 1`.

## Main declarations

* `Papers.arxiv_2311_15767.LipIcc01`, `Papers.arxiv_2311_15767.unitBallLip`,
  `Papers.arxiv_2311_15767.standardInfoLip`.
* `Papers.arxiv_2311_15767.bisectBracket`, `Papers.arxiv_2311_15767.bisectApprox`,
  `Papers.arxiv_2311_15767.bisectRoot`, `Papers.arxiv_2311_15767.bisectSolOp`,
  `Papers.arxiv_2311_15767.ex_bisection_properties`,
  `Papers.arxiv_2311_15767.ex_bisection_adaptive_upper_bound`,
  `Papers.arxiv_2311_15767.ex_bisection_gap_literal_counterexample`,
  `Papers.arxiv_2311_15767.ex_bisection_nonAdaptive_lower_bound`.

## Source correspondence

* `Krieg_Kritzer_Accepted_Manuscript_2024.tex` (`arXiv:2311.15767`), Section 3:
  - Example 2 (`L851-888`, Figure `ex.pdf`): `LipIcc01`, `bisectRoot`, `bisectSolOp`,
    `ex_bisection_properties`, `ex_bisection_adaptive_upper_bound`,
    `ex_bisection_gap_literal_counterexample`, `ex_bisection_nonAdaptive_lower_bound`.

## Formalization notes

* At `L871`, the text claims any `n` sampling points leave an empty open interval
  `(a, a + 1/(2n)) ⊆ [0, 1/2]`. That literal claim fails when all `n` points lie in `(0, 1/2)` at
  `x_j = (j + 1) / (2 * (n + 1))` (`ex_bisection_gap_literal_counterexample`). The `1 / (8n)`
  non-adaptive lower bound still holds unconditionally by splitting `< n` vs `n` points in
  `(0, 1/2)` (`ex_bisection_nonAdaptive_lower_bound`).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2311_15767

/-! ### 1. Lipschitz Space on `[0, 1]` -/

section LipSpace

/-- Space of Lipschitz-continuous real-valued functions on `[0, 1]`. -/
structure LipIcc01 where
  /-- Underlying real-valued function on `[0, 1]`. -/
  toFun : Set.Icc (0 : ℝ) 1 → ℝ
  /-- Existence of a finite Lipschitz constant on `[0, 1]`. -/
  lipschitz' : ∃ K : ℝ≥0, LipschitzWith K toFun

instance instFunLikeLipIcc01 : FunLike LipIcc01 (Set.Icc (0 : ℝ) 1) ℝ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext]
theorem LipIcc01.ext {f g : LipIcc01} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp]
theorem LipIcc01.coe_mk (toFun : Set.Icc (0 : ℝ) 1 → ℝ)
    (lipschitz' : ∃ K : ℝ≥0, LipschitzWith K toFun) (x : Set.Icc (0 : ℝ) 1) :
    (LipIcc01.mk toFun lipschitz') x = toFun x :=
  rfl

theorem LipIcc01.isLipschitz (f : LipIcc01) : Metric.IsLipschitz (f : Set.Icc (0 : ℝ) 1 → ℝ) :=
  Metric.isLipschitz_iff.mpr f.lipschitz'

/-- Continuous map view of `f : LipIcc01` on the compact interval `[0, 1]`. -/
def LipIcc01.toContinuousMap (f : LipIcc01) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  ⟨f, f.isLipschitz.continuous⟩

@[simp]
theorem LipIcc01.toContinuousMap_apply (f : LipIcc01) (x : Set.Icc (0 : ℝ) 1) :
    f.toContinuousMap x = f x := by
  rw [LipIcc01.toContinuousMap]; rfl

/-- Supremum norm `‖f‖_∞` on `[0, 1]`. -/
def LipIcc01.supNorm (f : LipIcc01) : ℝ :=
  ‖f.toContinuousMap‖

theorem LipIcc01.supNorm_def (f : LipIcc01) :
    f.supNorm = ‖f.toContinuousMap‖ := by
  rw [LipIcc01.supNorm]

theorem LipIcc01.supNorm_nonneg (f : LipIcc01) : 0 ≤ f.supNorm := by
  rw [LipIcc01.supNorm_def]
  exact norm_nonneg _

theorem LipIcc01.abs_apply_le_supNorm (f : LipIcc01) (x : Set.Icc (0 : ℝ) 1) :
    |f x| ≤ f.supNorm := by
  simpa [LipIcc01.supNorm_def] using f.toContinuousMap.norm_coe_le_norm x

theorem LipIcc01.supNorm_le_iff (f : LipIcc01) {C : ℝ} (hC : 0 ≤ C) :
    f.supNorm ≤ C ↔ ∀ x : Set.Icc (0 : ℝ) 1, |f x| ≤ C := by
  rw [LipIcc01.supNorm_def, ContinuousMap.norm_le _ hC]
  simp only [Real.norm_eq_abs, LipIcc01.toContinuousMap_apply]

/-- Optimal Lipschitz constant of `f : LipIcc01`. -/
def LipIcc01.lipConst (f : LipIcc01) : ℝ :=
  sInf { K : ℝ | 0 ≤ K ∧ ∀ x y : Set.Icc (0 : ℝ) 1, |f x - f y| ≤ K * |x.1 - y.1| }

theorem LipIcc01.lipConst_def (f : LipIcc01) :
    f.lipConst =
      sInf { K : ℝ | 0 ≤ K ∧ ∀ x y : Set.Icc (0 : ℝ) 1, |f x - f y| ≤ K * |x.1 - y.1| } := by
  rw [LipIcc01.lipConst]

private lemma LipIcc01.lipConst_eq_seminorm (f : LipIcc01) :
    f.lipConst = Metric.lipschitzSeminorm (f : Set.Icc (0 : ℝ) 1 → ℝ) := by
  rw [LipIcc01.lipConst_def, Metric.lipschitzSeminorm_def]
  simp only [Subtype.dist_eq, Real.dist_eq]

theorem LipIcc01.lipConst_nonneg (f : LipIcc01) : 0 ≤ f.lipConst := by
  rw [f.lipConst_eq_seminorm]
  exact Metric.lipschitzSeminorm_nonneg (f : Set.Icc (0 : ℝ) 1 → ℝ)

theorem LipIcc01.abs_sub_le_lipConst (f : LipIcc01) (x y : Set.Icc (0 : ℝ) 1) :
    |f x - f y| ≤ f.lipConst * |x.1 - y.1| := by
  rw [f.lipConst_eq_seminorm]
  simpa [Subtype.dist_eq, Real.dist_eq] using
    Metric.dist_le_lipschitzSeminorm_mul_dist f.isLipschitz x y

theorem LipIcc01.lipConst_le_of (f : LipIcc01) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ x y : Set.Icc (0 : ℝ) 1, |f x - f y| ≤ K * |x.1 - y.1|) :
    f.lipConst ≤ K := by
  rw [f.lipConst_eq_seminorm]
  refine Metric.lipschitzSeminorm_le_of_forall hK fun x y ↦ ?_
  simpa [Subtype.dist_eq, Real.dist_eq] using h x y

theorem LipIcc01.lipschitz_add (f g : LipIcc01) :
    ∃ K : ℝ≥0, LipschitzWith K (f.toFun + g.toFun) :=
  Metric.isLipschitz_iff.mp (f.isLipschitz.add g.isLipschitz)

theorem LipIcc01.lipschitz_neg (f : LipIcc01) :
    ∃ K : ℝ≥0, LipschitzWith K (-f.toFun) :=
  Metric.isLipschitz_iff.mp f.isLipschitz.neg

theorem LipIcc01.lipschitz_sub (f g : LipIcc01) :
    ∃ K : ℝ≥0, LipschitzWith K (f.toFun - g.toFun) :=
  Metric.isLipschitz_iff.mp (f.isLipschitz.sub g.isLipschitz)

theorem LipIcc01.lipschitz_nsmul (n : ℕ) (f : LipIcc01) :
    ∃ K : ℝ≥0, LipschitzWith K (n • f.toFun) :=
  Metric.isLipschitz_iff.mp (by
    have hf : Metric.IsLipschitz f.toFun := f.isLipschitz
    rw [← Nat.cast_smul_eq_nsmul ℝ n f.toFun]
    exact hf.smul (n : ℝ))

theorem LipIcc01.lipschitz_zsmul (k : ℤ) (f : LipIcc01) :
    ∃ K : ℝ≥0, LipschitzWith K (k • f.toFun) :=
  Metric.isLipschitz_iff.mp (by
    have hf : Metric.IsLipschitz f.toFun := f.isLipschitz
    rw [← Int.cast_smul_eq_zsmul ℝ k f.toFun]
    exact hf.smul (k : ℝ))

theorem LipIcc01.lipschitz_smul (c : ℝ) (f : LipIcc01) :
    ∃ K : ℝ≥0, LipschitzWith K (c • f.toFun) :=
  Metric.isLipschitz_iff.mp (f.isLipschitz.smul c)

instance instZeroLipIcc01 : Zero LipIcc01 where
  zero := ⟨0, ⟨0, LipschitzWith.const' 0⟩⟩

instance instInhabitedLipIcc01 : Inhabited LipIcc01 := ⟨0⟩

@[simp]
theorem LipIcc01.zero_apply (x : Set.Icc (0 : ℝ) 1) : (0 : LipIcc01) x = 0 :=
  rfl

instance instAddLipIcc01 : Add LipIcc01 where
  add f g := ⟨f.toFun + g.toFun, LipIcc01.lipschitz_add f g⟩

@[simp]
theorem LipIcc01.add_apply (f g : LipIcc01) (x : Set.Icc (0 : ℝ) 1) :
    (f + g) x = f x + g x :=
  rfl

instance instNegLipIcc01 : Neg LipIcc01 where
  neg f := ⟨-f.toFun, LipIcc01.lipschitz_neg f⟩

@[simp]
theorem LipIcc01.neg_apply (f : LipIcc01) (x : Set.Icc (0 : ℝ) 1) :
    (-f) x = -f x :=
  rfl

instance instSubLipIcc01 : Sub LipIcc01 where
  sub f g := ⟨f.toFun - g.toFun, LipIcc01.lipschitz_sub f g⟩

@[simp]
theorem LipIcc01.sub_apply (f g : LipIcc01) (x : Set.Icc (0 : ℝ) 1) :
    (f - g) x = f x - g x :=
  rfl

instance instSMulNatLipIcc01 : SMul ℕ LipIcc01 where
  smul n f := ⟨n • f.toFun, LipIcc01.lipschitz_nsmul n f⟩

instance instSMulIntLipIcc01 : SMul ℤ LipIcc01 where
  smul k f := ⟨k • f.toFun, LipIcc01.lipschitz_zsmul k f⟩

instance instSMulRealLipIcc01 : SMul ℝ LipIcc01 where
  smul c f := ⟨c • f.toFun, LipIcc01.lipschitz_smul c f⟩

@[simp]
theorem LipIcc01.smul_apply (c : ℝ) (f : LipIcc01) (x : Set.Icc (0 : ℝ) 1) :
    (c • f) x = c * f x :=
  rfl

theorem LipIcc01.coe_injective :
    Function.Injective (DFunLike.coe : LipIcc01 → Set.Icc (0 : ℝ) 1 → ℝ) :=
  DFunLike.coe_injective

instance instAddCommGroupLipIcc01 : AddCommGroup LipIcc01 :=
  LipIcc01.coe_injective.addCommGroup DFunLike.coe rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModuleRealLipIcc01 : Module ℝ LipIcc01 :=
  LipIcc01.coe_injective.module ℝ
    { toFun := DFunLike.coe, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    fun _ _ ↦ rfl

/-- The norm `‖f‖ = max ‖f‖_∞ (lipConst f)` on `LipIcc01`. -/
instance instNormLipIcc01 : Norm LipIcc01 where
  norm f := max f.supNorm f.lipConst

theorem LipIcc01.norm_def (f : LipIcc01) :
    ‖f‖ = max f.supNorm f.lipConst :=
  rfl

theorem LipIcc01.supNorm_smul (c : ℝ) (f : LipIcc01) :
    (c • f).supNorm = |c| * f.supNorm := by
  have hcm : (c • f).toContinuousMap = c • f.toContinuousMap := by
    ext x; simp
  rw [LipIcc01.supNorm_def, LipIcc01.supNorm_def, hcm, norm_smul, Real.norm_eq_abs]

theorem LipIcc01.lipConst_smul (c : ℝ) (f : LipIcc01) :
    (c • f).lipConst = |c| * f.lipConst := by
  rw [LipIcc01.lipConst_eq_seminorm, LipIcc01.lipConst_eq_seminorm]
  exact Metric.lipschitzSeminorm_smul c (f : Set.Icc (0 : ℝ) 1 → ℝ)

theorem LipIcc01.supNorm_add_le (f g : LipIcc01) :
    (f + g).supNorm ≤ f.supNorm + g.supNorm := by
  have hcm : (f + g).toContinuousMap = f.toContinuousMap + g.toContinuousMap := by
    ext x; simp
  rw [LipIcc01.supNorm_def, LipIcc01.supNorm_def, LipIcc01.supNorm_def, hcm]
  exact norm_add_le _ _

theorem LipIcc01.lipConst_add_le (f g : LipIcc01) :
    (f + g).lipConst ≤ f.lipConst + g.lipConst := by
  rw [LipIcc01.lipConst_eq_seminorm, LipIcc01.lipConst_eq_seminorm,
    LipIcc01.lipConst_eq_seminorm]
  exact Metric.lipschitzSeminorm_add_le f.isLipschitz g.isLipschitz

theorem LipIcc01.norm_nonneg' (f : LipIcc01) : 0 ≤ ‖f‖ := by
  rw [LipIcc01.norm_def]
  exact le_max_of_le_left f.supNorm_nonneg

theorem LipIcc01.norm_smul_eq (c : ℝ) (f : LipIcc01) : ‖c • f‖ = ‖c‖ * ‖f‖ := by
  rw [LipIcc01.norm_def, LipIcc01.norm_def, LipIcc01.supNorm_smul, LipIcc01.lipConst_smul,
    Real.norm_eq_abs, ← mul_max_of_nonneg _ _ (abs_nonneg c)]

theorem LipIcc01.norm_add_le' (f g : LipIcc01) : ‖f + g‖ ≤ ‖f‖ + ‖g‖ := by
  rw [LipIcc01.norm_def, LipIcc01.norm_def, LipIcc01.norm_def]
  exact max_le
    ((LipIcc01.supNorm_add_le f g).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
    ((LipIcc01.lipConst_add_le f g).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))

theorem LipIcc01.norm_eq_zero_iff' (f : LipIcc01) : ‖f‖ = 0 ↔ f = 0 := by
  constructor
  · intro hf
    rw [LipIcc01.norm_def] at hf
    have h0 : f.supNorm = 0 :=
      le_antisymm (le_trans (le_max_left _ _) hf.le) f.supNorm_nonneg
    rw [LipIcc01.supNorm_def, norm_eq_zero] at h0
    ext x
    have hx := congrArg (fun φ : C(Set.Icc (0 : ℝ) 1, ℝ) ↦ φ x) h0
    simpa using hx
  · rintro rfl
    have h1 : (0 : LipIcc01).supNorm = 0 := by
      have hcm : (0 : LipIcc01).toContinuousMap = 0 := by ext x; simp
      rw [LipIcc01.supNorm_def, hcm, norm_zero]
    have h2 : (0 : LipIcc01).lipConst = 0 := by
      rw [LipIcc01.lipConst_eq_seminorm]
      exact Metric.lipschitzSeminorm_zero
    rw [LipIcc01.norm_def, h1, h2, max_self]

instance instNormedAddCommGroupLipIcc01 : NormedAddCommGroup LipIcc01 :=
  NormedAddCommGroup.ofCore
    { norm_nonneg := LipIcc01.norm_nonneg'
      norm_smul := LipIcc01.norm_smul_eq
      norm_triangle := LipIcc01.norm_add_le'
      norm_eq_zero_iff := LipIcc01.norm_eq_zero_iff' }

instance instNormedSpaceRealLipIcc01 : NormedSpace ℝ LipIcc01 :=
  NormedSpace.ofCore
    { norm_nonneg := LipIcc01.norm_nonneg'
      norm_smul := LipIcc01.norm_smul_eq
      norm_triangle := LipIcc01.norm_add_le'
      norm_eq_zero_iff := LipIcc01.norm_eq_zero_iff' }

theorem LipIcc01.supNorm_le_norm (f : LipIcc01) : f.supNorm ≤ ‖f‖ := by
  rw [LipIcc01.norm_def]
  exact le_max_left _ _

theorem LipIcc01.lipConst_le_norm (f : LipIcc01) : f.lipConst ≤ ‖f‖ := by
  rw [LipIcc01.norm_def]
  exact le_max_right _ _

theorem LipIcc01.abs_apply_le_norm (f : LipIcc01) (x : Set.Icc (0 : ℝ) 1) :
    |f x| ≤ ‖f‖ :=
  (f.abs_apply_le_supNorm x).trans f.supNorm_le_norm

theorem LipIcc01.norm_le_iff (f : LipIcc01) {C : ℝ} :
    ‖f‖ ≤ C ↔ f.supNorm ≤ C ∧ f.lipConst ≤ C := by
  rw [LipIcc01.norm_def, max_le_iff]

/-- Unit ball `F = { f : LipIcc01 | ‖f‖ ≤ 1 }`. -/
def unitBallLip : Set LipIcc01 :=
  Metric.closedBall (0 : LipIcc01) 1

theorem unitBallLip_def : unitBallLip = Metric.closedBall (0 : LipIcc01) 1 := by
  rw [unitBallLip]

@[simp]
theorem mem_unitBallLip_iff {f : LipIcc01} : f ∈ unitBallLip ↔ ‖f‖ ≤ 1 := by
  rw [unitBallLip_def, Metric.mem_closedBall, dist_zero_right]

theorem zero_mem_unitBallLip : (0 : LipIcc01) ∈ unitBallLip := by
  simp

/-- Standard point-evaluation information `Λ^std` on `LipIcc01`. -/
def standardInfoLip : Set (LipIcc01 → ℝ) :=
  { L | ∃ x : Set.Icc (0 : ℝ) 1, L = fun f ↦ f x }

theorem standardInfoLip_def :
    standardInfoLip = { L : LipIcc01 → ℝ | ∃ x : Set.Icc (0 : ℝ) 1, L = fun f ↦ f x } := by
  rw [standardInfoLip]

@[simp]
theorem mem_standardInfoLip_iff {L : LipIcc01 → ℝ} :
    L ∈ standardInfoLip ↔ ∃ x : Set.Icc (0 : ℝ) 1, L = fun f ↦ f x := by
  rw [standardInfoLip_def]; rfl

private def clampIcc01 (x : ℝ) : Set.Icc (0 : ℝ) 1 :=
  ⟨max 0 (min x 1), le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

private lemma clampIcc01_coe_of_mem {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (clampIcc01 x).1 = x := by
  dsimp only [clampIcc01]
  rw [min_eq_left hx.2, max_eq_right hx.1]

private lemma abs_max_sub_max_le (u v c : ℝ) : |max u c - max v c| ≤ |u - v| := by
  have h : ∀ a b : ℝ, max a c - max b c ≤ |a - b| := fun a b ↦
    sub_le_iff_le_add'.mpr (max_le (by linarith [le_max_left b c, le_abs_self (a - b)])
      (le_add_of_le_of_nonneg (le_max_right b c) (abs_nonneg _)))
  exact abs_sub_le_iff.mpr ⟨h u v, by rw [abs_sub_comm]; exact h v u⟩

private lemma abs_min_sub_min_le (u v c : ℝ) : |min u c - min v c| ≤ |u - v| := by
  have h : ∀ a b : ℝ, min a c - min b c ≤ |a - b| := fun a b ↦ by
    have hle : min a c - |a - b| ≤ min b c :=
      le_min (by linarith [min_le_left a c, le_abs_self (a - b)])
        (by linarith [min_le_right a c, abs_nonneg (a - b)])
    linarith
  exact abs_sub_le_iff.mpr ⟨h u v, by rw [abs_sub_comm]; exact h v u⟩

private lemma lipschitzWith_ite_le {a : ℝ} {g h : ℝ → ℝ} {K₁ K₂ : ℝ≥0}
    (hg : LipschitzWith K₁ g) (hh : LipschitzWith K₂ h) (hga : g a = h a) :
    LipschitzWith (max K₁ K₂) (fun x ↦ if x ≤ a then g x else h x) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  wlog hxy : x ≤ y generalizing x y
  · rw [dist_comm, dist_comm x y]
    exact this y x (le_of_not_ge hxy)
  have hK₁ : (K₁ : ℝ) ≤ (max K₁ K₂ : ℝ≥0) := mod_cast le_max_left K₁ K₂
  have hK₂ : (K₂ : ℝ) ≤ (max K₁ K₂ : ℝ≥0) := mod_cast le_max_right K₁ K₂
  by_cases hy : y ≤ a
  · have hx : x ≤ a := hxy.trans hy
    simp only [hx, hy, ↓reduceIte]
    exact (lipschitzWith_iff_dist_le_mul.mp hg x y).trans
      (mul_le_mul_of_nonneg_right hK₁ dist_nonneg)
  · have hay : a < y := not_le.mp hy
    by_cases hx : x ≤ a
    · simp only [hx, hy, ↓reduceIte]
      have h1 := lipschitzWith_iff_dist_le_mul.mp hg x a
      have h2 := lipschitzWith_iff_dist_le_mul.mp hh a y
      rw [hga] at h1
      calc
        dist (g x) (h y) ≤ dist (g x) (h a) + dist (h a) (h y) := dist_triangle _ _ _
        _ ≤ K₁ * dist x a + K₂ * dist a y := add_le_add h1 h2
        _ ≤ (max K₁ K₂ : ℝ≥0) * dist x a + (max K₁ K₂ : ℝ≥0) * dist a y :=
            add_le_add (mul_le_mul_of_nonneg_right hK₁ dist_nonneg)
              (mul_le_mul_of_nonneg_right hK₂ dist_nonneg)
        _ = (max K₁ K₂ : ℝ≥0) * dist x y := by
            rw [Real.dist_eq, Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx),
              abs_of_nonpos (sub_nonpos.mpr hay.le), abs_of_nonpos (sub_nonpos.mpr hxy)]
            ring
    · simp only [hx, hy, ↓reduceIte]
      exact (lipschitzWith_iff_dist_le_mul.mp hh x y).trans
        (mul_le_mul_of_nonneg_right hK₂ dist_nonneg)

end LipSpace

/-! ### 2. Example 2: Bisection Root-Finding (`L851-888`, Figure `ex.pdf`) -/

section ExampleTwo

/-- Deterministic bisection bracket sequence `[a_k, b_k] ⊆ [0, 1/2]` targeting
`m = (f 0 + f (1/2)) / 2` via the scale-invariant sign rule `(f c - m) * (f (1/2) - f 0) ≥ 0`. -/
def bisectBracket (f : LipIcc01) : ℕ → ℝ × ℝ
  | 0 => (0, 1 / 2)
  | k + 1 =>
    let iv := bisectBracket f k
    let c := (iv.1 + iv.2) / 2
    let m := (f ⟨0, le_rfl, zero_le_one⟩ + f ⟨1 / 2, by norm_num, by norm_num⟩) / 2
    let d := f ⟨1 / 2, by norm_num, by norm_num⟩ - f ⟨0, le_rfl, zero_le_one⟩
    if 0 ≤ (f (clampIcc01 c) - m) * d then (iv.1, c) else (c, iv.2)

@[simp]
theorem bisectBracket_zero (f : LipIcc01) : bisectBracket f 0 = (0, 1 / 2) := by
  rw [bisectBracket]

private lemma bisectBracket_succ (f : LipIcc01) (k : ℕ) :
    bisectBracket f (k + 1) =
      let iv := bisectBracket f k
      let c := (iv.1 + iv.2) / 2
      let m := (f ⟨0, le_rfl, zero_le_one⟩ + f ⟨1 / 2, by norm_num, by norm_num⟩) / 2
      let d := f ⟨1 / 2, by norm_num, by norm_num⟩ - f ⟨0, le_rfl, zero_le_one⟩
      if 0 ≤ (f (clampIcc01 c) - m) * d then (iv.1, c) else (c, iv.2) := by
  rw [bisectBracket]

/-- Midpoint approximation `z_k(f)` after `k` bisection steps. -/
def bisectApprox (f : LipIcc01) (k : ℕ) : ℝ :=
  ((bisectBracket f k).1 + (bisectBracket f k).2) / 2

theorem bisectApprox_def (f : LipIcc01) (k : ℕ) :
    bisectApprox f k = ((bisectBracket f k).1 + (bisectBracket f k).2) / 2 := by
  rw [bisectApprox]

/-- Limit `z(f) ∈ [0, 1/2]` of the deterministic bisection method. -/
def bisectRoot (f : LipIcc01) : ℝ :=
  ⨆ k : ℕ, (bisectBracket f k).1

theorem bisectRoot_def (f : LipIcc01) :
    bisectRoot f = ⨆ k : ℕ, (bisectBracket f k).1 := by
  rw [bisectRoot]

private lemma bisectBracket_inv (f : LipIcc01) (k : ℕ) :
    let a := (bisectBracket f k).1
    let b := (bisectBracket f k).2
    let m := (f ⟨0, le_rfl, zero_le_one⟩ + f ⟨1 / 2, by norm_num, by norm_num⟩) / 2
    let d := f ⟨1 / 2, by norm_num, by norm_num⟩ - f ⟨0, le_rfl, zero_le_one⟩
    0 ≤ a ∧ a ≤ b ∧ b ≤ 1 / 2 ∧ b - a = (2⁻¹ : ℝ) ^ (k + 1) ∧
      (f (clampIcc01 a) - m) * d ≤ 0 ∧ 0 ≤ (f (clampIcc01 b) - m) * d := by
  induction k with
  | zero =>
      simp only [bisectBracket_zero, zero_add, pow_one]
      have ha : clampIcc01 0 = ⟨0, le_rfl, zero_le_one⟩ :=
        Subtype.ext (clampIcc01_coe_of_mem ⟨le_rfl, zero_le_one⟩)
      have hb : clampIcc01 (1 / 2) = ⟨1 / 2, by norm_num, by norm_num⟩ :=
        Subtype.ext (clampIcc01_coe_of_mem ⟨by norm_num, by norm_num⟩)
      rw [ha, hb]
      have hsq : 0 ≤ (f ⟨1 / 2, by norm_num, by norm_num⟩ - f ⟨0, le_rfl, zero_le_one⟩) ^ 2 / 2 :=
        by positivity
      refine ⟨le_rfl, by norm_num, le_rfl, by norm_num, ?_, ?_⟩
      · linarith [show (f ⟨0, le_rfl, zero_le_one⟩ -
            (f ⟨0, le_rfl, zero_le_one⟩ + f ⟨1 / 2, by norm_num, by norm_num⟩) / 2) *
            (f ⟨1 / 2, by norm_num, by norm_num⟩ - f ⟨0, le_rfl, zero_le_one⟩) =
          -((f ⟨1 / 2, by norm_num, by norm_num⟩ - f ⟨0, le_rfl, zero_le_one⟩) ^ 2 / 2) by ring]
      · linarith [show (f ⟨1 / 2, by norm_num, by norm_num⟩ -
            (f ⟨0, le_rfl, zero_le_one⟩ + f ⟨1 / 2, by norm_num, by norm_num⟩) / 2) *
            (f ⟨1 / 2, by norm_num, by norm_num⟩ - f ⟨0, le_rfl, zero_le_one⟩) =
          (f ⟨1 / 2, by norm_num, by norm_num⟩ - f ⟨0, le_rfl, zero_le_one⟩) ^ 2 / 2 by ring]
  | succ k ih =>
      rcases ih with ⟨ha, hab, hb, hlen, hfa, hfb⟩
      rw [bisectBracket_succ]
      dsimp only
      split_ifs with hcond
      · refine ⟨ha, by linarith, by linarith, ?_, hfa, hcond⟩
        rw [pow_succ]; linarith
      · refine ⟨by linarith, by linarith, hb, ?_, (not_le.mp hcond).le, hfb⟩
        rw [pow_succ]; linarith

private lemma bisectBracket_fst_mono (f : LipIcc01) : Monotone fun k ↦ (bisectBracket f k).1 :=
  monotone_nat_of_le_succ fun k ↦ by
    have ⟨_, hab, _⟩ := bisectBracket_inv f k
    rw [bisectBracket_succ]; dsimp only; split_ifs <;> linarith

private lemma bisectBracket_snd_anti (f : LipIcc01) : Antitone fun k ↦ (bisectBracket f k).2 :=
  antitone_nat_of_succ_le fun k ↦ by
    have ⟨_, hab, _⟩ := bisectBracket_inv f k
    rw [bisectBracket_succ]; dsimp only; split_ifs <;> linarith

private lemma bisectBracket_fst_le_snd (f : LipIcc01) (j k : ℕ) :
    (bisectBracket f j).1 ≤ (bisectBracket f k).2 := by
  have hj := (bisectBracket_fst_mono f) (le_max_left j k)
  have hk := (bisectBracket_snd_anti f) (le_max_right j k)
  exact hj.trans ((bisectBracket_inv f (max j k)).2.1.trans hk)

theorem bisectRoot_mem_bracket (f : LipIcc01) (k : ℕ) :
    (bisectBracket f k).1 ≤ bisectRoot f ∧ bisectRoot f ≤ (bisectBracket f k).2 := by
  rw [bisectRoot_def]
  have hbdd : BddAbove (Set.range fun j ↦ (bisectBracket f j).1) :=
    ⟨1 / 2, fun _ ⟨j, hj⟩ ↦ hj ▸ (bisectBracket_inv f j).2.1.trans (bisectBracket_inv f j).2.2.1⟩
  refine ⟨le_ciSup hbdd k, ciSup_le fun j ↦ bisectBracket_fst_le_snd f j k⟩

theorem bisectRoot_mem_Icc (f : LipIcc01) :
    bisectRoot f ∈ Set.Icc (0 : ℝ) (1 / 2) := by
  have h0 := bisectRoot_mem_bracket f 0
  simp only [bisectBracket_zero] at h0
  exact h0

theorem abs_bisectRoot_sub_bisectApprox (f : LipIcc01) (k : ℕ) :
    |bisectRoot f - bisectApprox f k| ≤ (2⁻¹ : ℝ) ^ (k + 2) := by
  obtain ⟨hlo, hhi⟩ := bisectRoot_mem_bracket f k
  have hlen := (bisectBracket_inv f k).2.2.2.1
  rw [bisectApprox_def, abs_le, pow_succ]
  constructor <;> linarith

theorem apply_bisectRoot (f : LipIcc01) :
    f ⟨bisectRoot f, (bisectRoot_mem_Icc f).1, (bisectRoot_mem_Icc f).2.trans (by norm_num)⟩ =
      (f ⟨0, le_rfl, zero_le_one⟩ + f ⟨1 / 2, by norm_num, by norm_num⟩) / 2 := by
  let m : ℝ := (f ⟨0, le_rfl, zero_le_one⟩ + f ⟨1 / 2, by norm_num, by norm_num⟩) / 2
  let d : ℝ := f ⟨1 / 2, by norm_num, by norm_num⟩ - f ⟨0, le_rfl, zero_le_one⟩
  let zPt : Set.Icc (0 : ℝ) 1 :=
    ⟨bisectRoot f, (bisectRoot_mem_Icc f).1, (bisectRoot_mem_Icc f).2.trans (by norm_num)⟩
  rcases eq_or_ne d 0 with hd0 | hdne
  · have hleft : ∀ k : ℕ, bisectBracket f k = (0, (2⁻¹ : ℝ) ^ (k + 1)) := by
      intro k
      induction k with
      | zero => simp [bisectBracket_zero]
      | succ k ih =>
          rw [bisectBracket_succ, ih]
          dsimp only
          have hcond : 0 ≤ (f (clampIcc01 ((0 + (2⁻¹ : ℝ) ^ (k + 1)) / 2)) - m) * d := by
            simp [hd0]
          rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot hcond).elim]
          ext <;> [rfl; (rw [pow_succ]; ring)]
    have hz0 : bisectRoot f = 0 := by
      rw [bisectRoot_def]
      simp [hleft]
    have hzPt : zPt = ⟨0, le_rfl, zero_le_one⟩ := Subtype.ext hz0
    have hf0h : f ⟨1 / 2, by norm_num, by norm_num⟩ = f ⟨0, le_rfl, zero_le_one⟩ :=
      sub_eq_zero.mp hd0
    change f zPt = m
    dsimp only [m]
    rw [hzPt, hf0h]
    ring
  · have hpow : Tendsto (fun k : ℕ ↦ (2⁻¹ : ℝ) ^ (k + 1)) atTop (𝓝 0) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1))
    have hfst_tend : Tendsto (fun k : ℕ ↦ (bisectBracket f k).1) atTop (𝓝 (bisectRoot f)) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (f := fun k : ℕ ↦ (bisectBracket f k).1)
        (g := fun k : ℕ ↦ bisectRoot f - (2⁻¹ : ℝ) ^ (k + 1))
        (h := fun _ ↦ bisectRoot f) ?_ tendsto_const_nhds
        (fun k ↦ by
          have := (bisectBracket_inv f k).2.2.2.1
          linarith [(bisectRoot_mem_bracket f k).2])
        (fun k ↦ (bisectRoot_mem_bracket f k).1)
      simpa using (tendsto_const_nhds (x := bisectRoot f)).sub hpow
    have hsnd_tend : Tendsto (fun k : ℕ ↦ (bisectBracket f k).2) atTop (𝓝 (bisectRoot f)) := by
      have heq : (fun k : ℕ ↦ (bisectBracket f k).2) =
          fun k : ℕ ↦ (bisectBracket f k).1 + (2⁻¹ : ℝ) ^ (k + 1) := by
        ext k; linarith [(bisectBracket_inv f k).2.2.2.1]
      rw [heq]
      simpa using hfst_tend.add hpow
    have hcl_fst : Tendsto (fun k : ℕ ↦ clampIcc01 (bisectBracket f k).1) atTop (𝓝 zPt) := by
      rw [tendsto_subtype_rng]
      refine hfst_tend.congr fun k ↦ ?_
      have hinv := bisectBracket_inv f k
      exact (clampIcc01_coe_of_mem ⟨hinv.1, hinv.2.1.trans (hinv.2.2.1.trans (by norm_num))⟩).symm
    have hcl_snd : Tendsto (fun k : ℕ ↦ clampIcc01 (bisectBracket f k).2) atTop (𝓝 zPt) := by
      rw [tendsto_subtype_rng]
      refine hsnd_tend.congr fun k ↦ ?_
      have hinv := bisectBracket_inv f k
      exact (clampIcc01_coe_of_mem ⟨hinv.1.trans hinv.2.1, hinv.2.2.1.trans (by norm_num)⟩).symm
    have hcont : Continuous fun x : Set.Icc (0 : ℝ) 1 ↦ (f x - m) * d :=
      (f.toContinuousMap.continuous.sub continuous_const).mul continuous_const
    have hle0 : (f zPt - m) * d ≤ 0 :=
      le_of_tendsto ((hcont.tendsto zPt).comp hcl_fst)
        (Eventually.of_forall fun k ↦ (bisectBracket_inv f k).2.2.2.2.1)
    have hge0 : 0 ≤ (f zPt - m) * d :=
      ge_of_tendsto ((hcont.tendsto zPt).comp hcl_snd)
        (Eventually.of_forall fun k ↦ (bisectBracket_inv f k).2.2.2.2.2)
    have hmul0 : (f zPt - m) * d = 0 := le_antisymm hle0 hge0
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_right hdne)

theorem bisectBracket_smul {c : ℝ} (hc : c ≠ 0) (f : LipIcc01) (k : ℕ) :
    bisectBracket (c • f) k = bisectBracket f k := by
  induction k with
  | zero => simp [bisectBracket_zero]
  | succ k ih =>
      rw [bisectBracket_succ, bisectBracket_succ, ih]
      dsimp only
      have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
      have hmul :
          ((c • f) (clampIcc01 (((bisectBracket f k).1 + (bisectBracket f k).2) / 2)) -
              ((c • f) ⟨0, le_rfl, zero_le_one⟩ + (c • f) ⟨1 / 2, by norm_num, by norm_num⟩) / 2) *
            ((c • f) ⟨1 / 2, by norm_num, by norm_num⟩ - (c • f) ⟨0, le_rfl, zero_le_one⟩) =
          c ^ 2 *
            ((f (clampIcc01 (((bisectBracket f k).1 + (bisectBracket f k).2) / 2)) -
                (f ⟨0, le_rfl, zero_le_one⟩ + f ⟨1 / 2, by norm_num, by norm_num⟩) / 2) *
              (f ⟨1 / 2, by norm_num, by norm_num⟩ - f ⟨0, le_rfl, zero_le_one⟩)) := by
        simp only [LipIcc01.smul_apply]; ring
      simp only [hmul, mul_nonneg_iff_of_pos_left hc2]

theorem bisectRoot_smul {c : ℝ} (hc : c ≠ 0) (f : LipIcc01) :
    bisectRoot (c • f) = bisectRoot f := by
  simp only [bisectRoot_def, bisectBracket_smul hc f]

/-- Solution operator `S(f) = f(z(f) + 1/2)` for Example 2. -/
def bisectSolOp (f : LipIcc01) : ℝ :=
  f ⟨bisectRoot f + 1 / 2,
    by linarith [(bisectRoot_mem_Icc f).1],
    by linarith [(bisectRoot_mem_Icc f).2]⟩

theorem bisectSolOp_apply (f : LipIcc01) :
    bisectSolOp f =
      f ⟨bisectRoot f + 1 / 2,
        by linarith [(bisectRoot_mem_Icc f).1],
        by linarith [(bisectRoot_mem_Icc f).2]⟩ := by
  rw [bisectSolOp]

theorem bisectSolOp_isHomogeneous : IsHomogeneous ℝ bisectSolOp := by
  intro c f
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul, bisectSolOp_apply, LipIcc01.zero_apply, zero_smul]
  · rw [bisectSolOp_apply, bisectSolOp_apply, LipIcc01.smul_apply, smul_eq_mul]
    congr 1
    exact congrArg f
      (Subtype.ext (show bisectRoot (c • f) + 1 / 2 = bisectRoot f + 1 / 2 by
        rw [bisectRoot_smul hc f]))

theorem bisectSolOp_isPosHomogeneous : IsPosHomogeneous ℝ bisectSolOp :=
  bisectSolOp_isHomogeneous.isPosHomogeneous

theorem bisectSolOp_not_linear : ¬ IsLinearMap ℝ bisectSolOp := by
  intro hlin
  let f₁ : LipIcc01 := ⟨fun x ↦ x.1, ⟨1, fun x y ↦ by simp [Subtype.edist_eq]⟩⟩
  let f₂ : LipIcc01 :=
    ⟨fun x ↦ max (1 / 2 - x.1) 0,
      ⟨1, by
        rw [lipschitzWith_iff_dist_le_mul]
        intro a b
        rw [Real.dist_eq, Subtype.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
        exact (abs_max_sub_max_le (1 / 2 - a.1) (1 / 2 - b.1) 0).trans_eq
          (by rw [show (1 / 2 - a.1) - (1 / 2 - b.1) = -(a.1 - b.1) by ring, abs_neg])⟩⟩
  have hz1 : bisectRoot f₁ = 1 / 4 := by
    have h := apply_bisectRoot f₁
    dsimp only [f₁, LipIcc01.coe_mk] at h
    linarith
  have hz2 : bisectRoot f₂ = 1 / 4 := by
    have h := apply_bisectRoot f₂
    dsimp only [f₂, LipIcc01.coe_mk] at h
    have hmax : max (1 / 2 - bisectRoot f₂) 0 = 1 / 4 := by
      have h0 : max (1 / 2 - (0 : ℝ)) 0 = 1 / 2 := by norm_num
      have h1 : max (1 / 2 - (1 / 2 : ℝ)) 0 = 0 := by norm_num
      linarith [h, h0, h1]
    rcases max_choice (1 / 2 - bisectRoot f₂) 0 with heq | heq
    · linarith
    · linarith
  have h12_eq : (f₁ + f₂) ⟨0, le_rfl, zero_le_one⟩ = (f₁ + f₂) ⟨1 / 2, by norm_num, by norm_num⟩ :=
    by simp [f₁, f₂]
  have hleft : ∀ k : ℕ, bisectBracket (f₁ + f₂) k = (0, (2⁻¹ : ℝ) ^ (k + 1)) := by
    intro k
    induction k with
    | zero => simp [bisectBracket_zero]
    | succ k ih =>
        rw [bisectBracket_succ, ih]
        dsimp only
        have hd0 : (f₁ + f₂) ⟨1 / 2, by norm_num, by norm_num⟩ -
            (f₁ + f₂) ⟨0, le_rfl, zero_le_one⟩ = 0 := sub_eq_zero.mpr h12_eq.symm
        have hcond : 0 ≤ ((f₁ + f₂) (clampIcc01 ((0 + (2⁻¹ : ℝ) ^ (k + 1)) / 2)) -
            ((f₁ + f₂) ⟨0, le_rfl, zero_le_one⟩ +
              (f₁ + f₂) ⟨1 / 2, by norm_num, by norm_num⟩) / 2) *
            ((f₁ + f₂) ⟨1 / 2, by norm_num, by norm_num⟩ -
              (f₁ + f₂) ⟨0, le_rfl, zero_le_one⟩) := by
          rw [hd0, mul_zero]
        rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot hcond).elim]
        ext <;> [rfl; (rw [pow_succ]; ring)]
  have hz12 : bisectRoot (f₁ + f₂) = 0 := by
    rw [bisectRoot_def]
    simp [hleft]
  have hs1 : bisectSolOp f₁ = 3 / 4 := by
    rw [bisectSolOp_apply]
    dsimp only [f₁, LipIcc01.coe_mk]
    linarith
  have hs2 : bisectSolOp f₂ = 0 := by
    rw [bisectSolOp_apply]
    dsimp only [f₂, LipIcc01.coe_mk]
    rw [hz2]
    exact max_eq_right (by norm_num)
  have hs12 : bisectSolOp (f₁ + f₂) = 1 / 2 := by
    rw [bisectSolOp_apply]
    simp only [LipIcc01.add_apply, f₁, f₂, LipIcc01.coe_mk, hz12]
    norm_num
  have hadd := hlin.map_add f₁ f₂
  linarith

/-- Verification of `(1)`, `(2')`, and `(3)` for Example 2. -/
theorem ex_bisection_properties :
    (unitBallLip.Nonempty ∧ IsRealConvex ℝ unitBallLip ∧ Balanced ℝ unitBallLip) ∧
      (IsPosHomogeneous ℝ bisectSolOp ∧ IsHomogeneous ℝ bisectSolOp ∧ ¬ IsLinearMap ℝ bisectSolOp) ∧
      (∀ L ∈ standardInfoLip, IsLinearMap ℝ L) := by
  refine ⟨⟨⟨0, zero_mem_unitBallLip⟩, ?_, ?_⟩,
    ⟨bisectSolOp_isPosHomogeneous, bisectSolOp_isHomogeneous, bisectSolOp_not_linear⟩, ?_⟩
  · rw [isRealConvex_iff_convex, unitBallLip_def]
    exact convex_closedBall (0 : LipIcc01) 1
  · rw [unitBallLip_def]
    exact balanced_closedBall_zero (𝕜 := ℝ) (E := LipIcc01) (r := 1)
  · intro L hL
    obtain ⟨x, rfl⟩ := mem_standardInfoLip_iff.mp hL
    exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

private def bisectBracketFromVals (v0 vhalf : ℝ) (fvals : ℕ → ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, 1 / 2)
  | k + 1 =>
    let iv := bisectBracketFromVals v0 vhalf fvals k
    let c := (iv.1 + iv.2) / 2
    let m := (v0 + vhalf) / 2
    let d := vhalf - v0
    if 0 ≤ (fvals k - m) * d then (iv.1, c) else (c, iv.2)

private lemma bisectBracketFromVals_congr (v0 vhalf : ℝ) {f₁ f₂ : ℕ → ℝ} {k : ℕ}
    (h : ∀ t < k, f₁ t = f₂ t) :
    bisectBracketFromVals v0 vhalf f₁ k = bisectBracketFromVals v0 vhalf f₂ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [bisectBracketFromVals, bisectBracketFromVals,
        ih fun t ht ↦ h t (Nat.lt_succ_of_lt ht), h k (Nat.lt_succ_self k)]

private def bisectionQueryPoint (n j : ℕ) (prev : Fin j → ℝ) : Set.Icc (0 : ℝ) 1 :=
  if hj0 : j = 0 then
    if n = 1 then ⟨3 / 4, by norm_num, by norm_num⟩ else ⟨0, le_rfl, zero_le_one⟩
  else if hj1 : j = 1 then ⟨1 / 2, by norm_num, by norm_num⟩
  else
    let v0 := prev ⟨0, by omega⟩
    let vhalf := prev ⟨1, by omega⟩
    let fvals : ℕ → ℝ := fun t ↦ if ht : 2 + t < j then prev ⟨2 + t, ht⟩ else 0
    let iv := bisectBracketFromVals v0 vhalf fvals (j - 2)
    let zApprox := (iv.1 + iv.2) / 2
    if j < n then clampIcc01 zApprox else clampIcc01 (zApprox + 1 / 2)

private def bisectionAdaptiveAlg (n : ℕ) :
    Alg (n + 1) ℝ LipIcc01 ℝ standardInfoLip where
  info :=
    { selector := fun j prev f ↦ f (bisectionQueryPoint n j.1 prev)
      mem_pool := fun j prev ↦ ⟨bisectionQueryPoint n j.1 prev, rfl⟩ }
  recovery y :=
    if n = 0 then 0
    else if n = 1 then y ⟨0, by omega⟩
    else y ⟨n, Nat.lt_succ_self n⟩

/-- Adaptive upper bound (`L867`): for every `n : ℕ`, there is an adaptive algorithm using `n + 1`
evaluations with worst-case error at most `2⁻¹ ^ n` on `unitBallLip`. -/
theorem ex_bisection_adaptive_upper_bound (n : ℕ) :
    ∃ A : Alg (n + 1) ℝ LipIcc01 ℝ standardInfoLip,
      worstCaseErr A.eval bisectSolOp unitBallLip ≤ ENNReal.ofReal ((2⁻¹ : ℝ) ^ n) := by
  refine ⟨bisectionAdaptiveAlg n, ?_⟩
  rw [worstCaseErr_def]
  refine iSup₂_le fun f hf ↦ ?_
  rw [mem_unitBallLip_iff] at hf
  have hreal : |bisectSolOp f - (bisectionAdaptiveAlg n).eval f| ≤ (2⁻¹ : ℝ) ^ n := by
    by_cases hn0 : n = 0
    · subst hn0
      simp only [bisectionAdaptiveAlg, Alg.eval_apply, ↓reduceIte, sub_zero, pow_zero]
      exact (f.abs_apply_le_norm _).trans hf
    · by_cases hn1 : n = 1
      · subst hn1
        have hev1 : (bisectionAdaptiveAlg 1).eval f =
            (bisectionAdaptiveAlg 1).info.eval f ⟨0, by omega⟩ := rfl
        have hy0 : (bisectionAdaptiveAlg 1).info.eval f ⟨0, by omega⟩ =
            f ⟨3 / 4, by norm_num, by norm_num⟩ := by
          rw [InfoMapping.eval_apply]
          simp [bisectionAdaptiveAlg, bisectionQueryPoint]
        rw [hev1, hy0, bisectSolOp_apply]
        calc
          |f _ - f ⟨3 / 4, by norm_num, by norm_num⟩|
              ≤ f.lipConst * |(bisectRoot f + 1 / 2) - 3 / 4| := f.abs_sub_le_lipConst _ _
          _ ≤ 1 * |bisectRoot f - 1 / 4| := by
              refine mul_le_mul (f.lipConst_le_norm.trans hf) ?_ (abs_nonneg _) zero_le_one
              rw [show (bisectRoot f + 1 / 2) - 3 / 4 = bisectRoot f - 1 / 4 by ring]
          _ ≤ 1 * (2⁻¹ : ℝ) ^ (0 + 2) := by
              refine mul_le_mul_of_nonneg_left ?_ zero_le_one
              rw [show (1 / 4 : ℝ) = bisectApprox f 0 by
                rw [bisectApprox_def, bisectBracket_zero]; norm_num]
              exact abs_bisectRoot_sub_bisectApprox f 0
          _ ≤ (2⁻¹ : ℝ) ^ 1 := by norm_num
      · have hn2 : 2 ≤ n := by omega
        set y := (bisectionAdaptiveAlg n).info.eval f
        have hy_apply : ∀ j : Fin (n + 1),
            y j = f (bisectionQueryPoint n j.1 fun i : Fin j.1 ↦ y ⟨i.1, i.2.trans j.2⟩) :=
          fun j ↦ (bisectionAdaptiveAlg n).info.eval_apply f j
        have hy0 : y ⟨0, by omega⟩ = f ⟨0, le_rfl, zero_le_one⟩ := by
          rw [hy_apply ⟨0, by omega⟩]
          simp [bisectionQueryPoint, hn1]
        have hy1 : y ⟨1, by omega⟩ = f ⟨1 / 2, by norm_num, by norm_num⟩ := by
          rw [hy_apply ⟨1, by omega⟩]
          simp [bisectionQueryPoint]
        have hstep : ∀ k : ℕ, k ≤ n - 2 →
            let v0 := y ⟨0, by omega⟩
            let vhalf := y ⟨1, by omega⟩
            let fvals : ℕ → ℝ := fun t ↦ if ht : 2 + t < n then y ⟨2 + t, by omega⟩ else 0
            bisectBracketFromVals v0 vhalf fvals k = bisectBracket f k ∧
              (∀ hklt : k < n - 2,
                y ⟨2 + k, by omega⟩ =
                  f (clampIcc01 (((bisectBracket f k).1 + (bisectBracket f k).2) / 2))) := by
          intro k
          induction k with
          | zero =>
              intro hk
              refine ⟨rfl, fun hklt ↦ ?_⟩
              have hj2 : (2 : ℕ) < n := by omega
              rw [hy_apply ⟨2, by omega⟩]
              simp [bisectionQueryPoint, hj2, bisectBracketFromVals, bisectBracket_zero]
          | succ k ih =>
              intro hk
              obtain ⟨hbr, hval⟩ := ih (Nat.le_of_succ_le hk)
              have hval_k := hval (by omega)
              have hbr_succ :
                  bisectBracketFromVals (y ⟨0, by omega⟩) (y ⟨1, by omega⟩)
                    (fun t ↦ if ht : 2 + t < n then y ⟨2 + t, by omega⟩ else 0) (k + 1) =
                  bisectBracket f (k + 1) := by
                rw [bisectBracketFromVals, bisectBracket_succ, hbr]
                dsimp only
                have h2k : 2 + k < n := by omega
                rw [dite_eq_left h2k, hval_k, hy0, hy1]
              refine ⟨hbr_succ, fun hklt ↦ ?_⟩
              have hjk : 2 + (k + 1) < n := by omega
              rw [hy_apply ⟨2 + (k + 1), by omega⟩]
              simp only [bisectionQueryPoint, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, false_and,
                ↓reduceDIte, show 2 + (k + 1) ≠ 1 by omega, show 2 + (k + 1) - 2 = k + 1 by omega,
                hjk, ↓reduceIte]
              have hcongr :
                  bisectBracketFromVals (y ⟨0, by omega⟩) (y ⟨1, by omega⟩)
                    (fun t ↦ if ht : 2 + t < 2 + (k + 1) then y ⟨2 + t, by omega⟩ else 0)
                    (k + 1) =
                  bisectBracketFromVals (y ⟨0, by omega⟩) (y ⟨1, by omega⟩)
                    (fun t ↦ if ht : 2 + t < n then y ⟨2 + t, by omega⟩ else 0) (k + 1) := by
                refine bisectBracketFromVals_congr _ _ fun t ht ↦ ?_
                have ht1 : 2 + t < 2 + (k + 1) := by omega
                have ht2 : 2 + t < n := by omega
                simp [ht1, ht2]
              rw [hcongr, hbr_succ]
        have hbr_end := (hstep (n - 2) le_rfl).1
        have hyn :
            y ⟨n, Nat.lt_succ_self n⟩ = f (clampIcc01 (bisectApprox f (n - 2) + 1 / 2)) := by
          rw [hy_apply ⟨n, Nat.lt_succ_self n⟩]
          simp only [bisectionQueryPoint, show n ≠ 0 from hn0, ↓reduceDIte,
            show n ≠ 1 from hn1, lt_irrefl n, ↓reduceIte]
          rw [hbr_end, bisectApprox_def]
        have heval : (bisectionAdaptiveAlg n).eval f = y ⟨n, Nat.lt_succ_self n⟩ := by
          simp [bisectionAdaptiveAlg, Alg.eval_apply, hn0, hn1, y]
        have happrox_mem : bisectApprox f (n - 2) ∈ Set.Icc (0 : ℝ) (1 / 2) := by
          obtain ⟨ha0, hab, hb_half, _⟩ := bisectBracket_inv f (n - 2)
          rw [bisectApprox_def]
          exact ⟨by linarith, by linarith⟩
        have hclamp :
            (clampIcc01 (bisectApprox f (n - 2) + 1 / 2)).1 = bisectApprox f (n - 2) + 1 / 2 :=
          clampIcc01_coe_of_mem ⟨by linarith [happrox_mem.1], by linarith [happrox_mem.2]⟩
        rw [heval, hyn, bisectSolOp_apply]
        calc
          |f _ - f (clampIcc01 (bisectApprox f (n - 2) + 1 / 2))|
              ≤ f.lipConst * |(bisectRoot f + 1 / 2) -
                  (clampIcc01 (bisectApprox f (n - 2) + 1 / 2)).1| :=
                f.abs_sub_le_lipConst _ _
          _ ≤ 1 * |bisectRoot f - bisectApprox f (n - 2)| := by
              rw [hclamp]
              refine mul_le_mul (f.lipConst_le_norm.trans hf) ?_ (abs_nonneg _) zero_le_one
              rw [show (bisectRoot f + 1 / 2) - (bisectApprox f (n - 2) + 1 / 2) =
                bisectRoot f - bisectApprox f (n - 2) by ring]
          _ ≤ 1 * (2⁻¹ : ℝ) ^ (n - 2 + 2) :=
              mul_le_mul_of_nonneg_left (abs_bisectRoot_sub_bisectApprox f (n - 2)) zero_le_one
          _ = (2⁻¹ : ℝ) ^ n := by rw [one_mul, Nat.sub_add_cancel hn2]
  change (‖bisectSolOp f - (bisectionAdaptiveAlg n).eval f‖₊ : ℝ≥0∞) ≤
    ENNReal.ofReal ((2⁻¹ : ℝ) ^ n)
  rw [← eNorm_eq_nnNorm, ← ofReal_norm, Real.norm_eq_abs]
  exact ENNReal.ofReal_le_ofReal hreal

private lemma exists_avoiding_interval_half (m : ℕ) (p : Fin m → ℝ) :
    ∃ a : ℝ, 0 ≤ a ∧ a + 1 / (2 * ((m : ℝ) + 1)) ≤ 1 / 2 ∧
      ∀ j : Fin m, p j ∉ Set.Ioo a (a + 1 / (2 * ((m : ℝ) + 1))) := by
  have hden : (0 : ℝ) < 2 * ((m : ℝ) + 1) := by positivity
  have hpig : ∃ k : Fin (m + 1), ∀ j : Fin m,
      p j ∉ Set.Ioo ((k : ℝ) / (2 * ((m : ℝ) + 1)))
        (((k : ℝ) + 1) / (2 * ((m : ℝ) + 1))) := by
    by_contra hcon
    push Not at hcon
    choose g hg using hcon
    have hginj : Function.Injective g := by
      intro k₁ k₂ hge
      have h1 := hg k₁; have h2 := hg k₂; rw [hge] at h1
      have h1lt : k₁.1 < k₂.1 + 1 := by
        exact_mod_cast (div_lt_div_iff_of_pos_right hden).mp (h1.1.trans h2.2)
      have h2lt : k₂.1 < k₁.1 + 1 := by
        exact_mod_cast (div_lt_div_iff_of_pos_right hden).mp (h2.1.trans h1.2)
      ext; omega
    have hcard := Fintype.card_le_of_injective g hginj
    simp at hcard
  obtain ⟨k, hk⟩ := hpig
  refine ⟨(k : ℝ) / (2 * ((m : ℝ) + 1)), by positivity, ?_, ?_⟩
  · have hk1 : (k : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.succ_le_of_lt k.isLt
    calc
      (k : ℝ) / (2 * ((m : ℝ) + 1)) + 1 / (2 * ((m : ℝ) + 1))
          = ((k : ℝ) + 1) / (2 * ((m : ℝ) + 1)) := by ring
      _ ≤ ((m : ℝ) + 1) / (2 * ((m : ℝ) + 1)) := div_le_div_of_nonneg_right hk1 hden.le
      _ = 1 / 2 := by field_simp [show (m : ℝ) + 1 ≠ 0 by positivity]
  · intro j hj
    apply hk j
    rwa [show ((k : ℝ) + 1) / (2 * ((m : ℝ) + 1)) =
      (k : ℝ) / (2 * ((m : ℝ) + 1)) + 1 / (2 * ((m : ℝ) + 1)) by ring]

/-- Literal counterexample to the gap claim at `L871` (`x_j = (j + 1) / (2 * (n + 1))`), paired
with the true `1 / (2 * (m + 1))` pigeonhole gap. -/
theorem ex_bisection_gap_literal_counterexample {n : ℕ} (hn : 1 ≤ n) :
    let x : Fin n → Set.Icc (0 : ℝ) 1 :=
      fun j ↦ ⟨((j : ℝ) + 1) / (2 * ((n : ℝ) + 1)),
        by positivity,
        (div_le_one (by positivity : (0 : ℝ) < 2 * ((n : ℝ) + 1))).mpr
          (by exact_mod_cast (by omega : j.1 + 1 ≤ 2 * (n + 1)))⟩
    (¬ ∃ a : ℝ, 0 ≤ a ∧ a + 1 / (2 * (n : ℝ)) ≤ 1 / 2 ∧
      ∀ j : Fin n, (x j).1 ∉ Set.Ioo a (a + 1 / (2 * (n : ℝ)))) ∧
      (∃ a : ℝ, 0 ≤ a ∧ a + 1 / (2 * ((n : ℝ) + 1)) ≤ 1 / 2 ∧
        ∀ j : Fin n, (x j).1 ∉ Set.Ioo a (a + 1 / (2 * ((n : ℝ) + 1)))) := by
  intro x
  refine ⟨?_, exists_avoiding_interval_half n (fun j ↦ (x j).1)⟩
  rintro ⟨a, ha0, ha_half, ha_avoid⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hden_pos : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
  by_cases hall : ∀ j : Fin n, a < (x j).1
  · have h0 := hall ⟨0, hn⟩
    have hav0 := ha_avoid ⟨0, hn⟩
    have hx0_le : a + 1 / (2 * (n : ℝ)) ≤ (x ⟨0, hn⟩).1 := by
      by_contra hlt
      exact hav0 ⟨h0, not_le.mp hlt⟩
    have hx0_eq : (x ⟨0, hn⟩).1 = 1 / (2 * ((n : ℝ) + 1)) := by simp [x]
    have hgap_lt : 1 / (2 * ((n : ℝ) + 1)) < 1 / (2 * (n : ℝ)) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    linarith
  · push Not at hall
    let S : Finset (Fin n) := Finset.univ.filter fun j ↦ (x j).1 ≤ a
    have hSne : S.Nonempty := by
      obtain ⟨j, hj⟩ := hall
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    let j0 := S.max' hSne
    have hj0_le : (x j0).1 ≤ a := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
    by_cases hlast : j0.1 + 1 = n
    · have hj0_eq : (x j0).1 = (n : ℝ) / (2 * ((n : ℝ) + 1)) := by
        dsimp only [x]
        rw [show (j0 : ℝ) + 1 = n by exact_mod_cast hlast]
      have hgt : 1 / 2 < (n : ℝ) / (2 * ((n : ℝ) + 1)) + 1 / (2 * (n : ℝ)) := by
        rw [div_add_div _ _ (by positivity) (by positivity), lt_div_iff₀ (by positivity)]
        nlinarith
      linarith
    · have hj1_lt : j0.1 + 1 < n := by omega
      let j1 : Fin n := ⟨j0.1 + 1, hj1_lt⟩
      have hj1_not : j1 ∉ S := fun hmem ↦ by
        have := Finset.le_max' S j1 hmem
        exact Nat.not_succ_le_self j0.1 this
      have ha_lt_j1 : a < (x j1).1 := by
        by_contra hle
        exact hj1_not (Finset.mem_filter.mpr ⟨Finset.mem_univ j1, not_lt.mp hle⟩)
      have hj1_le : a + 1 / (2 * (n : ℝ)) ≤ (x j1).1 := by
        by_contra hlt
        exact ha_avoid j1 ⟨ha_lt_j1, not_le.mp hlt⟩
      have hstep : (x j1).1 - (x j0).1 = 1 / (2 * ((n : ℝ) + 1)) := by
        dsimp only [x, j1]
        push_cast
        ring
      have hgap_lt : 1 / (2 * ((n : ℝ) + 1)) < 1 / (2 * (n : ℝ)) :=
        one_div_lt_one_div_of_lt (by positivity) (by linarith)
      linarith

private lemma rampPiece_lipschitz {c δ : ℝ} (hδ0 : 0 ≤ δ) (hcδ : c + δ ≤ 1 / 2) :
    LipschitzWith 1 (fun x : Set.Icc (0 : ℝ) 1 ↦
      if x.1 ≤ 1 / 2 then max (min (x.1 - c) δ) 0 else δ + (x.1 - 1 / 2)) := by
  have hg : LipschitzWith 1 (fun x : ℝ ↦ max (min (x - c) δ) 0) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    have h1 := abs_max_sub_max_le (min (x - c) δ) (min (y - c) δ) 0
    have h2 := abs_min_sub_min_le (x - c) (y - c) δ
    exact h1.trans (h2.trans_eq (by rw [show (x - c) - (y - c) = x - y by ring]))
  have hh : LipschitzWith 1 (fun x : ℝ ↦ δ + (x - 1 / 2)) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul,
      show (δ + (x - 1 / 2)) - (δ + (y - 1 / 2)) = x - y by ring]
  have hjoin : max (min ((1 / 2 : ℝ) - c) δ) 0 = δ + (1 / 2 - 1 / 2) := by
    rw [min_eq_right (by linarith), max_eq_left hδ0, sub_self, add_zero]
  have hfull := lipschitzWith_ite_le hg hh hjoin
  rw [max_self] at hfull
  simpa only [one_mul, Function.comp_def] using
    hfull.comp (LipschitzWith.subtype_val (Set.Icc (0 : ℝ) 1))

private noncomputable def rampPiece (c δ : ℝ) (hδ0 : 0 ≤ δ) (hcδ : c + δ ≤ 1 / 2) :
    LipIcc01 where
  toFun x := if x.1 ≤ 1 / 2 then max (min (x.1 - c) δ) 0 else δ + (x.1 - 1 / 2)
  lipschitz' := ⟨1, rampPiece_lipschitz hδ0 hcδ⟩

private lemma rampPiece_apply_le_half {c δ : ℝ} {hδ0 : 0 ≤ δ} {hcδ : c + δ ≤ 1 / 2}
    {x : Set.Icc (0 : ℝ) 1} (hx : x.1 ≤ 1 / 2) :
    rampPiece c δ hδ0 hcδ x = max (min (x.1 - c) δ) 0 :=
  ite_eq_left_iff.mpr fun hnot ↦ (hnot hx).elim

private lemma rampPiece_apply_gt_half {c δ : ℝ} {hδ0 : 0 ≤ δ} {hcδ : c + δ ≤ 1 / 2}
    {x : Set.Icc (0 : ℝ) 1} (hx : 1 / 2 < x.1) :
    rampPiece c δ hδ0 hcδ x = δ + (x.1 - 1 / 2) :=
  ite_eq_right_iff.mpr fun hle ↦ (not_lt.mpr hle hx).elim

private lemma rampPiece_mem_unitBall {c δ : ℝ} (hδ0 : 0 ≤ δ) (hcδ : c + δ ≤ 1 / 2)
    (hδ1 : δ ≤ 1 / 2) :
    rampPiece c δ hδ0 hcδ ∈ unitBallLip := by
  rw [mem_unitBallLip_iff, LipIcc01.norm_le_iff]
  refine ⟨?_, ?_⟩
  · rw [LipIcc01.supNorm_le_iff _ zero_le_one]
    intro x
    by_cases hx : x.1 ≤ 1 / 2
    · rw [rampPiece_apply_le_half hx]
      have h0 : 0 ≤ max (min (x.1 - c) δ) 0 := le_max_right _ _
      have h1 : max (min (x.1 - c) δ) 0 ≤ 1 :=
        max_le ((min_le_right _ _).trans (by linarith)) zero_le_one
      exact abs_le.mpr ⟨by linarith, h1⟩
    · rw [rampPiece_apply_gt_half (not_le.mp hx)]
      have h0 : 0 ≤ δ + (x.1 - 1 / 2) := by linarith [not_le.mp hx]
      have h1 : δ + (x.1 - 1 / 2) ≤ 1 := by linarith [x.2.2]
      exact abs_le.mpr ⟨by linarith, h1⟩
  · refine LipIcc01.lipConst_le_of _ zero_le_one fun x y ↦ ?_
    have hl := lipschitzWith_iff_dist_le_mul.mp (rampPiece_lipschitz hδ0 hcδ) x y
    simpa [Real.dist_eq, Subtype.dist_eq, rampPiece] using hl

private lemma bisectSolOp_rampPiece {c δ : ℝ} (hc0 : 0 ≤ c) (hδpos : 0 < δ) (hcδ : c + δ ≤ 1 / 2) :
    bisectSolOp (rampPiece c δ hδpos.le hcδ) = c + 3 / 2 * δ := by
  let f := rampPiece c δ hδpos.le hcδ
  have hf0 : f ⟨0, le_rfl, zero_le_one⟩ = 0 := by
    dsimp only [f]
    rw [rampPiece_apply_le_half (x := ⟨0, le_rfl, zero_le_one⟩) (by norm_num)]
    exact max_eq_right ((min_le_left _ _).trans (by linarith))
  have hf_half : f ⟨1 / 2, by norm_num, by norm_num⟩ = δ := by
    dsimp only [f]
    rw [rampPiece_apply_le_half (x := ⟨1 / 2, by norm_num, by norm_num⟩) le_rfl]
    rw [min_eq_right (by linarith), max_eq_left hδpos.le]
  have hz_eq := apply_bisectRoot f
  rw [hf0, hf_half, zero_add] at hz_eq
  have hz_le : bisectRoot f ≤ 1 / 2 := (bisectRoot_mem_Icc f).2
  have hz_ramp : f ⟨bisectRoot f, (bisectRoot_mem_Icc f).1, hz_le.trans (by norm_num)⟩ =
      max (min (bisectRoot f - c) δ) 0 := by
    dsimp only [f]
    exact rampPiece_apply_le_half hz_le
  rw [hz_ramp] at hz_eq
  have hz_val : bisectRoot f = c + δ / 2 := by
    rcases max_choice (min (bisectRoot f - c) δ) 0 with hmax | hmax
    · rw [hmax] at hz_eq
      rcases min_choice (bisectRoot f - c) δ with hmin | hmin
      · linarith
      · linarith
    · linarith
  rw [bisectSolOp_apply, rampPiece_apply_gt_half (by linarith)]
  change δ + ((bisectRoot f + 1 / 2) - 1 / 2) = c + 3 / 2 * δ
  rw [hz_val]; ring

private lemma half_lower_bound_of_eq_info {n : ℕ}
    (A : Alg n ℝ LipIcc01 ℝ standardInfoLip) {f g : LipIcc01}
    (hf : f ∈ unitBallLip) (hg : g ∈ unitBallLip)
    (hN : A.info.eval f = A.info.eval g) {ε : ℝ}
    (_hε : 0 ≤ ε) (hdiff : 2 * ε ≤ |bisectSolOp f - bisectSolOp g|) :
    ENNReal.ofReal ε ≤ worstCaseErr A.eval bisectSolOp unitBallLip := by
  have hAf : A.eval f = A.eval g := by simp only [Alg.eval_apply, hN]
  have htri : 2 * ε ≤ |bisectSolOp f - A.eval f| + |bisectSolOp g - A.eval g| := by
    calc
      2 * ε ≤ |bisectSolOp f - bisectSolOp g| := hdiff
      _ = |(bisectSolOp f - A.eval f) - (bisectSolOp g - A.eval g)| := by rw [hAf]; ring_nf
      _ ≤ |bisectSolOp f - A.eval f| + |bisectSolOp g - A.eval g| := abs_sub _ _
  have hsum : ENNReal.ofReal (2 * ε) ≤ 2 * worstCaseErr A.eval bisectSolOp unitBallLip := by
    rw [worstCaseErr_def]
    calc
      ENNReal.ofReal (2 * ε)
          ≤ ENNReal.ofReal (|bisectSolOp f - A.eval f| + |bisectSolOp g - A.eval g|) :=
            ENNReal.ofReal_le_ofReal htri
      _ = (‖bisectSolOp f - A.eval f‖₊ : ℝ≥0∞) + (‖bisectSolOp g - A.eval g‖₊ : ℝ≥0∞) := by
          rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _), ← Real.norm_eq_abs,
            ← Real.norm_eq_abs, ofReal_norm, ofReal_norm, eNorm_eq_nnNorm, eNorm_eq_nnNorm]
      _ ≤ (⨆ h ∈ unitBallLip, (‖bisectSolOp h - A.eval h‖₊ : ℝ≥0∞)) +
            (⨆ h ∈ unitBallLip, (‖bisectSolOp h - A.eval h‖₊ : ℝ≥0∞)) :=
          add_le_add (le_iSup₂_of_le f hf le_rfl) (le_iSup₂_of_le g hg le_rfl)
      _ = 2 * ⨆ h ∈ unitBallLip, (‖bisectSolOp h - A.eval h‖₊ : ℝ≥0∞) := (two_mul _).symm
  calc
    ENNReal.ofReal ε = (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (2 * ε) := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ← mul_assoc, one_div,
        ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    _ ≤ (1 / 2 : ℝ≥0∞) * (2 * worstCaseErr A.eval bisectSolOp unitBallLip) :=
        mul_le_mul_of_nonneg_left hsum zero_le
    _ = worstCaseErr A.eval bisectSolOp unitBallLip := by
        rw [← mul_assoc, one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

/-- Unconditional non-adaptive lower bound for Example 2 (`L870`, `L884-885`): for every `n ≥ 1`
and every non-adaptive `n`-measurement algorithm, the worst-case error is at least `1 / (8n)`. -/
theorem ex_bisection_nonAdaptive_lower_bound {n : ℕ} (hn : 1 ≤ n)
    (A : Alg n ℝ LipIcc01 ℝ standardInfoLip) (hA : A.info.IsNonAdaptive) :
    ENNReal.ofReal (1 / (8 * (n : ℝ))) ≤ worstCaseErr A.eval bisectSolOp unitBallLip := by
  classical
  let pts : Fin n → Set.Icc (0 : ℝ) 1 :=
    fun i ↦ Classical.choose (mem_standardInfoLip_iff.mp (A.info.mem_pool i (fun _ ↦ 0)))
  have hpts : ∀ i : Fin n, A.info.selector i (fun _ ↦ 0) = fun f ↦ f (pts i) :=
    fun i ↦ Classical.choose_spec (mem_standardInfoLip_iff.mp (A.info.mem_pool i (fun _ ↦ 0)))
  have heval_pts : ∀ f : LipIcc01, ∀ i : Fin n, A.info.eval f i = f (pts i) := fun f i ↦ by
    rw [A.info.eval_apply, hA i _ (fun _ ↦ 0), hpts i]
  let S : Finset (Fin n) := Finset.univ.filter fun i ↦ (pts i).1 ∈ Set.Ioo (0 : ℝ) (1 / 2)
  have hScard : S.card ≤ n := (Finset.card_filter_le _ _).trans (by simp)
  by_cases hlt : S.card < n
  · let e := S.equivFin
    let p : Fin S.card → ℝ := fun k ↦ (pts (e.symm k).1).1
    obtain ⟨a, ha0, ha_half, ha_avoid⟩ := exists_avoiding_interval_half S.card p
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hS1 : (S.card : ℝ) + 1 ≤ n := by exact_mod_cast hlt
    have hgap_le : 1 / (2 * (n : ℝ)) ≤ 1 / (2 * ((S.card : ℝ) + 1)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    let δ : ℝ := 1 / (4 * (n : ℝ))
    have hδpos : 0 < δ := by dsimp [δ]; positivity
    have hδ_half : 2 * δ = 1 / (2 * (n : ℝ)) := by dsimp [δ]; ring
    have ha_2δ : a + 2 * δ ≤ 1 / 2 := by linarith
    let f := rampPiece a δ hδpos.le (by linarith)
    let g := rampPiece (a + δ) δ hδpos.le (by linarith)
    have hf : f ∈ unitBallLip := rampPiece_mem_unitBall hδpos.le (by linarith) (by linarith)
    have hg : g ∈ unitBallLip :=
      rampPiece_mem_unitBall hδpos.le (by linarith) (by linarith)
    have hN : A.info.eval f = A.info.eval g := by
      ext i
      rw [heval_pts f i, heval_pts g i]
      have hnot_in : (pts i).1 ∉ Set.Ioo a (a + 2 * δ) := by
        intro hmem
        have hiS : i ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_univ i, ⟨by linarith [hmem.1], by linarith [hmem.2]⟩⟩
        have havoid := ha_avoid (e ⟨i, hiS⟩)
        simp only [p, Equiv.symm_apply_apply] at havoid
        exact havoid ⟨hmem.1, by linarith [hmem.2, hδ_half, hgap_le]⟩
      rcases not_and_or.mp hnot_in with hle | hge
      · have hle' : (pts i).1 ≤ a := not_lt.mp hle
        have hhalf : (pts i).1 ≤ 1 / 2 := hle'.trans (by linarith)
        dsimp only [f, g]
        rw [rampPiece_apply_le_half hhalf, rampPiece_apply_le_half hhalf]
        rw [max_eq_right ((min_le_left _ _).trans (by linarith)),
          max_eq_right ((min_le_left _ _).trans (by linarith))]
      · have hge' : a + 2 * δ ≤ (pts i).1 := not_lt.mp hge
        by_cases hhalf : (pts i).1 ≤ 1 / 2
        · dsimp only [f, g]
          rw [rampPiece_apply_le_half hhalf, rampPiece_apply_le_half hhalf]
          rw [min_eq_right (by linarith), min_eq_right (by linarith)]
        · have hgt := not_le.mp hhalf
          dsimp only [f, g]
          rw [rampPiece_apply_gt_half hgt, rampPiece_apply_gt_half hgt]
    have hdiff : 2 * (1 / (8 * (n : ℝ))) ≤ |bisectSolOp f - bisectSolOp g| := by
      dsimp only [f, g]
      rw [bisectSolOp_rampPiece ha0 hδpos (by linarith),
        bisectSolOp_rampPiece (by linarith) hδpos (by linarith)]
      rw [show (a + 3 / 2 * δ) - (a + δ + 3 / 2 * δ) = -δ by ring, abs_neg, abs_of_pos hδpos]
      dsimp [δ]
      rw [show 2 * (1 / (8 * (n : ℝ))) = 1 / (4 * (n : ℝ)) by ring]
    exact half_lower_bound_of_eq_info A hf hg hN (by positivity) hdiff
  · have hSall : S.card = n := Nat.le_antisymm hScard (not_lt.mp hlt)
    have hmemS : ∀ i : Fin n, i ∈ S := fun i ↦ by
      by_contra hnot
      have hsub : S ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_univ S, fun heq ↦ hnot (heq ▸ Finset.mem_univ i)⟩
      have := Finset.card_lt_card hsub
      simp [hSall] at this
    let fHalf : LipIcc01 :=
      ⟨fun x ↦ x.1 / 2,
        ⟨1, by
          rw [lipschitzWith_iff_dist_le_mul]
          intro x y
          rw [Real.dist_eq, Subtype.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul,
            show x.1 / 2 - y.1 / 2 = (1 / 2) * (x.1 - y.1) by ring, abs_mul,
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          linarith [abs_nonneg (x.1 - y.1)]⟩⟩
    have hgHalf_lip : LipschitzWith 1 (fun x : Set.Icc (0 : ℝ) 1 ↦
        if x.1 ≤ 1 / 2 then x.1 / 2 else 1 / 2 - x.1 / 2) := by
      have hg1 : LipschitzWith 1 (fun x : ℝ ↦ x / 2) := by
        rw [lipschitzWith_iff_dist_le_mul]
        intro x y
        rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul,
          show x / 2 - y / 2 = (1 / 2) * (x - y) by ring, abs_mul,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        linarith [abs_nonneg (x - y)]
      have hg2 : LipschitzWith 1 (fun x : ℝ ↦ 1 / 2 - x / 2) := by
        rw [lipschitzWith_iff_dist_le_mul]
        intro x y
        rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul,
          show (1 / 2 - x / 2) - (1 / 2 - y / 2) = -(1 / 2) * (x - y) by ring, abs_mul]
        norm_num
        linarith [abs_nonneg (x - y)]
      have hfull := lipschitzWith_ite_le (a := (1 / 2 : ℝ)) hg1 hg2 (by norm_num)
      rw [max_self] at hfull
      simpa only [one_mul, Function.comp_def] using
        hfull.comp (LipschitzWith.subtype_val (Set.Icc (0 : ℝ) 1))
    let gHalf : LipIcc01 :=
      ⟨fun x ↦ if x.1 ≤ 1 / 2 then x.1 / 2 else 1 / 2 - x.1 / 2, ⟨1, hgHalf_lip⟩⟩
    have hf : fHalf ∈ unitBallLip := by
      rw [mem_unitBallLip_iff, LipIcc01.norm_le_iff]
      refine ⟨(LipIcc01.supNorm_le_iff _ zero_le_one).mpr fun x ↦ ?_,
        LipIcc01.lipConst_le_of _ zero_le_one fun x y ↦ ?_⟩
      · dsimp only [fHalf, LipIcc01.coe_mk]
        exact abs_le.mpr ⟨by linarith [x.2.1], by linarith [x.2.2]⟩
      · change |x.1 / 2 - y.1 / 2| ≤ 1 * |x.1 - y.1|
        rw [one_mul, show x.1 / 2 - y.1 / 2 = (1 / 2) * (x.1 - y.1) by ring, abs_mul,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        linarith [abs_nonneg (x.1 - y.1)]
    have hg : gHalf ∈ unitBallLip := by
      rw [mem_unitBallLip_iff, LipIcc01.norm_le_iff]
      refine ⟨(LipIcc01.supNorm_le_iff _ zero_le_one).mpr fun x ↦ ?_,
        LipIcc01.lipConst_le_of _ zero_le_one fun x y ↦ by
          simpa [Real.dist_eq, Subtype.dist_eq, gHalf] using
            lipschitzWith_iff_dist_le_mul.mp hgHalf_lip x y⟩
      dsimp only [gHalf, LipIcc01.coe_mk]
      split_ifs
      · exact abs_le.mpr ⟨by linarith [x.2.1], by linarith [x.2.2]⟩
      · exact abs_le.mpr ⟨by linarith [x.2.2], by linarith [x.2.1]⟩
    have hN : A.info.eval fHalf = A.info.eval gHalf := by
      ext i
      rw [heval_pts fHalf i, heval_pts gHalf i]
      have hpts_lt : (pts i).1 ≤ 1 / 2 := (Finset.mem_filter.mp (hmemS i)).2.2.le
      dsimp only [fHalf, gHalf, LipIcc01.coe_mk]
      exact (ite_eq_left_iff.mpr fun hnot ↦ (hnot hpts_lt).elim).symm
    have hzf : bisectRoot fHalf = 1 / 4 := by
      have h := apply_bisectRoot fHalf
      change bisectRoot fHalf / 2 = (0 / 2 + (1 / 2) / 2) / 2 at h
      linarith
    have hzg : bisectRoot gHalf = 1 / 4 := by
      have h := apply_bisectRoot gHalf
      have hle := (bisectRoot_mem_Icc gHalf).2
      have hgl : gHalf ⟨bisectRoot gHalf, (bisectRoot_mem_Icc gHalf).1, hle.trans (by norm_num)⟩ =
          bisectRoot gHalf / 2 := ite_eq_left_iff.mpr fun hnot ↦ (hnot hle).elim
      have hg0 : gHalf ⟨0, le_rfl, zero_le_one⟩ = 0 := by simp [gHalf]
      have hg_half : gHalf ⟨1 / 2, by norm_num, by norm_num⟩ = 1 / 4 := by
        dsimp only [gHalf, LipIcc01.coe_mk]
        rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot le_rfl).elim]
        norm_num
      rw [hgl, hg0, hg_half] at h
      linarith
    have hsf : bisectSolOp fHalf = 3 / 8 := by
      rw [bisectSolOp_apply]
      change (bisectRoot fHalf + 1 / 2) / 2 = 3 / 8
      linarith [hzf]
    have hsg : bisectSolOp gHalf = 1 / 8 := by
      rw [bisectSolOp_apply]
      dsimp only [gHalf, LipIcc01.coe_mk]
      have hgt : ¬ bisectRoot gHalf + 1 / 2 ≤ 1 / 2 := by linarith [hzg]
      rw [ite_eq_right_iff.mpr fun hle ↦ (hgt hle).elim, hzg]
      norm_num
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hle_18 : 2 * (1 / (8 * (n : ℝ))) ≤ |bisectSolOp fHalf - bisectSolOp gHalf| := by
      rw [hsf, hsg]
      have : 1 / (4 * (n : ℝ)) ≤ 1 / 4 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn])
      norm_num at this ⊢
      linarith
    exact half_lower_bound_of_eq_info A hf hg hN (by positivity) hle_18

end ExampleTwo

end Papers.arxiv_2311_15767
