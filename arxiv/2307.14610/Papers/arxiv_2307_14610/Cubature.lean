module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Pesenson, "Exact positive cubature
   formulas via generalized sampling on combinatorial graphs", arXiv:2307.14610,
   https://arxiv.org/abs/2307.14610. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.BanachLattice.BauerNamioka
public import Papers.arxiv_2307_14610.L1EstimatesAndCommunity

/-!
# Exact Positive Cubature Formulas on Paley–Wiener Spaces via Bauer–Namioka Extension

This module formalizes Section 6 of Isaac Pesenson's paper *Exact positive
cubature formulas via generalized sampling on combinatorial graphs* (`arXiv:2307.14610`):

1. **Positive cluster sampling functionals**: `IsNonnegClusterSampling`, ensuring that each
   normalized sampling functional `f ↦ ⟪ζ_j, f⟫_ℂ` maps real-valued nonnegative graph signals to
   real nonnegative numbers.
2. **Weighted sample Banach space `(\mathbb{R}^{|J|}, |||\cdot|||)` and positive cone**:
   `SampleVec`, `nonnegSampleCone`, and `SampleVec.basis`.
3. **Real Paley–Wiener subspace and cubature defect functional** (Eq. (6.2)):
`realPaleyWienerSubspace`, `realSampleLinearMap`,
   `cubatureDefectFunctional`, and `cubatureDefect_lower_bound_on_paleyWiener`.
4. **Lower bound on `\mathcal{F} \cap (\mathcal{U} + \mathcal{C})`** (Lemma 6.2):
`cubatureDefect_bddBelow_on_closedBall_add_cone`.
5. **Exact positive cubature formula on `G.paleyWiener ω`** (Theorem 6.3, and
   cutoff bound Eq. (1.1)): `exists_positive_cubature_weights` (applying
   `ConvexCone.exists_continuousLinearMap_extension_of_closedBall_bddBelow` from
   `PaperLib.Analysis.Normed.BanachLattice.BauerNamioka` and extending from real to all
   complex-valued signals in `G.paleyWiener ω`) and `exists_cutoff_freq_positive_cubature`.

## Main declarations

- `Papers.arxiv_2307_14610.IsNonnegClusterSampling`: positivity of the normalized sampling
  functionals `⟪ζ_j, ·⟫_ℂ` on real nonnegative graph signals.
- `Papers.arxiv_2307_14610.SampleVec`, `Papers.arxiv_2307_14610.nonnegSampleCone`: the
  weighted sample space `(\mathbb{R}^{|J|}, |||\cdot|||)` and its nonnegative cone `\mathcal{C}`.
- `Papers.arxiv_2307_14610.cubatureDefectFunctional`: the functional `\Theta` on `\mathcal{R}(Q)`.
- `Papers.arxiv_2307_14610.cubatureDefect_bddBelow_on_closedBall_add_cone`: Lemma 6.2.
- `Papers.arxiv_2307_14610.exists_positive_cubature_weights`: Theorem 6.3
  for all complex-valued `f ∈ G.paleyWiener ω`.
- `Papers.arxiv_2307_14610.exists_cutoff_freq_positive_cubature`: bandwidth cutoff corollary.

## Source correspondence

- Section 6:
  - Eq. (6.2): `cubatureDefectFunctional`.
  - Eq. (6.5): `cubatureDefect_lower_bound_on_paleyWiener`.
  - Lemma 6.2: `cubatureDefect_bddBelow_on_closedBall_add_cone`.
  - Theorem 6.3: `exists_positive_cubature_weights`.
  - Eq. (1.1): `exists_cutoff_freq_positive_cubature`.

## Formalization Notes

- Lemma 6.2 (`main.tex` line 581) states the lower bound `\Theta(\mathcal{F} \cap (\mathcal{U} +
  \mathcal{C})) > 2\gamma / (\gamma - 1) = -2\gamma / (1 - \gamma)` for `0 < \gamma < 1 / 2`,
  while the final line of its proof (`main.tex` line 628) weakens `\gamma` to `1` to write
  `-2 / (1 - \gamma)`. `cubatureDefect_bddBelow_on_closedBall_add_cone` proves the tighter
  bound `-(2 * \gamma / (1 - \gamma)) ≤ \Theta(y)` for all `0 ≤ \gamma < 1 / 2` (using `≤` so
  that the `\gamma = 0` boundary case `\Theta(0) = 0` is included).
-/

public section

open scoped InnerProductSpace Real Pointwise

namespace Papers.arxiv_2307_14610

/-! ### Positive Cluster Sampling Functionals -/

section PositiveSampling

variable {V J : Type*} [Fintype V] [Fintype J]

/-- A `ClusterSampling` family `Ξ` is **positive** if each normalized sampling functional
`f ↦ ⟪ζ_j, f⟫_ℂ` maps real-valued nonnegative graph signals to real nonnegative numbers. -/
@[expose]
def IsNonnegClusterSampling (P : ClusterPartition V J) (Ξ : ClusterSampling P) : Prop :=
  ∀ j : J, ∀ f : EuclideanSpace ℂ V,
    (∀ v : V, (f v).im = 0 ∧ 0 ≤ (f v).re) →
      (⟪normalizedSampleVec P Ξ j, f⟫_ℂ).im = 0 ∧ 0 ≤ (⟪normalizedSampleVec P Ξ j, f⟫_ℂ).re

/-- A positive cluster sampling family maps every real-valued signal (`∀ v, (f v).im = 0`) to a
real number (`(⟪ζ_j, f⟫_ℂ).im = 0`). -/
theorem IsNonnegClusterSampling.inner_im_eq_zero_of_im_eq_zero {P : ClusterPartition V J}
    {Ξ : ClusterSampling P} (hpos : IsNonnegClusterSampling P Ξ) (j : J)
    {f : EuclideanSpace ℂ V} (hf : ∀ v : V, (f v).im = 0) :
    (⟪normalizedSampleVec P Ξ j, f⟫_ℂ).im = 0 := by
  let M : ℝ := ∑ v : V, |(f v).re|
  let fShift : EuclideanSpace ℂ V := WithLp.toLp 2 fun v : V ↦ (((f v).re + M : ℝ) : ℂ)
  let fConst : EuclideanSpace ℂ V := WithLp.toLp 2 fun _ : V ↦ (M : ℂ)
  have hfShift_nonneg : ∀ v : V, (fShift v).im = 0 ∧ 0 ≤ (fShift v).re := fun v ↦ by
    refine ⟨by simp [fShift], ?_⟩
    simp only [fShift, Complex.ofReal_re]
    have hle : |(f v).re| ≤ M :=
      Finset.single_le_sum (f := fun u : V ↦ |(f u).re|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ v)
    linarith [neg_abs_le (f v).re]
  have hfConst_nonneg : ∀ v : V, (fConst v).im = 0 ∧ 0 ≤ (fConst v).re := fun _ ↦ by
    refine ⟨by simp [fConst], ?_⟩
    simp only [fConst, Complex.ofReal_re]
    exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hdiff : f = fShift - fConst := by
    ext v
    apply Complex.ext
    · simp [fShift, fConst]
    · simp [fShift, fConst, hf v]
  rw [hdiff, inner_sub_right, Complex.sub_im,
    (hpos j fShift hfShift_nonneg).1, (hpos j fConst hfConst_nonneg).1, sub_self]

end PositiveSampling

section RealToComplex

variable {V : Type*}

/-- Helper to embed a real signal `u : V → ℝ` into `EuclideanSpace ℂ V`. -/
@[expose]
noncomputable def realToComplexSignal (u : V → ℝ) : EuclideanSpace ℂ V :=
  WithLp.toLp 2 fun v : V ↦ (u v : ℂ)

@[simp]
theorem realToComplexSignal_apply (u : V → ℝ) (v : V) :
    realToComplexSignal u v = (u v : ℂ) :=
  rfl

theorem realToComplexSignal_add (u₁ u₂ : V → ℝ) :
    realToComplexSignal (u₁ + u₂) = realToComplexSignal u₁ + realToComplexSignal u₂ := by
  ext v
  simp

theorem realToComplexSignal_smul (c : ℝ) (u : V → ℝ) :
    realToComplexSignal (c • u) = (c : ℂ) • realToComplexSignal u := by
  ext v
  simp

end RealToComplex

section PositiveSamplingReal

variable {V J : Type*} [Fintype V] [Fintype J]

theorem IsNonnegClusterSampling.inner_realToComplexSignal_eq_ofReal {P : ClusterPartition V J}
    {Ξ : ClusterSampling P} (hpos : IsNonnegClusterSampling P Ξ) (j : J) (u : V → ℝ) :
    ⟪normalizedSampleVec P Ξ j, realToComplexSignal u⟫_ℂ =
      ((⟪normalizedSampleVec P Ξ j, realToComplexSignal u⟫_ℂ).re : ℂ) := by
  have him := hpos.inner_im_eq_zero_of_im_eq_zero j (f := realToComplexSignal u)
    (fun v ↦ by simp)
  apply Complex.ext <;> simp [him]

end PositiveSamplingReal

/-! ### Weighted Sample Banach Space `(\mathbb{R}^{|J|}, |||\cdot|||)` and Cone `\mathcal{C}` -/

section SampleSpace

variable {V J : Type*} [Fintype V] [Fintype J]

/-- Element of the weighted sample space `\mathcal{E} = (\mathbb{R}^{|J|}, |||\cdot|||)`
(`main.tex` line 568). -/
@[ext]
structure SampleVec (P : ClusterPartition V J) where
  /-- Coordinate vector `\{\alpha_j\}_{j \in J} \in \mathbb{R}^{|J|}`. -/
  val : J → ℝ

namespace SampleVec

instance (P : ClusterPartition V J) : Zero (SampleVec P) := ⟨⟨0⟩⟩
instance (P : ClusterPartition V J) : Add (SampleVec P) := ⟨fun a b ↦ ⟨a.val + b.val⟩⟩
instance (P : ClusterPartition V J) : Neg (SampleVec P) := ⟨fun a ↦ ⟨-a.val⟩⟩
instance (P : ClusterPartition V J) : Sub (SampleVec P) := ⟨fun a b ↦ ⟨a.val - b.val⟩⟩
instance (P : ClusterPartition V J) : SMul ℕ (SampleVec P) := ⟨fun n a ↦ ⟨n • a.val⟩⟩
instance (P : ClusterPartition V J) : SMul ℤ (SampleVec P) := ⟨fun z a ↦ ⟨z • a.val⟩⟩
instance (P : ClusterPartition V J) : SMul ℝ (SampleVec P) := ⟨fun c a ↦ ⟨c • a.val⟩⟩

@[simp] theorem zero_val (P : ClusterPartition V J) : (0 : SampleVec P).val = 0 := rfl
@[simp] theorem add_val {P : ClusterPartition V J} (a b : SampleVec P) :
    (a + b).val = a.val + b.val := rfl
@[simp] theorem neg_val {P : ClusterPartition V J} (a : SampleVec P) :
    (-a).val = -a.val := rfl
@[simp] theorem sub_val {P : ClusterPartition V J} (a b : SampleVec P) :
    (a - b).val = a.val - b.val := rfl
@[simp] theorem smul_val {P : ClusterPartition V J} (c : ℝ) (a : SampleVec P) :
    (c • a).val = c • a.val := rfl

instance (P : ClusterPartition V J) : AddCommGroup (SampleVec P) :=
  Function.Injective.addCommGroup SampleVec.val
    (fun _ _ h ↦ SampleVec.ext h) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance (P : ClusterPartition V J) : Module ℝ (SampleVec P) :=
  Function.Injective.module ℝ
    { toFun := SampleVec.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ SampleVec.ext h) (fun _ _ ↦ rfl)

noncomputable instance (P : ClusterPartition V J) : Norm (SampleVec P) :=
  ⟨fun a ↦ weightedSampleL1Norm P a.val⟩

theorem norm_def {P : ClusterPartition V J} (a : SampleVec P) :
    ‖a‖ = weightedSampleL1Norm P a.val :=
  rfl

noncomputable instance (P : ClusterPartition V J) : NormedAddCommGroup (SampleVec P) :=
  NormedAddCommGroup.ofCore (𝕜 := ℝ)
    { norm_nonneg := fun a ↦ weightedSampleL1Norm_nonneg P a.val
      norm_smul := fun c a ↦ by
        rw [norm_def, smul_val, weightedSampleL1Norm_smul, Real.norm_eq_abs, norm_def]
      norm_triangle := fun a b ↦ weightedSampleL1Norm_add_le P a.val b.val
      norm_eq_zero_iff := fun a ↦ by
        rw [norm_def, weightedSampleL1Norm_eq_zero_iff]
        exact ⟨fun h ↦ by ext i; exact congrFun h i, fun h ↦ by subst h; rfl⟩ }

noncomputable instance (P : ClusterPartition V J) : NormedSpace ℝ (SampleVec P) :=
  NormedSpace.ofCore (𝕜 := ℝ)
    { norm_nonneg := fun a ↦ weightedSampleL1Norm_nonneg P a.val
      norm_smul := fun c a ↦ by
        rw [norm_def, smul_val, weightedSampleL1Norm_smul, Real.norm_eq_abs, norm_def]
      norm_triangle := fun a b ↦ weightedSampleL1Norm_add_le P a.val b.val
      norm_eq_zero_iff := fun a ↦ by
        rw [norm_def, weightedSampleL1Norm_eq_zero_iff]
        exact ⟨fun h ↦ by ext i; exact congrFun h i, fun h ↦ by subst h; rfl⟩ }

/-- Standard basis vector `e_j` in `SampleVec P`. -/
def basis (P : ClusterPartition V J) [DecidableEq J] (j : J) : SampleVec P :=
  ⟨fun i ↦ if i = j then 1 else 0⟩

theorem norm_basis (P : ClusterPartition V J) [DecidableEq J] (j : J) :
    ‖basis P j‖ = ((P.cluster j).card : ℝ) := by
  rw [norm_def (P := P), weightedSampleL1Norm_def P, Finset.sum_eq_single j]
  · simp [basis]
  · intro i _ hi
    simp [basis, hi]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ j))

theorem eq_sum_smul_basis {P : ClusterPartition V J} [DecidableEq J] (a : SampleVec P) :
    a = ∑ j : J, a.val j • basis P j := by
  apply SampleVec.ext
  funext i
  have hval : ∀ s : Finset J,
      (∑ j ∈ s, a.val j • basis P j).val i = ∑ j ∈ s, (a.val j • basis P j).val i := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih =>
        rw [Finset.sum_insert hx, Finset.sum_insert hx, add_val, Pi.add_apply, ih]
  rw [hval]
  simp [basis]

end SampleVec

/-- The nonnegative orthant cone `\mathcal{C} = \{\alpha \in \mathcal{E} : \alpha_j \ge 0\}`
(`main.tex` line 570). -/
def nonnegSampleCone (P : ClusterPartition V J) : ConvexCone ℝ (SampleVec P) where
  carrier := {a : SampleVec P | ∀ j : J, 0 ≤ a.val j}
  smul_mem' _ hc _ ha j := mul_nonneg hc.le (ha j)
  add_mem' _ ha _ hb j := add_nonneg (ha j) (hb j)

theorem nonnegSampleCone_pointed (P : ClusterPartition V J) :
    (nonnegSampleCone P).Pointed := by
  change ∀ j : J, (0 : ℝ) ≤ (0 : SampleVec P).val j
  exact fun _ ↦ le_rfl

theorem basis_mem_nonnegSampleCone (P : ClusterPartition V J) [DecidableEq J] (j : J) :
    SampleVec.basis P j ∈ nonnegSampleCone P := fun i ↦
  show 0 ≤ (SampleVec.basis P j).val i from by
    dsimp [SampleVec.basis]
    split_ifs <;> norm_num

end SampleSpace

/-! ### Real Paley–Wiener Subspace, Sampling Operator, and Cubature Defect Functional -/

section CubatureFunctional

variable {V J : Type*} [Fintype V] [Fintype J]

/-- The real-valued Paley–Wiener subspace `\{u : V \to \mathbb{R} \mid u_{\mathbb{C}} \in
\mathbf{E}_\omega(G)\}` as a real submodule of `V → ℝ`. -/
noncomputable def realPaleyWienerSubspace (G : WeightedGraph V) (ω : ℝ) : Submodule ℝ (V → ℝ) where
  carrier := {u : V → ℝ | realToComplexSignal u ∈ G.paleyWiener ω}
  add_mem' ha hb := by
    change realToComplexSignal (_ + _) ∈ G.paleyWiener ω
    rw [realToComplexSignal_add]
    exact Submodule.add_mem _ ha hb
  zero_mem' := by
    have h0 : realToComplexSignal (0 : V → ℝ) = 0 := by ext v; simp
    change realToComplexSignal 0 ∈ G.paleyWiener ω
    rw [h0]
    exact Submodule.zero_mem _
  smul_mem' c _ ha := by
    change realToComplexSignal (c • _) ∈ G.paleyWiener ω
    rw [realToComplexSignal_smul]
    exact Submodule.smul_mem _ _ ha

/-- The real sampling linear map `Q_{\mathbb{R}} : \mathrm{realPaleyWienerSubspace}\ G\ \omega
\to_{\mathbb{R}} \mathrm{SampleVec}\ P`. -/
noncomputable def realSampleLinearMap (G : WeightedGraph V) (P : ClusterPartition V J)
    (Ξ : ClusterSampling P) (ω : ℝ) :
    realPaleyWienerSubspace G ω →ₗ[ℝ] SampleVec P where
  toFun u := ⟨fun j ↦ (⟪normalizedSampleVec P Ξ j, realToComplexSignal u.1⟫_ℂ).re⟩
  map_add' u₁ u₂ := by
    apply SampleVec.ext
    funext j
    change (⟪normalizedSampleVec P Ξ j, realToComplexSignal (u₁ + u₂).1⟫_ℂ).re =
      (⟪normalizedSampleVec P Ξ j, realToComplexSignal u₁.1⟫_ℂ).re +
        (⟪normalizedSampleVec P Ξ j, realToComplexSignal u₂.1⟫_ℂ).re
    rw [Submodule.coe_add, realToComplexSignal_add, inner_add_right, Complex.add_re]
  map_smul' c u := by
    apply SampleVec.ext
    funext j
    change (⟪normalizedSampleVec P Ξ j, realToComplexSignal (c • u).1⟫_ℂ).re =
      (RingHom.id ℝ c) * (⟪normalizedSampleVec P Ξ j, realToComplexSignal u.1⟫_ℂ).re
    rw [SetLike.val_smul, realToComplexSignal_smul, inner_smul_right,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, RingHom.id_apply]

/-- Under `IsNonnegClusterSampling P Ξ` and `√ω * C_Ξ < 1`, `realSampleLinearMap` is injective on
`realPaleyWienerSubspace G ω`. -/
theorem realSampleLinearMap_injective [Nonempty J] (G : WeightedGraph V)
    (P : ClusterPartition V J) (hconn : IsConnectedPartition G P) (Ξ : ClusterSampling P)
    (hpos : IsNonnegClusterSampling P Ξ) {ω : ℝ} (hω : 0 ≤ ω)
    (hγ : Real.sqrt ω * clusterL1Const P G Ξ < 1) :
    Function.Injective (realSampleLinearMap G P Ξ ω) := by
  intro u₁ u₂ heq
  have hcomplex :
      sampleOperator P Ξ (realToComplexSignal u₁.1) =
        sampleOperator P Ξ (realToComplexSignal u₂.1) := by
    ext j
    have hre : (⟪normalizedSampleVec P Ξ j, realToComplexSignal u₁.1⟫_ℂ).re =
        (⟪normalizedSampleVec P Ξ j, realToComplexSignal u₂.1⟫_ℂ).re :=
      congrFun (congrArg SampleVec.val heq) j
    have him1 := hpos.inner_im_eq_zero_of_im_eq_zero j (f := realToComplexSignal u₁.1)
      (fun _ ↦ by simp)
    have him2 := hpos.inner_im_eq_zero_of_im_eq_zero j (f := realToComplexSignal u₂.1)
      (fun _ ↦ by simp)
    exact Complex.ext hre (him1.trans him2.symm)
  have hsig := sampleOperator_injective_on_paleyWiener G P hconn Ξ hω hγ u₁.2 u₂.2 hcomplex
  ext v
  exact Complex.ofReal_injective (congrFun (congrArg WithLp.ofLp hsig) v)

/-- The cubature defect functional `\Theta` (Eq. (6.2), `main.tex` line 559) on the
sample range `\mathcal{F} = \mathcal{R}(Q_{\mathbb{R}})`:
`\Theta(y) = \sum_{v \in V} (Q_{\mathbb{R}}^{-1} y)(v) -
  \frac{1 - 2\gamma}{1 - \gamma} \sum_{j \in J} y_j |S_j|`. -/
noncomputable def cubatureDefectFunctional [Nonempty J] (G : WeightedGraph V)
    (P : ClusterPartition V J) (hconn : IsConnectedPartition G P) (Ξ : ClusterSampling P)
    (hpos : IsNonnegClusterSampling P Ξ) {ω : ℝ} (hω : 0 ≤ ω)
    (hγ : Real.sqrt ω * clusterL1Const P G Ξ < 1) (γ : ℝ) :
    LinearMap.range (realSampleLinearMap G P Ξ ω) →ₗ[ℝ] ℝ where
  toFun y :=
    (∑ v : V, ((LinearEquiv.ofInjective (realSampleLinearMap G P Ξ ω)
      (realSampleLinearMap_injective G P hconn Ξ hpos hω hγ)).symm y).1 v) -
      ((1 - 2 * γ) / (1 - γ)) * ∑ j : J, y.1.val j * ((P.cluster j).card : ℝ)
  map_add' y₁ y₂ := by
    rw [map_add]
    have hv : ∀ v : V,
        (((LinearEquiv.ofInjective (realSampleLinearMap G P Ξ ω)
            (realSampleLinearMap_injective G P hconn Ξ hpos hω hγ)).symm y₁ +
          (LinearEquiv.ofInjective (realSampleLinearMap G P Ξ ω)
            (realSampleLinearMap_injective G P hconn Ξ hpos hω hγ)).symm y₂)).1 v =
          ((LinearEquiv.ofInjective (realSampleLinearMap G P Ξ ω)
            (realSampleLinearMap_injective G P hconn Ξ hpos hω hγ)).symm y₁).1 v +
          ((LinearEquiv.ofInjective (realSampleLinearMap G P Ξ ω)
            (realSampleLinearMap_injective G P hconn Ξ hpos hω hγ)).symm y₂).1 v :=
      fun _ ↦ rfl
    simp_rw [hv, Finset.sum_add_distrib]
    have hsum :
        (∑ j : J, (y₁ + y₂).1.val j * ((P.cluster j).card : ℝ)) =
          (∑ j : J, y₁.1.val j * ((P.cluster j).card : ℝ)) +
            ∑ j : J, y₂.1.val j * ((P.cluster j).card : ℝ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : (y₁ + y₂).1.val j = y₁.1.val j + y₂.1.val j := rfl
      rw [hj]
      ring
    rw [hsum]
    ring
  map_smul' c y := by
    rw [map_smul, RingHom.id_apply, smul_eq_mul]
    have hv : ∀ v : V,
        (c • (LinearEquiv.ofInjective (realSampleLinearMap G P Ξ ω)
            (realSampleLinearMap_injective G P hconn Ξ hpos hω hγ)).symm y).1 v =
          c * ((LinearEquiv.ofInjective (realSampleLinearMap G P Ξ ω)
            (realSampleLinearMap_injective G P hconn Ξ hpos hω hγ)).symm y).1 v :=
      fun _ ↦ rfl
    simp_rw [hv, ← Finset.mul_sum]
    have hsum :
        (∑ j : J, (c • y).1.val j * ((P.cluster j).card : ℝ)) =
          c * ∑ j : J, y.1.val j * ((P.cluster j).card : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : (c • y).1.val j = c * y.1.val j := rfl
      rw [hj]
      ring
    rw [hsum]
    ring

theorem cubatureDefectFunctional_apply_realSample [Nonempty J] (G : WeightedGraph V)
    (P : ClusterPartition V J) (hconn : IsConnectedPartition G P) (Ξ : ClusterSampling P)
    (hpos : IsNonnegClusterSampling P Ξ) {ω : ℝ} (hω : 0 ≤ ω)
    (hγ : Real.sqrt ω * clusterL1Const P G Ξ < 1) (γ : ℝ)
    (u : realPaleyWienerSubspace G ω) :
    cubatureDefectFunctional G P hconn Ξ hpos hω hγ γ
        (LinearMap.rangeRestrict (realSampleLinearMap G P Ξ ω) u) =
      (∑ v : V, u.1 v) -
        ((1 - 2 * γ) / (1 - γ)) *
          ∑ j : J,
            (⟪normalizedSampleVec P Ξ j, realToComplexSignal u.1⟫_ℂ).re *
              ((P.cluster j).card : ℝ) := by
  have hinv :
      (LinearEquiv.ofInjective (realSampleLinearMap G P Ξ ω)
        (realSampleLinearMap_injective G P hconn Ξ hpos hω hγ)).symm
          (LinearMap.rangeRestrict (realSampleLinearMap G P Ξ ω) u) = u :=
    realSampleLinearMap_injective G P hconn Ξ hpos hω hγ
      (LinearEquiv.ofInjective_symm_apply (realSampleLinearMap G P Ξ ω) _)
  dsimp only [cubatureDefectFunctional, LinearMap.coe_mk, AddHom.coe_mk]
  rw [hinv]
  rfl

/-- **Inequality (Eq. (6.5), `main.tex` line 605)**: for any `0 ≤ ω`,
`γ = √ω * C_Ξ < 1`, and any real Paley–Wiener signal `u ∈ realPaleyWienerSubspace G ω`,
setting `y_j = (⟪ζ_j, u⟫_ℂ).re`,
`(γ / (1 - γ)) * ∑_{j ∈ J} (y_j - |y_j|) * |S_j| ≤
  ∑_{v ∈ V} u(v) - ((1 - 2γ) / (1 - γ)) * ∑_{j ∈ J} y_j * |S_j|`. -/
theorem cubatureDefect_lower_bound_on_paleyWiener [Nonempty J] (G : WeightedGraph V)
    (P : ClusterPartition V J) (hconn : IsConnectedPartition G P) (Ξ : ClusterSampling P)
    (hpos : IsNonnegClusterSampling P Ξ) {ω : ℝ} (hω : 0 ≤ ω)
    (hγ : Real.sqrt ω * clusterL1Const P G Ξ < 1) (u : realPaleyWienerSubspace G ω) :
    let γ : ℝ := Real.sqrt ω * clusterL1Const P G Ξ
    let y : J → ℝ := fun j ↦ (⟪normalizedSampleVec P Ξ j, realToComplexSignal u.1⟫_ℂ).re
    (γ / (1 - γ)) * ∑ j : J, (y j - |y j|) * ((P.cluster j).card : ℝ) ≤
      (∑ v : V, u.1 v) - ((1 - 2 * γ) / (1 - γ)) * ∑ j : J, y j * ((P.cluster j).card : ℝ) := by
  intro γ y
  have hγ_nonneg : 0 ≤ γ := mul_nonneg (Real.sqrt_nonneg _) (clusterL1Const_nonneg P G Ξ)
  have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ
  have hmain := norm_sum_sub_sample_weighted_le G P hconn Ξ hω u.2
  have hpp := (l1_plancherel_polya_bounds G P hconn Ξ hω u.2).1
  have hinner_real : ∀ j : J,
      ⟪normalizedSampleVec P Ξ j, realToComplexSignal u.1⟫_ℂ = (y j : ℂ) := fun j ↦
    hpos.inner_realToComplexSignal_eq_ofReal j u.1
  have hdiff_real :
      (∑ v : V, realToComplexSignal u.1 v -
        ∑ j : J, ⟪normalizedSampleVec P Ξ j, realToComplexSignal u.1⟫_ℂ *
          ((P.cluster j).card : ℂ)) =
        (((∑ v : V, u.1 v) - ∑ j : J, y j * ((P.cluster j).card : ℝ) : ℝ) : ℂ) := by
    simp only [realToComplexSignal_apply, hinner_real]
    push_cast
    rfl
  rw [hdiff_real, Complex.norm_real, Real.norm_eq_abs] at hmain
  have hsub_le : (∑ j : J, y j * ((P.cluster j).card : ℝ)) - ∑ v : V, u.1 v ≤
      γ * l1Norm (realToComplexSignal u.1 : V → ℂ) := by
    linarith [(abs_le.mp hmain).1]
  have hnorm_inner : ∀ j : J,
      ‖⟪normalizedSampleVec P Ξ j, realToComplexSignal u.1⟫_ℂ‖ = |y j| := fun j ↦ by
    rw [hinner_real j, Complex.norm_real, Real.norm_eq_abs]
  simp_rw [hnorm_inner] at hpp
  have hl1_le : l1Norm (realToComplexSignal u.1 : V → ℂ) ≤
      (1 / (1 - γ)) * ∑ j : J, |y j| * ((P.cluster j).card : ℝ) := by
    rw [one_div_mul_eq_div, le_div_iff₀ h1γ_pos, mul_comm]
    exact hpp
  have hcomb :
      (∑ j : J, y j * ((P.cluster j).card : ℝ)) - ∑ v : V, u.1 v ≤
        (γ * ∑ j : J, |y j| * ((P.cluster j).card : ℝ)) / (1 - γ) := by
    calc (∑ j : J, y j * ((P.cluster j).card : ℝ)) - ∑ v : V, u.1 v
        ≤ γ * l1Norm (realToComplexSignal u.1 : V → ℂ) := hsub_le
      _ ≤ γ * ((1 / (1 - γ)) * ∑ j : J, |y j| * ((P.cluster j).card : ℝ)) :=
          mul_le_mul_of_nonneg_left hl1_le hγ_nonneg
      _ = (γ * ∑ j : J, |y j| * ((P.cluster j).card : ℝ)) / (1 - γ) := by ring
  rw [le_div_iff₀ h1γ_pos] at hcomb
  rw [div_mul_eq_mul_div, div_le_iff₀ h1γ_pos]
  have hsplit :
      (∑ j : J, (y j - |y j|) * ((P.cluster j).card : ℝ)) =
        (∑ j : J, y j * ((P.cluster j).card : ℝ)) -
          ∑ j : J, |y j| * ((P.cluster j).card : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsplit]
  have hright :
      ((∑ v : V, u.1 v) -
        ((1 - 2 * γ) / (1 - γ)) * ∑ j : J, y j * ((P.cluster j).card : ℝ)) * (1 - γ) =
        (∑ v : V, u.1 v) * (1 - γ) -
          (1 - 2 * γ) * ∑ j : J, y j * ((P.cluster j).card : ℝ) := by
    have h1γ_ne : 1 - γ ≠ 0 := h1γ_pos.ne'
    field_simp
  rw [hright]
  nlinarith

/-- **Lemma 6.2 (`main.tex` line 578)**: if `IsNonnegClusterSampling P Ξ`,
`0 ≤ ω`, and `γ = √ω * C_Ξ < 1 / 2`, then the cubature defect functional `\Theta` is bounded below
by `-2γ / (1 - γ) = 2γ / (γ - 1)` on `\mathcal{F} \cap (\mathcal{U} + \mathcal{C})`.
(Note: the proof in `main.tex` line 628 weakens `γ` to `1` to write `-2 / (1 - γ)`, whereas the
tighter bound `-2γ / (1 - γ)` stated in Lemma 6.2 holds directly prior to that weakening.) -/
theorem cubatureDefect_bddBelow_on_closedBall_add_cone [Nonempty J] (G : WeightedGraph V)
    (P : ClusterPartition V J) (hconn : IsConnectedPartition G P) (Ξ : ClusterSampling P)
    (hpos : IsNonnegClusterSampling P Ξ) {ω : ℝ} (hω : 0 ≤ ω)
    (hγ_half : Real.sqrt ω * clusterL1Const P G Ξ < 1 / 2)
    (y : LinearMap.range (realSampleLinearMap G P Ξ ω))
    (hy : (y : SampleVec P) ∈
      Metric.closedBall (0 : SampleVec P) 1 + (nonnegSampleCone P : Set (SampleVec P))) :
    let γ : ℝ := Real.sqrt ω * clusterL1Const P G Ξ;
    -(2 * γ / (1 - γ)) ≤
      cubatureDefectFunctional G P hconn Ξ hpos hω (lt_trans hγ_half one_half_lt_one) γ y := by
  intro γ
  have hγ : γ < 1 := by linarith
  have hγ_nonneg : 0 ≤ γ := mul_nonneg (Real.sqrt_nonneg _) (clusterL1Const_nonneg P G Ξ)
  have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ
  obtain ⟨u, hu⟩ := y.2
  have hy_eq : y = LinearMap.rangeRestrict (realSampleLinearMap G P Ξ ω) u := Subtype.ext hu.symm
  rw [hy_eq, cubatureDefectFunctional_apply_realSample]
  have hf1 := cubatureDefect_lower_bound_on_paleyWiener G P hconn Ξ hpos hω hγ u
  obtain ⟨g, hg_ball, c, hc_cone, hgc_sum⟩ := hy
  rw [Metric.mem_closedBall, dist_zero_right, SampleVec.norm_def] at hg_ball
  have hy_coord : ∀ j : J,
      (⟪normalizedSampleVec P Ξ j, realToComplexSignal u.1⟫_ℂ).re = g.val j + c.val j := fun j ↦ by
    have hj1 : (y : SampleVec P).val j =
        (⟪normalizedSampleVec P Ξ j, realToComplexSignal u.1⟫_ℂ).re :=
      congrFun (congrArg SampleVec.val hu.symm) j
    have hj2 : (g + c).val j = (y : SampleVec P).val j :=
      congrFun (congrArg SampleVec.val hgc_sum) j
    rw [← hj1, ← hj2, SampleVec.add_val, Pi.add_apply]
  have hterm_ge : ∀ j : J,
      (-2 * |g.val j|) * ((P.cluster j).card : ℝ) ≤
        ((⟪normalizedSampleVec P Ξ j, realToComplexSignal u.1⟫_ℂ).re -
          |(⟪normalizedSampleVec P Ξ j, realToComplexSignal u.1⟫_ℂ).re|) *
          ((P.cluster j).card : ℝ) := fun j ↦ by
    rw [hy_coord j]
    have hc_nonneg : 0 ≤ c.val j := hc_cone j
    have habs1 : |g.val j + c.val j| ≤ |g.val j| + c.val j := by
      simpa [abs_of_nonneg hc_nonneg] using abs_add_le (g.val j) (c.val j)
    have habs2 : -|g.val j| ≤ g.val j := neg_abs_le (g.val j)
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    linarith
  have hsum_ge :
      -2 * weightedSampleL1Norm P g.val ≤
        ∑ j : J,
          ((⟪normalizedSampleVec P Ξ j, realToComplexSignal u.1⟫_ℂ).re -
            |(⟪normalizedSampleVec P Ξ j, realToComplexSignal u.1⟫_ℂ).re|) *
            ((P.cluster j).card : ℝ) := by
    calc -2 * weightedSampleL1Norm P g.val
        = ∑ j : J, (-2 * |g.val j|) * ((P.cluster j).card : ℝ) := by
            rw [weightedSampleL1Norm_def, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ ∑ j : J,
            ((⟪normalizedSampleVec P Ξ j, realToComplexSignal u.1⟫_ℂ).re -
              |(⟪normalizedSampleVec P Ξ j, realToComplexSignal u.1⟫_ℂ).re|) *
              ((P.cluster j).card : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ hterm_ge j
  have h_end :
      -(2 * γ / (1 - γ)) ≤
        (γ / (1 - γ)) *
          ∑ j : J,
            ((⟪normalizedSampleVec P Ξ j, realToComplexSignal u.1⟫_ℂ).re -
              |(⟪normalizedSampleVec P Ξ j, realToComplexSignal u.1⟫_ℂ).re|) *
              ((P.cluster j).card : ℝ) := by
    calc -(2 * γ / (1 - γ))
        = (γ / (1 - γ)) * (-2) := by ring
      _ ≤ (γ / (1 - γ)) * (-2 * weightedSampleL1Norm P g.val) := by
          refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hγ_nonneg h1γ_pos.le)
          nlinarith [weightedSampleL1Norm_nonneg P g.val]
      _ ≤ (γ / (1 - γ)) *
            ∑ j : J,
              ((⟪normalizedSampleVec P Ξ j, realToComplexSignal u.1⟫_ℂ).re -
                |(⟪normalizedSampleVec P Ξ j, realToComplexSignal u.1⟫_ℂ).re|) *
                ((P.cluster j).card : ℝ) :=
          mul_le_mul_of_nonneg_left hsum_ge (div_nonneg hγ_nonneg h1γ_pos.le)
  exact h_end.trans hf1

/-! ### Exact Positive Cubature Formula on `G.paleyWiener ω` (Theorem 6.3) -/

/-- **Theorem 6.3 (`main.tex` line 635)**:
Suppose `IsNonnegClusterSampling P Ξ`, `0 ≤ ω`, and `γ = √ω * C_Ξ < 1 / 2`. Then there exist
strictly positive cubature weights `ϖ : J → ℝ` satisfying
`((1 - 2γ) / (1 - γ)) * |S_j| ≤ ϖ_j ≤ ((3 - 2γ) / (1 - γ)) * |S_j|`
such that for **every** (complex-valued) bandlimited signal `f ∈ G.paleyWiener ω`,
`∑_{v ∈ V} f(v) = ∑_{j ∈ J} ϖ_j * ⟪ζ_j, f⟫_ℂ`. -/
theorem exists_positive_cubature_weights [Nonempty J] (G : WeightedGraph V)
    (P : ClusterPartition V J) (hconn : IsConnectedPartition G P) (Ξ : ClusterSampling P)
    (hpos : IsNonnegClusterSampling P Ξ) {ω : ℝ} (hω : 0 ≤ ω)
    (hγ_half : Real.sqrt ω * clusterL1Const P G Ξ < 1 / 2) :
    let γ : ℝ := Real.sqrt ω * clusterL1Const P G Ξ
    ∃ ϖ : J → ℝ,
      (∀ j : J, ((1 - 2 * γ) / (1 - γ)) * ((P.cluster j).card : ℝ) ≤ ϖ j ∧
        ϖ j ≤ ((3 - 2 * γ) / (1 - γ)) * ((P.cluster j).card : ℝ)) ∧
      ∀ f ∈ G.paleyWiener ω,
        ∑ v : V, f v = ∑ j : J, (ϖ j : ℂ) * ⟪normalizedSampleVec P Ξ j, f⟫_ℂ := by
  intro γ
  have hγ : γ < 1 := by linarith
  have hγ_nonneg : 0 ≤ γ := mul_nonneg (Real.sqrt_nonneg _) (clusterL1Const_nonneg P G Ξ)
  have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ
  have hM_nonneg : 0 ≤ 2 / (1 - γ) := by positivity
  -- Apply the Bauer–Namioka quantitative positive linear extension theorem.
  obtain ⟨Φ, hΦ_ext, hΦ_pos, hΦ_norm⟩ :=
    ConvexCone.exists_continuousLinearMap_extension_of_closedBall_bddBelow
      (nonnegSampleCone P) (nonnegSampleCone_pointed P)
      (LinearMap.range (realSampleLinearMap G P Ξ ω))
      (cubatureDefectFunctional G P hconn Ξ hpos hω hγ γ)
      hM_nonneg
      (fun y hy ↦ by
        have htight :=
          cubatureDefect_bddBelow_on_closedBall_add_cone G P hconn Ξ hpos hω hγ_half y hy
        have hle : -(2 / (1 - γ)) ≤ -(2 * γ / (1 - γ)) := by
          have : 2 * γ / (1 - γ) ≤ 2 / (1 - γ) :=
            div_le_div_of_nonneg_right (by linarith) h1γ_pos.le
          linarith
        exact hle.trans htight)
  have hcard_pos : ∀ j : J, (0 : ℝ) < ((P.cluster j).card : ℝ) := fun j ↦ by
    have h2 := P.two_le_card j
    exact Nat.cast_pos.mpr (by omega)
  obtain ⟨σ, hσ_bounds, hΦ_eval⟩ :
      ∃ σ : J → ℝ,
        (∀ j : J, 0 ≤ σ j ∧ σ j ≤ 2 / (1 - γ)) ∧
        ∀ a : SampleVec P, Φ a = ∑ j : J, σ j * a.val j * ((P.cluster j).card : ℝ) := by
    classical
    refine ⟨fun j ↦ Φ (SampleVec.basis P j) / ((P.cluster j).card : ℝ), fun j ↦ ?_, fun a ↦ ?_⟩
    · refine ⟨div_nonneg (hΦ_pos _ (basis_mem_nonnegSampleCone P j)) (hcard_pos j).le, ?_⟩
      rw [div_le_iff₀ (hcard_pos j)]
      calc Φ (SampleVec.basis P j) ≤ ‖Φ (SampleVec.basis P j)‖ := le_abs_self _
        _ ≤ ‖Φ‖ * ‖SampleVec.basis P j‖ := Φ.le_opNorm _
        _ ≤ (2 / (1 - γ)) * ((P.cluster j).card : ℝ) := by
            rw [SampleVec.norm_basis]
            exact mul_le_mul_of_nonneg_right hΦ_norm (hcard_pos j).le
    · conv_lhs => rw [SampleVec.eq_sum_smul_basis a]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, smul_eq_mul]
      have hne : ((P.cluster j).card : ℝ) ≠ 0 := (hcard_pos j).ne'
      field_simp
  obtain ⟨ϖ, hϖ_def, hϖ_bounds⟩ :
      ∃ ϖ : J → ℝ,
        (∀ j : J, ϖ j = ((1 - 2 * γ) / (1 - γ) + σ j) * ((P.cluster j).card : ℝ)) ∧
        ∀ j : J, ((1 - 2 * γ) / (1 - γ)) * ((P.cluster j).card : ℝ) ≤ ϖ j ∧
          ϖ j ≤ ((3 - 2 * γ) / (1 - γ)) * ((P.cluster j).card : ℝ) := by
    refine ⟨fun j ↦ ((1 - 2 * γ) / (1 - γ) + σ j) * ((P.cluster j).card : ℝ),
      fun _ ↦ rfl, fun j ↦ ?_⟩
    obtain ⟨hσ0, hσ2⟩ := hσ_bounds j
    refine ⟨mul_le_mul_of_nonneg_right (by linarith) (hcard_pos j).le, ?_⟩
    have htop : (1 - 2 * γ) / (1 - γ) + 2 / (1 - γ) = (3 - 2 * γ) / (1 - γ) := by ring
    exact mul_le_mul_of_nonneg_right (by linarith) (hcard_pos j).le
  refine ⟨ϖ, hϖ_bounds, fun f hf ↦ ?_⟩
  -- First establish exact cubature for any real signal `u ∈ realPaleyWienerSubspace G ω`.
  have hreal_cub : ∀ u : V → ℝ, realToComplexSignal u ∈ G.paleyWiener ω →
      ∑ v : V, u v =
        ∑ j : J, ϖ j * (⟪normalizedSampleVec P Ξ j, realToComplexSignal u⟫_ℂ).re := by
    intro u hu
    let uSub : realPaleyWienerSubspace G ω := ⟨u, hu⟩
    let ySub : LinearMap.range (realSampleLinearMap G P Ξ ω) :=
      LinearMap.rangeRestrict (realSampleLinearMap G P Ξ ω) uSub
    have hext := hΦ_ext ySub
    rw [cubatureDefectFunctional_apply_realSample] at hext
    have hΦy := hΦ_eval (ySub : SampleVec P)
    have hval : ∀ j : J,
        (ySub : SampleVec P).val j =
          (⟪normalizedSampleVec P Ξ j, realToComplexSignal u⟫_ℂ).re := fun _ ↦ rfl
    simp_rw [hval] at hΦy
    have heq_sub :
        (∑ v : V, u v) -
          ((1 - 2 * γ) / (1 - γ)) *
            ∑ j : J, (⟪normalizedSampleVec P Ξ j, realToComplexSignal u⟫_ℂ).re *
              ((P.cluster j).card : ℝ) =
          ∑ j : J, σ j * (⟪normalizedSampleVec P Ξ j, realToComplexSignal u⟫_ℂ).re *
            ((P.cluster j).card : ℝ) :=
      hext.symm.trans hΦy
    calc ∑ v : V, u v
        = (((1 - 2 * γ) / (1 - γ)) *
            ∑ j : J, (⟪normalizedSampleVec P Ξ j, realToComplexSignal u⟫_ℂ).re *
              ((P.cluster j).card : ℝ)) +
            ∑ j : J, σ j * (⟪normalizedSampleVec P Ξ j, realToComplexSignal u⟫_ℂ).re *
              ((P.cluster j).card : ℝ) := by linarith
      _ = ∑ j : J, ϖ j * (⟪normalizedSampleVec P Ξ j, realToComplexSignal u⟫_ℂ).re := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hϖ_def j]
            ring
  -- Decompose `f = f_re + I • f_im` and apply `hreal_cub` to both parts.
  let uRe : V → ℝ := fun v ↦ (f v).re
  let uIm : V → ℝ := fun v ↦ (f v).im
  have huRe_mem : realToComplexSignal uRe ∈ G.paleyWiener ω :=
    G.reSignal_mem_paleyWiener hf
  have huIm_mem : realToComplexSignal uIm ∈ G.paleyWiener ω :=
    G.imSignal_mem_paleyWiener hf
  have hf_decomp : f = realToComplexSignal uRe + Complex.I • realToComplexSignal uIm := by
    ext v
    apply Complex.ext <;> simp [uRe, uIm]
  have hinner_decomp : ∀ j : J,
      ⟪normalizedSampleVec P Ξ j, f⟫_ℂ =
        ((⟪normalizedSampleVec P Ξ j, realToComplexSignal uRe⟫_ℂ).re : ℂ) +
          Complex.I * ((⟪normalizedSampleVec P Ξ j, realToComplexSignal uIm⟫_ℂ).re : ℂ) :=
    fun j ↦ by
      conv_lhs => rw [hf_decomp]
      rw [inner_add_right, inner_smul_right,
        hpos.inner_realToComplexSignal_eq_ofReal j uRe,
        hpos.inner_realToComplexSignal_eq_ofReal j uIm]
      simp only [Complex.ofReal_re]
  have hcub_re := hreal_cub uRe huRe_mem
  have hcub_im := hreal_cub uIm huIm_mem
  calc ∑ v : V, f v
      = ∑ v : V, (((f v).re : ℂ) + ((f v).im : ℂ) * Complex.I) :=
          Finset.sum_congr rfl fun v _ ↦ (Complex.re_add_im (f v)).symm
    _ = ((∑ v : V, uRe v : ℝ) : ℂ) + Complex.I * ((∑ v : V, uIm v : ℝ) : ℂ) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, mul_comm _ Complex.I]
          push_cast
          rfl
    _ = ((∑ j : J, ϖ j *
            (⟪normalizedSampleVec P Ξ j, realToComplexSignal uRe⟫_ℂ).re : ℝ) : ℂ) +
          Complex.I * ((∑ j : J, ϖ j *
            (⟪normalizedSampleVec P Ξ j, realToComplexSignal uIm⟫_ℂ).re : ℝ) : ℂ) := by
          rw [hcub_re, hcub_im]
    _ = ∑ j : J, (ϖ j : ℂ) * ⟪normalizedSampleVec P Ξ j, f⟫_ℂ := by
          push_cast
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hinner_decomp j]
          ring

/-- **Cutoff frequency corollary (Eq. (1.1), `main.tex` line 643)**: for any target parameter
`0 < γ₀ < 1 / 2`, if `0 < clusterL1Const P G Ξ` and `ω = (γ₀ / clusterL1Const P G Ξ) ^ 2`, then
`G.paleyWiener ω` admits an exact positive cubature formula with weights in
`[((1 - 2γ₀)/(1 - γ₀)) |S_j|, ((3 - 2γ₀)/(1 - γ₀)) |S_j|]`. -/
theorem exists_cutoff_freq_positive_cubature [Nonempty J] (G : WeightedGraph V)
    (P : ClusterPartition V J) (hconn : IsConnectedPartition G P) (Ξ : ClusterSampling P)
    (hpos : IsNonnegClusterSampling P Ξ) {γ₀ : ℝ} (hγ₀_pos : 0 < γ₀) (hγ₀_half : γ₀ < 1 / 2)
    (hC_pos : 0 < clusterL1Const P G Ξ) :
    let ω : ℝ := (γ₀ / clusterL1Const P G Ξ) ^ 2
    ∃ ϖ : J → ℝ,
      (∀ j : J, ((1 - 2 * γ₀) / (1 - γ₀)) * ((P.cluster j).card : ℝ) ≤ ϖ j ∧
        ϖ j ≤ ((3 - 2 * γ₀) / (1 - γ₀)) * ((P.cluster j).card : ℝ)) ∧
      ∀ f ∈ G.paleyWiener ω,
        ∑ v : V, f v = ∑ j : J, (ϖ j : ℂ) * ⟪normalizedSampleVec P Ξ j, f⟫_ℂ := by
  intro ω
  have hω : 0 ≤ ω := sq_nonneg _
  have hγ_eq : Real.sqrt ω * clusterL1Const P G Ξ = γ₀ := by
    dsimp only [ω]
    rw [Real.sqrt_sq (div_nonneg hγ₀_pos.le hC_pos.le), div_mul_cancel₀ _ hC_pos.ne']
  have hγ_half : Real.sqrt ω * clusterL1Const P G Ξ < 1 / 2 := by linarith
  simpa only [hγ_eq] using exists_positive_cubature_weights G P hconn Ξ hpos hω hγ_half

end CubatureFunctional

end Papers.arxiv_2307_14610
