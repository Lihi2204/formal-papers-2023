module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rongrong Lin, Yingjia Yao, Yulan Liu,
   "Kernel Support Vector Machine Classifiers with the $\ell_0$-Norm Hinge Loss",
   arXiv:2306.13991 (v1), https://arxiv.org/abs/2306.13991. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.SubregularityCalculus
public import Papers.arxiv_2306_13991.Representer

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Limiting Subdifferential of the $\ell_0$-Norm Hinge Loss

Formalization of Section 3.1 and Appendix A of Rongrong Lin, Yingjia Yao, and Yulan Liu,
"Kernel Support Vector Machine Classifiers with the $\ell_0$-Norm Hinge Loss"
(`arXiv:2306.13991v1`, `L01KSVM_IEEE.tex`).

## Main declarations

* `Papers.arxiv_2306_13991.l01CompositeObj`,
  `Papers.arxiv_2306_13991.posSupportSet`,
  `Papers.arxiv_2306_13991.nonposActiveIndex`,
  `Papers.arxiv_2306_13991.nonposConstraintSet`,
  `Papers.arxiv_2306_13991.restrictNonposMap`, and
  `Papers.arxiv_2306_13991.nonposOrthant`: composite $\ell_0$-norm hinge objective, active
  index sets, non-positive orthant constraints, and restricted maps.
* `Papers.arxiv_2306_13991.mem_innerFrechetSubdiff_coe_iff_exists_pos`,
  `Papers.arxiv_2306_13991.mem_innerLimitingSubdiff_coe_iff_exists_seq`,
  `Papers.arxiv_2306_13991.mem_innerFrechetNormalCone_eucl_iff_exists_pos`,
  `Papers.arxiv_2306_13991.mem_innerLimitingNormalCone_eucl_iff_exists_seq`, and
  `Papers.arxiv_2306_13991.isMetricallySubregularAt_iff_exists_ball`: Euclidean metric,
  sequential, and infimum-distance bridges for Fréchet/limiting subdifferentials, normal cones,
  and metric subregularity.
* `Papers.arxiv_2306_13991.innerFrechetSubdiff_l01CompositeObj_eq_normalCone`,
  `Papers.arxiv_2306_13991.innerLimitingSubdiff_l01CompositeObj_eq_normalCone`, and
  `Papers.arxiv_2306_13991.subdiff_l01CompositeObj_eq_of_isMetricallySubregularAt`: normal-cone
  identifications and adjoint chain rules for composite $\ell_0$-norm hinge objectives under
  $C^1$ regularity and metric subregularity.
* `Papers.arxiv_2306_13991.isMetricallySubregularAt_restrictNonposMap_affine`: automatic
  Hoffman metric subregularity of active non-positive orthant systems for continuous affine maps.
* `Papers.arxiv_2306_13991.mem_innerLimitingSubdiff_vecL01HingeLoss_iff`,
  `Papers.arxiv_2306_13991.innerLimitingSubdiff_vecL01HingeLoss_eq`,
  `Papers.arxiv_2306_13991.mem_innerLimitingSubdiff_l01HingeLoss_iff`, and
  `Papers.arxiv_2306_13991.innerLimitingSubdiff_l01HingeLoss_eq`: explicit limiting
  subdifferential formulas for vector and scalar $\ell_0$-norm hinge losses.
* `Papers.arxiv_2306_13991.ksvmMarginMap`,
  `Papers.arxiv_2306_13991.ksvmCompositeHingeObj`,
  `Papers.arxiv_2306_13991.mem_innerLimitingSubdiff_ksvmCompositeHingeObj_iff`,
  `Papers.arxiv_2306_13991.mem_innerLimitingSubdiff_ksvmCompositeHingeObj_iff_partition`,
  `Papers.arxiv_2306_13991.mem_innerLimitingSubdiff_smul_ksvmCompositeHingeObj_iff`, and
  `Papers.arxiv_2306_13991.mem_innerLimitingSubdiff_smul_ksvmCompositeHingeObj_iff_partition`:
  explicit limiting subdifferential formulas for unscaled and $C$-scaled composite kernel SVM
  hinge-loss objectives.

## Source correspondence

* `L01KSVM_IEEE.tex`:
  - Section 3 (Definitions 3.1–3.4): Euclidean variational-analysis bridges.
  - Section 3.1: `l01CompositeObj`.
  - Section 3.1 & Appendix A: `posSupportSet`,
    `nonposActiveIndex`, `nonposConstraintSet`, `restrictNonposMap`, `nonposOrthant`,
    `innerFrechetSubdiff_l01CompositeObj_eq_normalCone`,
    `innerLimitingSubdiff_l01CompositeObj_eq_normalCone`,
    `subdiff_l01CompositeObj_eq_of_isMetricallySubregularAt`.
  - Section 3.1: `isMetricallySubregularAt_restrictNonposMap_affine`.
  - Section 3.1: `mem_innerLimitingSubdiff_vecL01HingeLoss_iff`,
    `innerLimitingSubdiff_vecL01HingeLoss_eq`, `mem_innerLimitingSubdiff_l01HingeLoss_iff`,
    `innerLimitingSubdiff_l01HingeLoss_eq`.
  - Section 3.1: `ksvmMarginMap`, `ksvmCompositeHingeObj`,
    `mem_innerLimitingSubdiff_ksvmCompositeHingeObj_iff`,
    `mem_innerLimitingSubdiff_ksvmCompositeHingeObj_iff_partition`,
    `mem_innerLimitingSubdiff_smul_ksvmCompositeHingeObj_iff`,
    `mem_innerLimitingSubdiff_smul_ksvmCompositeHingeObj_iff_partition`.

## Formalization Notes

* In `arXiv:2306.13991v1`, Section 3.1 (Eq. (3.1) and Lemma 3.5(ii), `L01KSVM_IEEE.tex`,
  lines 896–923) states `g` as a differentiable mapping. Bare Fréchet differentiability
  at $\overline{\boldsymbol{z}}$ is insufficient for the limiting normal-cone preimage chain
  rule when $g'$ is discontinuous at $\overline{\boldsymbol{z}}$ (as shown by
  `not_subdiff_l01CompositeObj_eq_of_not_contDiffAt` via an oscillating $z^2 \sin(1/z)$ map);
  Lemma 3.5(ii) is formalized under the natural repaired hypothesis `ContDiffAt ℝ 1 g zBar`.
-/

public section

noncomputable section

open Filter Finset InnerProductSpace Matrix Set Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2306_13991

/-! ### Composite $\ell_0$-norm hinge objective and active index sets -/

section CompositeDefs

/-- Composite $\ell_0$-norm hinge objective $\varphi(\boldsymbol{z}) = C L_{0/1}(g(\boldsymbol{z}))$
for penalty parameter `C` and mapping `g : EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)`. -/
@[expose] def l01CompositeObj {l m : ℕ} (C : ℝ)
    (g : EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin l)) : ℝ :=
  C * vecL01HingeLoss (g z)

/-- Definitional unfolding of `l01CompositeObj`. -/
theorem l01CompositeObj_def {l m : ℕ} (C : ℝ)
    (g : EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin l)) :
    l01CompositeObj C g z = C * vecL01HingeLoss (g z) :=
  rfl

/-- Evaluation formula for `l01CompositeObj`. -/
@[simp, grind =]
theorem l01CompositeObj_apply {l m : ℕ} (C : ℝ)
    (g : EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin l)) :
    l01CompositeObj C g z = C * vecL01HingeLoss (g z) :=
  rfl

/-- Positive support index set
$\mathrm{ps}(\boldsymbol{u}) = \{i \in \mathrm{Fin}\, m \mid 0 < u_i\}$
of a vector `u : EuclideanSpace ℝ (Fin m)`. -/
@[expose] def posSupportSet {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) : Finset (Fin m) :=
  Finset.univ.filter fun i : Fin m ↦ 0 < u i

/-- Definitional unfolding of `posSupportSet`. -/
theorem posSupportSet_def {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) :
    posSupportSet u = Finset.univ.filter fun i : Fin m ↦ 0 < u i :=
  rfl

/-- Membership characterization for `posSupportSet`. -/
@[simp, grind =]
theorem mem_posSupportSet_iff {m : ℕ} {u : EuclideanSpace ℝ (Fin m)} {i : Fin m} :
    i ∈ posSupportSet u ↔ 0 < u i := by
  simp [posSupportSet]

/-- Expression of `vecL01HingeLoss u` as the cardinality of `posSupportSet u`. -/
theorem vecL01HingeLoss_eq_card_posSupportSet {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) :
    vecL01HingeLoss u = ((posSupportSet u).card : ℝ) :=
  vecL01HingeLoss_eq_card_pos u

/-- Subtype of coordinate indices `i : Fin m` where `uBar i ≤ 0` (the complement
$\overline{I}$ of the positive support at `uBar`). -/
@[expose] def nonposActiveIndex (m : ℕ) (uBar : EuclideanSpace ℝ (Fin m)) : Type :=
  {i : Fin m // uBar i ≤ 0}

instance (m : ℕ) (uBar : EuclideanSpace ℝ (Fin m)) :
    DecidableEq (nonposActiveIndex m uBar) :=
  inferInstanceAs (DecidableEq {i : Fin m // uBar i ≤ 0})

instance (m : ℕ) (uBar : EuclideanSpace ℝ (Fin m)) :
    Fintype (nonposActiveIndex m uBar) :=
  inferInstanceAs (Fintype {i : Fin m // uBar i ≤ 0})

/-- Extensionality lemma for `nonposActiveIndex`. -/
@[ext]
theorem nonposActiveIndex.ext {m : ℕ} {uBar : EuclideanSpace ℝ (Fin m)}
    {a b : nonposActiveIndex m uBar} (h : a.1 = b.1) : a = b :=
  Subtype.ext h

/-- Active non-positive constraint set $\Theta_{\overline{I}} = \{\boldsymbol{z} \mid \forall i,\,
g_i(\overline{\boldsymbol{z}}) \le 0 \implies g_i(\boldsymbol{z}) \le 0\}$. -/
@[expose] def nonposConstraintSet {l m : ℕ}
    (g : EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    (zBar : EuclideanSpace ℝ (Fin l)) : Set (EuclideanSpace ℝ (Fin l)) :=
  {z | ∀ i : Fin m, g zBar i ≤ 0 → g z i ≤ 0}

/-- Definitional unfolding of `nonposConstraintSet`. -/
theorem nonposConstraintSet_def {l m : ℕ}
    (g : EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    (zBar : EuclideanSpace ℝ (Fin l)) :
    nonposConstraintSet g zBar = {z | ∀ i : Fin m, g zBar i ≤ 0 → g z i ≤ 0} :=
  rfl

/-- Membership characterization for `nonposConstraintSet`. -/
@[simp, grind =]
theorem mem_nonposConstraintSet_iff {l m : ℕ}
    {g : EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {zBar z : EuclideanSpace ℝ (Fin l)} :
    z ∈ nonposConstraintSet g zBar ↔ ∀ i : Fin m, g zBar i ≤ 0 → g z i ≤ 0 :=
  Iff.rfl

/-- The reference point `zBar` always belongs to `nonposConstraintSet g zBar`. -/
theorem self_mem_nonposConstraintSet {l m : ℕ}
    (g : EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    (zBar : EuclideanSpace ℝ (Fin l)) :
    zBar ∈ nonposConstraintSet g zBar :=
  fun _ h ↦ h

/-- Coordinate projection onto `nonposActiveIndex m uBar` as a continuous linear map. -/
private def restrictNonposProjCLM {m : ℕ} (uBar : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (nonposActiveIndex m uBar) :=
  ({ toFun := fun u ↦ WithLp.toLp 2 fun i : nonposActiveIndex m uBar ↦ u i.1
     map_add' := fun _ _ ↦ rfl
     map_smul' := fun _ _ ↦ rfl } :
    EuclideanSpace ℝ (Fin m) →ₗ[ℝ]
      EuclideanSpace ℝ (nonposActiveIndex m uBar)).toContinuousLinearMap

private theorem restrictNonposProjCLM_apply {m : ℕ} (uBar u : EuclideanSpace ℝ (Fin m))
    (i : nonposActiveIndex m uBar) :
    restrictNonposProjCLM uBar u i = u i.1 :=
  rfl

private theorem adjoint_restrictNonposProjCLM_apply {m : ℕ} (uBar : EuclideanSpace ℝ (Fin m))
    (μ : EuclideanSpace ℝ (nonposActiveIndex m uBar)) (j : Fin m) :
    (restrictNonposProjCLM uBar).adjoint μ j =
      if hj : uBar j ≤ 0 then μ ⟨j, hj⟩ else 0 := by
  classical
  let eⱼ : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single j (1 : ℝ)
  have hinner_lhs : ⟪(restrictNonposProjCLM uBar).adjoint μ, eⱼ⟫_ℝ =
      (restrictNonposProjCLM uBar).adjoint μ j := by
    rw [PiLp.inner_apply, Finset.sum_eq_single j]
    · simp [eⱼ]
    · intro k _ hkj
      simp [eⱼ, hkj]
    · intro hj_mem
      exact absurd (Finset.mem_univ j) hj_mem
  have hinner_rhs : ⟪μ, restrictNonposProjCLM uBar eⱼ⟫_ℝ =
      if hj : uBar j ≤ 0 then μ ⟨j, hj⟩ else 0 := by
    rw [PiLp.inner_apply]
    split_ifs with hj
    · let jAct : nonposActiveIndex m uBar := ⟨j, hj⟩
      refine (Finset.sum_eq_single jAct (fun k _ hkj ↦ ?_) (fun hmem ↦ ?_)).trans ?_
      · have hkj' : k.1 ≠ j := fun h ↦ hkj (nonposActiveIndex.ext h)
        simp [restrictNonposProjCLM_apply, eⱼ, hkj']
      · exact absurd (Finset.mem_univ jAct) hmem
      · have h1 : (restrictNonposProjCLM uBar eⱼ) jAct = 1 := by
          rw [restrictNonposProjCLM_apply]
          simp [eⱼ, jAct]
        change (restrictNonposProjCLM uBar eⱼ) jAct * μ jAct = μ jAct
        rw [h1, one_mul]
    · refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hkj' : k.1 ≠ j := fun h ↦ hj (h ▸ k.2)
      simp [restrictNonposProjCLM_apply, eⱼ, hkj']
  rw [← hinner_lhs, ContinuousLinearMap.adjoint_inner_left, hinner_rhs]

/-- Restricted mapping $g_{\overline{I}}(\boldsymbol{z}) = (g_i(\boldsymbol{z}))_{i \in
\overline{I}}$ onto the coordinates with $g_i(\overline{\boldsymbol{z}}) \le 0$. -/
@[expose] def restrictNonposMap {l m : ℕ}
    (g : EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    (zBar : EuclideanSpace ℝ (Fin l)) :
    EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (nonposActiveIndex m (g zBar)) :=
  fun z ↦ WithLp.toLp 2 fun i : nonposActiveIndex m (g zBar) ↦ g z i.1

/-- Definitional unfolding of `restrictNonposMap`. -/
theorem restrictNonposMap_def {l m : ℕ}
    (g : EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    (zBar : EuclideanSpace ℝ (Fin l)) :
    restrictNonposMap g zBar =
      fun z ↦ WithLp.toLp 2 fun i : nonposActiveIndex m (g zBar) ↦ g z i.1 :=
  rfl

/-- Coordinate evaluation of `restrictNonposMap`. -/
@[simp, grind =]
theorem restrictNonposMap_apply {l m : ℕ}
    (g : EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    (zBar z : EuclideanSpace ℝ (Fin l)) (i : nonposActiveIndex m (g zBar)) :
    restrictNonposMap g zBar z i = g z i.1 :=
  rfl

/-- Non-positive orthant $\mathbb{R}_-^\iota = \{\boldsymbol{w} \in \mathrm{EuclideanSpace}\,
\mathbb{R}\, \iota \mid \forall i,\, w_i \le 0\}$. -/
@[expose] def nonposOrthant (ι : Type*) : Set (EuclideanSpace ℝ ι) :=
  {w | ∀ i, w i ≤ 0}

/-- Definitional unfolding of `nonposOrthant`. -/
theorem nonposOrthant_def (ι : Type*) :
    nonposOrthant ι = {w : EuclideanSpace ℝ ι | ∀ i, w i ≤ 0} :=
  rfl

/-- Membership characterization for `nonposOrthant`. -/
@[simp, grind =]
theorem mem_nonposOrthant_iff {ι : Type*} {w : EuclideanSpace ℝ ι} :
    w ∈ nonposOrthant ι ↔ ∀ i, w i ≤ 0 :=
  Iff.rfl

/-- Zero belongs to `nonposOrthant ι`. -/
theorem zero_mem_nonposOrthant (ι : Type*) :
    (0 : EuclideanSpace ℝ ι) ∈ nonposOrthant ι :=
  fun _ ↦ le_rfl

/-- The non-positive orthant `nonposOrthant ι` is norm-closed. -/
theorem isClosed_nonposOrthant (ι : Type*) :
    IsClosed (nonposOrthant ι) := by
  rw [show nonposOrthant ι = ⋂ i : ι, {w : EuclideanSpace ℝ ι | w i ≤ 0} by ext w; simp]
  exact isClosed_iInter fun i ↦
    isClosed_le (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i) continuous_const

/-- The non-positive orthant `nonposOrthant ι` is convex. -/
theorem convex_nonposOrthant (ι : Type*) :
    Convex ℝ (nonposOrthant ι) := fun w₁ hw₁ w₂ hw₂ a b ha hb _ i ↦ by
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hw₁ i))
    (mul_nonpos_of_nonneg_of_nonpos hb (hw₂ i))

/-- Preimage characterization of `nonposConstraintSet g zBar` via `restrictNonposMap g zBar` and
`nonposOrthant`. -/
theorem preimage_restrictNonposMap_nonposOrthant {l m : ℕ}
    (g : EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    (zBar : EuclideanSpace ℝ (Fin l)) :
    restrictNonposMap g zBar ⁻¹' nonposOrthant (nonposActiveIndex m (g zBar)) =
      nonposConstraintSet g zBar := by
  ext z
  simp only [Set.mem_preimage, mem_nonposOrthant_iff, restrictNonposMap_apply,
    mem_nonposConstraintSet_iff]
  exact ⟨fun h i hi ↦ h ⟨i, hi⟩, fun h i ↦ h i.1 i.2⟩

/-- At the reference point `zBar`, `restrictNonposMap g zBar zBar` lies in `nonposOrthant`. -/
theorem restrictNonposMap_self_mem_nonposOrthant {l m : ℕ}
    (g : EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    (zBar : EuclideanSpace ℝ (Fin l)) :
    restrictNonposMap g zBar zBar ∈ nonposOrthant (nonposActiveIndex m (g zBar)) :=
  fun i ↦ i.2

end CompositeDefs

/-! ### Variational-analysis bridges on Euclidean spaces -/

section VariationalBridges

/-- Euclidean $\varepsilon$-$\delta$ characterization of `VariationalAnalysis.innerFrechetSubdiff`
for a real-valued function `φ : EuclideanSpace ℝ (Fin l) → ℝ`. -/
theorem mem_innerFrechetSubdiff_coe_iff_exists_pos {l : ℕ}
    {φ : EuclideanSpace ℝ (Fin l) → ℝ} {zBar v : EuclideanSpace ℝ (Fin l)} :
    v ∈ VariationalAnalysis.innerFrechetSubdiff (fun z ↦ (φ z : EReal)) zBar ↔
      ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ z, ‖z - zBar‖ < δ →
        φ zBar + ⟪v, z - zBar⟫_ℝ - ε * ‖z - zBar‖ ≤ φ z := by
  rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos]
  simp
  norm_cast
  simp only [sub_le_iff_le_add]

/-- Euclidean quotient $\liminf$ characterization of `VariationalAnalysis.innerFrechetSubdiff`
for a real-valued function `φ : EuclideanSpace ℝ (Fin l) → ℝ`. -/
theorem mem_innerFrechetSubdiff_coe_iff_div {l : ℕ}
    {φ : EuclideanSpace ℝ (Fin l) → ℝ} {zBar v : EuclideanSpace ℝ (Fin l)} :
    v ∈ VariationalAnalysis.innerFrechetSubdiff (fun z ↦ (φ z : EReal)) zBar ↔
      ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ z, z ≠ zBar → ‖z - zBar‖ < δ →
        -ε ≤ (φ z - φ zBar - ⟪v, z - zBar⟫_ℝ) / ‖z - zBar‖ := by
  rw [mem_innerFrechetSubdiff_coe_iff_exists_pos]
  refine forall_congr' fun ε ↦ imp_congr_right fun _ ↦ exists_congr fun δ ↦
    and_congr_right fun _ ↦ ⟨fun h z hz hnorm ↦ ?_, fun h z hnorm ↦ ?_⟩
  · have hpos : 0 < ‖z - zBar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
    rw [le_div_iff₀ hpos]
    linarith [h z hnorm]
  · by_cases hz : z = zBar
    · subst hz
      simp
    · have hpos : 0 < ‖z - zBar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
      have hdiv := h z hz hnorm
      rw [le_div_iff₀ hpos] at hdiv
      linarith

/-- Sequential characterization of `VariationalAnalysis.innerLimitingSubdiff` for a real-valued
function `φ : EuclideanSpace ℝ (Fin l) → ℝ`. -/
theorem mem_innerLimitingSubdiff_coe_iff_exists_seq {l : ℕ}
    {φ : EuclideanSpace ℝ (Fin l) → ℝ} {zBar v : EuclideanSpace ℝ (Fin l)} :
    v ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (φ z : EReal)) zBar ↔
      ∃ (z d : ℕ → EuclideanSpace ℝ (Fin l)),
        (∀ k, d k ∈
          VariationalAnalysis.innerFrechetSubdiff (fun w ↦ (φ w : EReal)) (z k)) ∧
          Tendsto z atTop (𝓝 zBar) ∧
          Tendsto (fun k ↦ φ (z k)) atTop (𝓝 (φ zBar)) ∧
          Tendsto d atTop (𝓝 v) := by
  rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff_exists_seq]
  simp

/-- Euclidean $\varepsilon$-$\delta$ characterization of
`VariationalAnalysis.innerFrechetNormalCone`. -/
theorem mem_innerFrechetNormalCone_eucl_iff_exists_pos {l : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin l))} {zBar v : EuclideanSpace ℝ (Fin l)} :
    v ∈ VariationalAnalysis.innerFrechetNormalCone S zBar ↔
      zBar ∈ S ∧ ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ z ∈ S, ‖z - zBar‖ < δ →
        ⟪v, z - zBar⟫_ℝ ≤ ε * ‖z - zBar‖ :=
  VariationalAnalysis.mem_innerFrechetNormalCone_iff_exists_pos

/-- Euclidean quotient $\limsup$ characterization of
`VariationalAnalysis.innerFrechetNormalCone`. -/
theorem mem_innerFrechetNormalCone_eucl_iff_div {l : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin l))} {zBar v : EuclideanSpace ℝ (Fin l)} :
    v ∈ VariationalAnalysis.innerFrechetNormalCone S zBar ↔
      zBar ∈ S ∧ ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ z ∈ S, z ≠ zBar → ‖z - zBar‖ < δ →
        ⟪v, z - zBar⟫_ℝ / ‖z - zBar‖ ≤ ε := by
  rw [mem_innerFrechetNormalCone_eucl_iff_exists_pos]
  refine and_congr_right fun _ ↦ forall_congr' fun ε ↦ imp_congr_right fun _ ↦
    exists_congr fun δ ↦ and_congr_right fun _ ↦
      ⟨fun h z hz hne hnorm ↦ ?_, fun h z hz hnorm ↦ ?_⟩
  · have hpos : 0 < ‖z - zBar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    exact (div_le_iff₀ hpos).mpr (h z hz hnorm)
  · by_cases hne : z = zBar
    · subst hne
      simp
    · have hpos : 0 < ‖z - zBar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      exact (div_le_iff₀ hpos).mp (h z hz hne hnorm)

/-- Sequential characterization of `VariationalAnalysis.innerLimitingNormalCone` on
`EuclideanSpace ℝ (Fin l)`. -/
theorem mem_innerLimitingNormalCone_eucl_iff_exists_seq {l : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin l))} {zBar v : EuclideanSpace ℝ (Fin l)} :
    v ∈ VariationalAnalysis.innerLimitingNormalCone S zBar ↔
      ∃ (z w : ℕ → EuclideanSpace ℝ (Fin l)),
        (∀ k, z k ∈ S) ∧ Tendsto z atTop (𝓝 zBar) ∧ Tendsto w atTop (𝓝 v) ∧
          ∀ k, w k ∈ VariationalAnalysis.innerFrechetNormalCone S (z k) :=
  VariationalAnalysis.mem_innerLimitingNormalCone_iff_exists_seq

/-- Open-ball infimum-distance characterization of
`VariationalAnalysis.IsMetricallySubregularAt`. -/
theorem isMetricallySubregularAt_iff_exists_ball {l n : ℕ}
    {G : EuclideanSpace ℝ (Fin l) → Set (EuclideanSpace ℝ (Fin n))}
    {zBar : EuclideanSpace ℝ (Fin l)} {pBar : EuclideanSpace ℝ (Fin n)} :
    VariationalAnalysis.IsMetricallySubregularAt G zBar pBar ↔
      pBar ∈ G zBar ∧ ∃ κ ≥ (0 : ℝ), ∃ δ > (0 : ℝ),
        ∀ z ∈ Metric.ball zBar δ, (G z).Nonempty →
          Metric.infDist z {w | pBar ∈ G w} ≤ κ * Metric.infDist pBar (G z) := by
  rw [VariationalAnalysis.isMetricallySubregularAt_iff]
  constructor
  · rintro ⟨κ, hp, hκ, U, hU, hreg⟩
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hU
    exact ⟨hp, κ, hκ, δ, hδ, fun z hz hGz ↦ hreg z (hsub hz) hGz⟩
  · rintro ⟨hp, κ, hκ, δ, hδ, hreg⟩
    exact ⟨κ, hp, hκ, Metric.ball zBar δ, Metric.ball_mem_nhds zBar hδ, hreg⟩

end VariationalBridges

/-! ### Normal-cone and chain-rule characterizations of $\partial (C L_{0/1} \circ g)$ -/

section CompositeSubdifferential

/-- On a sufficiently small open ball around `zBar` where `g` is continuous at `zBar`,
`l01CompositeObj C g z` equals `l01CompositeObj C g zBar` on `nonposConstraintSet g zBar` and
exceeds it by at least `C` off `nonposConstraintSet g zBar`. -/
private theorem exists_ball_l01CompositeObj_eq_and_add_le
    {l m : ℕ} {C : ℝ} (hC : 0 < C)
    {g : EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {zBar : EuclideanSpace ℝ (Fin l)} (hg : ContinuousAt g zBar) :
    ∃ r > (0 : ℝ),
      (∀ z ∈ Metric.ball zBar r ∩ nonposConstraintSet g zBar,
        l01CompositeObj C g z = l01CompositeObj C g zBar) ∧
      (∀ z ∈ Metric.ball zBar r \ nonposConstraintSet g zBar,
        l01CompositeObj C g zBar + C ≤ l01CompositeObj C g z) := by
  let I : Finset (Fin m) := posSupportSet (g zBar)
  have hnhds : ∀ i ∈ I, {z : EuclideanSpace ℝ (Fin l) | 0 < g z i} ∈ 𝓝 zBar := by
    intro i hi
    have hcont_i : ContinuousAt (fun z ↦ g z i) zBar :=
      (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).continuousAt.comp hg
    exact hcont_i (isOpen_Ioi.mem_nhds (mem_posSupportSet_iff.mp hi))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp ((Filter.biInter_finset_mem I).mpr hnhds)
  have hval_bar : l01CompositeObj C g zBar = C * (I.card : ℝ) := by
    rw [l01CompositeObj_apply, vecL01HingeLoss_eq_card_posSupportSet]
  refine ⟨r, hr, fun z ⟨hz_ball, hz_mem⟩ ↦ ?_, fun z ⟨hz_ball, hz_nmem⟩ ↦ ?_⟩
  · have hpos_I : ∀ i ∈ I, 0 < g z i := by
      intro i hi
      simpa using Set.mem_iInter₂.mp (hball hz_ball) i hi
    have hsub : posSupportSet (g z) ⊆ I := by
      intro i hi
      by_contra hi_not
      have hle0 : g zBar i ≤ 0 := not_lt.mp (by simpa [I] using hi_not)
      exact (mem_posSupportSet_iff.mp hi).not_ge (hz_mem i hle0)
    have hsup : I ⊆ posSupportSet (g z) := fun i hi ↦ mem_posSupportSet_iff.mpr (hpos_I i hi)
    have heq_set : posSupportSet (g z) = I := Finset.Subset.antisymm hsub hsup
    rw [l01CompositeObj_apply, vecL01HingeLoss_eq_card_posSupportSet, heq_set, hval_bar]
  · have hpos_I : ∀ i ∈ I, 0 < g z i := by
      intro i hi
      simpa using Set.mem_iInter₂.mp (hball hz_ball) i hi
    have hsub : I ⊆ posSupportSet (g z) := fun i hi ↦ mem_posSupportSet_iff.mpr (hpos_I i hi)
    simp only [mem_nonposConstraintSet_iff, not_forall, not_le] at hz_nmem
    rcases hz_nmem with ⟨i₀, hi₀_le, hi₀_pos⟩
    have hi₀_mem : i₀ ∈ posSupportSet (g z) := mem_posSupportSet_iff.mpr hi₀_pos
    have hi₀_nmem : i₀ ∉ I := fun h ↦ (mem_posSupportSet_iff.mp h).not_ge hi₀_le
    have hssub : I ⊂ posSupportSet (g z) :=
      Finset.ssubset_iff_of_subset hsub |>.mpr ⟨i₀, hi₀_mem, hi₀_nmem⟩
    have hcard_lt : I.card < (posSupportSet (g z)).card := Finset.card_lt_card hssub
    have hcard_le : (I.card : ℝ) + 1 ≤ ((posSupportSet (g z)).card : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt hcard_lt)
    rw [hval_bar, l01CompositeObj_apply, vecL01HingeLoss_eq_card_posSupportSet]
    nlinarith

/-- On the open ball from `exists_ball_l01CompositeObj_eq_and_add_le`, the Fréchet subdifferential
of `l01CompositeObj C g` coincides with the Fréchet normal cone to `nonposConstraintSet g zBar`
at every point `z' ∈ Metric.ball zBar r ∩ nonposConstraintSet g zBar`. -/
private theorem innerFrechetSubdiff_l01CompositeObj_eq_on_ball
    {l m : ℕ} {C : ℝ} (hC : 0 < C)
    {g : EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {zBar : EuclideanSpace ℝ (Fin l)} {r : ℝ}
    (heq : ∀ z ∈ Metric.ball zBar r ∩ nonposConstraintSet g zBar,
      l01CompositeObj C g z = l01CompositeObj C g zBar)
    (hadd : ∀ z ∈ Metric.ball zBar r \ nonposConstraintSet g zBar,
      l01CompositeObj C g zBar + C ≤ l01CompositeObj C g z)
    {z' : EuclideanSpace ℝ (Fin l)}
    (hz' : z' ∈ Metric.ball zBar r ∩ nonposConstraintSet g zBar) :
    VariationalAnalysis.innerFrechetSubdiff (fun z ↦ (l01CompositeObj C g z : EReal)) z' =
      VariationalAnalysis.innerFrechetNormalCone (nonposConstraintSet g zBar) z' := by
  rcases hz' with ⟨hz'_ball, hz'_mem⟩
  have hval_z' : l01CompositeObj C g z' = l01CompositeObj C g zBar := heq z' ⟨hz'_ball, hz'_mem⟩
  have hr' : 0 < r - dist z' zBar := sub_pos.mpr (Metric.mem_ball.mp hz'_ball)
  ext v
  rw [mem_innerFrechetSubdiff_coe_iff_exists_pos, mem_innerFrechetNormalCone_eucl_iff_exists_pos]
  refine ⟨fun hsub ↦ ⟨hz'_mem, fun ε hε ↦ ?_⟩, fun ⟨_, hnorm⟩ ε hε ↦ ?_⟩
  · obtain ⟨δ₁, hδ₁, hsub_δ⟩ := hsub ε hε
    refine ⟨min δ₁ (r - dist z' zBar), lt_min hδ₁ hr', fun z hz_mem hz_dist ↦ ?_⟩
    have hz_ball : z ∈ Metric.ball zBar r := by
      rw [Metric.mem_ball]
      have htri : dist z zBar ≤ ‖z - z'‖ + dist z' zBar := by
        simpa [dist_eq_norm z z'] using dist_triangle z z' zBar
      linarith [hz_dist.trans_le (min_le_right _ _)]
    have hval_z : l01CompositeObj C g z = l01CompositeObj C g zBar := heq z ⟨hz_ball, hz_mem⟩
    have hineq := hsub_δ z (hz_dist.trans_le (min_le_left _ _))
    linarith
  · obtain ⟨δ₁, hδ₁, hnorm_δ⟩ := hnorm ε hε
    let δ₂ : ℝ := C / (‖v‖ + 1)
    have hδ₂ : 0 < δ₂ := div_pos hC (by positivity)
    refine ⟨min δ₁ (min δ₂ (r - dist z' zBar)), lt_min hδ₁ (lt_min hδ₂ hr'), fun z hz_dist ↦ ?_⟩
    have hz_ball : z ∈ Metric.ball zBar r := by
      rw [Metric.mem_ball]
      have htri : dist z zBar ≤ ‖z - z'‖ + dist z' zBar := by
        simpa [dist_eq_norm z z'] using dist_triangle z z' zBar
      linarith [hz_dist.trans_le ((min_le_right _ _).trans (min_le_right _ _))]
    by_cases hz_mem : z ∈ nonposConstraintSet g zBar
    · have hval_z : l01CompositeObj C g z = l01CompositeObj C g zBar := heq z ⟨hz_ball, hz_mem⟩
      have hineq := hnorm_δ z hz_mem (hz_dist.trans_le (min_le_left _ _))
      linarith
    · have hval_z : l01CompositeObj C g zBar + C ≤ l01CompositeObj C g z :=
        hadd z ⟨hz_ball, hz_mem⟩
      have hinner_le : ⟪v, z - z'⟫_ℝ ≤ C := by
        have hcs : ⟪v, z - z'⟫_ℝ ≤ ‖v‖ * ‖z - z'‖ := real_inner_le_norm v (z - z')
        have hlt2 : ‖z - z'‖ < δ₂ :=
          hz_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
        have hmul1 : ‖v‖ * ‖z - z'‖ ≤ (‖v‖ + 1) * ‖z - z'‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        have hmul2 : (‖v‖ + 1) * ‖z - z'‖ ≤ (‖v‖ + 1) * δ₂ :=
          mul_le_mul_of_nonneg_left hlt2.le (by positivity)
        have hdiv_eq : (‖v‖ + 1) * δ₂ = C := by
          dsimp [δ₂]
          field_simp [show (‖v‖ + 1) ≠ 0 by positivity]
        linarith
      have heps_nonneg : 0 ≤ ε * ‖z - z'‖ := mul_nonneg hε.le (norm_nonneg _)
      linarith

/-- **Fréchet subdifferential identification for composite $\ell_0$-norm hinge objectives**:
for `0 < C` and `ContinuousAt g zBar`, the primal Fréchet subdifferential of
`l01CompositeObj C g` at `zBar` coincides with the primal Fréchet normal cone to
`nonposConstraintSet g zBar` at `zBar`. -/
theorem innerFrechetSubdiff_l01CompositeObj_eq_normalCone
    {l m : ℕ} {C : ℝ} (hC : 0 < C)
    {g : EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {zBar : EuclideanSpace ℝ (Fin l)} (hg : ContinuousAt g zBar) :
    VariationalAnalysis.innerFrechetSubdiff (fun z ↦ (l01CompositeObj C g z : EReal)) zBar =
      VariationalAnalysis.innerFrechetNormalCone (nonposConstraintSet g zBar) zBar := by
  obtain ⟨r, hr, heq, hadd⟩ := exists_ball_l01CompositeObj_eq_and_add_le hC hg
  exact innerFrechetSubdiff_l01CompositeObj_eq_on_ball hC heq hadd
    ⟨Metric.mem_ball_self hr, self_mem_nonposConstraintSet g zBar⟩

/-- **Limiting subdifferential identification for composite $\ell_0$-norm hinge objectives**:
for `0 < C` and `ContinuousAt g zBar`, the primal limiting subdifferential of
`l01CompositeObj C g` at `zBar` coincides with the primal limiting normal cone to
`nonposConstraintSet g zBar` at `zBar`. -/
theorem innerLimitingSubdiff_l01CompositeObj_eq_normalCone
    {l m : ℕ} {C : ℝ} (hC : 0 < C)
    {g : EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {zBar : EuclideanSpace ℝ (Fin l)} (hg : ContinuousAt g zBar) :
    VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (l01CompositeObj C g z : EReal)) zBar =
      VariationalAnalysis.innerLimitingNormalCone (nonposConstraintSet g zBar) zBar := by
  obtain ⟨r, hr, heq, hadd⟩ := exists_ball_l01CompositeObj_eq_and_add_le hC hg
  ext v
  rw [mem_innerLimitingSubdiff_coe_iff_exists_seq, mem_innerLimitingNormalCone_eucl_iff_exists_seq]
  constructor
  · rintro ⟨z, d, hd_fre, hz_lim, hval_lim, hd_lim⟩
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hz_lim.eventually (Metric.ball_mem_nhds zBar hr))
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.1
      (hval_lim.eventually (Iio_mem_nhds (lt_add_of_pos_right (l01CompositeObj C g zBar) hC)))
    let N : ℕ := max N₁ N₂
    have hz_mem : ∀ k, z (k + N) ∈ nonposConstraintSet g zBar := by
      intro k
      by_contra hnmem
      have hk1 : z (k + N) ∈ Metric.ball zBar r :=
        hN₁ (k + N) (le_trans (le_max_left _ _) (Nat.le_add_left N k))
      have hk2 : l01CompositeObj C g (z (k + N)) < l01CompositeObj C g zBar + C :=
        hN₂ (k + N) (le_trans (le_max_right _ _) (Nat.le_add_left N k))
      have hge := hadd (z (k + N)) ⟨hk1, hnmem⟩
      linarith
    refine ⟨fun k ↦ z (k + N), fun k ↦ d (k + N), hz_mem,
      hz_lim.comp (tendsto_add_atTop_nat N), hd_lim.comp (tendsto_add_atTop_nat N), fun k ↦ ?_⟩
    have hk1 : z (k + N) ∈ Metric.ball zBar r :=
      hN₁ (k + N) (le_trans (le_max_left _ _) (Nat.le_add_left N k))
    rw [← innerFrechetSubdiff_l01CompositeObj_eq_on_ball hC heq hadd ⟨hk1, hz_mem k⟩]
    exact hd_fre (k + N)
  · rintro ⟨z, w, hz_mem, hz_lim, hw_lim, hw_fre⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hz_lim.eventually (Metric.ball_mem_nhds zBar hr))
    refine ⟨fun k ↦ z (k + N), fun k ↦ w (k + N), fun k ↦ ?_,
      hz_lim.comp (tendsto_add_atTop_nat N), ?_, hw_lim.comp (tendsto_add_atTop_nat N)⟩
    · have hk_ball : z (k + N) ∈ Metric.ball zBar r := hN (k + N) (Nat.le_add_left N k)
      rw [innerFrechetSubdiff_l01CompositeObj_eq_on_ball
        hC heq hadd ⟨hk_ball, hz_mem (k + N)⟩]
      exact hw_fre (k + N)
    · have hval_const : (fun k ↦ l01CompositeObj C g (z (k + N))) =
          fun _ ↦ l01CompositeObj C g zBar := by
        ext k
        exact heq (z (k + N)) ⟨hN (k + N) (Nat.le_add_left N k), hz_mem (k + N)⟩
      rw [hval_const]
      exact tendsto_const_nhds

/-- **Regularity and adjoint chain rule for composite $\ell_0$-norm hinge objectives**:
under $C^1$ regularity `ContDiffAt ℝ 1 g zBar`, `0 < C`, and metric subregularity of
`fun z ↦ (fun d ↦ restrictNonposMap g zBar z - d) '' nonposOrthant (nonposActiveIndex m (g zBar))`
at `zBar` for `0`, the Fréchet and limiting subdifferentials of `l01CompositeObj C g` at `zBar`
coincide and equal `(fderiv ℝ (restrictNonposMap g zBar) zBar).adjoint ''
innerLimitingNormalCone (nonposOrthant (nonposActiveIndex m (g zBar)))
(restrictNonposMap g zBar zBar)`. -/
theorem subdiff_l01CompositeObj_eq_of_isMetricallySubregularAt
    {l m : ℕ} {C : ℝ} (hC : 0 < C)
    {g : EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {zBar : EuclideanSpace ℝ (Fin l)} (hg : ContDiffAt ℝ 1 g zBar)
    (hsub : VariationalAnalysis.IsMetricallySubregularAt
      (fun z ↦ (fun d ↦ restrictNonposMap g zBar z - d) ''
        nonposOrthant (nonposActiveIndex m (g zBar)))
      zBar 0) :
    VariationalAnalysis.innerFrechetSubdiff (fun z ↦ (l01CompositeObj C g z : EReal)) zBar =
      VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (l01CompositeObj C g z : EReal)) zBar ∧
    VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (l01CompositeObj C g z : EReal)) zBar =
      (fderiv ℝ (restrictNonposMap g zBar) zBar).adjoint ''
        VariationalAnalysis.innerLimitingNormalCone
          (nonposOrthant (nonposActiveIndex m (g zBar)))
          (restrictNonposMap g zBar zBar) := by
  let ι := nonposActiveIndex m (g zBar)
  let F : EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ ι := restrictNonposMap g zBar
  let D : Set (EuclideanSpace ℝ ι) := nonposOrthant ι
  have hF_c1 : ContDiffAt ℝ 1 F zBar :=
    (restrictNonposProjCLM (g zBar)).contDiff.contDiffAt.comp zBar hg
  have hD_closed : IsClosed D := isClosed_nonposOrthant ι
  have hD_conv : Convex ℝ D := convex_nonposOrthant ι
  have hzBar_mem : F zBar ∈ D := restrictNonposMap_self_mem_nonposOrthant g zBar
  have hpre : F ⁻¹' D = nonposConstraintSet g zBar :=
    preimage_restrictNonposMap_nonposOrthant g zBar
  have hfre_eq := innerFrechetSubdiff_l01CompositeObj_eq_normalCone hC hg.continuousAt
  have hlim_eq := innerLimitingSubdiff_l01CompositeObj_eq_normalCone hC hg.continuousAt
  have hchain_fre :=
    VariationalAnalysis.innerFrechetNormalCone_preimage_eq_of_convex_isMetricallySubregularAt
      hF_c1 hD_closed hD_conv hzBar_mem hsub
  have hchain_lim :=
    VariationalAnalysis.innerNormalCone_preimage_eq_of_convex_isMetricallySubregularAt
      hF_c1 hD_closed hD_conv hzBar_mem hsub
  have hcone_eq : VariationalAnalysis.innerFrechetNormalCone D (F zBar) =
      VariationalAnalysis.innerLimitingNormalCone D (F zBar) := by
    ext w
    simp only [VariationalAnalysis.mem_innerFrechetNormalCone_iff,
      VariationalAnalysis.mem_innerLimitingNormalCone_iff,
      VariationalAnalysis.limitingNormalCone_eq_frechetNormalCone_of_convex hD_conv hzBar_mem]
  rw [← hpre] at hfre_eq hlim_eq
  refine ⟨?_, ?_⟩
  · rw [hfre_eq, hlim_eq, hchain_fre, hchain_lim, hcone_eq]
  · rw [hlim_eq, hchain_lim]

end CompositeSubdifferential

/-! ### Automatic metric subregularity for continuous affine mappings -/

section AffineSubregularity

/-- **Automatic Hoffman metric subregularity for affine mappings**: for any continuous affine map
`g : EuclideanSpace ℝ (Fin l) →ᴬ[ℝ] EuclideanSpace ℝ (Fin m)` and `zBar : EuclideanSpace ℝ (Fin l)`,
the active non-positive orthant system
`fun z ↦ (fun d ↦ restrictNonposMap g zBar z - d) '' nonposOrthant (nonposActiveIndex m (g zBar))`
is metrically subregular at `zBar` for `0`. -/
theorem isMetricallySubregularAt_restrictNonposMap_affine
    {l m : ℕ} (g : EuclideanSpace ℝ (Fin l) →ᴬ[ℝ] EuclideanSpace ℝ (Fin m))
    (zBar : EuclideanSpace ℝ (Fin l)) :
    VariationalAnalysis.IsMetricallySubregularAt
      (fun z ↦ (fun d ↦ restrictNonposMap g zBar z - d) ''
        nonposOrthant (nonposActiveIndex m (g zBar)))
      zBar 0 := by
  let gAct : EuclideanSpace ℝ (Fin l) →ᴬ[ℝ]
      EuclideanSpace ℝ (nonposActiveIndex m (g zBar)) :=
    (restrictNonposProjCLM (g zBar)).toContinuousAffineMap.comp g
  have hgAct_eq : (gAct : EuclideanSpace ℝ (Fin l) →
      EuclideanSpace ℝ (nonposActiveIndex m (g zBar))) = restrictNonposMap g zBar := rfl
  have hsub := VariationalAnalysis.isMetricallySubregularAt_affine_sub_nonposOrthant
    gAct (fun i ↦ i.2)
  simpa [hgAct_eq, nonposOrthant] using hsub

/-- Adjoint limiting subdifferential formula for `l01CompositeObj C g` when `g` is a continuous
affine map and `0 < C`. -/
private theorem innerLimitingSubdiff_l01CompositeObj_affine
    {l m : ℕ} {C : ℝ} (hC : 0 < C)
    (g : EuclideanSpace ℝ (Fin l) →ᴬ[ℝ] EuclideanSpace ℝ (Fin m))
    (zBar : EuclideanSpace ℝ (Fin l)) :
    VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (l01CompositeObj C g z : EReal)) zBar =
      (fderiv ℝ (restrictNonposMap g zBar) zBar).adjoint ''
        VariationalAnalysis.innerLimitingNormalCone
          (nonposOrthant (nonposActiveIndex m (g zBar)))
          (restrictNonposMap g zBar zBar) := by
  have hg_c1 : ContDiffAt ℝ 1 (g : EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)) zBar := by
    have hdecomp : (fun z : EuclideanSpace ℝ (Fin l) ↦ g.contLinear z + g 0) = g :=
      funext fun z ↦ (congrFun g.decomp z).symm
    exact hdecomp ▸ (g.contLinear.contDiff.contDiffAt.add contDiffAt_const)
  exact (subdiff_l01CompositeObj_eq_of_isMetricallySubregularAt hC hg_c1
    (isMetricallySubregularAt_restrictNonposMap_affine g zBar)).2

end AffineSubregularity

/-! ### Limiting subdifferential of vector and scalar $\ell_0$-norm hinge losses -/

section HingeSubdifferential

/-- **Limiting subdifferential of the vector $\ell_0$-norm hinge loss**: for
`u lam : EuclideanSpace ℝ (Fin m)`, `lam ∈ ∂ L_{0/1}(u)` if and only if `0 ≤ lam i` whenever
`u i = 0`, and `lam i = 0` whenever `u i ≠ 0`. -/
theorem mem_innerLimitingSubdiff_vecL01HingeLoss_iff
    {m : ℕ} (u lam : EuclideanSpace ℝ (Fin m)) :
    lam ∈ VariationalAnalysis.innerLimitingSubdiff
        (fun z ↦ (vecL01HingeLoss z : EReal)) u ↔
      ∀ i : Fin m, (u i = 0 → 0 ≤ lam i) ∧ (u i ≠ 0 → lam i = 0) := by
  have hobj : (fun z : EuclideanSpace ℝ (Fin m) ↦ (vecL01HingeLoss z : EReal)) =
      fun z ↦ (l01CompositeObj 1
        (ContinuousAffineMap.id ℝ (EuclideanSpace ℝ (Fin m))) z : EReal) := by
    ext z
    simp [l01CompositeObj_apply]
  rw [hobj, innerLimitingSubdiff_l01CompositeObj_affine zero_lt_one
    (ContinuousAffineMap.id ℝ (EuclideanSpace ℝ (Fin m))) u]
  have hid_eq : (⇑(ContinuousAffineMap.id ℝ (EuclideanSpace ℝ (Fin m)))) = id := rfl
  rw [hid_eq]
  have hfderiv : fderiv ℝ (restrictNonposMap id u) u = restrictNonposProjCLM u :=
    (restrictNonposProjCLM u).hasFDerivAt.fderiv
  rw [hfderiv]
  simp only [Set.mem_image]
  constructor
  · rintro ⟨μ, hμ_cone, hμ_eq⟩ j
    have hμ_coords : ∀ i : nonposActiveIndex m u, 0 ≤ μ i ∧ (u i.1 < 0 → μ i = 0) := by
      have h := (VariationalAnalysis.mem_innerLimitingNormalCone_nonposOrthant_iff
        (w := restrictNonposMap id u u) (μ := μ) (fun i ↦ i.2)).mp
        (by simpa [nonposOrthant] using hμ_cone)
      simpa [restrictNonposMap_apply] using h
    have hlam_j : (if hj : u j ≤ 0 then μ ⟨j, hj⟩ else 0) = lam j := by
      rw [← adjoint_restrictNonposProjCLM_apply u μ j]
      exact congrArg (fun w : EuclideanSpace ℝ (Fin m) ↦ w j) hμ_eq
    refine ⟨fun hj0 ↦ ?_, fun hjne ↦ ?_⟩
    · split_ifs at hlam_j with hj_le
      · rw [← hlam_j]
        exact (hμ_coords ⟨j, hj_le⟩).1
      · exact absurd hj0.le hj_le
    · split_ifs at hlam_j with hj_le
      · have hj_lt : u j < 0 := lt_of_le_of_ne hj_le hjne
        rw [← hlam_j]
        exact (hμ_coords ⟨j, hj_le⟩).2 hj_lt
      · exact hlam_j.symm
  · intro hlam
    let μ : EuclideanSpace ℝ (nonposActiveIndex m u) :=
      WithLp.toLp 2 fun i : nonposActiveIndex m u ↦ lam i.1
    refine ⟨μ, ?_, ?_⟩
    · have hμ_coords : ∀ i : nonposActiveIndex m u, 0 ≤ μ i ∧ (u i.1 < 0 → μ i = 0) := by
        intro i
        refine ⟨?_, fun hi_lt ↦ (hlam i.1).2 hi_lt.ne⟩
        by_cases hi0 : u i.1 = 0
        · exact (hlam i.1).1 hi0
        · rw [(hlam i.1).2 hi0]
      have h := (VariationalAnalysis.mem_innerLimitingNormalCone_nonposOrthant_iff
        (w := restrictNonposMap id u u) (μ := μ) (fun i ↦ i.2)).mpr
        (by simpa [restrictNonposMap_apply] using hμ_coords)
      simpa [nonposOrthant] using h
    · ext j
      change (restrictNonposProjCLM u).adjoint μ j = lam j
      rw [adjoint_restrictNonposProjCLM_apply]
      split_ifs with hj
      · rfl
      · have hj_ne : u j ≠ 0 := (not_le.mp hj).ne'
        exact ((hlam j).2 hj_ne).symm

/-- Set equality form of `mem_innerLimitingSubdiff_vecL01HingeLoss_iff`. -/
theorem innerLimitingSubdiff_vecL01HingeLoss_eq
    {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) :
    VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (vecL01HingeLoss z : EReal)) u =
      {lam : EuclideanSpace ℝ (Fin m) |
        ∀ i : Fin m, (u i = 0 → 0 ≤ lam i) ∧ (u i ≠ 0 → lam i = 0)} := by
  ext lam
  exact mem_innerLimitingSubdiff_vecL01HingeLoss_iff u lam

/-- Linear isometry equivalence between `ℝ` and `EuclideanSpace ℝ (Fin 1)`. -/
private def scalarToEuclOne : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun t := WithLp.toLp 2 fun _ : Fin 1 ↦ t
  invFun u := u 0
  left_inv _ := rfl
  right_inv u := by
    ext i
    fin_cases i
    rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' t := by
    change ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ t)‖ = ‖t‖
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simpa using Real.sqrt_sq_eq_abs t

/-- **Limiting subdifferential of the scalar $\ell_0$-norm hinge loss**: for `t lam : ℝ`,
`lam ∈ ∂ ℓ_{0/1}(t)` if and only if `lam = 0` when `t ≠ 0`, and `0 ≤ lam` when `t = 0`. -/
theorem mem_innerLimitingSubdiff_l01HingeLoss_iff (t lam : ℝ) :
    lam ∈ VariationalAnalysis.innerLimitingSubdiff
        (fun x : ℝ ↦ (l01HingeLoss x : EReal)) t ↔
      (t ≠ 0 → lam = 0) ∧ (t = 0 → 0 ≤ lam) := by
  have hcomp : (fun x : ℝ ↦ (l01HingeLoss x : EReal)) =
      (fun u : EuclideanSpace ℝ (Fin 1) ↦ (vecL01HingeLoss u : EReal)) ∘ scalarToEuclOne := by
    ext x
    rw [Function.comp_apply, vecL01HingeLoss_def, Fin.sum_univ_one]
    rfl
  rw [hcomp, VariationalAnalysis.mem_innerLimitingSubdiff_comp_linearIsometryEquiv scalarToEuclOne,
    mem_innerLimitingSubdiff_vecL01HingeLoss_iff]
  simp only [Fin.forall_fin_one, scalarToEuclOne, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk]
  tauto

/-- Set equality form of `mem_innerLimitingSubdiff_l01HingeLoss_iff`. -/
theorem innerLimitingSubdiff_l01HingeLoss_eq (t : ℝ) :
    VariationalAnalysis.innerLimitingSubdiff (fun x : ℝ ↦ (l01HingeLoss x : EReal)) t =
      {lam : ℝ | (t ≠ 0 → lam = 0) ∧ (t = 0 → 0 ≤ lam)} := by
  ext lam
  exact mem_innerLimitingSubdiff_l01HingeLoss_iff t lam

end HingeSubdifferential

/-! ### Limiting subdifferential of the composite kernel SVM hinge-loss objective -/

section KsvmCompositeSubdifferential

/-- Margin vector map $g(\boldsymbol{c}, b) = \mathbf{1} - \mathrm{diag}(\boldsymbol{y})
\boldsymbol{K}\boldsymbol{c} - b\boldsymbol{y}$ on the Hilbert product
`WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)`. -/
@[expose] def ksvmMarginMap {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i ↦ 1 - y i * (K *ᵥ p.fst.ofLp) i - p.snd * y i

/-- Definitional unfolding of `ksvmMarginMap`. -/
theorem ksvmMarginMap_def {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)) :
    ksvmMarginMap K y p =
      WithLp.toLp 2 fun i ↦ 1 - y i * (K *ᵥ p.fst.ofLp) i - p.snd * y i :=
  rfl

/-- Coordinate evaluation formula for `ksvmMarginMap`. -/
@[simp, grind =]
theorem ksvmMarginMap_apply {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)) (i : Fin m) :
    ksvmMarginMap K y p i = 1 - y i * (K *ᵥ p.fst.ofLp) i - p.snd * y i :=
  rfl

/-- Composite kernel SVM $\ell_0$-norm hinge loss objective
$\varphi(\boldsymbol{c}, b) = L_{0/1}(\mathbf{1} - \mathrm{diag}(\boldsymbol{y})
\boldsymbol{K}\boldsymbol{c} - b\boldsymbol{y})$. -/
@[expose] def ksvmCompositeHingeObj {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)) : ℝ :=
  vecL01HingeLoss (ksvmMarginMap K y p)

/-- Definitional unfolding of `ksvmCompositeHingeObj`. -/
theorem ksvmCompositeHingeObj_def {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)) :
    ksvmCompositeHingeObj K y p = vecL01HingeLoss (ksvmMarginMap K y p) :=
  rfl

/-- Evaluation formula for `ksvmCompositeHingeObj`. -/
@[simp, grind =]
theorem ksvmCompositeHingeObj_apply {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)) :
    ksvmCompositeHingeObj K y p = vecL01HingeLoss (ksvmMarginMap K y p) :=
  rfl

/-- Linear isometry equivalence between `WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)` and
`EuclideanSpace ℝ (Fin (m + 1))`. -/
private def prodLpToEuclSucc (m : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) where
  toFun p := WithLp.toLp 2 (Fin.snoc p.fst.ofLp p.snd)
  invFun z := WithLp.toLp 2 (WithLp.toLp 2 (Fin.init z.ofLp), z (Fin.last m))
  left_inv p := by
    refine (WithLp.ofLp_injective 2) (Prod.ext ?_ ?_)
    · ext i
      simp [Fin.init_snoc]
    · simp [Fin.snoc_last]
  right_inv z := by
    ext i
    simp [Fin.snoc_init_self]
  map_add' p q := by
    ext i
    induction i using Fin.lastCases <;> simp
  map_smul' r p := by
    ext i
    induction i using Fin.lastCases <;> simp
  norm_map' p := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_castSucc]
    simp [PiLp.norm_sq_eq_of_L2, Fin.snoc_castSucc, Fin.snoc_last]

/-- Linear part of the margin map on `EuclideanSpace ℝ (Fin (m + 1))`. -/
private def ksvmMarginLinearCLM {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) :
    EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  ({ toFun := fun dz ↦
       WithLp.toLp 2 fun i : Fin m ↦ -y i * (K *ᵥ Fin.init dz.ofLp) i - dz (Fin.last m) * y i
     map_add' := fun dz₁ dz₂ ↦ by
       ext i
       have hinit : Fin.init (dz₁ + dz₂).ofLp = Fin.init dz₁.ofLp + Fin.init dz₂.ofLp := rfl
       simp only [hinit, Matrix.mulVec_add, Pi.add_apply, PiLp.add_apply]
       ring
     map_smul' := fun r dz ↦ by
       ext i
       have hinit : Fin.init (r • dz).ofLp = r • Fin.init dz.ofLp := rfl
       simp only [hinit, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
         PiLp.smul_apply, RingHom.id_apply]
       ring } :
    EuclideanSpace ℝ (Fin (m + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)).toContinuousLinearMap

private theorem ksvmMarginLinearCLM_apply {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ)
    (dz : EuclideanSpace ℝ (Fin (m + 1))) (i : Fin m) :
    ksvmMarginLinearCLM K y dz i = -y i * (K *ᵥ Fin.init dz.ofLp) i - dz (Fin.last m) * y i :=
  rfl

/-- Continuous affine margin map on `EuclideanSpace ℝ (Fin (m + 1))` transporting
`ksvmMarginMap K y` across `prodLpToEuclSucc m`. -/
private def ksvmMarginAffineMap {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) :
    EuclideanSpace ℝ (Fin (m + 1)) →ᴬ[ℝ] EuclideanSpace ℝ (Fin m) :=
  (ksvmMarginLinearCLM K y).toContinuousAffineMap +
    ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin (m + 1)))
      (WithLp.toLp 2 fun _ : Fin m ↦ (1 : ℝ))

private theorem ksvmMarginAffineMap_comp_prodLpToEuclSucc {m : ℕ}
    (K : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)) :
    ksvmMarginAffineMap K y (prodLpToEuclSucc m p) = ksvmMarginMap K y p := by
  ext i
  change ksvmMarginLinearCLM K y (prodLpToEuclSucc m p) i + 1 =
    1 - y i * (K *ᵥ p.fst.ofLp) i - p.snd * y i
  rw [ksvmMarginLinearCLM_apply]
  have hinit : Fin.init (prodLpToEuclSucc m p).ofLp = p.fst.ofLp := by
    ext j
    simp [prodLpToEuclSucc, Fin.init_snoc]
  have hlast : prodLpToEuclSucc m p (Fin.last m) = p.snd := by
    simp [prodLpToEuclSucc, Fin.snoc_last]
  rw [hinit, hlast]
  ring

private theorem symm_adjoint_ksvmMarginLinearCLM {m : ℕ}
    {K : Matrix (Fin m) (Fin m) ℝ} (hK : K.IsSymm) (y : Fin m → ℝ)
    (η : EuclideanSpace ℝ (Fin m)) :
    (prodLpToEuclSucc m).symm ((ksvmMarginLinearCLM K y).adjoint η) =
      WithLp.toLp 2
        (WithLp.toLp 2 (K *ᵥ fun i ↦ y i * (-η i)), ⟪WithLp.toLp 2 y, -η⟫_ℝ) := by
  refine ext_inner_right ℝ fun dp ↦ ?_
  rw [← (prodLpToEuclSucc m).inner_map_map ((prodLpToEuclSucc m).symm _),
    (prodLpToEuclSucc m).apply_symm_apply, ContinuousLinearMap.adjoint_inner_left]
  have hL : ksvmMarginLinearCLM K y (prodLpToEuclSucc m dp) =
      WithLp.toLp 2 fun i : Fin m ↦ -y i * (K *ᵥ dp.fst.ofLp) i - dp.snd * y i := by
    ext i
    simp only [ksvmMarginLinearCLM_apply]
    have hinit : Fin.init (prodLpToEuclSucc m dp).ofLp = dp.fst.ofLp := by
      ext j
      simp [prodLpToEuclSucc, Fin.init_snoc]
    have hlast : prodLpToEuclSucc m dp (Fin.last m) = dp.snd := by
      simp [prodLpToEuclSucc, Fin.snoc_last]
    rw [hinit, hlast]
  rw [hL, WithLp.prod_inner_apply]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.neg_apply, mul_neg, neg_mul]
  have hquad : (∑ i : Fin m, -(y i * (K *ᵥ dp.fst.ofLp) i * η i)) =
      ∑ i : Fin m, dp.fst i * (K *ᵥ fun j ↦ -(y j * η j)) i := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul, Finset.sum_neg_distrib]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hK.apply j i]
    ring
  have hlin : (∑ x : Fin m, dp.snd * y x * η x) = dp.snd * ∑ x : Fin m, y x * η x := by
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum]
  simp_rw [sub_mul, Finset.sum_sub_distrib, neg_mul]
  simp only [Finset.sum_neg_distrib]
  rw [← Finset.sum_neg_distrib, hquad, hlin]
  simp_rw [mul_comm (η _) (y _)]
  rw [mul_neg, ← sub_eq_add_neg]
  rfl

/-- **Limiting subdifferential of the composite kernel SVM $\ell_0$-norm hinge loss objective**:
for a symmetric kernel matrix `K`, label vector `y`, and `(c, b)`, `v` belongs to the primal
limiting subdifferential of `ksvmCompositeHingeObj K y` at `(c, b)` if and only if
`v = (K *ᵥ (y * lam), ⟪y, lam⟫)` for some `lam : EuclideanSpace ℝ (Fin m)` satisfying
`lam i ≤ 0` when the `i`-th margin is `0`, and `lam i = 0` when the `i`-th margin is nonzero. -/
theorem mem_innerLimitingSubdiff_ksvmCompositeHingeObj_iff
    {m : ℕ} {K : Matrix (Fin m) (Fin m) ℝ} (hK : K.IsSymm) (y : Fin m → ℝ)
    (c : EuclideanSpace ℝ (Fin m)) (b : ℝ)
    (v : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)) :
    v ∈ VariationalAnalysis.innerLimitingSubdiff
        (fun p ↦ (ksvmCompositeHingeObj K y p : EReal)) (WithLp.toLp 2 (c, b)) ↔
      ∃ lam : EuclideanSpace ℝ (Fin m),
        v.fst = WithLp.toLp 2 (K *ᵥ fun i ↦ y i * lam i) ∧
          v.snd = ⟪WithLp.toLp 2 y, lam⟫_ℝ ∧
          ∀ i : Fin m,
            (ksvmMarginMap K y (WithLp.toLp 2 (c, b)) i = 0 → lam i ≤ 0) ∧
              (ksvmMarginMap K y (WithLp.toLp 2 (c, b)) i ≠ 0 → lam i = 0) := by
  let pBar : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ) := WithLp.toLp 2 (c, b)
  let e := prodLpToEuclSucc m
  let g := ksvmMarginAffineMap K y
  let uBar : EuclideanSpace ℝ (Fin m) := g (e pBar)
  have hg_bar : uBar = ksvmMarginMap K y pBar := ksvmMarginAffineMap_comp_prodLpToEuclSucc K y pBar
  have hcomp : (fun p ↦ (ksvmCompositeHingeObj K y p : EReal)) =
      (fun z ↦ (l01CompositeObj 1 (g : EuclideanSpace ℝ (Fin (m + 1)) →
        EuclideanSpace ℝ (Fin m)) z : EReal)) ∘ e := by
    ext p
    rw [Function.comp_apply, ksvmCompositeHingeObj_apply, l01CompositeObj_apply, one_mul,
      ksvmMarginAffineMap_comp_prodLpToEuclSucc]
  have hfderiv : fderiv ℝ (restrictNonposMap (g : EuclideanSpace ℝ (Fin (m + 1)) →
      EuclideanSpace ℝ (Fin m)) (e pBar)) (e pBar) =
      (restrictNonposProjCLM uBar).comp (ksvmMarginLinearCLM K y) := by
    have hmap : restrictNonposMap (g : EuclideanSpace ℝ (Fin (m + 1)) →
        EuclideanSpace ℝ (Fin m)) (e pBar) =
        fun z ↦ (restrictNonposProjCLM uBar).comp (ksvmMarginLinearCLM K y) z +
          restrictNonposProjCLM uBar (WithLp.toLp 2 fun _ : Fin m ↦ (1 : ℝ)) := by
      ext z i
      rfl
    rw [hmap]
    exact (((restrictNonposProjCLM uBar).comp
      (ksvmMarginLinearCLM K y)).hasFDerivAt.add_const _).fderiv
  change v ∈ VariationalAnalysis.innerLimitingSubdiff
    (fun p ↦ (ksvmCompositeHingeObj K y p : EReal)) pBar ↔ _
  rw [hcomp, VariationalAnalysis.mem_innerLimitingSubdiff_comp_linearIsometryEquiv e,
    innerLimitingSubdiff_l01CompositeObj_affine zero_lt_one g (e pBar), hfderiv]
  simp only [Set.mem_image, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.coe_comp,
    Function.comp_apply]
  constructor
  · rintro ⟨μ, hμ_cone, hμ_eq⟩
    have hμ_coords : ∀ k : nonposActiveIndex m uBar,
        0 ≤ μ k ∧ (uBar k.1 < 0 → μ k = 0) := by
      have h := (VariationalAnalysis.mem_innerLimitingNormalCone_nonposOrthant_iff
        (w := restrictNonposMap (g : EuclideanSpace ℝ (Fin (m + 1)) →
          EuclideanSpace ℝ (Fin m)) (e pBar) (e pBar))
        (μ := μ) (fun k ↦ k.2)).mp (by simpa [nonposOrthant] using hμ_cone)
      simpa [restrictNonposMap_apply] using h
    let η : EuclideanSpace ℝ (Fin m) := (restrictNonposProjCLM uBar).adjoint μ
    let lam : EuclideanSpace ℝ (Fin m) := -η
    have hv_eq : v = e.symm ((ksvmMarginLinearCLM K y).adjoint η) :=
      (e.symm_apply_eq.mpr hμ_eq).symm
    rw [symm_adjoint_ksvmMarginLinearCLM hK y η] at hv_eq
    have hv_of : v.ofLp = (WithLp.toLp 2 (K *ᵥ fun i ↦ y i * lam i),
        ⟪WithLp.toLp 2 y, lam⟫_ℝ) := by
      simpa [lam] using congrArg WithLp.ofLp hv_eq
    refine ⟨lam, congrArg Prod.fst hv_of, congrArg Prod.snd hv_of, fun i ↦ ?_⟩
    have hlam_i : lam i = -if hi : uBar i ≤ 0 then μ ⟨i, hi⟩ else 0 := by
      change -(η i) = _
      dsimp [η]
      rw [adjoint_restrictNonposProjCLM_apply]
    rw [← hg_bar]
    refine ⟨fun hi0 ↦ ?_, fun hine ↦ ?_⟩
    · split_ifs at hlam_i with hi_le
      · rw [hlam_i, neg_nonpos]
        exact (hμ_coords ⟨i, hi_le⟩).1
      · exact absurd hi0.le hi_le
    · split_ifs at hlam_i with hi_le
      · have hi_lt : uBar i < 0 := lt_of_le_of_ne hi_le hine
        rw [hlam_i, (hμ_coords ⟨i, hi_le⟩).2 hi_lt, neg_zero]
      · rw [hlam_i, neg_zero]
  · rintro ⟨lam, hfst, hsnd, hlam⟩
    rw [← hg_bar] at hlam
    let μ : EuclideanSpace ℝ (nonposActiveIndex m uBar) :=
      WithLp.toLp 2 fun k ↦ -lam k.1
    refine ⟨μ, ?_, ?_⟩
    · have hμ_coords : ∀ k : nonposActiveIndex m uBar,
          0 ≤ μ k ∧ (uBar k.1 < 0 → μ k = 0) := by
        intro k
        refine ⟨?_, fun hk_lt ↦ ?_⟩
        · by_cases hk0 : uBar k.1 = 0
          · simp [μ, (hlam k.1).1 hk0]
          · simp [μ, (hlam k.1).2 hk0]
        · simp [μ, (hlam k.1).2 hk_lt.ne]
      have h := (VariationalAnalysis.mem_innerLimitingNormalCone_nonposOrthant_iff
        (w := restrictNonposMap (g : EuclideanSpace ℝ (Fin (m + 1)) →
          EuclideanSpace ℝ (Fin m)) (e pBar) (e pBar))
        (μ := μ) (fun k ↦ k.2)).mpr (by simpa [restrictNonposMap_apply] using hμ_coords)
      simpa [nonposOrthant] using h
    · let η : EuclideanSpace ℝ (Fin m) := (restrictNonposProjCLM uBar).adjoint μ
      have hneg_η : -η = lam := by
        ext i
        change -(η i) = lam i
        dsimp [η]
        rw [adjoint_restrictNonposProjCLM_apply]
        split_ifs with hi
        · simp [μ]
        · have hine : uBar i ≠ 0 := (not_le.mp hi).ne'
          rw [neg_zero, (hlam i).2 hine]
      have hfst' : WithLp.toLp 2 (K *ᵥ fun i ↦ y i * (-η i)) = v.fst := by
        have hlam_eq : (fun i ↦ y i * (-η i)) = (fun i ↦ y i * lam i) := by
          ext i
          rw [← hneg_η]
          rfl
        rw [hlam_eq]
        exact hfst.symm
      have hsnd' : ⟪WithLp.toLp 2 y, -η⟫_ℝ = v.snd := by
        rw [hneg_η]
        exact hsnd.symm
      have hsymm : e.symm ((ksvmMarginLinearCLM K y).adjoint η) = v := by
        rw [symm_adjoint_ksvmMarginLinearCLM hK y η]
        exact (WithLp.ofLp_injective 2) (Prod.ext hfst' hsnd')
      exact e.symm_apply_eq.mp hsymm

/-- Explicit 3-way partition characterization of `innerLimitingSubdiff` for
`ksvmCompositeHingeObj K y` over the active margin sets `I = {i | 0 < g_i(c, b)}`,
`\overline{I}_0 = {i | g_i(c, b) = 0}`, and `\overline{I}_< = {i | g_i(c, b) < 0}`. -/
theorem mem_innerLimitingSubdiff_ksvmCompositeHingeObj_iff_partition
    {m : ℕ} {K : Matrix (Fin m) (Fin m) ℝ} (hK : K.IsSymm) (y : Fin m → ℝ)
    (c : EuclideanSpace ℝ (Fin m)) (b : ℝ)
    (v : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)) :
    v ∈ VariationalAnalysis.innerLimitingSubdiff
        (fun p ↦ (ksvmCompositeHingeObj K y p : EReal)) (WithLp.toLp 2 (c, b)) ↔
      ∃ lam : EuclideanSpace ℝ (Fin m),
        v.fst = WithLp.toLp 2 (K *ᵥ fun i ↦ y i * lam i) ∧
          v.snd = ⟪WithLp.toLp 2 y, lam⟫_ℝ ∧
          (∀ i : Fin m, ksvmMarginMap K y (WithLp.toLp 2 (c, b)) i = 0 → lam i ≤ 0) ∧
          (∀ i : Fin m, 0 < ksvmMarginMap K y (WithLp.toLp 2 (c, b)) i → lam i = 0) ∧
          (∀ i : Fin m, ksvmMarginMap K y (WithLp.toLp 2 (c, b)) i < 0 → lam i = 0) := by
  rw [mem_innerLimitingSubdiff_ksvmCompositeHingeObj_iff hK y c b v]
  refine exists_congr fun lam ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · intro h
    refine ⟨fun i hi ↦ (h i).1 hi, fun i hi ↦ (h i).2 hi.ne', fun i hi ↦ (h i).2 hi.ne⟩
  · rintro ⟨h0, hpos, hneg⟩ i
    refine ⟨h0 i, fun hne ↦ ?_⟩
    rcases lt_trichotomy (ksvmMarginMap K y (WithLp.toLp 2 (c, b)) i) 0 with hlt | heq | hgt
    · exact hneg i hlt
    · exact absurd heq hne
    · exact hpos i hgt

/-- **Limiting subdifferential of the scaled composite kernel SVM $\ell_0$-norm hinge loss
objective**: for `0 < C`, a symmetric kernel matrix `K`, label vector `y`, and `(c, b)`,
`v` belongs to `∂ (C * ksvmCompositeHingeObj K y)` at `(c, b)` if and only if
`v = (K *ᵥ (y * lam), ⟪y, lam⟫)` for some `lam : EuclideanSpace ℝ (Fin m)` satisfying
`lam i ≤ 0` when the `i`-th margin is `0`, and `lam i = 0` when the `i`-th margin is
nonzero. -/
theorem mem_innerLimitingSubdiff_smul_ksvmCompositeHingeObj_iff
    {m : ℕ} {K : Matrix (Fin m) (Fin m) ℝ} (hK : K.IsSymm) (y : Fin m → ℝ)
    {C : ℝ} (hC : 0 < C) (c : EuclideanSpace ℝ (Fin m)) (b : ℝ)
    (v : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)) :
    v ∈ VariationalAnalysis.innerLimitingSubdiff
        (fun p ↦ (C * ksvmCompositeHingeObj K y p : EReal)) (WithLp.toLp 2 (c, b)) ↔
      ∃ lam : EuclideanSpace ℝ (Fin m),
        v.fst = WithLp.toLp 2 (K *ᵥ fun i ↦ y i * lam i) ∧
          v.snd = ⟪WithLp.toLp 2 y, lam⟫_ℝ ∧
          ∀ i : Fin m,
            (ksvmMarginMap K y (WithLp.toLp 2 (c, b)) i = 0 → lam i ≤ 0) ∧
              (ksvmMarginMap K y (WithLp.toLp 2 (c, b)) i ≠ 0 → lam i = 0) := by
  have heq_fun : (fun p ↦ (C * ksvmCompositeHingeObj K y p : EReal)) =
      fun p ↦ (C : EReal) * (ksvmCompositeHingeObj K y p : EReal) := by
    ext p
    simp
  rw [heq_fun, VariationalAnalysis.innerLimitingSubdiff_smul_of_pos hC, Set.mem_smul_set]
  constructor
  · rintro ⟨v₀, hv₀, hv₀_eq⟩
    have hv₀_val : v₀ = C⁻¹ • v := by
      have h1 : C⁻¹ • (C • v₀) = C⁻¹ • v := congrArg (fun z ↦ C⁻¹ • z) hv₀_eq
      rwa [smul_smul, inv_mul_cancel₀ hC.ne', one_smul] at h1
    rw [hv₀_val] at hv₀
    obtain ⟨lam₀, hfst, hsnd, hlam₀⟩ :=
      (mem_innerLimitingSubdiff_ksvmCompositeHingeObj_iff hK y c b (C⁻¹ • v)).mp hv₀
    refine ⟨C • lam₀, ?_, ?_, fun i ↦ ?_⟩
    · have hfst' : v.fst = C • (C⁻¹ • v).fst := by
        change v.fst = C • (C⁻¹ • v.fst)
        rw [smul_smul, mul_inv_cancel₀ hC.ne', one_smul]
      rw [hfst', hfst]
      ext i
      simp only [PiLp.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    · have hsnd' : v.snd = C * (C⁻¹ • v).snd := by
        change v.snd = C * (C⁻¹ * v.snd)
        rw [← mul_assoc, mul_inv_cancel₀ hC.ne', one_mul]
      rw [hsnd', hsnd, inner_smul_right]
    · simp only [PiLp.smul_apply, smul_eq_mul]
      exact ⟨fun hi0 ↦ mul_nonpos_of_nonneg_of_nonpos hC.le ((hlam₀ i).1 hi0),
        fun hine ↦ by rw [(hlam₀ i).2 hine, mul_zero]⟩
  · rintro ⟨lam, hfst, hsnd, hlam⟩
    refine ⟨C⁻¹ • v, ?_, ?_⟩
    · rw [mem_innerLimitingSubdiff_ksvmCompositeHingeObj_iff hK y c b]
      refine ⟨C⁻¹ • lam, ?_, ?_, fun i ↦ ?_⟩
      · change C⁻¹ • v.fst = _
        rw [hfst]
        ext i
        simp only [PiLp.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      · change C⁻¹ * v.snd = _
        rw [hsnd, inner_smul_right]
      · simp only [PiLp.smul_apply, smul_eq_mul]
        exact ⟨fun hi0 ↦ mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hC.le) ((hlam i).1 hi0),
          fun hine ↦ by rw [(hlam i).2 hine, mul_zero]⟩
    · rw [smul_smul, mul_inv_cancel₀ hC.ne', one_smul]

/-- Explicit 3-way partition characterization of `innerLimitingSubdiff` for
`C * ksvmCompositeHingeObj K y` (`0 < C`) over the active margin sets
`I = {i | 0 < g_i(c, b)}`, `\overline{I}_0 = {i | g_i(c, b) = 0}`, and
`\overline{I}_< = {i | g_i(c, b) < 0}`. -/
theorem mem_innerLimitingSubdiff_smul_ksvmCompositeHingeObj_iff_partition
    {m : ℕ} {K : Matrix (Fin m) (Fin m) ℝ} (hK : K.IsSymm) (y : Fin m → ℝ)
    {C : ℝ} (hC : 0 < C) (c : EuclideanSpace ℝ (Fin m)) (b : ℝ)
    (v : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)) :
    v ∈ VariationalAnalysis.innerLimitingSubdiff
        (fun p ↦ (C * ksvmCompositeHingeObj K y p : EReal)) (WithLp.toLp 2 (c, b)) ↔
      ∃ lam : EuclideanSpace ℝ (Fin m),
        v.fst = WithLp.toLp 2 (K *ᵥ fun i ↦ y i * lam i) ∧
          v.snd = ⟪WithLp.toLp 2 y, lam⟫_ℝ ∧
          (∀ i : Fin m, ksvmMarginMap K y (WithLp.toLp 2 (c, b)) i = 0 → lam i ≤ 0) ∧
          (∀ i : Fin m, 0 < ksvmMarginMap K y (WithLp.toLp 2 (c, b)) i → lam i = 0) ∧
          (∀ i : Fin m, ksvmMarginMap K y (WithLp.toLp 2 (c, b)) i < 0 → lam i = 0) := by
  rw [mem_innerLimitingSubdiff_smul_ksvmCompositeHingeObj_iff hK y hC c b v]
  refine exists_congr fun lam ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · intro h
    refine ⟨fun i hi ↦ (h i).1 hi, fun i hi ↦ (h i).2 hi.ne', fun i hi ↦ (h i).2 hi.ne⟩
  · rintro ⟨h0, hpos, hneg⟩ i
    refine ⟨h0 i, fun hne ↦ ?_⟩
    rcases lt_trichotomy (ksvmMarginMap K y (WithLp.toLp 2 (c, b)) i) 0 with hlt | heq | hgt
    · exact hneg i hlt
    · exact absurd heq hne
    · exact hpos i hgt

end KsvmCompositeSubdifferential

/-! ### Benchmark witnesses and $C^1$-regularity counterexample -/

section Witnesses

/-- Counterexample showing that bare Fréchet differentiability of `g` at `zBar` is insufficient
for the limiting normal-cone adjoint identity when `g` is not $C^1$ at `zBar`. -/
theorem not_subdiff_l01CompositeObj_eq_of_not_contDiffAt :
    ∃ (g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
      Differentiable ℝ g ∧
      ¬ ContDiffAt ℝ 1 g 0 ∧
      VariationalAnalysis.IsMetricallySubregularAt
        (fun z ↦ (fun d ↦ restrictNonposMap g 0 z - d) ''
          nonposOrthant (nonposActiveIndex 1 (g 0)))
        0 0 ∧
      VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (l01CompositeObj 1 g z : EReal)) 0 ≠
        (fderiv ℝ (restrictNonposMap g 0) 0).adjoint ''
          VariationalAnalysis.innerLimitingNormalCone
            (nonposOrthant (nonposActiveIndex 1 (g 0)))
            (restrictNonposMap g 0 0) := by
  obtain ⟨F, hF_diff, hF_not_c1, hF_sub, hF_not_inc⟩ :=
    VariationalAnalysis.not_innerLimitingNormalCone_preimage_subset_of_not_contDiffAt
  have hF0 : ∀ i : Fin 1, F 0 i ≤ 0 := by
    rcases hF_sub with ⟨_, ⟨d, hd, hd_eq⟩, _⟩
    have hFd : F 0 = d := sub_eq_zero.mp hd_eq
    simpa [hFd] using hd
  let eSpace : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (nonposActiveIndex 1 (F 0)) :=
    { toFun := fun w ↦ WithLp.toLp 2 fun i ↦ w i.1
      invFun := fun u ↦ WithLp.toLp 2 fun i ↦ u ⟨i, hF0 i⟩
      left_inv := fun w ↦ by ext i; rfl
      right_inv := fun u ↦ by ext i; rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      norm_map' := fun w ↦ by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
        refine Fintype.sum_bijective (fun i : nonposActiveIndex 1 (F 0) ↦ i.1)
          ⟨fun _ _ h ↦ nonposActiveIndex.ext h, fun i ↦ ⟨⟨i, hF0 i⟩, rfl⟩⟩ _ _ fun i ↦ rfl }
  have hcomp_F : restrictNonposMap F 0 = eSpace ∘ F := rfl
  have hsub' : VariationalAnalysis.IsMetricallySubregularAt
      (fun z ↦ (fun d ↦ restrictNonposMap F 0 z - d) ''
        nonposOrthant (nonposActiveIndex 1 (F 0))) 0 0 := by
    rw [VariationalAnalysis.isMetricallySubregularAt_iff_exists_pos_closedBall] at hF_sub ⊢
    obtain ⟨_, κ, hκ, δ, hδ, hreg⟩ := hF_sub
    refine ⟨⟨restrictNonposMap F 0 0, restrictNonposMap_self_mem_nonposOrthant F 0,
      sub_self _⟩, κ, hκ, δ, hδ, fun z hz _ ↦ ?_⟩
    let D₁ : Set (EuclideanSpace ℝ (Fin 1)) := {w | ∀ i, w i ≤ 0}
    let D₂ : Set (EuclideanSpace ℝ (nonposActiveIndex 1 (F 0))) :=
      nonposOrthant (nonposActiveIndex 1 (F 0))
    have hne : ((fun d ↦ F z - d) '' D₁).Nonempty := ⟨F z - 0, ⟨0, fun _ ↦ le_rfl, rfl⟩⟩
    have h1 := hreg z hz hne
    have hinv_eq :
        SetValuedMap.inv (fun x ↦ (fun d ↦ restrictNonposMap F 0 x - d) '' D₂) 0 =
        SetValuedMap.inv (fun x ↦ (fun d ↦ F x - d) '' D₁) 0 := by
      ext w
      change (0 : EuclideanSpace ℝ (nonposActiveIndex 1 (F 0))) ∈
          (fun d ↦ restrictNonposMap F 0 w - d) '' D₂ ↔
        (0 : EuclideanSpace ℝ (Fin 1)) ∈ (fun d ↦ F w - d) '' D₁
      simp only [Set.mem_image, sub_eq_zero, eq_comm, exists_eq_right, D₂, D₁,
        mem_nonposOrthant_iff, restrictNonposMap_apply, Set.mem_ofPred_eq]
      exact ⟨fun h i ↦ h ⟨i, hF0 i⟩, fun h i ↦ h i.1⟩
    have hinf_eq :
        Metric.infDist 0 ((fun d ↦ restrictNonposMap F 0 z - d) '' D₂) =
        Metric.infDist 0 ((fun d ↦ F z - d) '' D₁) := by
      have hne₂ : ((fun d ↦ restrictNonposMap F 0 z - d) '' D₂).Nonempty :=
        ⟨restrictNonposMap F 0 z - 0, ⟨0, zero_mem_nonposOrthant _, rfl⟩⟩
      refine le_antisymm ?_ ?_
      · rw [Metric.le_infDist hne]
        rintro _ ⟨d, hd, rfl⟩
        have hmem : restrictNonposMap F 0 z - eSpace d ∈
            (fun d' ↦ restrictNonposMap F 0 z - d') '' D₂ :=
          ⟨eSpace d, fun i ↦ hd i.1, rfl⟩
        have hdist : dist (0 : EuclideanSpace ℝ (nonposActiveIndex 1 (F 0)))
            (restrictNonposMap F 0 z - eSpace d) =
            dist (0 : EuclideanSpace ℝ (Fin 1)) (F z - d) := by
          have hmap : eSpace (F z - d) = restrictNonposMap F 0 z - eSpace d :=
            map_sub eSpace (F z) d
          rw [dist_zero_left, dist_zero_left, ← hmap, eSpace.norm_map]
        exact (Metric.infDist_le_dist_of_mem hmem).trans_eq hdist
      · rw [Metric.le_infDist hne₂]
        rintro _ ⟨u, hu, rfl⟩
        have hmem : F z - eSpace.symm u ∈ (fun d' ↦ F z - d') '' D₁ :=
          ⟨eSpace.symm u, fun i ↦ hu ⟨i, hF0 i⟩, rfl⟩
        have hdist : dist (0 : EuclideanSpace ℝ (Fin 1)) (F z - eSpace.symm u) =
            dist (0 : EuclideanSpace ℝ (nonposActiveIndex 1 (F 0)))
              (restrictNonposMap F 0 z - u) := by
          have hmap : eSpace (F z - eSpace.symm u) = restrictNonposMap F 0 z - u := by
            rw [map_sub, eSpace.apply_symm_apply]
            rfl
          rw [dist_zero_left, dist_zero_left, ← eSpace.norm_map, hmap]
        exact (Metric.infDist_le_dist_of_mem hmem).trans_eq hdist
    rw [hinv_eq, hinf_eq]
    exact h1
  refine ⟨F, hF_diff, hF_not_c1, hsub', fun heq ↦ hF_not_inc ?_⟩
  have hlim_eq := innerLimitingSubdiff_l01CompositeObj_eq_normalCone zero_lt_one
    hF_diff.continuous.continuousAt (zBar := 0)
  have hcon_eq : nonposConstraintSet F 0 =
      F ⁻¹' {w : EuclideanSpace ℝ (Fin 1) | ∀ i, w i ≤ 0} := by
    ext w
    simp [nonposConstraintSet, hF0]
  rw [hcon_eq] at hlim_eq
  rw [← hlim_eq, heq]
  rintro _ ⟨u, hu, rfl⟩
  have hfderiv : fderiv ℝ (restrictNonposMap F 0) 0 =
      (eSpace : EuclideanSpace ℝ (Fin 1) →L[ℝ]
        EuclideanSpace ℝ (nonposActiveIndex 1 (F 0))).comp (fderiv ℝ F 0) := by
    rw [hcomp_F]
    exact (eSpace.toContinuousLinearMap.hasFDerivAt.comp 0 (hF_diff 0).hasFDerivAt).fderiv
  rw [hfderiv, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.coe_comp,
    Function.comp_apply]
  have hadj_symm : (eSpace : EuclideanSpace ℝ (Fin 1) →L[ℝ]
      EuclideanSpace ℝ (nonposActiveIndex 1 (F 0))).adjoint u = eSpace.symm u := by
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left,
      ← eSpace.inner_map_map (eSpace.symm u) v, eSpace.apply_symm_apply]
    rfl
  rw [hadj_symm]
  refine ⟨eSpace.symm u, ?_, rfl⟩
  have hu_coords : ∀ i : nonposActiveIndex 1 (F 0),
      0 ≤ u i ∧ (restrictNonposMap F 0 0 i < 0 → u i = 0) :=
    (VariationalAnalysis.mem_innerLimitingNormalCone_nonposOrthant_iff
      (restrictNonposMap_self_mem_nonposOrthant F 0)).mp (by simpa [nonposOrthant] using hu)
  have hsymm_coords : ∀ i : Fin 1, 0 ≤ (eSpace.symm u) i ∧ (F 0 i < 0 → (eSpace.symm u) i = 0) :=
    fun i ↦ hu_coords ⟨i, hF0 i⟩
  exact (VariationalAnalysis.mem_innerLimitingNormalCone_nonposOrthant_iff hF0).mpr hsymm_coords

/-- Non-vacuity benchmark on `EuclideanSpace ℝ (Fin 2)` for the composite kernel SVM hinge-loss
subdifferential: for the identity kernel matrix, `y = ![1, -1]`, and `(c, b) = (0, 1)`, the first
margin vanishes while the second margin equals `2 > 0`, yielding an explicit nonzero limiting
subgradient. -/
theorem ksvmCompositeHingeObj_subdiff_witness_finTwo :
    let K : Matrix (Fin 2) (Fin 2) ℝ := 1
    let y : Fin 2 → ℝ := ![1, -1]
    let v : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ) :=
      WithLp.toLp 2 (WithLp.toLp 2 ![-1, 0], -1)
    v ∈ VariationalAnalysis.innerLimitingSubdiff
      (fun p ↦ (ksvmCompositeHingeObj K y p : EReal)) (WithLp.toLp 2 (0, 1)) := by
  intro K y v
  have hK : K.IsSymm := Matrix.isSymm_one
  rw [mem_innerLimitingSubdiff_ksvmCompositeHingeObj_iff hK y 0 1 v]
  refine ⟨WithLp.toLp 2 ![-1, 0], ?_, ?_, fun i ↦ ?_⟩
  · ext i
    fin_cases i <;> simp [v, K, y]
  · simp [v, y, PiLp.inner_apply]
  · fin_cases i
    · simp [y]
    · norm_num [y]

end Witnesses

end Papers.arxiv_2306_13991
