module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ju Tan, Ming Xu, "Cyclic Finser metrics on
   homogeneous spaces", arXiv:2304.01034, https://arxiv.org/abs/2304.01034. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_01034.Basic
public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.Lie.Nilpotent

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Trace
import Papers.arxiv_2304_01034.FlatAveraging
import Papers.arxiv_2304_01034.FlatFlow

/-!
# Cyclic Homogeneous Finsler Spaces, Nilpotent Obstruction, and Flatness Rigidity

Formalization of Sections 1 and 3 of Ju Tan and Ming Xu, "Cyclic Finser metrics on homogeneous
spaces" (`arXiv:2304.01034`).

## Main definitions

* `Papers.arxiv_2304_01034.IsCyclicFinsler`: cyclic condition for a homogeneous Finsler metric
  with respect to a reductive decomposition $\mathfrak{g} = \mathfrak{h} \oplus \mathfrak{m}$.
* `Papers.arxiv_2304_01034.topDecomp`: trivial reductive decomposition
  $\mathfrak{g} = 0 \oplus \mathfrak{g}$.
* `Papers.arxiv_2304_01034.IsCyclicFinslerLieAlgebra`: cyclic condition for a left-invariant
  Finsler metric on a Lie algebra.

## Main results

* **Theorem 1.1**:
  `isSymmetricDecomposition_of_isCyclicFinsler_of_isNaturallyReductiveFinsler` proves that a
  cyclic and naturally reductive homogeneous Finsler space is symmetric
  (`LieAlgebra.IsSymmetricDecomposition`).
* **Lemma 3.2**:
  `Papers.arxiv_2304_01034.sprayVector_eq_zero_of_orth_derived`,
  `Papers.arxiv_2304_01034.connectionOp_eq_neg_ad_of_orth_derived`,
  `Papers.arxiv_2304_01034.ad_selfAdjoint_of_orth_derived`,
  `Papers.arxiv_2304_01034.riemannCurvature_eq_neg_ad_sq_of_orth_derived`,
  `Papers.arxiv_2304_01034.orth_derived_of_mem_center`, and
  `Papers.arxiv_2304_01034.riemannCurvature_eq_zero_of_mem_center` establish $\eta(y) = 0$,
  $N(y, \cdot) = -\mathrm{ad}(y)$, $g_y$-self-adjointness of $\mathrm{ad}(y)$,
  $R_y = -\mathrm{ad}(y)^2$, and $R_y = 0$ on $\mathfrak{c}(\mathfrak{g}) \setminus \{0\}$.
* **Theorem 1.2**:
  `Papers.arxiv_2304_01034.trace_riemannCurvature_pos_of_mem_center_of_mem_derived`,
  `Papers.arxiv_2304_01034.isLieAbelian_of_isNilpotent_of_isCyclicFinsler`, and
  `Papers.arxiv_2304_01034.not_isCyclicFinslerLieAlgebra_of_isNilpotent_of_not_isLieAbelian` show
  that non-Abelian nilpotent Lie algebras admit no cyclic left-invariant Minkowski norms.
* **Theorem 1.3**:
  `Papers.arxiv_2304_01034.isLieAbelian_derivedSeries_one_of_flat` (Claim I),
  `Papers.arxiv_2304_01034.center_sup_derivedSeries_one_eq_top` (Claim II),
  `Papers.arxiv_2304_01034.derivedSeries_one_le_center` (Claim III), and
  `Papers.arxiv_2304_01034.isLieAbelian_of_isCyclicFinsler_of_flat` (unconditional Theorem 1.3).
* **Non-degenerate witnesses**: `Papers.arxiv_2304_01034.symmetricDecomposition_so3_witness`,
  `Papers.arxiv_2304_01034.not_isCyclicFinslerLieAlgebra_heisenberg_witness`, and
  `Papers.arxiv_2304_01034.isLieAbelian_flat_milnor3_zero_witness` on `LieAlgebra.Milnor3`.

## Theorem 1.3

`Papers.arxiv_2304_01034.isLieAbelian_derivedSeries_one_of_flat` proves Claim I
unconditionally via constancy of the Berwald connection on $\mathfrak{g} \setminus \{0\}$
(`FlatRegularity`, `FlatBerwald`, `FlatFlow`) and indicatrix second-moment averaging
(`FlatAveraging`) combined with Milnor's flat-metric theorem. Combining Claim I with Claims II and
III yields the unconditional rigidity theorem
`Papers.arxiv_2304_01034.isLieAbelian_of_isCyclicFinsler_of_flat`.

## Source correspondence

* Section 1 and Section 3 (`arXiv:2304.01034`, lines 304–570): Definition 3.1, Theorem 1.1,
  Lemma 3.2, Theorem 1.2, and Theorem 1.3 (`\label{main-thm-2}`, Claims I, II, and III).
-/

namespace Papers.arxiv_2304_01034

public section

/-! ### 1. Cyclic Homogeneous Finsler Spaces and Theorem 1.1 -/

section CyclicAndNaturallyReductive

variable {𝔤 : Type*} [PaperLib.NormedLieRing 𝔤] [PaperLib.NormedLieAlgebra ℝ 𝔤]

/-- A homogeneous Finsler space with reductive decomposition $\mathfrak{g} = \mathfrak{h} \oplus
\mathfrak{m}$ is *cyclic* if
$$g_y([x, y]_{\mathfrak{m}}, z) + g_y([y, z]_{\mathfrak{m}}, x) +
  g_y([z, x]_{\mathfrak{m}}, y) = 0$$
for all $y \in \mathfrak{m} \setminus \{0\}$ and $x, z \in \mathfrak{m}$. -/
@[expose]
def IsCyclicFinsler {𝔥 : LieSubalgebra ℝ 𝔤} {𝔪 : Submodule ℝ 𝔤}
    (h : LieAlgebra.IsReductiveDecomposition 𝔥 𝔪) (F : 𝔤 → ℝ) : Prop :=
  ∀ y : 𝔤, y ∈ 𝔪 → y ≠ 0 → ∀ x ∈ 𝔪, ∀ z ∈ 𝔪,
    FinslerGeometry.fundamentalTensor F y (h.projRight ⁅x, y⁆ : 𝔤) z +
      FinslerGeometry.fundamentalTensor F y (h.projRight ⁅y, z⁆ : 𝔤) x +
      FinslerGeometry.fundamentalTensor F y (h.projRight ⁅z, x⁆ : 𝔤) y = 0

/-- Characterization of `IsCyclicFinsler`. -/
theorem isCyclicFinsler_iff {𝔥 : LieSubalgebra ℝ 𝔤} {𝔪 : Submodule ℝ 𝔤}
    (h : LieAlgebra.IsReductiveDecomposition 𝔥 𝔪) (F : 𝔤 → ℝ) :
    IsCyclicFinsler h F ↔
      ∀ y : 𝔤, y ∈ 𝔪 → y ≠ 0 → ∀ x ∈ 𝔪, ∀ z ∈ 𝔪,
        FinslerGeometry.fundamentalTensor F y (h.projRight ⁅x, y⁆ : 𝔤) z +
          FinslerGeometry.fundamentalTensor F y (h.projRight ⁅y, z⁆ : 𝔤) x +
          FinslerGeometry.fundamentalTensor F y (h.projRight ⁅z, x⁆ : 𝔤) y = 0 :=
  Iff.rfl

/-- Trivial reductive decomposition $\mathfrak{g} = 0 \oplus \mathfrak{g}$ for a Lie algebra. -/
abbrev topDecomp (𝔤 : Type*) [LieRing 𝔤] [LieAlgebra ℝ 𝔤] :
    LieAlgebra.IsReductiveDecomposition (⊥ : LieSubalgebra ℝ 𝔤) ⊤ :=
  LieAlgebra.isReductiveDecomposition_bot_top

private lemma topDecomp_projRight (w : 𝔤) : ((topDecomp 𝔤).projRight w : 𝔤) = w :=
  congrArg Subtype.val ((topDecomp 𝔤).projRight_coe_right ⟨w, Submodule.mem_top⟩)

/-- A left-invariant Finsler metric on a Lie algebra $\mathfrak{g}$ is *cyclic* if it is cyclic
with respect to the trivial reductive decomposition $\mathfrak{g} = 0 \oplus \mathfrak{g}$. -/
@[expose]
def IsCyclicFinslerLieAlgebra (F : 𝔤 → ℝ) : Prop :=
  IsCyclicFinsler (topDecomp 𝔤) F

/-- Pointwise characterization of `IsCyclicFinslerLieAlgebra`. -/
theorem isCyclicFinslerLieAlgebra_iff {F : 𝔤 → ℝ} :
    IsCyclicFinslerLieAlgebra F ↔
      ∀ y : 𝔤, y ≠ 0 → ∀ x z : 𝔤,
        FinslerGeometry.fundamentalTensor F y ⁅x, y⁆ z +
          FinslerGeometry.fundamentalTensor F y ⁅y, z⁆ x +
          FinslerGeometry.fundamentalTensor F y ⁅z, x⁆ y = 0 := by
  simp only [IsCyclicFinslerLieAlgebra, IsCyclicFinsler, Submodule.mem_top, forall_true_left,
    topDecomp_projRight]

/-- **Theorem 1.1**: If a homogeneous Finsler space is both cyclic and
naturally reductive with respect to a reductive decomposition $\mathfrak{g} = \mathfrak{h} \oplus
\mathfrak{m}$, then $[\mathfrak{m}, \mathfrak{m}] \subseteq \mathfrak{h}$, so $(\mathfrak{h},
\mathfrak{m})$ is a symmetric (Cartan) decomposition. -/
theorem isSymmetricDecomposition_of_isCyclicFinsler_of_isNaturallyReductiveFinsler
    {𝔥 : LieSubalgebra ℝ 𝔤} {𝔪 : Submodule ℝ 𝔤}
    (h : LieAlgebra.IsReductiveDecomposition 𝔥 𝔪) {F : 𝔤 → ℝ}
    (hF : FinslerGeometry.IsMinkowskiNorm F)
    (hcyc : IsCyclicFinsler h F) (hnat : IsNaturallyReductiveFinsler h F) :
    LieAlgebra.IsSymmetricDecomposition 𝔥 𝔪 := by
  refine ⟨h, fun x hx z hz ↦ ?_⟩
  rw [← LieAlgebra.IsReductiveDecomposition.projRight_eq_zero_iff (h := h)]
  by_contra hne
  let y : 𝔤 := (h.projRight ⁅z, x⁆ : 𝔤)
  have hy_mem : y ∈ 𝔪 := (h.projRight ⁅z, x⁆).2
  have hxz_y : (h.projRight ⁅x, z⁆ : 𝔤) = -y := by
    simp only [y, ← lie_skew x z, map_neg, Submodule.coe_neg]
  have hy0 : y ≠ 0 := fun hy_zero ↦ hne (Subtype.ext (by
    change (h.projRight ⁅x, z⁆ : 𝔤) = 0
    rw [hxz_y, hy_zero, neg_zero]))
  have h1 := hnat y hy_mem hy0 x hx y hy_mem z hz
  rw [hF.cartanTensor_apply_self_2 hy0, mul_zero, add_zero, hxz_y, map_neg, neg_apply] at h1
  have h2 := hnat y hy_mem hy0 z hz y hy_mem x hx
  rw [hF.cartanTensor_apply_self_2 hy0, mul_zero, add_zero] at h2
  have h3 := hcyc y hy_mem hy0 x hx z hz
  have hskew_br : (h.projRight ⁅y, z⁆ : 𝔤) = -(h.projRight ⁅z, y⁆ : 𝔤) := by
    rw [← lie_skew y z, map_neg, Submodule.coe_neg]
  rw [hskew_br, map_neg, neg_apply] at h3
  have hpos : 0 < FinslerGeometry.fundamentalTensor F y y y := hF.fundamentalTensor_pos hy0 hy0
  have hyy : FinslerGeometry.fundamentalTensor F y y y = 0 := by linarith
  linarith

end CyclicAndNaturallyReductive

/-! ### 2. Lemma 3.2: Curvature and Self-Adjointness on Cyclic Finsler Lie Groups -/

section Lemma32

variable {𝔤 : Type*} [PaperLib.NormedLieRing 𝔤] [PaperLib.NormedLieAlgebra ℝ 𝔤]
  [FiniteDimensional ℝ 𝔤]

omit [FiniteDimensional ℝ 𝔤] in
private lemma bracket_eq_zero_of_mem_center {y : 𝔤} (hyc : y ∈ LieAlgebra.center ℝ 𝔤) (x : 𝔤) :
    ⁅x, y⁆ = 0 :=
  (LieModule.mem_maxTrivSubmodule ℝ 𝔤 𝔤 y).mp hyc x

omit [FiniteDimensional ℝ 𝔤] in
private lemma bracket_left_eq_zero_of_mem_center {y : 𝔤} (hyc : y ∈ LieAlgebra.center ℝ 𝔤) (x : 𝔤) :
    ⁅y, x⁆ = 0 := by
  rw [← lie_skew y x, bracket_eq_zero_of_mem_center hyc x, neg_zero]

/-- **Lemma 3.2(1)**: In a cyclic Finsler Lie algebra, if $y \ne 0$ satisfies
$g_y([\mathfrak{g}, \mathfrak{g}], y) = 0$, then the spray vector vanishes: $\eta(y) = 0$. -/
theorem sprayVector_eq_zero_of_orth_derived {F : 𝔤 → ℝ} (hF : FinslerGeometry.IsMinkowskiNorm F)
    {y : 𝔤} (hy0 : y ≠ 0)
    (horth : ∀ u v : 𝔤, FinslerGeometry.fundamentalTensor F y ⁅u, v⁆ y = 0) :
    sprayVector (topDecomp 𝔤) F y = 0 := by
  symm
  rw [eq_sprayVector_iff (topDecomp 𝔤) hF hy0]
  intro u
  rw [Submodule.coe_zero, map_zero, zero_apply, topDecomp_projRight,
    hF.fundamentalTensor_symm hy0 y ⁅(u : 𝔤), y⁆, horth (u : 𝔤) y]

/-- **Lemma 3.2(1)**: Under the same hypotheses, the connection operator
satisfies $N(y, v) = -\mathrm{ad}(y)(v) = [v, y]$ for all $v \in \mathfrak{g}$. -/
theorem connectionOp_eq_neg_ad_of_orth_derived {F : 𝔤 → ℝ}
    (hF : FinslerGeometry.IsMinkowskiNorm F) (hcyc : IsCyclicFinslerLieAlgebra F)
    {y : 𝔤} (hy0 : y ≠ 0)
    (horth : ∀ u v : 𝔤, FinslerGeometry.fundamentalTensor F y ⁅u, v⁆ y = 0)
    (v : (⊤ : Submodule ℝ 𝔤)) :
    connectionOp (topDecomp 𝔤) F y v = ⟨-⁅y, (v : 𝔤)⁆, Submodule.mem_top⟩ := by
  symm
  rw [eq_connectionOp_iff (topDecomp 𝔤) hF hy0]
  intro u
  have hη : sprayVector (topDecomp 𝔤) F y = 0 := sprayVector_eq_zero_of_orth_derived hF hy0 horth
  rw [hη, Submodule.coe_zero, topDecomp_projRight, topDecomp_projRight, topDecomp_projRight]
  have hc0 : FinslerGeometry.cartanTensor F y (u : 𝔤) (v : 𝔤) 0 = 0 :=
    map_zero (FinslerGeometry.cartanTensor F y (u : 𝔤) (v : 𝔤))
  rw [hc0, mul_zero, sub_zero, horth (u : 𝔤) (v : 𝔤), zero_add]
  have hcyc_uv := isCyclicFinslerLieAlgebra_iff.mp hcyc y hy0 (u : 𝔤) (v : 𝔤)
  have hskew : ⁅y, (v : 𝔤)⁆ = -⁅(v : 𝔤), y⁆ := (lie_skew y (v : 𝔤)).symm
  rw [horth (v : 𝔤) (u : 𝔤), add_zero] at hcyc_uv
  dsimp only
  rw [hskew, map_neg, neg_apply,
    hF.fundamentalTensor_symm hy0 ⁅(v : 𝔤), y⁆ (u : 𝔤)] at hcyc_uv
  rw [hskew, neg_neg, hF.fundamentalTensor_symm hy0 ⁅(v : 𝔤), y⁆ (u : 𝔤)]
  linarith

omit [FiniteDimensional ℝ 𝔤] in
/-- **Lemma 3.2(1)**: Under the same hypotheses, $\mathrm{ad}(y)$ is
self-adjoint with respect to $g_y$: $g_y([y, u], v) = g_y(u, [y, v])$. -/
theorem ad_selfAdjoint_of_orth_derived {F : 𝔤 → ℝ} (hF : FinslerGeometry.IsMinkowskiNorm F)
    (hcyc : IsCyclicFinslerLieAlgebra F) {y : 𝔤} (hy0 : y ≠ 0)
    (horth : ∀ u v : 𝔤, FinslerGeometry.fundamentalTensor F y ⁅u, v⁆ y = 0) (u v : 𝔤) :
    FinslerGeometry.fundamentalTensor F y ⁅y, u⁆ v =
      FinslerGeometry.fundamentalTensor F y u ⁅y, v⁆ := by
  have hcyc_uv := isCyclicFinslerLieAlgebra_iff.mp hcyc y hy0 u v
  rw [horth v u, add_zero, ← lie_skew u y, map_neg, neg_apply,
    hF.fundamentalTensor_symm hy0 ⁅y, v⁆ u] at hcyc_uv
  linarith

/-- **Lemma 3.2(1)**: Under the same hypotheses, the homogeneous Riemann
curvature satisfies $R_y(u) = -\mathrm{ad}(y)^2(u) = -[y, [y, u]]$. -/
theorem riemannCurvature_eq_neg_ad_sq_of_orth_derived {F : 𝔤 → ℝ}
    (hF : FinslerGeometry.IsMinkowskiNorm F) (hcyc : IsCyclicFinslerLieAlgebra F)
    {y : 𝔤} (hy0 : y ≠ 0)
    (horth : ∀ u v : 𝔤, FinslerGeometry.fundamentalTensor F y ⁅u, v⁆ y = 0) (u : 𝔤) :
    riemannCurvature F y u = -⁅y, ⁅y, u⁆⁆ := by
  rw [riemannCurvature_apply]
  have hη : (sprayVector (topDecomp 𝔤) F y : 𝔤) = 0 := by
    rw [sprayVector_eq_zero_of_orth_derived hF hy0 horth, Submodule.coe_zero]
  have hN (w : (⊤ : Submodule ℝ 𝔤)) :
      connectionOp (topDecomp 𝔤) F y w = ⟨-⁅y, (w : 𝔤)⁆, Submodule.mem_top⟩ :=
    connectionOp_eq_neg_ad_of_orth_derived hF hcyc hy0 horth w
  dsimp only
  rw [hη, map_zero, zero_apply, Submodule.coe_zero, zero_sub,
    hN ⟨u, Submodule.mem_top⟩, hN ⟨-⁅y, u⁆, Submodule.mem_top⟩,
    hN ⟨⁅y, u⁆, Submodule.mem_top⟩, lie_neg, neg_neg]
  abel_nf

omit [FiniteDimensional ℝ 𝔤] in
/-- **Lemma 3.2(2)**: Any nonzero central element
$y \in \mathfrak{c}(\mathfrak{g})$ in a cyclic Finsler Lie algebra satisfies
$g_y([\mathfrak{g}, \mathfrak{g}], y) = 0$. -/
theorem orth_derived_of_mem_center {F : 𝔤 → ℝ} (hcyc : IsCyclicFinslerLieAlgebra F)
    {y : 𝔤} (hyc : y ∈ LieAlgebra.center ℝ 𝔤) (hy0 : y ≠ 0) (u v : 𝔤) :
    FinslerGeometry.fundamentalTensor F y ⁅u, v⁆ y = 0 := by
  have hcyc_vyu := isCyclicFinslerLieAlgebra_iff.mp hcyc y hy0 v u
  simp only [bracket_eq_zero_of_mem_center hyc v, bracket_left_eq_zero_of_mem_center hyc u,
    map_zero, zero_apply, zero_add] at hcyc_vyu
  exact hcyc_vyu

/-- **Lemma 3.2(2)**: For any nonzero central element
$y \in \mathfrak{c}(\mathfrak{g})$ in a cyclic Finsler Lie algebra, $R_y = 0$. -/
theorem riemannCurvature_eq_zero_of_mem_center {F : 𝔤 → ℝ}
    (hF : FinslerGeometry.IsMinkowskiNorm F) (hcyc : IsCyclicFinslerLieAlgebra F)
    {y : 𝔤} (hyc : y ∈ LieAlgebra.center ℝ 𝔤) (hy0 : y ≠ 0) :
    riemannCurvature F y = 0 := by
  ext u
  rw [riemannCurvature_eq_neg_ad_sq_of_orth_derived hF hcyc hy0
    (orth_derived_of_mem_center hcyc hyc hy0),
    bracket_left_eq_zero_of_mem_center hyc u, lie_zero, neg_zero, LinearMap.zero_apply]

end Lemma32

/-! ### 3. Theorem 1.2: Non-Existence on Non-Abelian Nilpotent Lie Groups -/

section NilpotentObstruction

variable {𝔤 : Type*} [PaperLib.NormedLieRing 𝔤] [PaperLib.NormedLieAlgebra ℝ 𝔤]
  [FiniteDimensional ℝ 𝔤]

private lemma sprayVector_eq_zero_of_mem_center {F : 𝔤 → ℝ}
    (hF : FinslerGeometry.IsMinkowskiNorm F) {y : 𝔤} (hyc : y ∈ LieAlgebra.center ℝ 𝔤)
    (hy0 : y ≠ 0) :
    sprayVector (topDecomp 𝔤) F y = 0 := by
  symm
  rw [eq_sprayVector_iff (topDecomp 𝔤) hF hy0]
  intro u
  rw [Submodule.coe_zero, map_zero, zero_apply, topDecomp_projRight,
    bracket_eq_zero_of_mem_center hyc (u : 𝔤), map_zero]

private lemma connectionOp_skew_of_mem_center {F : 𝔤 → ℝ}
    (hF : FinslerGeometry.IsMinkowskiNorm F) {y : 𝔤} (hyc : y ∈ LieAlgebra.center ℝ 𝔤)
    (hy0 : y ≠ 0) (v u : (⊤ : Submodule ℝ 𝔤)) :
    FinslerGeometry.fundamentalTensor F y (connectionOp (topDecomp 𝔤) F y v : 𝔤) (u : 𝔤) =
      -FinslerGeometry.fundamentalTensor F y (v : 𝔤)
        (connectionOp (topDecomp 𝔤) F y u : 𝔤) := by
  have h1 := two_mul_fundamentalTensor_connectionOp (topDecomp 𝔤) hF hy0 v u
  have h2 := two_mul_fundamentalTensor_connectionOp (topDecomp 𝔤) hF hy0 u v
  have hη : sprayVector (topDecomp 𝔤) F y = 0 := sprayVector_eq_zero_of_mem_center hF hyc hy0
  have hc0 (a b : 𝔤) : FinslerGeometry.cartanTensor F y a b 0 = 0 :=
    map_zero (FinslerGeometry.cartanTensor F y a b)
  simp only [hη, Submodule.coe_zero, topDecomp_projRight,
    bracket_eq_zero_of_mem_center hyc (u : 𝔤), bracket_eq_zero_of_mem_center hyc (v : 𝔤),
    hc0, map_zero, zero_apply, mul_zero, add_zero, sub_zero] at h1 h2
  rw [← lie_skew (u : 𝔤) (v : 𝔤), map_neg, neg_apply] at h1
  rw [hF.fundamentalTensor_symm hy0 (v : 𝔤)]
  linarith

private lemma riemannCurvature_eq_neg_connectionOp_sq_of_mem_center {F : 𝔤 → ℝ}
    (hF : FinslerGeometry.IsMinkowskiNorm F) {y : 𝔤} (hyc : y ∈ LieAlgebra.center ℝ 𝔤)
    (hy0 : y ≠ 0) (u : 𝔤) :
    riemannCurvature F y u =
      -(connectionOp (topDecomp 𝔤) F y
        (connectionOp (topDecomp 𝔤) F y ⟨u, Submodule.mem_top⟩) : 𝔤) := by
  rw [riemannCurvature_apply]
  have hη : (sprayVector (topDecomp 𝔤) F y : 𝔤) = 0 := by
    rw [sprayVector_eq_zero_of_mem_center hF hyc hy0, Submodule.coe_zero]
  dsimp only
  rw [hη, map_zero, zero_apply, Submodule.coe_zero, zero_sub,
    bracket_left_eq_zero_of_mem_center hyc u,
    show (⟨0, Submodule.mem_top⟩ : (⊤ : Submodule ℝ 𝔤)) = 0 from rfl,
    map_zero, Submodule.coe_zero, add_zero,
    bracket_left_eq_zero_of_mem_center hyc _, sub_zero]

private lemma trace_neg_sq_pos_of_skew {W : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] {B : LinearMap.BilinForm ℝ W} (hB : B.IsPosDef)
    (T : W →ₗ[ℝ] W) (hskew : ∀ u v : W, B (T u) v = -B u (T v)) (hT : T ≠ 0) :
    0 < LinearMap.trace ℝ W (-(T.comp T)) := by
  classical
  let core : InnerProductSpace.Core ℝ W :=
    { inner := fun u v ↦ B u v
      conj_inner_symm := fun u v ↦ by
        simp only [starRingEnd_apply, star_trivial]
        exact hB.isSymm.eq v u
      re_inner_nonneg := fun u ↦ by
        by_cases hu : u = 0
        · subst hu; simp
        · exact (hB.pos_of_ne_zero hu).le
      definite := fun u hu ↦ by
        by_contra h0
        linarith [hB.pos_of_ne_zero h0]
      add_left := fun u₁ u₂ v ↦ by simp [map_add]
      smul_left := fun c u v ↦ by simp [map_smul, smul_eq_mul] }
  let instN : NormedAddCommGroup W := core.toNormedAddCommGroup
  let instIP : InnerProductSpace ℝ W := InnerProductSpace.ofCore core.toCore
  let e : OrthonormalBasis (Fin (Module.finrank ℝ W)) ℝ W := stdOrthonormalBasis ℝ W
  have htr : LinearMap.trace ℝ W (-(T.comp T)) = ∑ i, B (T (e i)) (T (e i)) := by
    rw [LinearMap.trace_eq_matrix_trace ℝ e.toBasis]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.diag_apply, map_neg, Matrix.neg_apply, LinearMap.toMatrix_apply,
      LinearMap.comp_apply, e.coe_toBasis_repr_apply, e.coe_toBasis, e.repr_apply_apply]
    change -(B (e i) (T (T (e i)))) = B (T (e i)) (T (e i))
    rw [hskew (e i) (T (e i))]
  rw [htr]
  have hnonneg : ∀ i ∈ Finset.univ, 0 ≤ B (T (e i)) (T (e i)) := fun i _ ↦ by
    by_cases h0 : T (e i) = 0
    · simp [h0]
    · exact (hB.pos_of_ne_zero h0).le
  have hex : ∃ i ∈ Finset.univ, 0 < B (T (e i)) (T (e i)) := by
    by_contra hall
    push Not at hall
    have hTe0 : ∀ i, T (e i) = 0 := fun i ↦ by
      by_contra hne
      linarith [hall i (Finset.mem_univ i), hB.pos_of_ne_zero hne]
    apply hT
    ext u
    rw [← e.toBasis.sum_repr u, map_sum, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [e.coe_toBasis, map_smul, hTe0 i, smul_zero]
  exact Finset.sum_pos' hnonneg hex

/-- Positivity of the Ricci trace $\mathrm{Ric}(y) = \mathrm{tr}(R_y) > 0$ for any nonzero element
$y \in \mathfrak{c}(\mathfrak{g}) \cap [\mathfrak{g}, \mathfrak{g}]$ (Huang 2015, proof of
Theorem 5.1). -/
theorem trace_riemannCurvature_pos_of_mem_center_of_mem_derived {F : 𝔤 → ℝ}
    (hF : FinslerGeometry.IsMinkowskiNorm F) {y : 𝔤} (hyc : y ∈ LieAlgebra.center ℝ 𝔤)
    (hyd : y ∈ LieAlgebra.derivedSeries ℝ 𝔤 1) (hy0 : y ≠ 0) :
    0 < LinearMap.trace ℝ 𝔤 (riemannCurvature F y) := by
  let B : LinearMap.BilinForm ℝ 𝔤 := (FinslerGeometry.fundamentalTensor F y).toBilinForm
  have hB : B.IsPosDef := fundamentalTensor_toBilinForm_isPosDef hF hy0
  let toTop : 𝔤 →ₗ[ℝ] (⊤ : Submodule ℝ 𝔤) :=
    { toFun := fun x ↦ ⟨x, Submodule.mem_top⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let Nop : 𝔤 →ₗ[ℝ] 𝔤 :=
    (Submodule.subtype ⊤).comp ((connectionOp (topDecomp 𝔤) F y).comp toTop)
  have hR_eq : riemannCurvature F y = -(Nop.comp Nop) := by
    ext u
    exact riemannCurvature_eq_neg_connectionOp_sq_of_mem_center hF hyc hy0 u
  have hN_skew (u v : 𝔤) : B (Nop u) v = -B u (Nop v) :=
    connectionOp_skew_of_mem_center hF hyc hy0 ⟨u, Submodule.mem_top⟩ ⟨v, Submodule.mem_top⟩
  have hN_ne : Nop ≠ 0 := by
    intro hN0
    have horth_all : ∀ u v : 𝔤, B ⁅u, v⁆ y = 0 := by
      intro u v
      have h1 := two_mul_fundamentalTensor_connectionOp (topDecomp 𝔤) hF hy0
        ⟨v, Submodule.mem_top⟩ ⟨u, Submodule.mem_top⟩
      have hη : sprayVector (topDecomp 𝔤) F y = 0 := sprayVector_eq_zero_of_mem_center hF hyc hy0
      have hc0 : FinslerGeometry.cartanTensor F y u v 0 = 0 :=
        map_zero (FinslerGeometry.cartanTensor F y u v)
      have hNv : (connectionOp (topDecomp 𝔤) F y ⟨v, Submodule.mem_top⟩ : 𝔤) = 0 := by
        change Nop v = 0; rw [hN0, LinearMap.zero_apply]
      simp only [hη, Submodule.coe_zero, topDecomp_projRight,
        bracket_eq_zero_of_mem_center hyc u, bracket_eq_zero_of_mem_center hyc v,
        hc0, hNv, map_zero, zero_apply, mul_zero, add_zero, sub_zero] at h1
      exact h1.symm
    have hspan : (LieAlgebra.derivedSeries ℝ 𝔤 1).toSubmodule =
        Submodule.span ℝ {z : 𝔤 | ∃ u v : 𝔤, ⁅u, v⁆ = z} := by
      rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
        LieAlgebra.derivedSeriesOfIdeal_zero, LieSubmodule.lieIdeal_oper_eq_linear_span]
      congr 1
      ext z
      simp only [Set.mem_ofPred_eq]
      exact ⟨fun ⟨x, n, h⟩ ↦ ⟨x.1, n.1, h⟩,
        fun ⟨u, v, h⟩ ↦ ⟨⟨u, Submodule.mem_top⟩, ⟨v, Submodule.mem_top⟩, h⟩⟩
    have hy_orth : B y y = 0 := by
      have hyd' : y ∈ Submodule.span ℝ {z : 𝔤 | ∃ u v : 𝔤, ⁅u, v⁆ = z} := hspan ▸ hyd
      refine Submodule.span_induction (p := fun z _ ↦ B z y = 0)
        (fun z hz ↦ ?_) (by simp)
        (fun a b _ _ ha hb ↦ by rw [map_add, LinearMap.add_apply, ha, hb, add_zero])
        (fun c a _ ha ↦ by rw [map_smul, LinearMap.smul_apply, smul_eq_mul, ha, mul_zero]) hyd'
      rcases hz with ⟨u, v, rfl⟩
      exact horth_all u v
    linarith [hB.pos_of_ne_zero hy0]
  rw [hR_eq]
  exact trace_neg_sq_pos_of_skew hB Nop hN_skew hN_ne

/-- **Theorem 1.2**: Every finite-dimensional nilpotent real Lie algebra
admitting a cyclic left-invariant Minkowski norm is Abelian. -/
theorem isLieAbelian_of_isNilpotent_of_isCyclicFinsler [LieModule.IsNilpotent 𝔤 𝔤]
    {F : 𝔤 → ℝ} (hF : FinslerGeometry.IsMinkowskiNorm F) (hcyc : IsCyclicFinslerLieAlgebra F) :
    IsLieAbelian 𝔤 := by
  by_contra hnab
  have hd1_ne : LieAlgebra.derivedSeries ℝ 𝔤 1 ≠ ⊥ := by
    intro hd1
    apply hnab
    refine ⟨fun x y ↦ ?_⟩
    have hmem : ⁅x, y⁆ ∈ LieAlgebra.derivedSeries ℝ 𝔤 1 := by
      rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
        LieAlgebra.derivedSeriesOfIdeal_zero]
      exact LieSubmodule.lie_mem_lie Submodule.mem_top Submodule.mem_top
    rwa [hd1, LieSubmodule.mem_bot] at hmem
  classical
  have hnil : ∃ k : ℕ, LieModule.lowerCentralSeries ℝ 𝔤 𝔤 k = ⊥ :=
    (LieModule.isNilpotent_iff ℝ 𝔤 𝔤).mp inferInstance
  let m : ℕ := Nat.find hnil
  have hm_eq : LieModule.lowerCentralSeries ℝ 𝔤 𝔤 m = ⊥ := Nat.find_spec hnil
  have hm0 : m ≠ 0 := by
    intro h0
    have htop : (⊤ : LieIdeal ℝ 𝔤) = ⊥ := by
      simpa [m, h0, LieModule.lowerCentralSeries_zero] using hm_eq
    apply hd1_ne
    rw [eq_bot_iff]
    intro x _
    have hx : x ∈ (⊤ : LieIdeal ℝ 𝔤) := Submodule.mem_top
    rwa [htop] at hx
  have hm1 : m ≠ 1 := by
    intro h1
    have hl1 : LieModule.lowerCentralSeries ℝ 𝔤 𝔤 1 = ⊥ := by simpa [m, h1] using hm_eq
    rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero] at hl1
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero] at hd1_ne
    exact hd1_ne hl1
  obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  rw [hk_eq] at hm_eq
  have hk0 : k ≠ 0 := fun h0 ↦ hm1 (by rw [hk_eq, h0])
  have hk_ne : (LieModule.lowerCentralSeries ℝ 𝔤 𝔤 k).toSubmodule ≠ ⊥ := by
    intro hbot
    refine Nat.find_min hnil (show k < Nat.find hnil by change k < m; omega) ?_
    ext x
    simpa using SetLike.ext_iff.mp hbot x
  obtain ⟨y, hy_mem, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk_ne
  have hyc : y ∈ LieAlgebra.center ℝ 𝔤 := by
    rw [LieModule.mem_maxTrivSubmodule]
    intro x
    have hmem : ⁅x, y⁆ ∈ LieModule.lowerCentralSeries ℝ 𝔤 𝔤 (k + 1) := by
      rw [LieModule.lowerCentralSeries_succ]
      exact LieSubmodule.lie_mem_lie Submodule.mem_top hy_mem
    rwa [hm_eq, LieSubmodule.mem_bot] at hmem
  have hyd : y ∈ LieAlgebra.derivedSeries ℝ 𝔤 1 := by
    have hle : LieModule.lowerCentralSeries ℝ 𝔤 𝔤 k ≤ LieModule.lowerCentralSeries ℝ 𝔤 𝔤 1 :=
      LieModule.antitone_lowerCentralSeries ℝ 𝔤 𝔤 (Nat.one_le_iff_ne_zero.mpr hk0)
    have h1eq : LieModule.lowerCentralSeries ℝ 𝔤 𝔤 1 = LieAlgebra.derivedSeries ℝ 𝔤 1 := by
      rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero,
        LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
        LieAlgebra.derivedSeriesOfIdeal_zero]
    exact h1eq ▸ hle hy_mem
  have hpos := trace_riemannCurvature_pos_of_mem_center_of_mem_derived hF hyc hyd hy0
  have hzero := riemannCurvature_eq_zero_of_mem_center hF hcyc hyc hy0
  rw [hzero, map_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Contrapositive formulation of **Theorem 1.2**: a non-Abelian nilpotent
Lie algebra does not admit any cyclic left-invariant Minkowski norm. -/
theorem not_isCyclicFinslerLieAlgebra_of_isNilpotent_of_not_isLieAbelian
    [LieModule.IsNilpotent 𝔤 𝔤] (hnab : ¬IsLieAbelian 𝔤) {F : 𝔤 → ℝ}
    (hF : FinslerGeometry.IsMinkowskiNorm F) :
    ¬IsCyclicFinslerLieAlgebra F := fun hcyc ↦
  hnab (isLieAbelian_of_isNilpotent_of_isCyclicFinsler hF hcyc)

end NilpotentObstruction

/-! ### 4. Theorem 1.3: Flat Cyclic Finsler Lie Algebras -/

section FlatRigidity

variable {𝔤 : Type*} [PaperLib.NormedLieRing 𝔤] [PaperLib.NormedLieAlgebra ℝ 𝔤]
  [FiniteDimensional ℝ 𝔤]

/-- **Theorem 1.3, Claim I**: If a left-invariant Minkowski norm on a
finite-dimensional Lie algebra $\mathfrak{g}$ is flat ($R_y = 0$ for all $y \ne 0$), then the
derived subalgebra $[\mathfrak{g}, \mathfrak{g}]$ is Abelian. -/
theorem isLieAbelian_derivedSeries_one_of_flat {F : 𝔤 → ℝ}
    (hF : FinslerGeometry.IsMinkowskiNorm F)
    (hflat : ∀ y : 𝔤, y ≠ 0 → riemannCurvature F y = 0) :
    IsLieAbelian (LieAlgebra.derivedSeries ℝ 𝔤 1) := by
  by_cases hdim : 1 < Module.rank ℝ 𝔤
  · obtain ⟨U, hU⟩ := exists_berwaldConnLie_eq_const_of_flat hF hflat hdim
    exact isLieAbelian_derivedSeries_one_of_berwaldConnLie_const hF hflat U hU
  · have hle : Module.finrank ℝ 𝔤 ≤ 1 := by
      have hrk : (Module.finrank ℝ 𝔤 : Cardinal) ≤ 1 := by
        rw [Module.finrank_eq_rank]
        exact not_lt.mp hdim
      exact_mod_cast hrk
    obtain ⟨v, hv⟩ := finrank_le_one_iff.mp hle
    refine ⟨fun a b ↦ Subtype.ext ?_⟩
    obtain ⟨c₁, hc₁⟩ := hv (a : 𝔤)
    obtain ⟨c₂, hc₂⟩ := hv (b : 𝔤)
    change ⁅(a : 𝔤), (b : 𝔤)⁆ = 0
    rw [← hc₁, ← hc₂, smul_lie, lie_smul, lie_self, smul_zero, smul_zero]

/-- **Theorem 1.3, Claim II**: If a cyclic Finsler Lie algebra is flat
($R_y = 0$ for all $y \ne 0$), then $\mathfrak{c}(\mathfrak{g}) + [\mathfrak{g}, \mathfrak{g}] =
\mathfrak{g}$. -/
theorem center_sup_derivedSeries_one_eq_top {F : 𝔤 → ℝ}
    (hF : FinslerGeometry.IsMinkowskiNorm F) (hcyc : IsCyclicFinslerLieAlgebra F)
    (hflat : ∀ y : 𝔤, y ≠ 0 → riemannCurvature F y = 0) :
    (LieAlgebra.center ℝ 𝔤).toSubmodule ⊔ (LieAlgebra.derivedSeries ℝ 𝔤 1).toSubmodule = ⊤ := by
  by_contra hne
  let W : Submodule ℝ 𝔤 :=
    (LieAlgebra.center ℝ 𝔤).toSubmodule ⊔ (LieAlgebra.derivedSeries ℝ 𝔤 1).toSubmodule
  obtain ⟨y, hy_not_W, horthW⟩ :=
    exists_mem_sdiff_forall_fundamentalTensor_eq_zero hF (W := W) hne
  have hy0 : y ≠ 0 := fun h0 ↦ hy_not_W (h0 ▸ W.zero_mem)
  have horth_der : ∀ u v : 𝔤, FinslerGeometry.fundamentalTensor F y ⁅u, v⁆ y = 0 := by
    intro u v
    have hmem : ⁅u, v⁆ ∈ W := by
      apply Submodule.mem_sup_right
      rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
        LieAlgebra.derivedSeriesOfIdeal_zero]
      exact LieSubmodule.lie_mem_lie Submodule.mem_top Submodule.mem_top
    exact horthW ⁅u, v⁆ hmem
  have had_sa := ad_selfAdjoint_of_orth_derived hF hcyc hy0 horth_der
  have hR_eq := riemannCurvature_eq_neg_ad_sq_of_orth_derived hF hcyc hy0 horth_der
  have hyc : y ∈ LieAlgebra.center ℝ 𝔤 := by
    rw [LieModule.mem_maxTrivSubmodule]
    intro v
    by_contra hvy
    have hy_v : ⁅y, v⁆ ≠ 0 := fun h0 ↦ hvy (by rw [← lie_skew v y, h0, neg_zero])
    have hpos : 0 < FinslerGeometry.fundamentalTensor F y ⁅y, v⁆ ⁅y, v⁆ :=
      hF.fundamentalTensor_pos hy0 hy_v
    have hcalc : FinslerGeometry.fundamentalTensor F y ⁅y, v⁆ ⁅y, v⁆ = 0 := by
      rw [had_sa v ⁅y, v⁆]
      have hRv : riemannCurvature F y v = 0 := by rw [hflat y hy0, LinearMap.zero_apply]
      rw [hR_eq v] at hRv
      have hsq : ⁅y, ⁅y, v⁆⁆ = 0 := neg_eq_zero.mp hRv
      rw [hsq, map_zero]
    linarith
  exact hy_not_W (Submodule.mem_sup_left hyc)

omit [FiniteDimensional ℝ 𝔤] in
/-- **Theorem 1.3, Claim III**: If $\mathfrak{c}(\mathfrak{g}) +
[\mathfrak{g}, \mathfrak{g}] = \mathfrak{g}$ and $[\mathfrak{g}, \mathfrak{g}]$ is Abelian,
then $[\mathfrak{g}, \mathfrak{g}] \subseteq \mathfrak{c}(\mathfrak{g})$. -/
theorem derivedSeries_one_le_center
    (hsum : (LieAlgebra.center ℝ 𝔤).toSubmodule ⊔
      (LieAlgebra.derivedSeries ℝ 𝔤 1).toSubmodule = ⊤)
    (hder_ab : IsLieAbelian (LieAlgebra.derivedSeries ℝ 𝔤 1)) :
    (LieAlgebra.derivedSeries ℝ 𝔤 1).toSubmodule ≤ (LieAlgebra.center ℝ 𝔤).toSubmodule := by
  intro v hv
  rw [LieSubmodule.mem_toSubmodule, LieModule.mem_maxTrivSubmodule]
  intro u
  have hu : u ∈ (LieAlgebra.center ℝ 𝔤).toSubmodule ⊔
      (LieAlgebra.derivedSeries ℝ 𝔤 1).toSubmodule := hsum ▸ Submodule.mem_top
  obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp hu
  rw [add_lie]
  have h1 : ⁅u₁, v⁆ = 0 := bracket_left_eq_zero_of_mem_center hu₁ v
  have h2 : ⁅u₂, v⁆ = 0 :=
    congrArg Subtype.val (hder_ab.trivial ⟨u₂, hu₂⟩ ⟨v, hv⟩)
  rw [h1, h2, add_zero]

/-- **Theorem 1.3**: Every flat cyclic left-invariant Finsler Lie algebra
is Abelian. -/
theorem isLieAbelian_of_isCyclicFinsler_of_flat {F : 𝔤 → ℝ}
    (hF : FinslerGeometry.IsMinkowskiNorm F) (hcyc : IsCyclicFinslerLieAlgebra F)
    (hflat : ∀ y : 𝔤, y ≠ 0 → riemannCurvature F y = 0) :
    IsLieAbelian 𝔤 := by
  have hder_ab := isLieAbelian_derivedSeries_one_of_flat hF hflat
  have hsum := center_sup_derivedSeries_one_eq_top hF hcyc hflat
  have hle := derivedSeries_one_le_center hsum hder_ab
  have hcenter_top : (LieAlgebra.center ℝ 𝔤).toSubmodule = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ (LieAlgebra.center ℝ 𝔤).toSubmodule ⊔
        (LieAlgebra.derivedSeries ℝ 𝔤 1).toSubmodule := hsum ▸ Submodule.mem_top
    obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp hx
    exact Submodule.add_mem _ hu₁ (hle hu₂)
  refine ⟨fun x y ↦ ?_⟩
  have hy : y ∈ LieAlgebra.center ℝ 𝔤 := by
    rw [← LieSubmodule.mem_toSubmodule, hcenter_top]; exact Submodule.mem_top
  exact bracket_eq_zero_of_mem_center hy x

end FlatRigidity

/-! ### 5. Non-Degenerate Joint-Hypothesis Witnesses -/

section Witnesses

open scoped RealInnerProductSpace Topology

/-- Non-degenerate joint-hypothesis witness for **Theorem 1.1**: on the
non-Abelian 3D Lie algebra $\mathfrak{so}(3)$ (`LieAlgebra.Milnor3 1 1 1`) with reductive splitting
$\mathfrak{h} = \mathrm{span}\{e_0\}$ and $\mathfrak{m} = \mathrm{span}\{e_1, e_2\}$ ($\dim
\mathfrak{m} = 2$), the Euclidean norm $F(y) = \|y\|$ is both cyclic and naturally reductive,
yielding the symmetric decomposition $(\mathfrak{h}, \mathfrak{m})$. -/
theorem symmetricDecomposition_so3_witness :
    let 𝔤 := LieAlgebra.Milnor3 1 1 1
    let e := LieAlgebra.Milnor3.orthonormalBasis 1 1 1
    ∃ (𝔥 : LieSubalgebra ℝ 𝔤) (𝔪 : Submodule ℝ 𝔤)
      (h : LieAlgebra.IsReductiveDecomposition 𝔥 𝔪),
      𝔥.toSubmodule = Submodule.span ℝ {e 0} ∧
      𝔪 = Submodule.span ℝ {e 1, e 2} ∧
      ¬IsLieAbelian 𝔤 ∧
      Module.finrank ℝ 𝔥.toSubmodule = 1 ∧
      Module.finrank ℝ 𝔪 = 2 ∧
      FinslerGeometry.IsMinkowskiNorm (fun y : 𝔤 ↦ ‖y‖) ∧
      IsCyclicFinsler h (fun y : 𝔤 ↦ ‖y‖) ∧
      IsNaturallyReductiveFinsler h (fun y : 𝔤 ↦ ‖y‖) ∧
      LieAlgebra.IsSymmetricDecomposition 𝔥 𝔪 := by
  intro 𝔤 e
  have hmb : LieAlgebra.IsMilnorBasis e 1 1 1 := LieAlgebra.Milnor3.isMilnorBasis 1 1 1
  have h01 : ⁅e 0, e 1⁆ = e 2 := by simpa using hmb.lie_zero_one
  have h02 : ⁅e 0, e 2⁆ = -e 1 := by simpa using hmb.lie_zero_two
  have h12 : ⁅e 1, e 2⁆ = e 0 := by simpa using hmb.lie_one_two
  have h21 : ⁅e 2, e 1⁆ = -e 0 := by simpa using hmb.lie_two_one
  let 𝔥 : LieSubalgebra ℝ 𝔤 :=
    { carrier := (Submodule.span ℝ {e 0} : Set 𝔤)
      zero_mem' := Submodule.zero_mem _
      add_mem' := fun ha hb ↦ Submodule.add_mem _ ha hb
      smul_mem' := fun c _ ha ↦ Submodule.smul_mem _ c ha
      lie_mem' := fun {x y} hx hy ↦ by
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
        obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
        rw [smul_lie, lie_smul, lie_self, smul_zero, smul_zero]
        exact Submodule.zero_mem _ }
  let 𝔪 : Submodule ℝ 𝔤 := Submodule.span ℝ {e 1, e 2}
  have hm_iff (x : 𝔤) : x ∈ 𝔪 ↔ ⟪e 0, x⟫ = 0 := by
    constructor
    · intro hx
      refine Submodule.span_induction (p := fun z _ ↦ ⟪e 0, z⟫ = 0)
        (fun z hz ↦ ?_) (inner_zero_right _)
        (fun a b _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
        (fun c a _ ha ↦ by rw [real_inner_smul_right, ha, mul_zero]) hx
      rcases hz with rfl | rfl
      · exact e.inner_eq_zero (by decide : (0 : Fin 3) ≠ 1)
      · exact e.inner_eq_zero (by decide : (0 : Fin 3) ≠ 2)
    · intro hx0
      have hrepr : x = ⟪e 1, x⟫ • e 1 + ⟪e 2, x⟫ • e 2 := by
        have hs := (e.sum_repr' x).symm
        rw [Fin.sum_univ_three, hx0, zero_smul, zero_add] at hs
        exact hs
      rw [hrepr]
      exact 𝔪.add_mem
        (𝔪.smul_mem _ (Submodule.subset_span (Set.mem_insert _ _)))
        (𝔪.smul_mem _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  have hcompl : IsCompl 𝔥.toSubmodule 𝔪 := by
    refine ⟨Submodule.disjoint_def.mpr fun x hx hm ↦ ?_,
      codisjoint_iff.mpr <| eq_top_iff.mpr fun x _ ↦ Submodule.mem_sup.mpr ?_⟩
    · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
      have h0 : ⟪e 0, a • e 0⟫ = 0 := (hm_iff _).mp hm
      rw [real_inner_smul_right, e.inner_eq_one 0, mul_one] at h0
      rw [h0, zero_smul]
    · refine ⟨⟪e 0, x⟫ • e 0, Submodule.smul_mem _ _ (Submodule.subset_span rfl),
        ⟪e 1, x⟫ • e 1 + ⟪e 2, x⟫ • e 2, ?_, ?_⟩
      · exact 𝔪.add_mem
          (𝔪.smul_mem _ (Submodule.subset_span (Set.mem_insert _ _)))
          (𝔪.smul_mem _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
      · have hs := e.sum_repr' x
        rw [Fin.sum_univ_three] at hs
        simpa [add_assoc] using hs
  have hreduct : LieAlgebra.IsReductiveDecomposition 𝔥 𝔪 := by
    refine ⟨hcompl, fun x hx y hy ↦ ?_⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    have hyrepr : y = ⟪e 1, y⟫ • e 1 + ⟪e 2, y⟫ • e 2 := by
      have hs := (e.sum_repr' y).symm
      rw [Fin.sum_univ_three, (hm_iff y).mp hy, zero_smul, zero_add] at hs
      exact hs
    rw [hyrepr, smul_lie, lie_add, lie_smul, lie_smul, h01, h02, hm_iff]
    simp only [inner_add_right, real_inner_smul_right, inner_neg_right,
      e.inner_eq_zero (by decide : (0 : Fin 3) ≠ 1),
      e.inner_eq_zero (by decide : (0 : Fin 3) ≠ 2), neg_zero, mul_zero, add_zero]
  have hlie_mm : ∀ x ∈ 𝔪, ∀ y ∈ 𝔪, ⁅x, y⁆ ∈ 𝔥 := by
    intro x hx y hy
    have hxrepr : x = ⟪e 1, x⟫ • e 1 + ⟪e 2, x⟫ • e 2 := by
      have hs := (e.sum_repr' x).symm
      rw [Fin.sum_univ_three, (hm_iff x).mp hx, zero_smul, zero_add] at hs
      exact hs
    have hyrepr : y = ⟪e 1, y⟫ • e 1 + ⟪e 2, y⟫ • e 2 := by
      have hs := (e.sum_repr' y).symm
      rw [Fin.sum_univ_three, (hm_iff y).mp hy, zero_smul, zero_add] at hs
      exact hs
    rw [hxrepr, hyrepr]
    simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, smul_zero, zero_add, add_zero,
      h12, h21, smul_neg, smul_smul, ← neg_smul, ← add_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have hproj_zero : ∀ x ∈ 𝔪, ∀ y ∈ 𝔪, (hreduct.projRight ⁅x, y⁆ : 𝔤) = 0 := fun x hx y hy ↦ by
    rw [hreduct.projRight_apply_of_mem_left (hlie_mm x hx y hy), Submodule.coe_zero]
  have hnab : ¬IsLieAbelian 𝔤 := by
    rintro ⟨htriv⟩
    have h0 : e 0 = 0 := by rw [← h12]; exact htriv (e 1) (e 2)
    exact e.orthonormal.ne_zero 0 h0
  have hdim_h : Module.finrank ℝ 𝔥.toSubmodule = 1 :=
    finrank_span_singleton (e.orthonormal.ne_zero 0)
  let eq_m : (Fin 2 → ℝ) ≃ₗ[ℝ] 𝔪 :=
    { toFun := fun c ↦ ⟨c 0 • e 1 + c 1 • e 2, 𝔪.add_mem
        (𝔪.smul_mem _ (Submodule.subset_span (Set.mem_insert _ _)))
        (𝔪.smul_mem _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))⟩
      invFun := fun v ↦ ![⟪e 1, (v : 𝔤)⟫, ⟪e 2, (v : 𝔤)⟫]
      left_inv := fun c ↦ by
        ext i
        fin_cases i <;>
          simp [e.inner_eq_ite, real_inner_smul_right, inner_add_right]
      right_inv := fun v ↦ Subtype.ext <| by
        have hs := (e.sum_repr' (v : 𝔤)).symm
        rw [Fin.sum_univ_three, (hm_iff (v : 𝔤)).mp v.2, zero_smul, zero_add] at hs
        simpa using hs.symm
      map_add' := fun c₁ c₂ ↦ Subtype.ext <| by
        simp only [Submodule.coe_add, Pi.add_apply, add_smul]
        abel
      map_smul' := fun r c ↦ Subtype.ext <| by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, SetLike.val_smul, smul_add,
          smul_smul] }
  have hdim_m : Module.finrank ℝ 𝔪 = 2 := by
    rw [← eq_m.finrank_eq, Module.finrank_fin_fun]
  have hF : FinslerGeometry.IsMinkowskiNorm (fun y : 𝔤 ↦ ‖y‖) :=
    FinslerGeometry.isMinkowskiNorm_norm
  have hcyc : IsCyclicFinsler hreduct (fun y : 𝔤 ↦ ‖y‖) := by
    rw [isCyclicFinsler_iff]
    intro y hy _ x hx z hz
    simp only [hproj_zero x hx y hy, hproj_zero y hy z hz, hproj_zero z hz x hx, map_zero,
      zero_apply, add_zero]
  have hnat : IsNaturallyReductiveFinsler hreduct (fun y : 𝔤 ↦ ‖y‖) := by
    rw [isNaturallyReductiveFinsler_iff]
    intro y hy _ x hx u hu v hv
    simp only [hproj_zero x hx u hu, hproj_zero x hx v hv, hproj_zero x hx y hy, map_zero,
      zero_apply, mul_zero, add_zero]
  have hsymm : LieAlgebra.IsSymmetricDecomposition 𝔥 𝔪 :=
    isSymmetricDecomposition_of_isCyclicFinsler_of_isNaturallyReductiveFinsler
      hreduct hF hcyc hnat
  exact ⟨𝔥, 𝔪, hreduct, rfl, rfl, hnab, hdim_h, hdim_m, hF, hcyc, hnat, hsymm⟩

/-- Non-degenerate joint-hypothesis witness for **Theorem 1.2**: the 3D
Heisenberg Lie algebra (`LieAlgebra.Milnor3 1 0 0`) is nilpotent and non-Abelian, hence admits no
cyclic left-invariant Minkowski norm (witnessed on $F(y) = \|y\|$). -/
theorem not_isCyclicFinslerLieAlgebra_heisenberg_witness :
    LieModule.IsNilpotent (LieAlgebra.Milnor3 1 0 0) (LieAlgebra.Milnor3 1 0 0) ∧
      ¬IsLieAbelian (LieAlgebra.Milnor3 1 0 0) ∧
      FinslerGeometry.IsMinkowskiNorm (fun y : LieAlgebra.Milnor3 1 0 0 ↦ ‖y‖) ∧
      ¬IsCyclicFinslerLieAlgebra (fun y : LieAlgebra.Milnor3 1 0 0 ↦ ‖y‖) := by
  have hbr_coords (u v : LieAlgebra.Milnor3 1 0 0) :
      (⁅u, v⁆ : LieAlgebra.Milnor3 1 0 0).toEuclidean 1 = 0 ∧
        (⁅u, v⁆ : LieAlgebra.Milnor3 1 0 0).toEuclidean 2 = 0 := by
    simp
  have hlcs1 : ∀ z ∈ LieModule.lowerCentralSeries ℝ (LieAlgebra.Milnor3 1 0 0)
      (LieAlgebra.Milnor3 1 0 0) 1,
      z.toEuclidean 1 = 0 ∧ z.toEuclidean 2 = 0 := by
    intro z hz
    rw [← LieSubmodule.mem_toSubmodule, LieModule.lowerCentralSeries_succ,
      LieModule.lowerCentralSeries_zero, LieSubmodule.lieIdeal_oper_eq_linear_span] at hz
    refine Submodule.span_induction
      (p := fun q _ ↦ q.toEuclidean 1 = 0 ∧ q.toEuclidean 2 = 0)
      (fun q hq ↦ ?_) ⟨rfl, rfl⟩
      (fun a b _ _ ha hb ↦
        ⟨by change a.toEuclidean 1 + b.toEuclidean 1 = 0; linarith [ha.1, hb.1],
         by change a.toEuclidean 2 + b.toEuclidean 2 = 0; linarith [ha.2, hb.2]⟩)
      (fun c a _ ha ↦ ⟨by simp [ha.1], by simp [ha.2]⟩) hz
    rcases hq with ⟨x, y, rfl⟩
    exact hbr_coords x.1 y.1
  have hlcs2 : LieModule.lowerCentralSeries ℝ (LieAlgebra.Milnor3 1 0 0)
      (LieAlgebra.Milnor3 1 0 0) 2 = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    rw [← LieSubmodule.mem_toSubmodule, LieModule.lowerCentralSeries_succ,
      LieSubmodule.lieIdeal_oper_eq_linear_span] at hz
    rw [LieSubmodule.mem_bot]
    refine Submodule.span_induction (p := fun q _ ↦ q = 0)
      (fun q hq ↦ ?_) rfl
      (fun a b _ _ ha hb ↦ by rw [ha, hb, add_zero])
      (fun c a _ ha ↦ by rw [ha, smul_zero]) hz
    rcases hq with ⟨x, y, rfl⟩
    obtain ⟨h1, h2⟩ := hlcs1 y.1 y.2
    refine LieAlgebra.Milnor3.ext fun i ↦ ?_
    fin_cases i
    · change (⁅x.1, y.1⁆ : LieAlgebra.Milnor3 1 0 0).toEuclidean 0 = 0
      rw [LieAlgebra.Milnor3.toEuclidean_lie_zero, h1, h2]
      ring
    · change (⁅x.1, y.1⁆ : LieAlgebra.Milnor3 1 0 0).toEuclidean 1 = 0
      simp
    · change (⁅x.1, y.1⁆ : LieAlgebra.Milnor3 1 0 0).toEuclidean 2 = 0
      simp
  have hnil : LieModule.IsNilpotent (LieAlgebra.Milnor3 1 0 0) (LieAlgebra.Milnor3 1 0 0) :=
    (LieModule.isNilpotent_iff ℝ _ _).mpr ⟨2, hlcs2⟩
  have hnab : ¬IsLieAbelian (LieAlgebra.Milnor3 1 0 0) := by
    rintro ⟨htriv⟩
    let e := LieAlgebra.Milnor3.orthonormalBasis 1 0 0
    have h12 : ⁅e 1, e 2⁆ = e 0 := by
      simpa using (LieAlgebra.Milnor3.isMilnorBasis 1 0 0).lie_one_two
    have h0 : e 0 = 0 := by rw [← h12]; exact htriv (e 1) (e 2)
    exact e.orthonormal.ne_zero 0 h0
  have hF : FinslerGeometry.IsMinkowskiNorm (fun y : LieAlgebra.Milnor3 1 0 0 ↦ ‖y‖) :=
    FinslerGeometry.isMinkowskiNorm_norm
  have hncyc : ¬IsCyclicFinslerLieAlgebra (fun y : LieAlgebra.Milnor3 1 0 0 ↦ ‖y‖) :=
    not_isCyclicFinslerLieAlgebra_of_isNilpotent_of_not_isLieAbelian hnab hF
  exact ⟨hnil, hnab, hF, hncyc⟩

/-- Non-degenerate joint-hypothesis witness for **Theorem 1.3**: on the
3D Lie algebra `LieAlgebra.Milnor3 0 0 0` ($\mathrm{dim} = 3$), $F(y) = \|y\|$ is a flat cyclic
Minkowski norm ($R_y = 0$ for all $y \ne 0$), matching all hypotheses of
`isLieAbelian_of_isCyclicFinsler_of_flat`. -/
theorem isLieAbelian_flat_milnor3_zero_witness :
    let 𝔤 := LieAlgebra.Milnor3 0 0 0
    let F : 𝔤 → ℝ := fun y ↦ ‖y‖
    Module.finrank ℝ 𝔤 = 3 ∧
      FinslerGeometry.IsMinkowskiNorm F ∧
      IsCyclicFinslerLieAlgebra F ∧
      (∀ y : 𝔤, y ≠ 0 → riemannCurvature F y = 0) ∧
      IsLieAbelian 𝔤 := by
  intro 𝔤 F
  have hbr0 (u v : LieAlgebra.Milnor3 0 0 0) : ⁅u, v⁆ = 0 := by
    refine LieAlgebra.Milnor3.ext fun i ↦ ?_
    fin_cases i
    · change (⁅u, v⁆ : LieAlgebra.Milnor3 0 0 0).toEuclidean 0 = 0
      simp
    · change (⁅u, v⁆ : LieAlgebra.Milnor3 0 0 0).toEuclidean 1 = 0
      simp
    · change (⁅u, v⁆ : LieAlgebra.Milnor3 0 0 0).toEuclidean 2 = 0
      simp
  have hdim : Module.finrank ℝ 𝔤 = 3 := LieAlgebra.Milnor3.finrank
  have hF : FinslerGeometry.IsMinkowskiNorm F := FinslerGeometry.isMinkowskiNorm_norm
  have hcyc : IsCyclicFinslerLieAlgebra F := by
    rw [isCyclicFinslerLieAlgebra_iff]
    intro y _ x z
    simp [hbr0]
  have hconn (z : 𝔤) (hz : z ≠ 0) : connectionOp (topDecomp 𝔤) F z = 0 := by
    refine LinearMap.ext fun v ↦ ?_
    symm
    rw [eq_connectionOp_iff (topDecomp 𝔤) hF hz]
    intro u
    have hc : FinslerGeometry.cartanTensor F z (u : 𝔤) (v : 𝔤)
        (sprayVector (topDecomp 𝔤) F z : 𝔤) = 0 := by
      dsimp only [F]
      rw [FinslerGeometry.cartanTensor_norm]
      simp
    simp only [hbr0, LinearMap.zero_apply, Submodule.coe_zero, map_zero, zero_apply, hc,
      mul_zero, add_zero, sub_zero]
  have hflat : ∀ y : 𝔤, y ≠ 0 → riemannCurvature F y = 0 := by
    intro y hy0
    refine LinearMap.ext fun u ↦ ?_
    rw [riemannCurvature_apply]
    have hev : (fun z : 𝔤 ↦ (connectionOp (topDecomp 𝔤) F z).toContinuousLinearMap) =ᶠ[𝓝 y]
        fun _ ↦ 0 := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hy0] with z hz
      simp [hconn z hz]
    have hfd :
        fderiv ℝ (fun z : 𝔤 ↦ (connectionOp (topDecomp 𝔤) F z).toContinuousLinearMap) y = 0 := by
      rw [hev.fderiv_eq]
      exact fderiv_const_apply 0
    have hNy : connectionOp (topDecomp 𝔤) F y = 0 := hconn y hy0
    simp [hfd, hNy, hbr0]
  have hab : IsLieAbelian 𝔤 :=
    isLieAbelian_of_isCyclicFinsler_of_flat hF hcyc hflat
  exact ⟨hdim, hF, hcyc, hflat, hab⟩

end Witnesses

end

end Papers.arxiv_2304_01034
