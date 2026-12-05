module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Comăneci, "Tropical convexity in
   location problems", arXiv:2307.04465, https://arxiv.org/abs/2307.04465, DOI:
   https://doi.org/10.1007/s00186-024-00869-w. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.TropicalConvexity.ConvexHull
public import Papers.arxiv_2307_04465.PolyhedralReg
public import TauCeti.Analysis.Convex.Subdifferential

import Mathlib.Analysis.Convex.Continuous

/-!
# Regularization of Symmetric Tropical Fermat–Weber Location Problems (`arXiv:2307.04465v1`)

Formalization of the symmetric tropical Fermat–Weber regularization results from Subsection 5.2
(`\label{prop:exactRegSol}`, lines 1060–1069) and Appendix A (`Euclidean structure on \torus{n}`,
lines 1492–1519) of Andrei Comăneci, *Tropical convexity in location problems*
(`arXiv:2307.04465v1`, `main.tex`), proved with standard axioms:

1. **Euclidean transport on `ProjTorus ι`**: global minimality equivalence
   `Papers.arxiv_2307_04465.isMinOn_projTorus_iff_zeroSum`, subdifferential identification on
   `zeroSumSubmodule ι`
   (`Papers.arxiv_2307_04465.mem_subdifferential_zeroSum_iff_mem_subdifferential_euclidean`),
   and subdifferential lift image equality
   (`Papers.arxiv_2307_04465.subdifferential_lift_eq_image_zeroSum`).
2. **Symmetric tropical Fermat–Weber objective and dual `L¹` gauge**: polyhedrality of
   `Papers.arxiv_2307_04465.symmFermatWeberObj`, unit-sublevel boundedness, exact dual-gauge
   formula `Papers.arxiv_2307_04465.dualGauge_lpGauge_one_zeroSum`, and integrality on integer
   lattice points (`Papers.arxiv_2307_04465.dualGauge_lpGauge_one_zeroSum_mem_range_intCast`).
3. **Counterexample and sharp quantitative bound**: the `ProjTorus (Fin 3)` counterexample
   `Papers.arxiv_2307_04465.exists_symmFW_reg_min_not_min_in_unit_interval` for `λ ∈ (1 / 2, 1)`,
   the sharp repaired theorem
   `Papers.arxiv_2307_04465.isMinOn_symmFermatWeberObj_of_isMinOn_add_lpGauge_one` for
   `λ ∈ (0, 1 / (Fintype.card ι - 1))`, and qualitative exact regularization
   `Papers.arxiv_2307_04465.exists_pos_forall_isMinOn_symmFermatWeberObj_of_hasGaugeLinearGrowth`.

## Main declarations

* `Papers.arxiv_2307_04465.isMinOn_projTorus_iff_zeroSum`,
  `Papers.arxiv_2307_04465.mem_subdifferential_zeroSum_iff_mem_subdifferential_euclidean`,
  `Papers.arxiv_2307_04465.mem_zeroSumSubmodule_of_mem_subdifferential_lift`,
  `Papers.arxiv_2307_04465.subdifferential_lift_eq_image_zeroSum`.
* `Papers.arxiv_2307_04465.symmFermatWeberObj`,
  `Papers.arxiv_2307_04465.symmFermatWeberObj_def`,
  `Papers.arxiv_2307_04465.isPolyhedralAffineMax_symmDist`,
  `Papers.arxiv_2307_04465.isPolyhedralAffineMax_symmFermatWeberObj`,
  `Papers.arxiv_2307_04465.isPolyhedralConvexFun_symmFermatWeberObj_zeroSum`.
* `Papers.arxiv_2307_04465.isBounded_sublevel_lpGauge_one_zeroSum`,
  `Papers.arxiv_2307_04465.dualGauge_lpGauge_one_zeroSum_eq_sup'`,
  `Papers.arxiv_2307_04465.dualGauge_lpGauge_one_zeroSum`,
  `Papers.arxiv_2307_04465.dualGauge_lpGauge_one_zeroSum_mem_range_intCast`,
  `Papers.arxiv_2307_04465.exists_symmFW_reg_min_not_min_in_unit_interval`,
  `Papers.arxiv_2307_04465.isMinOn_symmFermatWeberObj_of_isMinOn_add_lpGauge_one`,
  `Papers.arxiv_2307_04465.exists_pos_forall_isMinOn_symmFermatWeberObj_of_hasGaugeLinearGrowth`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2307.04465v1`):
* Subsection 5.2 (`\label{prop:exactRegSol}`, lines 1060–1069, specialized to
  `symmFermatWeberObj`):
  `Papers.arxiv_2307_04465.exists_pos_forall_isMinOn_symmFermatWeberObj_of_hasGaugeLinearGrowth`.
* Appendix A (`Euclidean structure on \torus{n}`, lines 1492–1519):
  `Papers.arxiv_2307_04465.isMinOn_projTorus_iff_zeroSum`,
  `Papers.arxiv_2307_04465.mem_subdifferential_zeroSum_iff_mem_subdifferential_euclidean`,
  `Papers.arxiv_2307_04465.subdifferential_lift_eq_image_zeroSum`,
  `Papers.arxiv_2307_04465.symmFermatWeberObj`,
  `Papers.arxiv_2307_04465.dualGauge_lpGauge_one_zeroSum`,
  `Papers.arxiv_2307_04465.exists_symmFW_reg_min_not_min_in_unit_interval`,
  `Papers.arxiv_2307_04465.isMinOn_symmFermatWeberObj_of_isMinOn_add_lpGauge_one`.

## Formalization Notes

* **Statement discrepancy at lines 1511–1512 of `main.tex` (`arXiv:2307.04465v1`)**:
  For `h(x) + λ * lpGauge 1 (x - v₀)` on `ProjTorus ι` (`n = Fintype.card ι ≥ 2`), the dual gauge
  `γ₁°` equals `lpGauge 1 (-·) / n` and takes integer values on `zeroSumSubmodule ι ∩ ℤ^ι`
  (`Papers.arxiv_2307_04465.dualGauge_lpGauge_one_zeroSum`), and the extreme points of `∂h(x)` lie
  in `zeroSumSubmodule ι ∩ ℤ^ι`. However, `∂h(x)` is the convex hull of such integer vectors
  rather than a subset of `ℤ^ι`, so non-vertex points can have non-integer coordinates with
  `γ₁°(-p) < 1` (down to `1 / (n - 1)`). Thus `λ ∈ (0, 1)` does not preserve minimality of `h`:
  `Papers.arxiv_2307_04465.exists_symmFW_reg_min_not_min_in_unit_interval` gives three distinct
  sites on `ProjTorus (Fin 3)` with `v₀ ∈ maxTropHull (Set.range v)` where every `λ ∈ (1 / 2, 1)`
  (in particular `λ = 3 / 4`) has a regularized minimum not minimizing `h`, whereas
  `λ ∈ (0, 1 / (n - 1))` holds for all `Nontrivial` finite `ι`
  (`Papers.arxiv_2307_04465.isMinOn_symmFermatWeberObj_of_isMinOn_add_lpGauge_one`).
-/

public section

namespace Papers.arxiv_2307_04465

open Filter Set Topology PaperLib.Tropical
open scoped BigOperators NNReal Pointwise RealInnerProductSpace

/-! ### 1. Euclidean Transport on `ProjTorus ι` -/

section EuclideanTransport

variable {ι : Type*} [Fintype ι]

/-- Global minimality on `ProjTorus ι` transports across `projTorusZeroSumEquiv`. -/
theorem isMinOn_projTorus_iff_zeroSum [Nonempty ι] {f : ProjTorus ι → ℝ} {u : ProjTorus ι} :
    IsMinOn f Set.univ u ↔
      IsMinOn (fun z : zeroSumSubmodule ι ↦ f (projTorusZeroSumEquiv.symm z)) Set.univ
        (projTorusZeroSumEquiv u) := by
  simp only [isMinOn_iff, Set.mem_univ, forall_const]
  refine ⟨fun h z ↦ ?_, fun h x ↦ ?_⟩
  · rw [projTorusZeroSumEquiv.symm_apply_apply]; exact h _
  · have h' := h (projTorusZeroSumEquiv x)
    rwa [projTorusZeroSumEquiv.symm_apply_apply, projTorusZeroSumEquiv.symm_apply_apply] at h'

private lemma inner_projTorusZeroSumEquiv_sub [Nonempty ι] (x x' : ι → ℝ)
    (y : zeroSumSubmodule ι) :
    inner ℝ (projTorusZeroSumEquiv (projTorusMk x' - projTorusMk x)) y =
      inner ℝ (WithLp.toLp 2 x' - WithLp.toLp 2 x) (y : EuclideanSpace ℝ ι) := by
  have hy_sum : ∑ i : ι, (y : EuclideanSpace ℝ ι) i = 0 := mem_zeroSumSubmodule_iff.mp y.2
  rw [← map_sub, Submodule.coe_inner, projTorusZeroSumEquiv_apply,
    EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial, PiLp.sub_apply, Pi.sub_apply]
  have hsum : ∑ i : ι, (y : EuclideanSpace ℝ ι) i *
      ((x' i - x i) - (∑ j, (x' j - x j)) / (Fintype.card ι : ℝ)) =
      ∑ i : ι, (y : EuclideanSpace ℝ ι) i * (x' i - x i) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hy_sum, zero_mul, sub_zero]
  simpa [mul_comm] using hsum

/-- Subdifferential identification between a function `f : ProjTorus ι → ℝ` pulled back to
`zeroSumSubmodule ι` and its lift `w ↦ f (projTorusMk (WithLp.ofLp w))` on
`EuclideanSpace ℝ ι`. -/
theorem mem_subdifferential_zeroSum_iff_mem_subdifferential_euclidean [Nonempty ι]
    (f : ProjTorus ι → ℝ) (x : ι → ℝ) (y : zeroSumSubmodule ι) :
    y ∈ TauCeti.subdifferential (innerₗ (zeroSumSubmodule ι))
        (fun z ↦ (f (projTorusZeroSumEquiv.symm z) : EReal))
        (projTorusZeroSumEquiv (projTorusMk x)) ↔
      (y : EuclideanSpace ℝ ι) ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι))
        (fun w ↦ (f (projTorusMk (WithLp.ofLp w)) : EReal)) (WithLp.toLp 2 x) := by
  rw [TauCeti.mem_subdifferential_coe_iff, TauCeti.mem_subdifferential_coe_iff]; constructor
  · intro h w; have h' := h (projTorusZeroSumEquiv (projTorusMk (WithLp.ofLp w)))
    rw [← map_sub, innerₗ_apply_apply, inner_projTorusZeroSumEquiv_sub x (WithLp.ofLp w) y,
      projTorusZeroSumEquiv.symm_apply_apply, projTorusZeroSumEquiv.symm_apply_apply] at h'
    rw [innerₗ_apply_apply]; exact h'
  · intro h z; set x' : ι → ℝ := WithLp.ofLp (z : EuclideanSpace ℝ ι)
    have h' := h (z : EuclideanSpace ℝ ι); rw [innerₗ_apply_apply] at h'
    have hz_eq : projTorusZeroSumEquiv (projTorusMk x') = z := by
      rw [← projTorusZeroSumEquiv_symm_apply z, projTorusZeroSumEquiv.apply_symm_apply]
    have hinner_eq : inner ℝ (z - projTorusZeroSumEquiv (projTorusMk x)) y =
        inner ℝ ((z : EuclideanSpace ℝ ι) - WithLp.toLp 2 x) (y : EuclideanSpace ℝ ι) := by
      conv_lhs => rw [← hz_eq, ← map_sub, inner_projTorusZeroSumEquiv_sub x x' y]
    rw [projTorusZeroSumEquiv.symm_apply_apply, projTorusZeroSumEquiv_symm_apply,
      innerₗ_apply_apply, hinner_eq]; exact h'

/-- Every subgradient of a constant-shift-invariant lift `w ↦ f (projTorusMk (WithLp.ofLp w))` on
`EuclideanSpace ℝ ι` lies in the zero-sum hyperplane `zeroSumSubmodule ι`. -/
theorem mem_zeroSumSubmodule_of_mem_subdifferential_lift (f : ProjTorus ι → ℝ)
    {w g : EuclideanSpace ℝ ι} (hg : g ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι))
      (fun z ↦ (f (projTorusMk (WithLp.ofLp z)) : EReal)) w) : g ∈ zeroSumSubmodule ι := by
  rw [mem_zeroSumSubmodule_iff]; rw [TauCeti.mem_subdifferential_coe_iff] at hg
  have hstep (c : ℝ) : c * ∑ i : ι, g i ≤ 0 := by
    have h1 := hg (w + WithLp.toLp 2 (c • (1 : ι → ℝ)))
    have hval : f (projTorusMk (WithLp.ofLp (w + WithLp.toLp 2 (c • (1 : ι → ℝ))))) =
        f (projTorusMk (WithLp.ofLp w)) := by
      congr 1; change projTorusMk (WithLp.ofLp w + c • (1 : ι → ℝ)) = _
      rw [projTorusMk_add_smul_one]
    rw [hval, add_sub_cancel_left, innerₗ_apply_apply,
      EuclideanSpace.inner_eq_star_dotProduct] at h1
    simp only [dotProduct, star_trivial, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] at h1
    rw [← Finset.sum_mul, mul_comm] at h1; linarith
  exact le_antisymm (by simpa using hstep 1) (by linarith [hstep (-1)])

/-- Exact equality between the subdifferential of the lift on `EuclideanSpace ℝ ι` and the
embedding of the subdifferential on `zeroSumSubmodule ι`. -/
theorem subdifferential_lift_eq_image_zeroSum [Nonempty ι] (f : ProjTorus ι → ℝ) (x : ι → ℝ) :
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι))
        (fun w ↦ (f (projTorusMk (WithLp.ofLp w)) : EReal)) (WithLp.toLp 2 x) =
      Subtype.val '' TauCeti.subdifferential (innerₗ (zeroSumSubmodule ι))
        (fun z ↦ (f (projTorusZeroSumEquiv.symm z) : EReal))
        (projTorusZeroSumEquiv (projTorusMk x)) := by
  ext g; refine ⟨fun hg ↦ ?_, fun ⟨y, hy, hy_eq⟩ ↦ hy_eq ▸
    (mem_subdifferential_zeroSum_iff_mem_subdifferential_euclidean f x y).mp hy⟩
  have hmem := mem_zeroSumSubmodule_of_mem_subdifferential_lift f hg
  exact ⟨⟨g, hmem⟩,
    (mem_subdifferential_zeroSum_iff_mem_subdifferential_euclidean f x ⟨g, hmem⟩).mpr hg, rfl⟩

end EuclideanTransport

/-! ### 2. Symmetric Tropical Fermat–Weber Objective and Dual `L¹` Gauge -/

section SymmFermatWeber

private noncomputable def diffCoord {ι : Type*} (i j : ι) : ProjTorus ι →ₗ[ℝ] ℝ :=
  (constLine ι).liftQ
    { toFun := fun x ↦ x i - x j
      map_add' := fun _ _ ↦ by simp only [Pi.add_apply]; ring
      map_smul' := fun _ _ ↦ by simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]; ring }
    (fun _ hx ↦ by obtain ⟨_, rfl⟩ := mem_constLine_iff.mp hx; simp)

private lemma diffCoord_projTorusMk {ι : Type*} (i j : ι) (x : ι → ℝ) :
    diffCoord i j (projTorusMk x) = x i - x j := by
  rw [projTorusMk_def, diffCoord, Submodule.mkQ_apply, Submodule.liftQ_apply]; rfl

variable {ι κ : Type*} [Fintype ι] [Nonempty ι]

/-- The symmetric tropical Fermat–Weber objective `x ↦ ∑ k, symmDist (v k) x` on
`ProjTorus ι`. -/
noncomputable def symmFermatWeberObj [Fintype κ] (v : κ → ProjTorus ι) (x : ProjTorus ι) : ℝ :=
  ∑ k, symmDist (v k) x

/-- Definitional expansion of `Papers.arxiv_2307_04465.symmFermatWeberObj`. -/
theorem symmFermatWeberObj_def [Fintype κ] (v : κ → ProjTorus ι) (x : ProjTorus ι) :
    symmFermatWeberObj v x = ∑ k, symmDist (v k) x := by rfl

/-- Every symmetric tropical distance function `x ↦ symmDist v₀ x` on `ProjTorus ι` is a
polyhedral affine maximum. -/
theorem isPolyhedralAffineMax_symmDist (v₀ : ProjTorus ι) :
    IsPolyhedralAffineMax (fun x : ProjTorus ι ↦ symmDist v₀ x) := by
  classical
  obtain ⟨y₀, rfl⟩ := projTorusMk_surjective v₀
  have hcard : 0 < Fintype.card (ι × ι) := Fintype.card_pos
  let e : ι × ι ≃ Fin ((Fintype.card (ι × ι) - 1) + 1) :=
    (Fintype.equivFin (ι × ι)).trans (finCongr (Nat.sub_add_cancel hcard).symm)
  refine isPolyhedralAffineMax_iff.mpr ⟨Fintype.card (ι × ι) - 1,
    fun k ↦ diffCoord (e.symm k).1 (e.symm k).2,
    fun k ↦ -(y₀ (e.symm k).1 - y₀ (e.symm k).2), fun x ↦ ?_⟩
  obtain ⟨x', rfl⟩ := projTorusMk_surjective x; dsimp only; rw [symmDist_projTorusMk]
  refine le_antisymm ?_ (Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ ?_)
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (x' - y₀)
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (x' - y₀); rw [hi₀, hj₀]
    refine le_trans (le_of_eq ?_) (Finset.le_sup' (fun k ↦
      diffCoord (e.symm k).1 (e.symm k).2 (projTorusMk x') +
        -(y₀ (e.symm k).1 - y₀ (e.symm k).2)) (Finset.mem_univ (e (i₀, j₀))))
    simp only [Equiv.symm_apply_apply, diffCoord_projTorusMk, Pi.sub_apply]; ring
  · rw [diffCoord_projTorusMk]
    have hhi := Finset.le_sup' (x' - y₀) (Finset.mem_univ (e.symm k).1)
    have hlo := Finset.inf'_le (x' - y₀) (Finset.mem_univ (e.symm k).2)
    simp only [Pi.sub_apply] at hhi hlo; linarith

/-- The symmetric tropical Fermat–Weber objective `symmFermatWeberObj v` is a polyhedral affine
maximum on `ProjTorus ι`. -/
theorem isPolyhedralAffineMax_symmFermatWeberObj [Fintype κ] (v : κ → ProjTorus ι) :
    IsPolyhedralAffineMax (symmFermatWeberObj v) := by
  change IsPolyhedralAffineMax (fun x ↦ ∑ k, symmDist (v k) x)
  exact IsPolyhedralAffineMax.finset_sum Finset.univ
    fun k _ ↦ isPolyhedralAffineMax_symmDist (v k)

/-- Pulling `symmFermatWeberObj v` back to the Euclidean zero-sum hyperplane `zeroSumSubmodule ι`
yields a polyhedral convex function. -/
theorem isPolyhedralConvexFun_symmFermatWeberObj_zeroSum [Fintype κ] (v : κ → ProjTorus ι) :
    IsPolyhedralConvexFun
      (fun z : zeroSumSubmodule ι ↦ symmFermatWeberObj v (projTorusZeroSumEquiv.symm z)) :=
  isPolyhedralAffineMax_iff_isPolyhedralConvexFun.mp
    ((isPolyhedralAffineMax_symmFermatWeberObj v).comp_linearMap
      projTorusZeroSumEquiv.symm.toLinearMap)

end SymmFermatWeber

section DualGaugeZeroSum

variable {ι : Type*} [Fintype ι]

private lemma lpGauge_one_zeroSum_eq_sum [Nonempty ι] (z : zeroSumSubmodule ι) :
    lpGauge 1 (projTorusZeroSumEquiv.symm z) = ∑ i : ι, ((z : EuclideanSpace ℝ ι) i -
      Finset.univ.inf' Finset.univ_nonempty (WithLp.ofLp (z : EuclideanSpace ℝ ι))) := by
  rw [projTorusZeroSumEquiv_symm_apply, lpGauge_one_eq_asymDist, asymDist_def, sub_zero,
    simplexGauge_projTorusMk]; simp [Finset.sum_sub_distrib]

private lemma norm_projTorusZeroSumEquiv_le [Nonempty ι] (x : ProjTorus ι) :
    ‖projTorusZeroSumEquiv x‖ ≤ Real.sqrt (Fintype.card ι : ℝ) * symmDist 0 x := by
  set z : zeroSumSubmodule ι := projTorusZeroSumEquiv x
  have hz_sum : ∑ i : ι, (z : EuclideanSpace ℝ ι) i = 0 := mem_zeroSumSubmodule_iff.mp z.2
  have hsymm_eq : symmDist 0 x =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (z : EuclideanSpace ℝ ι) i) -
      Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (z : EuclideanSpace ℝ ι) i) := by
    conv_lhs => rw [← projTorusZeroSumEquiv.symm_apply_apply x, projTorusZeroSumEquiv_symm_apply,
      ← map_zero projTorusMk, symmDist_projTorusMk]
    simp [z]
  have hinf_le0 :
      Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (z : EuclideanSpace ℝ ι) i) ≤ 0 := by
    by_contra hpos; push Not at hpos
    linarith [Finset.sum_pos (fun i _ ↦ hpos.trans_le (Finset.inf'_le _ (Finset.mem_univ i)))
      Finset.univ_nonempty]
  have h0_le_sup :
      0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (z : EuclideanSpace ℝ ι) i) := by
    by_contra hneg; push Not at hneg
    linarith [Finset.sum_neg (fun i _ ↦ (Finset.le_sup' _ (Finset.mem_univ i)).trans_lt hneg)
      Finset.univ_nonempty]
  have hcoord_abs : ∀ i : ι, |(z : EuclideanSpace ℝ ι) i| ≤ symmDist 0 x := fun i ↦ abs_le.mpr
    ⟨by linarith [Finset.inf'_le (fun j ↦ (z : EuclideanSpace ℝ ι) j) (Finset.mem_univ i)],
     by linarith [Finset.le_sup' (fun j ↦ (z : EuclideanSpace ℝ ι) j) (Finset.mem_univ i)]⟩
  have hnorm_sq : ‖z‖ ^ 2 ≤ (Fintype.card ι : ℝ) * symmDist 0 x ^ 2 := by
    change ‖(z : EuclideanSpace ℝ ι)‖ ^ 2 ≤ _; rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : ι, ‖(z : EuclideanSpace ℝ ι) i‖ ^ 2
        ≤ ∑ _i : ι, symmDist 0 x ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord_abs i) 2
      _ = (Fintype.card ι : ℝ) * symmDist 0 x ^ 2 := by simp
  exact (Real.le_sqrt_of_sq_le hnorm_sq).trans_eq
    (by rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (symmDist_nonneg 0 x)])

/-- The unit sublevel set of `lpGauge 1 ∘ projTorusZeroSumEquiv.symm` on `zeroSumSubmodule ι` is
bounded. -/
theorem isBounded_sublevel_lpGauge_one_zeroSum [Nonempty ι] : Bornology.IsBounded
    {z : zeroSumSubmodule ι | lpGauge 1 (projTorusZeroSumEquiv.symm z) ≤ 1} := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : zeroSumSubmodule ι)]
  refine ⟨Real.sqrt (Fintype.card ι : ℝ), fun z hz ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hle_lp : symmDist 0 (projTorusZeroSumEquiv.symm z) ≤
      lpGauge 1 (projTorusZeroSumEquiv.symm z) := by
    rw [lpGauge_one_zeroSum_eq_sum]
    conv_lhs => rw [projTorusZeroSumEquiv_symm_apply, ← map_zero projTorusMk, symmDist_projTorusMk]
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (WithLp.ofLp (z : EuclideanSpace ℝ ι) - 0)
    rw [show Finset.univ.sup' Finset.univ_nonempty (WithLp.ofLp (z : EuclideanSpace ℝ ι) - 0) =
        (z : EuclideanSpace ℝ ι) i₀ by simpa using hi₀,
      show Finset.univ.inf' Finset.univ_nonempty (WithLp.ofLp (z : EuclideanSpace ℝ ι) - 0) =
        Finset.univ.inf' Finset.univ_nonempty (WithLp.ofLp (z : EuclideanSpace ℝ ι)) by
        congr 1; ext i; simp]
    exact Finset.single_le_sum (fun j _ ↦ sub_nonneg.mpr
      (Finset.inf'_le (WithLp.ofLp (z : EuclideanSpace ℝ ι)) (Finset.mem_univ j)))
      (Finset.mem_univ i₀)
  rw [← projTorusZeroSumEquiv.apply_symm_apply z]
  exact (norm_projTorusZeroSumEquiv_le _).trans (by
    nlinarith [hle_lp.trans hz, Real.sqrt_nonneg (Fintype.card ι : ℝ)])

/-- Explicit supremum formula on `zeroSumSubmodule ι` for the dual gauge of `lpGauge 1`:
`dualGauge (lpGauge 1 ∘ projTorusZeroSumEquiv.symm) y = sup'_i (y i)`. -/
theorem dualGauge_lpGauge_one_zeroSum_eq_sup' [Nontrivial ι] (y : zeroSumSubmodule ι) :
    dualGauge (fun z : zeroSumSubmodule ι ↦ lpGauge 1 (projTorusZeroSumEquiv.symm z)) y =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ (y : EuclideanSpace ℝ ι) i := by
  classical
  let _ : Nonempty ι := inferInstance
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ (y : EuclideanSpace ℝ ι) i
  have hy_sum : ∑ i : ι, (y : EuclideanSpace ℝ ι) i = 0 := mem_zeroSumSubmodule_iff.mp y.2
  have hM_nonneg : 0 ≤ M := by
    by_contra hneg; push Not at hneg
    linarith [Finset.sum_neg (fun i _ ↦ (Finset.le_sup' (fun j ↦
      (y : EuclideanSpace ℝ ι) j) (Finset.mem_univ i)).trans_lt hneg) Finset.univ_nonempty]
  have hle_M : ∀ z : zeroSumSubmodule ι,
      lpGauge 1 (projTorusZeroSumEquiv.symm z) ≤ 1 → inner ℝ z y ≤ M := fun z hz ↦ by
    set x : ι → ℝ := WithLp.ofLp (z : EuclideanSpace ℝ ι)
    set m : ℝ := Finset.univ.inf' Finset.univ_nonempty x
    rw [show inner ℝ z y = ∑ i : ι, (x i - m) * (y : EuclideanSpace ℝ ι) i by
      rw [Submodule.coe_inner, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial, x]
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hy_sum, mul_zero, sub_zero]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _]
    calc ∑ i : ι, (x i - m) * (y : EuclideanSpace ℝ ι) i
        ≤ ∑ i : ι, (x i - m) * M := Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun j ↦ (y : EuclideanSpace ℝ ι) j) (Finset.mem_univ i))
            (sub_nonneg.mpr (Finset.inf'_le x (Finset.mem_univ i)))
      _ = (∑ i : ι, (x i - m)) * M := (Finset.sum_mul _ _ _).symm
      _ ≤ M := by nlinarith [(lpGauge_one_zeroSum_eq_sum z).symm ▸ hz, hM_nonneg]
  rw [dualGauge_def]
  refine le_antisymm
    (csSup_le ⟨0, ⟨0, by simp, inner_zero_left y⟩⟩ fun _ ⟨z, hz, hEq⟩ ↦ hEq ▸ hle_M z hz) ?_
  obtain ⟨i₀, _, hi₀⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty fun i ↦ (y : EuclideanSpace ℝ ι) i
  let e₀ : ι → ℝ := fun i ↦ if i = i₀ then 1 else 0
  let u : zeroSumSubmodule ι := projTorusZeroSumEquiv (projTorusMk e₀)
  have hu_mem : lpGauge 1 (projTorusZeroSumEquiv.symm u) ≤ 1 := by
    rw [projTorusZeroSumEquiv.symm_apply_apply, lpGauge_one_eq_asymDist, ← map_zero projTorusMk,
      asymDist_projTorusMk]
    obtain ⟨j₀, hj₀⟩ := exists_ne i₀
    rw [show Finset.univ.inf' Finset.univ_nonempty (e₀ - 0) = 0 from le_antisymm
        ((Finset.inf'_le (e₀ - 0) (Finset.mem_univ j₀)).trans_eq (by simp [e₀, hj₀]))
        (Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ by
          dsimp only [Pi.sub_apply, Pi.zero_apply, e₀]; split_ifs <;> norm_num),
      mul_zero, sub_zero]; simp [e₀]
  have hu_inner : inner ℝ u y = M := by
    rw [Submodule.coe_inner, projTorusZeroSumEquiv_apply, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial]
    have hsum_e₀ : ∑ i : ι, (y : EuclideanSpace ℝ ι) i *
          (e₀ i - (∑ j, e₀ j) / (Fintype.card ι : ℝ)) =
        ∑ i : ι, (y : EuclideanSpace ℝ ι) i * e₀ i := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hy_sum, zero_mul, sub_zero]
    rw [show (∑ i : ι, (y : EuclideanSpace ℝ ι) i *
        (WithLp.toLp 2 fun k ↦ e₀ k - (∑ j, e₀ j) / (Fintype.card ι : ℝ)) i) =
        ∑ i : ι, (y : EuclideanSpace ℝ ι) i * e₀ i from hsum_e₀,
      Finset.sum_eq_single_of_mem i₀ (Finset.mem_univ i₀)]
    · simp only [e₀, ↓reduceIte, mul_one]; exact hi₀.symm
    · intro i _ hi; simp [e₀, hi]
  exact le_csSup ⟨M, fun _ ⟨z, hz, hEq⟩ ↦ hEq ▸ hle_M z hz⟩ ⟨u, hu_mem, hu_inner⟩

/-- Exact dual-gauge identity on `zeroSumSubmodule ι`:
`dualGauge (lpGauge 1 ∘ projTorusZeroSumEquiv.symm) y =
lpGauge 1 (-projTorusZeroSumEquiv.symm y) / card ι`. -/
theorem dualGauge_lpGauge_one_zeroSum [Nontrivial ι] (y : zeroSumSubmodule ι) : dualGauge
    (fun z : zeroSumSubmodule ι ↦ lpGauge 1 (projTorusZeroSumEquiv.symm z)) y =
    lpGauge 1 (-projTorusZeroSumEquiv.symm y) / (Fintype.card ι : ℝ) := by
  let _ : Nonempty ι := inferInstance
  rw [dualGauge_lpGauge_one_zeroSum_eq_sup', projTorusZeroSumEquiv_symm_apply, ← map_neg,
    lpGauge_one_eq_asymDist, ← map_zero projTorusMk, asymDist_projTorusMk]
  have hy_sum : ∑ i : ι, (y : EuclideanSpace ℝ ι) i = 0 := mem_zeroSumSubmodule_iff.mp y.2
  have hsum_neg : ∑ i : ι, ((-WithLp.ofLp (y : EuclideanSpace ℝ ι)) i - (0 : ι → ℝ) i) = 0 := by
    simp only [Pi.neg_apply, Pi.zero_apply, sub_zero, Finset.sum_neg_distrib]
    linarith [show ∑ i : ι, (y : EuclideanSpace ℝ ι) i = 0 from hy_sum]
  have hinf_neg :
      Finset.univ.inf' Finset.univ_nonempty (-WithLp.ofLp (y : EuclideanSpace ℝ ι) - 0) =
        -Finset.univ.sup' Finset.univ_nonempty fun i ↦ (y : EuclideanSpace ℝ ι) i := by
    refine le_antisymm ?_ (Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_)
    · obtain ⟨i₀, _, hi₀⟩ :=
        Finset.exists_mem_eq_sup' Finset.univ_nonempty fun i ↦ (y : EuclideanSpace ℝ ι) i
      rw [hi₀]; exact (Finset.inf'_le _ (Finset.mem_univ i₀)).trans_eq (by simp)
    · simp only [sub_zero, Pi.neg_apply, neg_le_neg_iff]
      exact Finset.le_sup' (fun j ↦ (y : EuclideanSpace ℝ ι) j) (Finset.mem_univ i)
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [hsum_neg, hinf_neg]; field_simp [hcard]; ring

/-- On integer lattice points `y ∈ zeroSumSubmodule ι ∩ ℤ^ι`, the dual gauge of `lpGauge 1` takes
integer values. -/
theorem dualGauge_lpGauge_one_zeroSum_mem_range_intCast [Nontrivial ι] (y : zeroSumSubmodule ι)
    (hy_int : ∀ i : ι, (y : EuclideanSpace ℝ ι) i ∈ Set.range (Int.cast : ℤ → ℝ)) :
    dualGauge (fun z : zeroSumSubmodule ι ↦ lpGauge 1 (projTorusZeroSumEquiv.symm z)) y ∈
      Set.range (Int.cast : ℤ → ℝ) := by
  let _ : Nonempty ι := inferInstance; rw [dualGauge_lpGauge_one_zeroSum_eq_sup']
  obtain ⟨i₀, _, hi₀⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty fun i ↦ (y : EuclideanSpace ℝ ι) i
  exact hi₀ ▸ hy_int i₀

end DualGaugeZeroSum

/-! ### 3. Counterexample and Sharp Quantitative Threshold -/

section Counterexample

private lemma canonCoord_fin3_eq {x : Fin 3 → ℝ} (hx : ∀ i, 0 ≤ x i) {i₀ : Fin 3}
    (hi₀ : x i₀ = 0) : canonCoord (projTorusMk x) = x :=
  canonCoord_projTorusMk_eq_self (mem_orthantBoundary_iff.mpr ⟨hx, i₀, hi₀⟩)

private lemma symmDist_fin3_eq (x y : Fin 3 → ℝ) {i₀ j₀ : Fin 3}
    (hi₀ : ∀ i, (y - x) i ≤ (y - x) i₀) (hj₀ : ∀ i, (y - x) j₀ ≤ (y - x) i) :
    symmDist (projTorusMk x) (projTorusMk y) = (y - x) i₀ - (y - x) j₀ := by
  rw [symmDist_projTorusMk,
    le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ hi₀ i)
      (Finset.le_sup' (y - x) (Finset.mem_univ i₀)),
    le_antisymm (Finset.inf'_le (y - x) (Finset.mem_univ j₀))
      (Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ hj₀ i)]

private lemma isCompact_sublevel_symmFW_fin3 (v : Fin 3 → ProjTorus (Fin 3))
    (hv1 : v 1 = 0) (v₀ : ProjTorus (Fin 3)) {lam : ℝ} (hlam_pos : 0 < lam) :
    let obj : ProjTorus (Fin 3) → ℝ := fun x ↦ symmFermatWeberObj v x + lam * lpGauge 1 (x - v₀)
    IsCompact {x | obj x ≤ obj v₀} := by
  intro obj
  have hobj_cont : Continuous obj := (continuous_finsetSum Finset.univ fun k _ ↦
    continuous_symmDist.comp (continuous_const.prodMk continuous_id)).add (continuous_const.mul
      ((continuous_lpGauge (p := 1)).comp (continuous_id.sub continuous_const)))
  let S : Set (ProjTorus (Fin 3)) := {x | obj x ≤ obj v₀}
  have hS_bdd : Bornology.IsBounded (projTorusZeroSumEquiv '' S) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : zeroSumSubmodule (Fin 3))]
    refine ⟨Real.sqrt 3 * (obj v₀ + 1), fun z ⟨x, hx, hzx⟩ ↦ ?_⟩
    rw [← hzx, Metric.mem_closedBall, dist_zero_right]
    have hx_le : symmDist 0 x ≤ obj v₀ := by
      have h1 : symmDist 0 x ≤ symmFermatWeberObj v x := by
        rw [symmFermatWeberObj_def, Fin.sum_univ_three, hv1]
        linarith [symmDist_nonneg (v 0) x, symmDist_nonneg (v 2) x]
      have hx' : obj x ≤ obj v₀ := hx
      have hnn : 0 ≤ lam * lpGauge 1 (x - v₀) := mul_nonneg hlam_pos.le (lpGauge_nonneg 1 _)
      dsimp only [obj] at hx'; linarith
    exact (by simpa using norm_projTorusZeroSumEquiv_le x :
      ‖projTorusZeroSumEquiv x‖ ≤ Real.sqrt 3 * symmDist 0 x).trans
      (mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _))
  have hcomp_img := Metric.isCompact_of_isClosed_isBounded
    (projTorusZeroSumEquiv.toHomeomorph.isClosed_image.mpr (isClosed_le hobj_cont continuous_const))
    hS_bdd
  have hpre : projTorusZeroSumEquiv.symm '' (projTorusZeroSumEquiv '' S) = S := by
    ext x; refine ⟨fun ⟨z, ⟨a, _, hza⟩, hzx⟩ ↦ by rwa [← hzx, ← hza,
      projTorusZeroSumEquiv.symm_apply_apply], fun hx ↦ ⟨projTorusZeroSumEquiv x, ⟨x, hx, rfl⟩,
      projTorusZeroSumEquiv.symm_apply_apply x⟩⟩
  change IsCompact S; rw [← hpre]; exact hcomp_img.image projTorusZeroSumEquiv.symm.continuous

/-- **Statement-discrepancy counterexample** for lines 1511–1512 of `arXiv:2307.04465v1`:
on `ProjTorus (Fin 3)` with three pairwise distinct sites `v 0 = ![-1, 0, 0]`, `v 1 = 0`,
`v 2 = ![1, 0, 0]` and kernel `v₀ = v 2 ∈ maxTropHull (Set.range v)`, `0` is the unique global
minimizer of `symmFermatWeberObj v`, yet for every `lam ∈ Set.Ioo (1 / 2 : ℝ) 1` (in
particular `lam = 3 / 4 ∈ Set.Ioo 0 1`), `v₀` strictly outperforms `0` and the regularized
objective `symmFermatWeberObj v x + lam * lpGauge 1 (x - v₀)` attains a global minimum `m` that
does not minimize `symmFermatWeberObj v`. -/
theorem exists_symmFW_reg_min_not_min_in_unit_interval :
    let v : Fin 3 → ProjTorus (Fin 3) :=
      ![projTorusMk ![-1, 0, 0], 0, projTorusMk ![1, 0, 0]]
    let v₀ : ProjTorus (Fin 3) := v 2
    Function.Injective v ∧ v₀ ∈ maxTropHull (Set.range v) ∧
    (∀ x : ProjTorus (Fin 3), IsMinOn (symmFermatWeberObj v) Set.univ x ↔ x = 0) ∧
    (∀ lam ∈ Set.Ioo (1 / 2 : ℝ) 1, symmFermatWeberObj v v₀ + lam * lpGauge 1 (v₀ - v₀) <
        symmFermatWeberObj v 0 + lam * lpGauge 1 (0 - v₀) ∧ ∃ m : ProjTorus (Fin 3),
        IsMinOn (fun x ↦ symmFermatWeberObj v x + lam * lpGauge 1 (x - v₀)) Set.univ m ∧
        ¬ IsMinOn (symmFermatWeberObj v) Set.univ m) ∧
    (∃ m : ProjTorus (Fin 3), (3 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      IsMinOn (fun x ↦ symmFermatWeberObj v x + (3 / 4 : ℝ) * lpGauge 1 (x - v₀)) Set.univ m ∧
      ¬ IsMinOn (symmFermatWeberObj v) Set.univ m) := by
  intro v v₀; have hv0 : v 0 = projTorusMk ![-1, 0, 0] := rfl
  have hv1 : v 1 = 0 := rfl; have hv2 : v 2 = projTorusMk ![1, 0, 0] := rfl
  have hzero_mk : (0 : ProjTorus (Fin 3)) = projTorusMk ![0, 0, 0] := by
    rw [← map_zero projTorusMk]; congr 1; ext i; fin_cases i <;> rfl
  have hv_inj : Function.Injective v := by
    have hv0_c : canonCoord (v 0) = ![0, 1, 1] := by
      have hEq : v 0 = projTorusMk ![0, 1, 1] := by
        rw [hv0]; exact projTorusMk_eq_iff.mpr ⟨-1, by ext i; fin_cases i <;> norm_num⟩
      rw [hEq]; exact canonCoord_fin3_eq (fun i ↦ by fin_cases i <;> norm_num) (i₀ := 0) rfl
    have hv1_c : canonCoord (v 1) = ![0, 0, 0] := by
      rw [hv1, canonCoord_zero]; ext i; fin_cases i <;> rfl
    have hv2_c : canonCoord (v 2) = ![1, 0, 0] :=
      canonCoord_fin3_eq (fun i ↦ by fin_cases i <;> norm_num) (i₀ := 1) rfl
    exact fun i j hij ↦ by
      have hcoord := congrArg canonCoord hij
      fin_cases i <;> fin_cases j <;> simp [hv0_c, hv1_c, hv2_c] at hcoord ⊢
  have hd02 : symmDist (v 0) (v 2) = 2 := by
    rw [hv0, hv2, symmDist_fin3_eq _ _ (i₀ := 0) (j₀ := 1) (fun i ↦ by fin_cases i <;> norm_num)
      (fun i ↦ by fin_cases i <;> norm_num)]; norm_num
  have hd21 : symmDist (v 2) 0 = 1 := by
    rw [hv2, hzero_mk, symmDist_fin3_eq _ _ (i₀ := 1) (j₀ := 0)
      (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ by fin_cases i <;> norm_num)]; norm_num
  have hd01 : symmDist (v 0) 0 = 1 := by
    rw [hv0, hzero_mk, symmDist_fin3_eq _ _ (i₀ := 0) (j₀ := 1)
      (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ by fin_cases i <;> norm_num)]; norm_num
  have hH0 : symmFermatWeberObj v 0 = 2 := by
    rw [symmFermatWeberObj_def, Fin.sum_univ_three, hv1, symmDist_self]; linarith
  have hHv₀ : symmFermatWeberObj v v₀ = 3 := by
    rw [symmFermatWeberObj_def, Fin.sum_univ_three]
    have h12 : symmDist (v 1) (v 2) = 1 := by rw [hv1, symmDist_comm, hd21]
    change symmDist (v 0) (v 2) + symmDist (v 1) (v 2) + symmDist (v 2) (v 2) = 3
    rw [hd02, h12, symmDist_self]; norm_num
  have hmin0 : ∀ x : ProjTorus (Fin 3),
      IsMinOn (symmFermatWeberObj v) Set.univ x ↔ x = 0 := fun x ↦ by
    have hlower (z : ProjTorus (Fin 3)) : 2 + symmDist 0 z ≤ symmFermatWeberObj v z := by
      rw [symmFermatWeberObj_def, Fin.sum_univ_three]
      have htri := symmDist_triangle (v 0) z (v 2); rw [symmDist_comm z (v 2)] at htri
      rw [hv1] at *; linarith
    refine ⟨fun hx ↦ ?_, fun hx ↦ by
      rw [hx, isMinOn_iff]; intro z _; linarith [hlower z, symmDist_nonneg 0 z, hH0]⟩
    by_contra hx0; have := symmDist_pos_of_ne (Ne.symm hx0)
    have hle : symmFermatWeberObj v x ≤ symmFermatWeberObj v 0 := hx (Set.mem_univ 0)
    linarith [hlower x, hH0]
  have hgauge_0v₀ : lpGauge 1 (0 - v₀) = 2 := by
    have hneg_v₀ : 0 - v₀ = projTorusMk ![0, 1, 1] := by
      rw [zero_sub, show v₀ = projTorusMk ![1, 0, 0] from rfl, ← map_neg]
      exact projTorusMk_eq_iff.mpr ⟨-1, by ext i; fin_cases i <;> norm_num⟩
    rw [hneg_v₀, lpGauge_one_eq_asymDist, asymDist_def, sub_zero, simplexGauge_def,
      canonCoord_fin3_eq (fun i ↦ by fin_cases i <;> norm_num) (i₀ := 0) rfl, Fin.sum_univ_three]
    norm_num
  have hmain : ∀ lam ∈ Set.Ioo (1 / 2 : ℝ) 1,
      symmFermatWeberObj v v₀ + lam * lpGauge 1 (v₀ - v₀) <
        symmFermatWeberObj v 0 + lam * lpGauge 1 (0 - v₀) ∧
      ∃ m : ProjTorus (Fin 3),
        IsMinOn (fun x ↦ symmFermatWeberObj v x + lam * lpGauge 1 (x - v₀)) Set.univ m ∧
        ¬ IsMinOn (symmFermatWeberObj v) Set.univ m := fun lam hlam ↦ by
    have hstrict : symmFermatWeberObj v v₀ + lam * lpGauge 1 (v₀ - v₀) <
        symmFermatWeberObj v 0 + lam * lpGauge 1 (0 - v₀) := by
      rw [sub_self, lpGauge_zero, mul_zero, add_zero, hHv₀, hH0, hgauge_0v₀]; linarith [hlam.1]
    let obj : ProjTorus (Fin 3) → ℝ := fun x ↦ symmFermatWeberObj v x + lam * lpGauge 1 (x - v₀)
    have hobj_cont : Continuous obj := (continuous_finsetSum Finset.univ fun k _ ↦
      continuous_symmDist.comp (continuous_const.prodMk continuous_id)).add
      (continuous_const.mul ((continuous_lpGauge (p := 1)).comp
        (continuous_id.sub continuous_const)))
    obtain ⟨m, _, hm_min⟩ :=
      (isCompact_sublevel_symmFW_fin3 v hv1 v₀ (by linarith [hlam.1])).exists_isMinOn
        ⟨v₀, show obj v₀ ≤ obj v₀ from le_rfl⟩ hobj_cont.continuousOn
    have hm_glob : IsMinOn obj Set.univ m := fun z _ ↦
      if hz : obj z ≤ obj v₀ then hm_min hz else
        (hm_min (show obj v₀ ≤ obj v₀ from le_rfl)).trans (lt_of_not_ge hz).le
    refine ⟨hstrict, m, hm_glob, fun hmin_m ↦ ?_⟩
    have hm0 : m = 0 := (hmin0 m).mp hmin_m
    have hle : obj 0 ≤ obj v₀ := hm0 ▸ hm_glob (Set.mem_univ v₀)
    dsimp only [obj] at hle; linarith
  obtain ⟨_, m34, hm34_min, hm34_not⟩ := hmain (3 / 4) (by norm_num)
  exact ⟨hv_inj, subset_maxTropHull _ ⟨2, rfl⟩, hmin0, hmain,
    ⟨m34, by norm_num, hm34_min, hm34_not⟩⟩

end Counterexample

section RepairedQuantitative

private noncomputable def fwDirDeriv {ι κ : Type*} [Fintype κ]
    (A B : κ → Finset ι) (hA : ∀ r, (A r).Nonempty) (hB : ∀ r, (B r).Nonempty)
    (u : ι → ℝ) : ℝ := ∑ r : κ, ((B r).sup' (hB r) u - (A r).inf' (hA r) u)

private lemma inf'_ind_eq_ite {ι : Type*} [DecidableEq ι] (A S : Finset ι) (hA : A.Nonempty) :
    A.inf' hA (fun i ↦ if i ∈ S then (1 : ℝ) else 0) = if A ⊆ S then 1 else 0 := by
  split_ifs with h
  · exact le_antisymm (let ⟨i, hi⟩ := hA; (Finset.inf'_le _ hi).trans_eq (by simp [h hi]))
      (Finset.le_inf' hA _ fun i hi ↦ by simp [h hi])
  · rw [Finset.not_subset] at h; obtain ⟨i₀, hi₀A, hi₀S⟩ := h
    exact le_antisymm ((Finset.inf'_le _ hi₀A).trans_eq (by simp [hi₀S]))
      (Finset.le_inf' hA _ fun i _ ↦ by split_ifs <;> norm_num)

private lemma sup'_ind_eq_ite {ι : Type*} [DecidableEq ι] (B S : Finset ι) (hB : B.Nonempty) :
    B.sup' hB (fun j ↦ if j ∈ S then (1 : ℝ) else 0) = if ∃ j ∈ B, j ∈ S then 1 else 0 := by
  split_ifs with h
  · obtain ⟨j, hjB, hjS⟩ := h
    exact le_antisymm (Finset.sup'_le hB _ fun k _ ↦ by split_ifs <;> norm_num)
      ((Finset.le_sup' (fun k ↦ if k ∈ S then (1 : ℝ) else 0) hjB).trans_eq' (by simp [hjS]))
  · push Not at h; refine le_antisymm (Finset.sup'_le hB _ fun j hj ↦ by simp [h j hj]) ?_
    obtain ⟨j, hjB⟩ := hB
    exact (by split_ifs <;> norm_num : (0 : ℝ) ≤ if j ∈ S then 1 else 0).trans
      (Finset.le_sup' (fun k ↦ if k ∈ S then (1 : ℝ) else 0) hjB)

private lemma fwDirDeriv_le_symmFermatWeberObj_sub {ι κ : Type*} [Fintype ι] [Nontrivial ι]
    [Fintype κ] {xtilde : ι → ℝ} {vtilde : κ → ι → ℝ} {v : κ → ProjTorus ι}
    (hv : ∀ r, projTorusMk (vtilde r) = v r) {m : ProjTorus ι} (hm : projTorusMk xtilde = m)
    (A B : κ → Finset ι) (hA : ∀ r, (A r).Nonempty) (hB : ∀ r, (B r).Nonempty)
    (hA_eq : ∀ r, ∀ i ∈ A r, (xtilde - vtilde r) i =
      Finset.univ.sup' Finset.univ_nonempty (xtilde - vtilde r))
    (hB_eq : ∀ r, ∀ j ∈ B r, (xtilde - vtilde r) j =
      Finset.univ.inf' Finset.univ_nonempty (xtilde - vtilde r)) (u : ι → ℝ) :
    fwDirDeriv A B hA hB u ≤
      symmFermatWeberObj v (m - projTorusMk u) - symmFermatWeberObj v m := by
  let _ : Nonempty ι := inferInstance
  rw [fwDirDeriv, symmFermatWeberObj_def, symmFermatWeberObj_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  obtain ⟨i₀, hi₀_mem, hi₀_eq⟩ := Finset.exists_mem_eq_inf' (hA r) u
  obtain ⟨j₀, hj₀_mem, hj₀_eq⟩ := Finset.exists_mem_eq_sup' (hB r) u
  rw [← hv r, ← hm, ← map_sub, symmDist_projTorusMk, symmDist_projTorusMk, hi₀_eq, hj₀_eq]
  have h1 : (xtilde - vtilde r) i₀ - u i₀ ≤
      Finset.univ.sup' Finset.univ_nonempty ((xtilde - u) - vtilde r) :=
    (show ((xtilde - u) - vtilde r) i₀ = (xtilde - vtilde r) i₀ - u i₀ by
      simp only [Pi.sub_apply]; ring) ▸ Finset.le_sup' _ (Finset.mem_univ i₀)
  have h2 : Finset.univ.inf' Finset.univ_nonempty ((xtilde - u) - vtilde r) ≤
      (xtilde - vtilde r) j₀ - u j₀ :=
    (show ((xtilde - u) - vtilde r) j₀ = (xtilde - vtilde r) j₀ - u j₀ by
      simp only [Pi.sub_apply]; ring) ▸ Finset.inf'_le _ (Finset.mem_univ j₀)
  linarith [hA_eq r i₀ hi₀_mem, hB_eq r j₀ hj₀_mem]

private lemma fwDirDeriv_decomp {ι κ : Type*} [Fintype κ] [DecidableEq ι]
    (A B : κ → Finset ι) (hA : ∀ r, (A r).Nonempty) (hB : ∀ r, (B r).Nonempty)
    {S : Finset ι} {w w' : ι → ℝ} {α : ℝ} (hα : 0 < α)
    (hw_nn : ∀ i, 0 ≤ w i) (hw'_nn : ∀ i, 0 ≤ w' i)
    (hw_zero_off : ∀ i, i ∉ S → w i = 0) (hw'_zero_off : ∀ i, i ∉ S → w' i = 0)
    (hw_on : ∀ i ∈ S, w i = α + w' i) :
    fwDirDeriv A B hA hB w =
      α * fwDirDeriv A B hA hB (fun i ↦ if i ∈ S then 1 else 0) + fwDirDeriv A B hA hB w' := by
  let ind : ι → ℝ := fun i ↦ if i ∈ S then 1 else 0
  rw [fwDirDeriv, fwDirDeriv, fwDirDeriv, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hinf_eq : (A r).inf' (hA r) w = α * (A r).inf' (hA r) ind + (A r).inf' (hA r) w' := by
    rw [inf'_ind_eq_ite (A r) S (hA r)]; split_ifs with hAS
    · have hw_inf : (A r).inf' (hA r) w = α + (A r).inf' (hA r) w' := le_antisymm
        (by obtain ⟨i, hi, hi_eq⟩ := Finset.exists_mem_eq_inf' (hA r) w'
            rw [hi_eq, ← hw_on i (hAS hi)]; exact Finset.inf'_le w hi)
        (Finset.le_inf' (hA r) w fun i hi ↦ by
          rw [hw_on i (hAS hi)]; linarith [Finset.inf'_le w' hi])
      rw [hw_inf, mul_one]
    · rw [Finset.not_subset] at hAS; obtain ⟨i₀, hi₀A, hi₀S⟩ := hAS
      rw [le_antisymm ((Finset.inf'_le w hi₀A).trans_eq (hw_zero_off i₀ hi₀S))
          (Finset.le_inf' (hA r) w fun i _ ↦ hw_nn i),
        le_antisymm ((Finset.inf'_le w' hi₀A).trans_eq (hw'_zero_off i₀ hi₀S))
          (Finset.le_inf' (hA r) w' fun i _ ↦ hw'_nn i), mul_zero, add_zero]
  have hsup_eq : (B r).sup' (hB r) w = α * (B r).sup' (hB r) ind + (B r).sup' (hB r) w' := by
    rw [sup'_ind_eq_ite (B r) S (hB r)]; split_ifs with hBS
    · obtain ⟨j₁, hj₁B, hj₁S⟩ := hBS
      have hw_sup : (B r).sup' (hB r) w = α + (B r).sup' (hB r) w' := le_antisymm
        (Finset.sup'_le (hB r) w fun j hj ↦ by
          by_cases hjS : j ∈ S
          · rw [hw_on j hjS]; linarith [Finset.le_sup' w' hj]
          · rw [hw_zero_off j hjS]; linarith [hα, (hw'_nn j₁).trans (Finset.le_sup' w' hj₁B)])
        (by obtain ⟨j₀, hj₀B, hj₀_eq⟩ := Finset.exists_mem_eq_sup' (hB r) w'; rw [hj₀_eq]
            by_cases hj₀S : j₀ ∈ S
            · rw [← hw_on j₀ hj₀S]; exact Finset.le_sup' w hj₀B
            · rw [hw'_zero_off j₀ hj₀S, add_zero]
              exact (show α ≤ w j₁ by rw [hw_on j₁ hj₁S]; linarith [hw'_nn j₁]).trans
                (Finset.le_sup' w hj₁B))
      rw [hw_sup, mul_one]
    · push Not at hBS
      rw [le_antisymm (Finset.sup'_le (hB r) w fun j hj ↦ le_of_eq (hw_zero_off j (hBS j hj)))
          (let ⟨j, hj⟩ := hB r; (hw_nn j).trans (Finset.le_sup' w hj)),
        le_antisymm (Finset.sup'_le (hB r) w' fun j hj ↦ le_of_eq (hw'_zero_off j (hBS j hj)))
          (let ⟨j, hj⟩ := hB r; (hw'_nn j).trans (Finset.le_sup' w' hj)), mul_zero, add_zero]
  linarith

private lemma exists_proper_subset_fwDirDeriv_lt_zero {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] (A B : κ → Finset ι) (hA : ∀ r, (A r).Nonempty) (hB : ∀ r, (B r).Nonempty) :
    ∀ (n : ℕ) (w : ι → ℝ), (∀ i, 0 ≤ w i) → (∃ i₀, w i₀ = 0) → w ≠ 0 →
      (Finset.univ.filter fun i ↦ 0 < w i).card ≤ n → fwDirDeriv A B hA hB w < 0 →
      ∃ S : Finset ι, S.Nonempty ∧ S ≠ Finset.univ ∧
        fwDirDeriv A B hA hB (fun i ↦ if i ∈ S then 1 else 0) < 0 := by
  intro n; induction n with
  | zero =>
    intro w hw_nn _ hw_ne hcard _; exfalso
    have h0 := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard); apply hw_ne; ext i
    have hi : i ∉ Finset.univ.filter (fun j ↦ 0 < w j) := by rw [h0]; simp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    exact le_antisymm hi (hw_nn i)
  | succ n ih =>
    intro w hw_nn hw0 hw_ne hcard hneg; set S : Finset ι := Finset.univ.filter fun i ↦ 0 < w i
    have hS_ne : S.Nonempty := by
      by_contra hsemp; rw [Finset.not_nonempty_iff_eq_empty] at hsemp; apply hw_ne; ext i
      have hi : i ∉ S := by rw [hsemp]; simp
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
      exact le_antisymm hi (hw_nn i)
    have hS_proper : S ≠ Finset.univ := by
      obtain ⟨i₀, hi₀⟩ := hw0; intro huniv
      have hi₀S : i₀ ∈ S := huniv ▸ Finset.mem_univ i₀; simp [S, hi₀] at hi₀S
    let α : ℝ := S.inf' hS_ne w
    have hα_pos : 0 < α := (Finset.lt_inf'_iff hS_ne).mpr fun i hi ↦ (Finset.mem_filter.mp hi).2
    let w' : ι → ℝ := fun i ↦ if i ∈ S then w i - α else 0
    have hw'_nn : ∀ i, 0 ≤ w' i := fun i ↦ by
      dsimp only [w']; split_ifs with hi
      · exact sub_nonneg.mpr (Finset.inf'_le w hi)
      · exact le_rfl
    have hw'_zero_off : ∀ i, i ∉ S → w' i = 0 := fun i hi ↦ by simp [w', hi]
    have hw_zero_off : ∀ i, i ∉ S → w i = 0 := fun i hi ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
      exact le_antisymm hi (hw_nn i)
    have hdecomp := fwDirDeriv_decomp A B hA hB hα_pos hw_nn hw'_nn hw_zero_off hw'_zero_off
      (fun i hi ↦ by simp only [w', hi, ↓reduceIte]; ring)
    by_cases hS_lt : fwDirDeriv A B hA hB (fun i ↦ if i ∈ S then 1 else 0) < 0
    · exact ⟨S, hS_ne, hS_proper, hS_lt⟩
    · have hw'_lt : fwDirDeriv A B hA hB w' < 0 := by
        linarith [mul_nonneg hα_pos.le (not_lt.mp hS_lt)]
      have hw'_ne : w' ≠ 0 := fun h0 ↦ by
        have hzero : fwDirDeriv A B hA hB 0 = 0 := by simp [fwDirDeriv]
        rw [h0, hzero] at hw'_lt; exact lt_irrefl 0 hw'_lt
      obtain ⟨i₀, hi₀⟩ := hw0; obtain ⟨i₂, hi₂S, hi₂_eq⟩ := Finset.exists_mem_eq_inf' hS_ne w
      have hw'2 : w' i₂ = 0 := by simp [w', α, hi₂S, ← hi₂_eq]
      have hssub : (Finset.univ.filter fun i ↦ 0 < w' i) ⊂ S :=
        (Finset.ssubset_iff_of_subset fun i hi ↦ by
          rw [Finset.mem_filter] at hi; by_contra hiS; linarith [hi.2, hw'_zero_off i hiS]).mpr
          ⟨i₂, hi₂S, by simp [hw'2]⟩
      exact ih w' hw'_nn ⟨i₀, hw'_zero_off i₀ (by simp [S, hi₀])⟩ hw'_ne
        (by have := Finset.card_lt_card hssub; omega) hw'_lt

private lemma fwDirDeriv_ind_le_neg_one {ι κ : Type*} [Fintype κ] [DecidableEq ι]
    (A B : κ → Finset ι) (hA : ∀ r, (A r).Nonempty) (hB : ∀ r, (B r).Nonempty) (S : Finset ι)
    (hlt : fwDirDeriv A B hA hB (fun i ↦ if i ∈ S then 1 else 0) < 0) :
    fwDirDeriv A B hA hB (fun i ↦ if i ∈ S then 1 else 0) ≤ -1 := by
  let termZ : κ → ℤ := fun r ↦
    (if (∃ j ∈ B r, j ∈ S) then 1 else 0) - (if A r ⊆ S then 1 else 0)
  have hcast : fwDirDeriv A B hA hB (fun i ↦ if i ∈ S then 1 else 0) =
      ((∑ r : κ, termZ r : ℤ) : ℝ) := by
    rw [fwDirDeriv, Int.cast_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [sup'_ind_eq_ite (B r) S (hB r), inf'_ind_eq_ite (A r) S (hA r)]
    simp only [termZ, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero]
  rw [hcast] at hlt ⊢
  have hz : ∑ r : κ, termZ r < 0 := Int.cast_lt.mp (by simpa using hlt)
  exact_mod_cast (by omega : ∑ r : κ, termZ r ≤ -1)

private lemma sup'_sub_eps_ind {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {dr : ι → ℝ} {M ε : ℝ} {A S : Finset ι} (hA : A.Nonempty) (hA_eq : ∀ i ∈ A, dr i = M)
    (hM_le : ∀ j, dr j ≤ M) (hM_lt : ∀ j, j ∉ A → dr j < M)
    (hgap : ∀ j, dr j < M → 2 * ε ≤ M - dr j) (hε : 0 < ε) :
    Finset.univ.sup' Finset.univ_nonempty (fun j ↦ dr j - ε * (if j ∈ S then 1 else 0)) =
      M - ε * A.inf' hA (fun i ↦ if i ∈ S then 1 else 0) := by
  rw [inf'_ind_eq_ite A S hA]; split_ifs with hAS
  · rw [mul_one]; refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_) ?_
    · by_cases hjA : j ∈ A
      · simp only [hA_eq j hjA, hAS hjA, ↓reduceIte, mul_one, le_refl]
      · have := hgap j (hM_lt j hjA)
        have hind : (0 : ℝ) ≤ if j ∈ S then 1 else 0 := by split_ifs <;> norm_num
        nlinarith
    · obtain ⟨i₀, hi₀A⟩ := hA
      exact (Finset.le_sup' (fun j ↦ dr j - ε * (if j ∈ S then 1 else 0))
        (Finset.mem_univ i₀)).trans_eq' (by simp [hA_eq i₀ hi₀A, hAS hi₀A])
  · rw [mul_zero, sub_zero]; rw [Finset.not_subset] at hAS; obtain ⟨i₀, hi₀A, hi₀S⟩ := hAS
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_)
      ((Finset.le_sup' (fun j ↦ dr j - ε * (if j ∈ S then 1 else 0))
        (Finset.mem_univ i₀)).trans_eq' (by simp [hA_eq i₀ hi₀A, hi₀S]))
    have hind : (0 : ℝ) ≤ if j ∈ S then 1 else 0 := by split_ifs <;> norm_num
    nlinarith [hM_le j]

private lemma inf'_sub_eps_ind {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {dr : ι → ℝ} {mval ε : ℝ} {B S : Finset ι} (hB : B.Nonempty) (hB_eq : ∀ j ∈ B, dr j = mval)
    (hm_lt : ∀ i, i ∉ B → mval < dr i) (hgap : ∀ i, mval < dr i → 2 * ε ≤ dr i - mval)
    (hε : 0 < ε) :
    Finset.univ.inf' Finset.univ_nonempty (fun i ↦ dr i - ε * (if i ∈ S then 1 else 0)) =
      mval - ε * B.sup' hB (fun j ↦ if j ∈ S then 1 else 0) := by
  rw [sup'_ind_eq_ite B S hB]; split_ifs with hBS
  · obtain ⟨j₀, hj₀B, hj₀S⟩ := hBS; rw [mul_one]
    refine le_antisymm ((Finset.inf'_le (fun i ↦ dr i - ε * (if i ∈ S then 1 else 0))
      (Finset.mem_univ j₀)).trans_eq (by simp [hB_eq j₀ hj₀B, hj₀S]))
      (Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_)
    have hind : (if i ∈ S then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
    by_cases hiB : i ∈ B <;> [nlinarith [hB_eq i hiB]; nlinarith [hgap i (hm_lt i hiB)]]
  · push Not at hBS; rw [mul_zero, sub_zero]; obtain ⟨j₀, hj₀B⟩ := hB
    refine le_antisymm ((Finset.inf'_le (fun i ↦ dr i - ε * (if i ∈ S then 1 else 0))
      (Finset.mem_univ j₀)).trans_eq (by simp [hB_eq j₀ hj₀B, hBS j₀ hj₀B]))
      (Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_)
    by_cases hiB : i ∈ B
    · simp only [hB_eq i hiB, hBS i hiB, ↓reduceIte, mul_zero, sub_zero, le_refl]
    · have hind : (if i ∈ S then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
      nlinarith [hgap i (hm_lt i hiB)]

private lemma exists_gap_pos {ι κ : Type*} [Finite ι] [Finite κ] [Nonempty κ]
    (d : κ → ι → ℝ) (M mval : κ → ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ (∀ r j, d r j < M r → 2 * ε ≤ M r - d r j) ∧
      (∀ r i, mval r < d r i → 2 * ε ≤ d r i - mval r) := by
  classical
  cases nonempty_fintype ι; cases nonempty_fintype κ
  let gMax : κ → ℝ := fun r ↦ if h : (Finset.univ.filter fun j ↦ d r j < M r).Nonempty
    then (Finset.univ.filter fun j ↦ d r j < M r).inf' h fun j ↦ M r - d r j else 1
  let gMin : κ → ℝ := fun r ↦ if h : (Finset.univ.filter fun i ↦ mval r < d r i).Nonempty
    then (Finset.univ.filter fun i ↦ mval r < d r i).inf' h fun i ↦ d r i - mval r else 1
  have hpos (r : κ) : 0 < min (gMax r) (gMin r) := lt_min
    (by dsimp only [gMax]; split_ifs with h
        · exact (Finset.lt_inf'_iff h).mpr fun j hj ↦ sub_pos.mpr (Finset.mem_filter.mp hj).2
        · exact zero_lt_one)
    (by dsimp only [gMin]; split_ifs with h
        · exact (Finset.lt_inf'_iff h).mpr fun i hi ↦ sub_pos.mpr (Finset.mem_filter.mp hi).2
        · exact zero_lt_one)
  set ε : ℝ := (Finset.univ.inf' Finset.univ_nonempty fun r ↦ min (gMax r) (gMin r)) / 2
  have hle (r : κ) : 2 * ε ≤ min (gMax r) (gMin r) := (le_of_eq (by dsimp only [ε]; ring)).trans
    (Finset.inf'_le (fun s ↦ min (gMax s) (gMin s)) (Finset.mem_univ r))
  refine ⟨ε, half_pos ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun r _ ↦ hpos r),
    fun r j hj ↦ ?_, fun r i hi ↦ ?_⟩
  · have hne : (Finset.univ.filter fun k ↦ d r k < M r).Nonempty :=
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    refine ((hle r).trans (min_le_left _ _)).trans ?_; dsimp only [gMax]; split_ifs
    exact Finset.inf'_le (fun k ↦ M r - d r k) (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
  · have hne : (Finset.univ.filter fun k ↦ mval r < d r k).Nonempty :=
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    refine ((hle r).trans (min_le_right _ _)).trans ?_; dsimp only [gMin]; split_ifs
    exact Finset.inf'_le (fun k ↦ d r k - mval r) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)

/-- **Sharp quantitative regularization theorem** for the symmetric tropical Fermat–Weber problem:
on `ProjTorus ι` (`Fintype.card ι ≥ 2`), for any sites `v : κ → ProjTorus ι`, any kernel
`v₀ : ProjTorus ι`, and **every** `lam` with `0 < lam < 1 / (Fintype.card ι - 1)`, every global
minimizer of `symmFermatWeberObj v x + lam * lpGauge 1 (x - v₀)` is a global minimizer of
`symmFermatWeberObj v`. -/
theorem isMinOn_symmFermatWeberObj_of_isMinOn_add_lpGauge_one {ι κ : Type*} [Fintype ι]
    [Nontrivial ι] [Fintype κ] [Nonempty κ] (v : κ → ProjTorus ι) (v₀ : ProjTorus ι) {lam : ℝ}
    (hlam_pos : 0 < lam) (hlam_lt : lam < 1 / ((Fintype.card ι : ℝ) - 1)) {m : ProjTorus ι}
    (hm : IsMinOn (fun x ↦ symmFermatWeberObj v x + lam * lpGauge 1 (x - v₀)) Set.univ m) :
    IsMinOn (symmFermatWeberObj v) Set.univ m := by
  classical
  let _ : Nonempty ι := inferInstance
  by_contra hnot; rw [isMinOn_iff] at hnot; push Not at hnot
  obtain ⟨y, -, hy_lt⟩ := hnot; obtain ⟨xtilde, hxtilde⟩ := projTorusMk_surjective m
  choose vtilde hvtilde using fun r : κ ↦ projTorusMk_surjective (v r)
  let d : κ → ι → ℝ := fun r ↦ xtilde - vtilde r
  let M : κ → ℝ := fun r ↦ Finset.univ.sup' Finset.univ_nonempty (d r)
  let mval : κ → ℝ := fun r ↦ Finset.univ.inf' Finset.univ_nonempty (d r)
  let A : κ → Finset ι := fun r ↦ Finset.univ.filter fun i ↦ d r i = M r
  let B : κ → Finset ι := fun r ↦ Finset.univ.filter fun j ↦ d r j = mval r
  have hA : ∀ r, (A r).Nonempty := fun r ↦ by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (d r)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.symm⟩⟩
  have hB : ∀ r, (B r).Nonempty := fun r ↦ by
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (d r)
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj.symm⟩⟩
  have hA_eq : ∀ r, ∀ i ∈ A r, d r i = M r := fun r i hi ↦ (Finset.mem_filter.mp hi).2
  have hB_eq : ∀ r, ∀ j ∈ B r, d r j = mval r := fun r j hj ↦ (Finset.mem_filter.mp hj).2
  let w : ι → ℝ := canonCoord (m - y)
  have hmy : m - projTorusMk w = y := by rw [projTorusMk_canonCoord, sub_sub_cancel]
  have hw_ne : w ≠ 0 := fun h0 ↦ by
    have hmy' : y = m := by simpa [h0] using hmy.symm
    rw [hmy'] at hy_lt; exact lt_irrefl _ hy_lt
  have hD_neg : fwDirDeriv A B hA hB w < 0 := by
    have hle := fwDirDeriv_le_symmFermatWeberObj_sub hvtilde hxtilde A B hA hB hA_eq hB_eq w
    rw [hmy] at hle; linarith
  obtain ⟨S, hS_ne, _, hS_lt⟩ := exists_proper_subset_fwDirDeriv_lt_zero A B hA hB
    (Fintype.card ι) w (canonCoord_nonneg (m - y)) (exists_canonCoord_eq_zero (m - y))
    hw_ne (Finset.card_filter_le _ _) hD_neg
  have hS_le_neg1 := fwDirDeriv_ind_le_neg_one A B hA hB S hS_lt
  obtain ⟨ε, hε_pos, hε_max, hε_min⟩ := exists_gap_pos d M mval
  let ind : ι → ℝ := fun i ↦ if i ∈ S then 1 else 0
  let m_eps : ProjTorus ι := m - projTorusMk (ε • ind)
  have hH_le : symmFermatWeberObj v m_eps - symmFermatWeberObj v m ≤ -ε := by
    have hH_drop : symmFermatWeberObj v m_eps - symmFermatWeberObj v m =
        ε * fwDirDeriv A B hA hB ind := by
      rw [symmFermatWeberObj_def, symmFermatWeberObj_def, ← Finset.sum_sub_distrib, fwDirDeriv,
        Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_; dsimp only [m_eps]
      rw [← hvtilde r, ← hxtilde, ← map_sub, symmDist_projTorusMk, symmDist_projTorusMk]
      have hpt : (xtilde - ε • ind) - vtilde r = fun k ↦ d r k - ε * (if k ∈ S then 1 else 0) :=
        by ext k; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, d, ind]; ring
      rw [hpt, sup'_sub_eps_ind (hA r) (hA_eq r) (fun j ↦ Finset.le_sup' (d r) (Finset.mem_univ j))
          (fun j hjA ↦ lt_of_le_of_ne (Finset.le_sup' (d r) (Finset.mem_univ j))
            fun heq ↦ hjA (Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq⟩)) (hε_max r) hε_pos,
        inf'_sub_eps_ind (hB r) (hB_eq r)
          (fun i hiB ↦ lt_of_le_of_ne (Finset.inf'_le (d r) (Finset.mem_univ i))
            fun heq ↦ hiB (Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq.symm⟩)) (hε_min r) hε_pos]
      change (M r - ε * (A r).inf' (hA r) ind) - (mval r - ε * (B r).sup' (hB r) ind) -
        (M r - mval r) = _; ring
    rw [hH_drop]; nlinarith [hS_le_neg1, hε_pos]
  have hf_diff : lpGauge 1 (m_eps - v₀) - lpGauge 1 (m - v₀) ≤ ε * ((Fintype.card ι : ℝ) - 1) := by
    have htri := (show m_eps - v₀ = projTorusMk (-(ε • ind)) + (m - v₀) by
      dsimp only [m_eps]; rw [map_neg]; abel) ▸
      (isGauge_lpGauge (p := 1)).add_le (projTorusMk (-(ε • ind))) (m - v₀)
    have hg_step : lpGauge 1 (projTorusMk (-(ε • ind))) =
        ε * ((Fintype.card ι : ℝ) - (S.card : ℝ)) := by
      rw [lpGauge_one_eq_asymDist, ← map_zero projTorusMk, asymDist_projTorusMk]
      obtain ⟨i₁, hi₁S⟩ := hS_ne
      rw [show Finset.univ.inf' Finset.univ_nonempty (-(ε • ind) - 0) = -ε from le_antisymm
          ((Finset.inf'_le _ (Finset.mem_univ i₁)).trans_eq (by simp [ind, hi₁S]))
          (Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ by
            simp only [sub_zero, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, ind]
            split_ifs <;> linarith [hε_pos]),
        show ∑ i : ι, ((-(ε • ind)) i - (0 : ι → ℝ) i) = -ε * (S.card : ℝ) by
          simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_zero, ind,
            mul_ite, mul_one, mul_zero, Finset.sum_neg_distrib, Finset.sum_ite_mem,
            Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]; ring]; ring
    have hS_ge1 : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS_ne.card_pos
    nlinarith
  have hlam_prod : lam * (lpGauge 1 (m_eps - v₀) - lpGauge 1 (m - v₀)) < ε := by
    have hcard_pos : 0 < (Fintype.card ι : ℝ) - 1 := by
      have h1_lt : (1 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.one_lt_card
      linarith
    have h1 := (lt_div_iff₀ hcard_pos).mp hlam_lt
    have hmul := mul_le_mul_of_nonneg_left hf_diff hlam_pos.le
    nlinarith [hε_pos]
  have hm_le : symmFermatWeberObj v m + lam * lpGauge 1 (m - v₀) ≤
      symmFermatWeberObj v m_eps + lam * lpGauge 1 (m_eps - v₀) := hm (Set.mem_univ m_eps)
  linarith

/-- Qualitative exact-regularization theorem (`Proposition 27` of
`arXiv:2307.04465v1`) specialized to `symmFermatWeberObj` on `ProjTorus ι` with an arbitrary
convex regularizer having sub-linear growth. -/
theorem exists_pos_forall_isMinOn_symmFermatWeberObj_of_hasGaugeLinearGrowth {ι κ : Type*}
    [Fintype ι] [Nonempty ι] [Fintype κ] (v : κ → ProjTorus ι) {f : ProjTorus ι → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_lin : HasGaugeLinearGrowth f) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ ⦃lam : ℝ⦄, 0 < lam → lam < lam₀ → ∀ ⦃x : ProjTorus ι⦄,
      IsMinOn (fun z ↦ symmFermatWeberObj v z + lam * f z) Set.univ x →
      IsMinOn (symmFermatWeberObj v) Set.univ x :=
  exists_pos_forall_isMinOn_of_isPolyhedralAffineMax_growth
    (isPolyhedralAffineMax_symmFermatWeberObj v) hf_conv hf_lin

end RepairedQuantitative

end Papers.arxiv_2307_04465
