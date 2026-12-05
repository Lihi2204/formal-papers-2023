module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pradipta Bandyopadhyay, Deepak Gothwal,
   "The generalised (uniform) Mazur Intersection Property", arXiv:2301.01974,
   https://arxiv.org/abs/2301.01974v1, DOI: https://doi.org/10.1016/j.jmaa.2023.127001. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01974.CompatibleClasses

import Mathlib.Tactic.TFAE
import Papers.arxiv_2301_01974.Moduli

/-!
# Semidenting and Quasicontinuity Characterisations of Strong $\mathcal{C}$-MIP

Pointwise and global dual characterisations of strong $\mathcal{C}$-semidenting points, the
strong $\mathcal{C}$-Mazur intersection property (strong $\mathcal{C}$-MIP), and the
$\mathcal{C}$-semidenting equivalence for the $\mathcal{C}$-MIP on a real normed space $X$
relative to a compatible class $\mathcal{C}$:

1. **Strong $\mathcal{C}$-semidenting points**: four-way equivalence between
   $f \in \mathrm{asympSupportSet}\;\mathcal{C}$, `IsStrongCSemidentingPoint 𝒞 f`, closed-ball
   separation of $C + \beta B[0, 1]$ from $0$, and spherical-cap oscillation into
   $B_C(f, \varepsilon)$.
2. **Global strong $\mathcal{C}$-MIP**: four-way equivalence for `IsNormTauQuasicontinuous`,
   five-way equivalence for `HasStrongCMIP`, and slice-diameter / $\mathcal{C}$-denting density.
3. **$\mathcal{C}$-semidenting characterisation of $\mathcal{C}$-MIP**: equivalence between
   `HasCMIP X 𝒞` and every $f \in S(X^*)$ being a $\mathcal{C}$-semidenting point.

## Main declarations

- `isStrongCSemidentingPoint_tfae`,
  `mem_asympSupportSet_iff_isStrongCSemidentingPoint`,
  `IsStrongCSemidentingPoint.exists_closedBall_superset_add_smul`,
  `isStrongCSemidentingPoint_of_exists_closedBall_superset_add_smul`,
  `isStrongCSemidentingPoint_iff_exists_closedBall_superset_add_smul`,
  `forall_exists_closedBall_superset_add_smul_iff_nonempty`,
  `isStrongCSemidentingPoint_iff_exists_ball_unitDualSet_subset`.
- `isNormTauQuasicontinuous_tfae`, `hasStrongCMIP_tfae`,
  `hasStrongCMIP_iff_forall_isStrongCSemidentingPoint`,
  `hasStrongCMIP_iff_isNormTauQuasicontinuous`,
  `hasStrongCMIP_iff_forall_supportMapping_dense`,
  `forall_isStrongCSemidentingPoint_iff_dense_exists_weakStarSlice_diam_le`,
  `forall_isStrongCSemidentingPoint_of_dense_isCDentingPoint`,
  `forall_isStrongCSemidentingPoint_iff_dense_isCDentingPoint`.
- `hasCMIP_iff_forall_isCSemidentingPoint`.

## Source correspondence

- `main.tex` (`arXiv:2301.01974v1`):
  - Section 2, Theorem 2.6 $(d) \iff (e)$ (, lines 223–224, 227):
    `hasCMIP_iff_forall_isCSemidentingPoint`.
  - Section 3, Lemma 3.4 (, lines 258–352): `isStrongCSemidentingPoint_tfae` and
    pairwise equivalences.
  - Section 3, Theorem 3.5 (, lines 356–377): `hasStrongCMIP_tfae`,
    `isNormTauQuasicontinuous_tfae`, and pairwise equivalences.
  - Section 3, Remark 3.6 (lines 379–393):
    `forall_isStrongCSemidentingPoint_iff_dense_exists_weakStarSlice_diam_le`,
    `forall_isStrongCSemidentingPoint_of_dense_isCDentingPoint`, and
    `forall_isStrongCSemidentingPoint_iff_dense_isCDentingPoint`.
- Formalization notes: `[Nontrivial X]` reflects the standing nonzero-space convention ensuring
  $S(X)$ and $S(X^*)$ are nonempty and $\emptyset$ is an intersection of closed balls; in
  , rescaling $C$ to $R^{-1} C \subseteq B[0, 1]$ in $(c) \implies (b)$ and applying
  `sliceModulus1_le_sliceModulus3_of_norm_le` at $\delta / (2 R)$ in $(d) \implies (a)$ establishes
  the equivalence unconditionally for arbitrary $C \in \mathcal{C}$.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Metric Set
open scoped Pointwise Topology

namespace Papers.arxiv_2301_01974

/-! ### Private Geometric and Analytic Helpers -/

section Helpers

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma apply_le_norm_of_norm_le_one {f : StrongDual ℝ X} (hf : ‖f‖ ≤ 1) (z : X) :
    f z ≤ ‖z‖ :=
  (le_abs_self (f z)).trans <| (Real.norm_eq_abs _).symm ▸
    (f.le_opNorm z).trans ((mul_le_mul_of_nonneg_right hf (norm_nonneg z)).trans_eq (one_mul _))

private lemma neg_norm_le_apply_of_norm_le_one {f : StrongDual ℝ X} (hf : ‖f‖ ≤ 1) (z : X) :
    -‖z‖ ≤ f z := by
  have h := apply_le_norm_of_norm_le_one (f := -f) (by simpa using hf) z
  rw [neg_apply] at h; linarith

private lemma bddBelow_image_of_isBounded {K : Set X} (hK : Bornology.IsBounded K)
    (f : StrongDual ℝ X) : BddBelow (f '' K) := by
  obtain ⟨R, _, hKR⟩ := hK.exists_pos_norm_le
  refine ⟨-(‖f‖ * R), ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have h1 : |f y| ≤ ‖f‖ * R := (Real.norm_eq_abs _).symm ▸
    (f.le_opNorm y).trans (mul_le_mul_of_nonneg_left (hKR y hy) (norm_nonneg f))
  linarith [neg_le_of_abs_le h1]


private lemma exists_norm_eq_and_lt_apply_of_mem_sphere {f : StrongDual ℝ X}
    (hf : f ∈ Metric.sphere (0 : StrongDual ℝ X) 1) {R c : ℝ} (hR : 0 < R) (hc0 : 0 ≤ c)
    (hcR : c < R) :
    ∃ z₀ : X, ‖z₀‖ = R ∧ c < f z₀ := by
  have hfn : ‖f‖ = 1 := mem_sphere_zero_iff_norm.mp hf
  have hex : ∃ u ∈ Metric.closedBall (0 : X) 1, c / R < |f u| := by
    by_contra! hle
    have hsemi : dualSetSeminorm (Metric.closedBall (0 : X) 1) f ≤ c / R :=
      (dualSetSeminorm_le_iff Metric.isBounded_closedBall).mpr ⟨div_nonneg hc0 hR.le, hle⟩
    rw [dualSetSeminorm_closedBall_zero_one, hfn] at hsemi
    linarith [(div_lt_one hR).mpr hcR]
  obtain ⟨u, hu_ball, hu_gt⟩ := hex
  have hu_norm_le : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp hu_ball
  have hfu_pos : 0 < |f u| := (div_nonneg hc0 hR.le).trans_lt hu_gt
  have hu_norm_pos : 0 < ‖u‖ := norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hfu_pos
  let w : X := if 0 ≤ f u then u else -u
  have hw_norm : ‖w‖ = ‖u‖ := by dsimp [w]; split_ifs <;> simp
  have hfw : f w = |f u| := by
    dsimp [w]; split_ifs with hs
    · exact (abs_of_nonneg hs).symm
    · rw [map_neg, abs_of_neg (lt_of_not_ge hs)]
  let z₀ : X := (R / ‖w‖) • w
  refine ⟨z₀, ?_, ?_⟩
  · dsimp [z₀]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hR (hw_norm ▸ hu_norm_pos)),
      div_mul_cancel₀ R (hw_norm ▸ hu_norm_pos).ne']
  · dsimp [z₀]; rw [map_smul, smul_eq_mul, hfw]
    have hR_le : R ≤ R / ‖w‖ :=
      (le_div_iff₀ (hw_norm ▸ hu_norm_pos)).mpr
        (mul_le_of_le_one_right hR.le (hw_norm ▸ hu_norm_le))
    exact ((div_lt_iff₀' hR).mp hu_gt).trans_le (mul_le_mul_of_nonneg_right hR_le hfu_pos.le)

private lemma isClosed_closedAbsConvexHull_aux (S : Set X) :
    IsClosed (closedAbsConvexHull ℝ S) :=
  closedAbsConvexHull_eq_closure_absConvexHull (𝕜 := ℝ) (E := X) (s := S) ▸ isClosed_closure

private lemma convex_closedAbsConvexHull_aux (S : Set X) :
    Convex ℝ (closedAbsConvexHull ℝ S) :=
  closedAbsConvexHull_eq_closure_absConvexHull (𝕜 := ℝ) (E := X) (s := S) ▸
    convex_absConvexHull.closure

private lemma neg_mem_closedAbsConvexHull_aux {S : Set X} {x : X}
    (hx : x ∈ closedAbsConvexHull ℝ S) : -x ∈ closedAbsConvexHull ℝ S := by
  have hsub : closedAbsConvexHull ℝ S ⊆ {z : X | -z ∈ closedAbsConvexHull ℝ S} := by
    rw [closedAbsConvexHull_eq_closure_absConvexHull]
    refine closure_minimal (fun z hz ↦ ?_) (isClosed_closure.preimage continuous_neg)
    have hneg : (-1 : ℝ) • z ∈ absConvexHull ℝ S :=
      balanced_absConvexHull (-1) (by norm_num) ⟨z, hz, rfl⟩
    simpa [closedAbsConvexHull_eq_closure_absConvexHull] using subset_closure hneg
  exact hsub hx

private lemma exists_mem_sphere_forall_gt_of_zero_notMem {K : Set X} (hKne : K.Nonempty)
    (hKcl : IsClosed K) (hKcv : Convex ℝ K) (h0 : (0 : X) ∉ K) :
    ∃ f ∈ Metric.sphere (0 : StrongDual ℝ X) 1, ∃ α > 0, ∀ z ∈ K, α < f z := by
  obtain ⟨f₀, u, hu0, hf₀K⟩ := geometric_hahn_banach_point_closed hKcv hKcl h0
  rw [map_zero] at hu0
  obtain ⟨z₀, hz₀⟩ := hKne
  have hf₀z₀ : 0 < f₀ z₀ := hu0.trans (hf₀K z₀ hz₀)
  have hnf₀ : 0 < ‖f₀‖ := norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hf₀z₀
  refine ⟨‖f₀‖⁻¹ • f₀, ?_, u / ‖f₀‖, div_pos hu0 hnf₀, fun z hz ↦ ?_⟩
  · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnf₀),
      inv_mul_cancel₀ hnf₀.ne']
  · rw [smul_apply, smul_eq_mul, div_eq_inv_mul]
    exact mul_lt_mul_of_pos_left (hf₀K z hz) (inv_pos.mpr hnf₀)


private lemma weakStarSlice_rescale_cut_setup {𝒞 : Set (Set X)} (h𝒞 : IsCompatibleClass 𝒞)
    {f : StrongDual ℝ X} (hf : f ∈ Metric.sphere (0 : StrongDual ℝ X) 1)
    {C : Set X} (hC : C ∈ 𝒞) {ε : ℝ} (hε : 0 < ε) :
    ∃ (R : ℝ) (C' D A : Set X) (z₀ y₀ : X),
      0 < R ∧ C = R • C' ∧ C' ∈ 𝒞 ∧ C' ⊆ D ∧ D ∈ 𝒞 ∧ Convex ℝ D ∧ (∀ x ∈ D, -x ∈ D) ∧
      D ⊆ Metric.closedBall (0 : X) (1 + (ε / R) / 2) ∧ 1 + (ε / R) / 4 < f z₀ ∧ z₀ ∈ D ∧
      A ∈ 𝒞 ∧ IsClosed A ∧ Convex ℝ A ∧ (∀ x, x ∈ A ↔ x ∈ D ∧ (ε / R) / 4 ≤ f x) ∧
      y₀ ∈ A ∧ y₀ = (((ε / R) / 4) / f z₀) • z₀ ∧ (0 : X) ∉ A := by
  obtain ⟨R₀, _, hCR₀⟩ := (h𝒞.isBounded hC).exists_pos_norm_le
  let R := max R₀ 1
  have hR : 0 < R := zero_lt_one.trans_le (le_max_right R₀ 1)
  let C' := R⁻¹ • C
  have hC'_mem : C' ∈ 𝒞 := h𝒞.smul_mem hC R⁻¹
  have hC'_sub : C' ⊆ Metric.closedBall (0 : X) 1 := by
    rintro _ ⟨y, hy, rfl⟩
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    exact (inv_mul_le_one₀ hR).mpr ((hCR₀ y hy).trans (le_max_left R₀ 1))
  let ε' := ε / R
  have hε' : 0 < ε' := div_pos hε hR
  obtain ⟨z₀, hz₀_norm, hfz₀⟩ := exists_norm_eq_and_lt_apply_of_mem_sphere hf
    (by linarith : 0 < 1 + ε' / 2) (by linarith : 0 ≤ 1 + ε' / 4)
    (by linarith : 1 + ε' / 4 < 1 + ε' / 2)
  let D := closedAbsConvexHull ℝ (C' ∪ {z₀})
  have hD_mem : D ∈ 𝒞 := h𝒞.closedAbsConvexHull_mem (h𝒞.union_singleton_mem hC'_mem z₀)
  have hD_sub : D ⊆ Metric.closedBall (0 : X) (1 + ε' / 2) :=
    closedAbsConvexHull_min (fun x hx ↦ hx.elim
      (fun hx' ↦ mem_closedBall_zero_iff.mpr
        ((mem_closedBall_zero_iff.mp (hC'_sub hx')).trans (by linarith)))
      (fun hx' ↦ mem_closedBall_zero_iff.mpr (hx' ▸ hz₀_norm.le)))
      ⟨balanced_closedBall_zero, convex_closedBall 0 (1 + ε' / 2)⟩ Metric.isClosed_closedBall
  let A : Set X := {x ∈ D | ε' / 4 ≤ f x}
  have hA_cv : Convex ℝ A := fun x hx y hy a b ha hb hab ↦
    ⟨(convex_closedAbsConvexHull_aux _) hx.1 hy.1 ha hb hab, by
      show ε' / 4 ≤ f (a • x + b • y)
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; nlinarith [hx.2, hy.2]⟩
  have hfz₀_pos : 0 < f z₀ := by linarith
  let y₀ : X := ((ε' / 4) / f z₀) • z₀
  have hz₀_D : z₀ ∈ D := subset_closedAbsConvexHull (Or.inr rfl)
  have hy₀_A : y₀ ∈ A := by
    have hc_norm : ‖(ε' / 4) / f z₀‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_pos (div_pos (by positivity) hfz₀_pos)]
      exact (div_le_one hfz₀_pos).mpr (by linarith)
    have hbal : Balanced ℝ D := by
      rw [show D = closure (absConvexHull ℝ (C' ∪ {z₀})) from
        closedAbsConvexHull_eq_closure_absConvexHull]
      exact balanced_absConvexHull.closure
    refine ⟨hbal ((ε' / 4) / f z₀) hc_norm ⟨z₀, hz₀_D, rfl⟩, ?_⟩
    dsimp [y₀]; rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hfz₀_pos.ne']
  exact ⟨R, C', D, A, z₀, y₀, hR, (smul_inv_smul₀ hR.ne' C).symm, hC'_mem,
    Set.subset_union_left.trans subset_closedAbsConvexHull, hD_mem,
    convex_closedAbsConvexHull_aux _, fun _ hx ↦ neg_mem_closedAbsConvexHull_aux hx, hD_sub,
    hfz₀, hz₀_D, h𝒞.subset_mem hD_mem (Set.sep_subset _ _),
    (isClosed_closedAbsConvexHull_aux _).inter (isClosed_le continuous_const f.continuous), hA_cv,
    fun _ ↦ Iff.rfl, hy₀_A, rfl, fun h0 ↦ by have hle := h0.2; rw [map_zero] at hle; linarith⟩

private lemma phelps_slice_cut_approx {𝒞 : Set (Set X)} (h𝒞 : IsCompatibleClass 𝒞)
    {f : StrongDual ℝ X} (hf : f ∈ Metric.sphere (0 : StrongDual ℝ X) 1)
    {C C' D A : Set X} {R ε : ℝ} {z₀ y₀ x₀ : X} {r₁ β : ℝ}
    (hR_pos : 0 < R) (hε : 0 < ε) (hC_eq : C = R • C') (hC'_mem : C' ∈ 𝒞) (hC'_D : C' ⊆ D)
    (hD_mem : D ∈ 𝒞) (hD_cv : Convex ℝ D) (hD_symm : ∀ x ∈ D, -x ∈ D)
    (hD_sub : D ⊆ Metric.closedBall (0 : X) (1 + (ε / R) / 2))
    (hfz₀ : 1 + (ε / R) / 4 < f z₀) (hz₀_D : z₀ ∈ D)
    (hA_iff : ∀ x, x ∈ A ↔ x ∈ D ∧ (ε / R) / 4 ≤ f x) (hy₀_A : y₀ ∈ A)
    (hy₀_eq : y₀ = (((ε / R) / 4) / f z₀) • z₀)
    (hβ : 0 ≤ β) (hrb : 0 < r₁ + β)
    (hA_ball : A ⊆ Metric.closedBall x₀ r₁) (h0_not : (0 : X) ∉ Metric.closedBall x₀ (r₁ + β)) :
    ∃ S, IsWeakStarSlice S ∧ ∀ g ∈ S,
      0 < dualSetSeminorm D f ∧ 0 < dualSetSeminorm D g ∧
      dualSetSeminorm D f ≤ 1 + (ε / R) / 2 ∧ dualSetSeminorm D g ≤ 1 + (ε / R) / 2 ∧
      (0 < β → (1 + (ε / R) / 4) * β = (ε / R) / 4 →
        1 < dualSetSeminorm D f ∧ 1 < dualSetSeminorm D g) ∧
      dualSetSeminorm C' (f - (dualSetSeminorm D f / dualSetSeminorm D g) • g) ≤ (ε / R) / 2 ∧
      (dualSetSeminorm D f / dualSetSeminorm D g) • g ∈ dualSetBall C f ε := by
  have hfn : ‖f‖ = 1 := mem_sphere_zero_iff_norm.mp hf
  let ε' : ℝ := ε / R
  have hε' : 0 < ε' := div_pos hε hR_pos
  have hD_bdd : Bornology.IsBounded D := h𝒞.isBounded hD_mem
  have hrb_lt : r₁ + β < ‖x₀‖ := by
    have hnot : ¬ dist (0 : X) x₀ ≤ r₁ + β := Metric.mem_closedBall.not.mp h0_not
    rw [dist_zero_left] at hnot; linarith
  have hnx₀_pos : 0 < ‖x₀‖ := hrb.trans hrb_lt
  let u₀ : X := ‖x₀‖⁻¹ • x₀
  let δ₁ : ℝ := 1 - (r₁ + β) / ‖x₀‖
  have hu₀_sph : u₀ ∈ Metric.sphere (0 : X) 1 := by
    dsimp [u₀]; rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hnx₀_pos), inv_mul_cancel₀ hnx₀_pos.ne']
  refine ⟨weakStarSlice u₀ δ₁, isWeakStarSlice_iff.mpr ⟨u₀, hu₀_sph, δ₁,
    ⟨sub_pos.mpr ((div_lt_one hnx₀_pos).mpr hrb_lt), sub_lt_self 1 (div_pos hrb hnx₀_pos)⟩,
    rfl⟩, fun g hgS ↦ ?_⟩
  obtain ⟨hg_ball, hgu₀⟩ := mem_weakStarSlice_iff.mp hgS
  have hg_norm : ‖g‖ ≤ 1 := mem_closedBall_zero_iff.mp hg_ball
  have hgx₀ : r₁ + β < g x₀ := by
    have h1 : (r₁ + β) / ‖x₀‖ < ‖x₀‖⁻¹ * g x₀ := by
      dsimp [δ₁, u₀] at hgu₀; rw [map_smul, smul_eq_mul] at hgu₀; linarith
    have hmul := mul_lt_mul_of_pos_left h1 hnx₀_pos
    rwa [mul_div_cancel₀ _ hnx₀_pos.ne', ← mul_assoc, mul_inv_cancel₀ hnx₀_pos.ne',
      one_mul] at hmul
  have hgA_gt : ∀ x ∈ A, β < g x := fun x hx ↦ by
    have hdist : ‖x₀ - x‖ ≤ r₁ := by simpa [Metric.mem_closedBall, dist_eq_norm'] using hA_ball hx
    have hdiff : g x₀ - g x ≤ r₁ :=
      (map_sub g x₀ x).symm ▸ (apply_le_norm_of_norm_le_one hg_norm (x₀ - x)).trans hdist
    linarith
  have hfz₀_pos : 0 < f z₀ := by linarith
  have hgy₀_gt : β < g y₀ := hgA_gt y₀ hy₀_A
  have hgz₀_pos : 0 < g z₀ := by
    have heval : g y₀ = ((ε' / 4) / f z₀) * g z₀ := by rw [hy₀_eq, map_smul, smul_eq_mul]
    rw [heval] at hgy₀_gt
    exact pos_of_mul_pos_right (hβ.trans_lt hgy₀_gt) (div_pos (by positivity) hfz₀_pos).le
  let nf : ℝ := dualSetSeminorm D f
  let ng : ℝ := dualSetSeminorm D g
  have hnf_gt : 1 < nf := (by linarith : 1 < f z₀).trans_le
    ((le_abs_self _).trans (abs_apply_le_dualSetSeminorm hD_bdd hz₀_D))
  have hng_pos : 0 < ng := hgz₀_pos.trans_le
    ((le_abs_self _).trans (abs_apply_le_dualSetSeminorm hD_bdd hz₀_D))
  have hnf_le : nf ≤ 1 + ε' / 2 :=
    (dualSetSeminorm_le_norm_mul (fun x hx ↦ mem_closedBall_zero_iff.mp (hD_sub hx))
      (by positivity)).trans_eq (by rw [hfn, mul_one])
  have hng_le : ng ≤ 1 + ε' / 2 :=
    (dualSetSeminorm_le_norm_mul (fun x hx ↦ mem_closedBall_zero_iff.mp (hD_sub hx))
      (by positivity)).trans (by nlinarith)
  have hphelps : dualSetSeminorm D (f - (nf / ng) • g) ≤ ε' / 2 := by
    have h2 := dualSetSeminorm_sub_smul_le hD_bdd hD_cv hD_symm (zero_lt_one.trans hnf_gt) hng_pos
      (by positivity) fun x hxD hfx ↦ (hβ.trans_lt (hgA_gt x ((hA_iff x).mpr ⟨hxD, hfx⟩))).le
    linarith
  have hC'_le := (dualSetSeminorm_mono hD_bdd hC'_D).trans hphelps
  have hC_ball : (nf / ng) • g ∈ dualSetBall C f ε := by
    rw [mem_dualSetBall_iff, hC_eq, dualSetSeminorm_smul_set (h𝒞.isBounded hC'_mem),
      abs_of_pos hR_pos]
    exact (mul_lt_mul_of_pos_left (by linarith) hR_pos).trans_eq (mul_div_cancel₀ ε hR_pos.ne')
  refine ⟨zero_lt_one.trans hnf_gt, hng_pos, hnf_le, hng_le, fun hβ_pos hβ_eq ↦ ?_, hC'_le, hC_ball⟩
  rw [show g y₀ = ((ε' / 4) / f z₀) * g z₀ by rw [hy₀_eq, map_smul, smul_eq_mul]] at hgy₀_gt
  have hmul : f z₀ * β < (ε' / 4) * g z₀ := by
    have h1 := mul_lt_mul_of_pos_left hgy₀_gt hfz₀_pos
    rwa [← mul_assoc, mul_div_cancel₀ _ hfz₀_pos.ne'] at h1
  have hgz₀_gt : 1 < g z₀ := lt_of_mul_lt_mul_left
    (by calc
      (ε' / 4) * 1 = (1 + ε' / 4) * β := by rw [mul_one, hβ_eq]
      _ < f z₀ * β := mul_lt_mul_of_pos_right hfz₀ hβ_pos
      _ < (ε' / 4) * g z₀ := hmul) (by positivity)
  exact ⟨hnf_gt, hgz₀_gt.trans_le
    ((le_abs_self _).trans (abs_apply_le_dualSetSeminorm hD_bdd hz₀_D))⟩


omit [NormedSpace ℝ X] in
private lemma translate_closedBall_back {T : Set X} {y x₀ : X} {r₀ : ℝ}
    (hT : T ⊆ Metric.closedBall x₀ r₀) (h0 : (0 : X) ∉ Metric.closedBall x₀ r₀) :
    (fun w ↦ w - y) ⁻¹' T ⊆ Metric.closedBall (x₀ + y) r₀ ∧ y ∉ Metric.closedBall (x₀ + y) r₀ := by
  refine ⟨fun w hw ↦ ?_, fun hy_ball ↦ h0 ?_⟩
  · have hmem := hT hw
    rw [Metric.mem_closedBall, dist_eq_norm] at hmem ⊢
    rwa [show w - (x₀ + y) = (w - y) - x₀ by abel]
  · rw [Metric.mem_closedBall, dist_eq_norm] at hy_ball ⊢
    simpa [sub_eq_add_neg, add_assoc] using hy_ball

end Helpers

/-! ### Pointwise Characterisations of Strong $\mathcal{C}$-Semidenting Points -/

section StrongCSemidenting

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma isStrongCSemidentingPoint_of_mem_asympSupportSet {𝒞 : Set (Set X)}
    {f : StrongDual ℝ X} (h𝒞 : IsCompatibleClass 𝒞)
    (hf : f ∈ Metric.sphere (0 : StrongDual ℝ X) 1) (ha : f ∈ asympSupportSet 𝒞) :
    IsStrongCSemidentingPoint 𝒞 f := by
  rw [isStrongCSemidentingPoint_iff]
  refine ⟨hf, fun C hC ε hε ↦ ?_⟩
  have hC_bdd : Bornology.IsBounded C := h𝒞.isBounded hC
  obtain ⟨g, hg_mem, hg_ball⟩ := (mem_closure_compatTopology_iff h𝒞).mp
    (mem_asympSupportSet_iff.mp ha C hC (ε / 4) (by positivity)) C hC (ε / 4) (by positivity)
  rcases Set.mem_iUnion₂.mp hg_mem with ⟨x, hx_sm, hg_dual⟩
  obtain ⟨δ, hδ, hx_delta⟩ := mem_smoothSphere_iff.mp hx_sm
  obtain ⟨hx_sph, hd₁⟩ := mem_smoothSphereDelta_iff.mp hx_delta
  let α : ℝ := min (ε * δ / 8) (1 / 2)
  have hα_pos : 0 < α := lt_min (by positivity) (by norm_num)
  have hd₂ : sliceModulus2 C x α < ε / 2 := by
    have hle := sliceModulus2_le_sliceModulus1_add hx_sph hC_bdd hα_pos hδ
    have hquot : 2 * α / δ ≤ ε / 4 := by
      rw [div_le_iff₀ hδ]; linarith [min_le_left (ε * δ / 8) (1 / 2)]
    linarith
  refine ⟨weakStarSlice x α,
    isWeakStarSlice_iff.mpr ⟨x, hx_sph, α, ⟨hα_pos, (min_le_right _ _).trans_lt (by norm_num)⟩,
      rfl⟩, fun h hh_slice ↦ ?_⟩
  rw [mem_dualSetBall_iff, (sub_add_sub_cancel f g h).symm]
  have hgh : dualSetSeminorm C (g - h) ≤ sliceModulus2 C x α := by
    rw [sliceModulus2_def]
    exact dualSetSeminorm_sub_le_dualSetDiam hC_bdd isBounded_weakStarSlice
      (unitDualSet_subset_weakStarSlice hα_pos hg_dual) hh_slice
  linarith [dualSetSeminorm_add_le hC_bdd (f - g) (g - h), mem_dualSetBall_iff.mp hg_ball]

/-- If $f \in S(X^*)$ is a strong $\mathcal{C}$-semidenting point for a compatible class
$\mathcal{C}$, then for every $\beta \ge 0$ and nonempty $C \in \mathcal{C}$ with
$\inf f(\overline{C + \beta B[0, 1]}) > 0$, some closed ball $B[x_0, r_0]$ of positive radius
contains $C + \beta B[0, 1]$ and excludes $0$. -/
theorem IsStrongCSemidentingPoint.exists_closedBall_superset_add_smul {𝒞 : Set (Set X)}
    {f : StrongDual ℝ X} (h𝒞 : IsCompatibleClass 𝒞) (hf : IsStrongCSemidentingPoint 𝒞 f)
    {β : ℝ} (hβ : 0 ≤ β) {C : Set X} (hC : C ∈ 𝒞) (hCne : C.Nonempty)
    (hpos : 0 < sInf (f '' closure (C + β • Metric.closedBall (0 : X) 1))) :
    ∃ x₀ : X, ∃ r₀ > 0, C + β • Metric.closedBall (0 : X) 1 ⊆ Metric.closedBall x₀ r₀ ∧
      (0 : X) ∉ Metric.closedBall x₀ r₀ := by
  obtain ⟨hf_sph, hf_semi⟩ := isStrongCSemidentingPoint_iff.mp hf
  have hfn : ‖f‖ = 1 := mem_sphere_zero_iff_norm.mp hf_sph
  let K : Set X := closure (C + β • Metric.closedBall (0 : X) 1)
  let α : ℝ := sInf (f '' K)
  have hC_bdd : Bornology.IsBounded C := h𝒞.isBounded hC
  have hK_bdd : Bornology.IsBounded K := (hC_bdd.add (Metric.isBounded_closedBall.smul₀ β)).closure
  have hK_ge : ∀ y ∈ K, α ≤ f y :=
    fun y hy ↦ csInf_le (bddBelow_image_of_isBounded hK_bdd f) ⟨y, hy, rfl⟩
  obtain ⟨c₀, hc₀⟩ := hCne
  have h0_ball : (0 : X) ∈ Metric.closedBall (0 : X) 1 := Metric.mem_closedBall_self zero_le_one
  have hK_ne : K.Nonempty :=
    ⟨c₀ + β • (0 : X), subset_closure (Set.add_mem_add hc₀ (Set.smul_mem_smul_set h0_ball))⟩
  have hd_pos : 0 < Metric.infDist (0 : X) K := lt_of_lt_of_le hpos <|
    (Metric.le_infDist hK_ne).mpr fun y hy ↦
      (dist_zero_left y).symm ▸ (hK_ge y hy).trans (apply_le_norm_of_norm_le_one hfn.le y)
  have hfC_ge : ∀ c ∈ C, α + β ≤ f c := fun c hc ↦ by
    have hc_mem : c ∈ K := by
      have hmem : c + β • (0 : X) ∈ K :=
        subset_closure (Set.add_mem_add hc (Set.smul_mem_smul_set h0_ball))
      simpa using hmem
    have hsemi : dualSetSeminorm (Metric.closedBall (0 : X) 1) (β • f) ≤ f c - α := by
      rw [dualSetSeminorm_le_iff Metric.isBounded_closedBall]
      refine ⟨by linarith [hK_ge c hc_mem], fun u hu ↦ ?_⟩
      have hu_neg : -u ∈ Metric.closedBall (0 : X) 1 := by
        simpa using mem_closedBall_zero_iff.mp hu
      have h1 := hK_ge (c + β • u) (subset_closure (Set.add_mem_add hc (Set.smul_mem_smul_set hu)))
      have h2 := hK_ge (c + β • (-u))
        (subset_closure (Set.add_mem_add hc (Set.smul_mem_smul_set hu_neg)))
      rw [map_add, map_smul, smul_eq_mul] at h1
      rw [map_add, smul_neg, map_neg, map_smul, smul_eq_mul] at h2
      rw [smul_apply, smul_eq_mul, abs_le]; exact ⟨by linarith, by linarith⟩
    rw [dualSetSeminorm_closedBall_zero_one, norm_smul, Real.norm_eq_abs, abs_of_nonneg hβ,
      hfn, mul_one] at hsemi; linarith
  obtain ⟨S, hSw, hSB⟩ := hf_semi C hC (α / 2) (half_pos hpos)
  have hS_pos : ∀ g ∈ S, ∀ y ∈ K, 0 < g y := fun g hgS ↦ by
    have hg_norm : ‖g‖ ≤ 1 := mem_closedBall_zero_iff.mp (hSw.subset_closedBall hgS)
    have hfg : dualSetSeminorm C (f - g) < α / 2 := mem_dualSetBall_iff.mp (hSB hgS)
    have hsub : C + β • Metric.closedBall (0 : X) 1 ⊆ {y : X | α / 2 ≤ g y} := by
      rintro _ ⟨c, hc, _, ⟨u, hu, rfl⟩, rfl⟩
      have hdiff := abs_apply_le_dualSetSeminorm hC_bdd hc (f := f - g)
      rw [sub_apply] at hdiff
      have hgc : β + α / 2 < g c := by linarith [hfC_ge c hc, le_of_abs_le hdiff]
      have hgu : -β ≤ β * g u := by
        have hgu1 : -1 ≤ g u := by
          linarith [neg_norm_le_apply_of_norm_le_one hg_norm u, mem_closedBall_zero_iff.mp hu]
        nlinarith
      change α / 2 ≤ g (c + β • u); rw [map_add, map_smul, smul_eq_mul]; linarith
    exact fun y hy ↦ (half_pos hpos).trans_le
      (closure_minimal hsub (isClosed_le continuous_const g.continuous) hy)
  obtain ⟨x₀, r₀, hr₀, hK_ball, h0_not⟩ :=
    exists_closedBall_superset_zero_notMem hK_bdd hd_pos ⟨S, hSw, hS_pos⟩
  exact ⟨x₀, r₀, hr₀, subset_closure.trans hK_ball, h0_not⟩

/-- If every nonempty closed convex $C \in \mathcal{C}$ and $\beta \ge 0$ with
$\inf f(\overline{C + \beta B[0, 1]}) > 0$ admits a closed ball containing $C + \beta B[0, 1]$ and
excluding $0$, then $f \in S(X^*)$ is a strong $\mathcal{C}$-semidenting point. -/
theorem isStrongCSemidentingPoint_of_exists_closedBall_superset_add_smul {𝒞 : Set (Set X)}
    {f : StrongDual ℝ X} (h𝒞 : IsCompatibleClass 𝒞)
    (hf : f ∈ Metric.sphere (0 : StrongDual ℝ X) 1)
    (hc : ∀ β ≥ (0 : ℝ), ∀ ⦃C : Set X⦄, C ∈ 𝒞 → C.Nonempty → IsClosed C → Convex ℝ C →
      0 < sInf (f '' closure (C + β • Metric.closedBall (0 : X) 1)) →
      ∃ x₀ : X, ∃ r₀ > 0, C + β • Metric.closedBall (0 : X) 1 ⊆ Metric.closedBall x₀ r₀ ∧
        (0 : X) ∉ Metric.closedBall x₀ r₀) :
    IsStrongCSemidentingPoint 𝒞 f := by
  have hfn : ‖f‖ = 1 := mem_sphere_zero_iff_norm.mp hf
  rw [isStrongCSemidentingPoint_iff]
  refine ⟨hf, fun C hC ε hε ↦ ?_⟩
  obtain ⟨R, C', D, A, z₀, y₀, hR_pos, hC_eq, hC'_mem, hC'_D, hD_mem, hD_cv, hD_symm, hD_sub, hfz₀,
    hz₀_D, hA_mem, hA_cl, hA_cv, hA_iff, hy₀_A, hy₀_eq, _⟩ :=
    weakStarSlice_rescale_cut_setup h𝒞 hf hC hε
  let ε' := ε / R
  have hε' : 0 < ε' := div_pos hε hR_pos
  let β := (ε' / 4) / (1 + ε' / 4)
  have hβ_pos : 0 < β := by positivity
  have hβ_eq : (1 + ε' / 4) * β = ε' / 4 :=
    mul_div_cancel₀ (ε' / 4) (by positivity : 0 < 1 + ε' / 4).ne'
  have hsInf_pos : 0 < sInf (f '' closure (A + β • Metric.closedBall (0 : X) 1)) := by
    have hβ_diff : 0 < ε' / 4 - β := by
      dsimp [β]; rw [sub_pos, div_lt_iff₀ (by positivity : 0 < 1 + ε' / 4)]; nlinarith
    refine lt_of_lt_of_le hβ_diff (le_csInf ⟨f (y₀ + β • (0 : X)), y₀ + β • (0 : X),
      subset_closure (Set.add_mem_add hy₀_A
        (Set.smul_mem_smul_set (Metric.mem_closedBall_self zero_le_one))), rfl⟩ ?_)
    rintro _ ⟨w, hw, rfl⟩
    have hsub : A + β • Metric.closedBall (0 : X) 1 ⊆ {w : X | ε' / 4 - β ≤ f w} := by
      rintro _ ⟨a, ha, _, ⟨u, hu, rfl⟩, rfl⟩
      have hfu : -1 ≤ f u := by
        linarith [neg_norm_le_apply_of_norm_le_one hfn.le u, mem_closedBall_zero_iff.mp hu]
      have ha_val : ε' / 4 ≤ f a := ((hA_iff a).mp ha).2
      change ε' / 4 - β ≤ f (a + β • u); rw [map_add, map_smul, smul_eq_mul]; nlinarith
    exact closure_minimal hsub (isClosed_le continuous_const f.continuous) hw
  obtain ⟨x₀, r₀, hr₀, hAB_ball, h0_not⟩ :=
    hc β hβ_pos.le hA_mem ⟨y₀, hy₀_A⟩ hA_cl hA_cv hsInf_pos
  have hβ_le_r₀ : β ≤ r₀ := by
    have hfz₀_pos : 0 < f z₀ := by linarith
    have hnz₀_pos : 0 < ‖z₀‖ := norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hfz₀_pos
    let e : X := ‖z₀‖⁻¹ • z₀
    have he_norm : ‖e‖ = 1 := by
      dsimp [e]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnz₀_pos),
        inv_mul_cancel₀ hnz₀_pos.ne']
    have hp₁ := hAB_ball (Set.add_mem_add hy₀_A
      (Set.smul_mem_smul_set (mem_closedBall_zero_iff.mpr he_norm.le)))
    have hne_ball : -e ∈ Metric.closedBall (0 : X) 1 := by
      rw [mem_closedBall_zero_iff, norm_neg]; exact he_norm.le
    have hp₂ := hAB_ball (Set.add_mem_add hy₀_A (Set.smul_mem_smul_set hne_ball))
    have hd₂ : dist x₀ (y₀ + β • (-e)) ≤ r₀ := by rw [dist_comm]; exact Metric.mem_closedBall.mp hp₂
    have htri := (dist_triangle (y₀ + β • e) x₀ (y₀ + β • (-e))).trans
      (add_le_add (Metric.mem_closedBall.mp hp₁) hd₂)
    have hdiff_norm : dist (y₀ + β • e) (y₀ + β • (-e)) = 2 * β := by
      rw [dist_eq_norm, show (y₀ + β • e) - (y₀ + β • (-e)) = (2 * β) • e by
        rw [smul_neg, two_mul, add_smul]; abel,
        norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), he_norm, mul_one]
    linarith
  let r₁ := r₀ - β
  have hrb_eq : r₁ + β = r₀ := by dsimp [r₁]; ring
  have hA_ball := (subset_closedBall_iff_add_smul_closedBall_subset (sub_nonneg.mpr hβ_le_r₀)
    hβ_pos.le).mpr (hrb_eq.symm ▸ hAB_ball)
  obtain ⟨S, hSw, hS_approx⟩ := phelps_slice_cut_approx h𝒞 hf hR_pos hε hC_eq hC'_mem hC'_D
    hD_mem hD_cv hD_symm hD_sub hfz₀ hz₀_D hA_iff hy₀_A hy₀_eq hβ_pos.le (hrb_eq.symm ▸ hr₀)
    hA_ball (hrb_eq.symm ▸ h0_not)
  refine ⟨S, hSw, fun g hgS ↦ ?_⟩
  obtain ⟨_, hng_pos, hnf_le, hng_le, hgt_pair, hC'_le, _⟩ := hS_approx g hgS
  obtain ⟨hnf_gt, hng_gt⟩ := hgt_pair hβ_pos hβ_eq
  let nf := dualSetSeminorm D f
  let ng := dualSetSeminorm D g
  have hC'_scale : dualSetSeminorm C' ((nf / ng - 1) • g) < ε' / 2 := by
    have hmono := dualSetSeminorm_mono (h𝒞.isBounded hD_mem) hC'_D (f := (nf / ng - 1) • g)
    have hD_val : dualSetSeminorm D ((nf / ng - 1) • g) < ε' / 2 := by
      rw [dualSetSeminorm_smul_right]
      have hprod : |nf / ng - 1| * ng = |nf - ng| := by
        calc
          |nf / ng - 1| * ng = |nf / ng - 1| * |ng| := by rw [abs_of_pos hng_pos]
          _ = |(nf / ng - 1) * ng| := (abs_mul _ _).symm
          _ = |nf - ng| := by rw [sub_mul, div_mul_cancel₀ nf hng_pos.ne', one_mul]
      exact hprod ▸ abs_lt.mpr ⟨by linarith, by linarith⟩
    exact hmono.trans_lt hD_val
  have hC'_lt : dualSetSeminorm C' (f - g) < ε' := by
    rw [show f - g = (f - (nf / ng) • g) + ((nf / ng - 1) • g) by rw [sub_smul, one_smul]; abel]
    linarith [dualSetSeminorm_add_le (h𝒞.isBounded hC'_mem) (f - (nf / ng) • g)
      ((nf / ng - 1) • g)]
  rw [mem_dualSetBall_iff, hC_eq, dualSetSeminorm_smul_set (h𝒞.isBounded hC'_mem),
    abs_of_pos hR_pos]
  exact (mul_lt_mul_of_pos_left hC'_lt hR_pos).trans_eq (mul_div_cancel₀ ε hR_pos.ne')

/-- Equivalence between being a strong $\mathcal{C}$-semidenting point and closed-ball separation
of $C + \beta B[0, 1]$ from $0$ for nonempty closed convex $C \in \mathcal{C}$. -/
theorem isStrongCSemidentingPoint_iff_exists_closedBall_superset_add_smul {𝒞 : Set (Set X)}
    {f : StrongDual ℝ X} (h𝒞 : IsCompatibleClass 𝒞)
    (hf : f ∈ Metric.sphere (0 : StrongDual ℝ X) 1) :
    IsStrongCSemidentingPoint 𝒞 f ↔
      ∀ β ≥ (0 : ℝ), ∀ ⦃C : Set X⦄, C ∈ 𝒞 → C.Nonempty → IsClosed C → Convex ℝ C →
        0 < sInf (f '' closure (C + β • Metric.closedBall (0 : X) 1)) →
        ∃ x₀ : X, ∃ r₀ > 0, C + β • Metric.closedBall (0 : X) 1 ⊆ Metric.closedBall x₀ r₀ ∧
          (0 : X) ∉ Metric.closedBall x₀ r₀ :=
  ⟨fun hb _ hβ _ hC hCne _ _ hpos ↦ hb.exists_closedBall_superset_add_smul h𝒞 hβ hC hCne hpos,
    isStrongCSemidentingPoint_of_exists_closedBall_superset_add_smul h𝒞 hf⟩

/-- The `C.Nonempty` guard in the closed-ball separation condition for $C + \beta B[0, 1]$ is
redundant because $\mathrm{sInf}(f(\emptyset)) = 0$ makes $0 < \mathrm{sInf}(\emptyset)$ false. -/
theorem forall_exists_closedBall_superset_add_smul_iff_nonempty {𝒞 : Set (Set X)}
    {f : StrongDual ℝ X} :
    (∀ β ≥ (0 : ℝ), ∀ ⦃C : Set X⦄, C ∈ 𝒞 → IsClosed C → Convex ℝ C →
      0 < sInf (f '' closure (C + β • Metric.closedBall (0 : X) 1)) →
      ∃ x₀ : X, ∃ r₀ > 0, C + β • Metric.closedBall (0 : X) 1 ⊆ Metric.closedBall x₀ r₀ ∧
        (0 : X) ∉ Metric.closedBall x₀ r₀) ↔
      (∀ β ≥ (0 : ℝ), ∀ ⦃C : Set X⦄, C ∈ 𝒞 → C.Nonempty → IsClosed C → Convex ℝ C →
        0 < sInf (f '' closure (C + β • Metric.closedBall (0 : X) 1)) →
        ∃ x₀ : X, ∃ r₀ > 0, C + β • Metric.closedBall (0 : X) 1 ⊆ Metric.closedBall x₀ r₀ ∧
          (0 : X) ∉ Metric.closedBall x₀ r₀) := by
  refine ⟨fun h β hβ C hC _ hCcl hCcv hpos ↦ h β hβ hC hCcl hCcv hpos,
    fun h β hβ C hC hCcl hCcv hpos ↦ ?_⟩
  rcases C.eq_empty_or_nonempty with rfl | hCne
  · simp at hpos
  · exact h β hβ hC hCne hCcl hCcv hpos

private lemma mem_asympSupportSet_of_forall_exists_ball_unitDualSet_subset {𝒞 : Set (Set X)}
    {f : StrongDual ℝ X} (h𝒞 : IsCompatibleClass 𝒞)
    (hd : ∀ ε > 0, ∀ C ∈ 𝒞, ∃ δ > 0, ∃ x ∈ Metric.sphere (0 : X) 1,
      (⋃ z ∈ Metric.sphere (0 : X) 1 ∩ Metric.ball x δ, unitDualSet z) ⊆ dualSetBall C f ε) :
    f ∈ asympSupportSet 𝒞 := by
  refine mem_asympSupportSet_iff.mpr fun C hC ε hε ↦
    (mem_closure_compatTopology_iff h𝒞).mpr fun C₁ hC₁ η₀ hη₀ ↦ ?_
  let η := min η₀ (ε / 2)
  have hη_pos : 0 < η := lt_min hη₀ (half_pos hε)
  let C₀ := C ∪ C₁
  have hC₀_mem : C₀ ∈ 𝒞 := h𝒞.union_mem hC hC₁
  have hC₀_bdd : Bornology.IsBounded C₀ := h𝒞.isBounded hC₀_mem
  obtain ⟨R, hR_pos, hC₀R⟩ := hC₀_bdd.exists_pos_norm_le
  obtain ⟨δ, hδ_pos, x, hx_sph, hU⟩ := hd (η / 2) (half_pos hη_pos) C₀ hC₀_mem
  obtain ⟨g, hg_dual⟩ := unitDualSet_nonempty hx_sph
  have hg_ball₁ : g ∈ dualSetBall C₁ f η₀ :=
    dualSetBall_mono_radius ((half_lt_self hη_pos).le.trans (min_le_left _ _))
      (dualSetBall_anti_set hC₀_bdd Set.subset_union_right
        (hU (Set.mem_biUnion ⟨hx_sph, Metric.mem_ball_self hδ_pos⟩ hg_dual)))
  let δ' := δ / (2 * R)
  have hδ'_pos : 0 < δ' := div_pos hδ_pos (mul_pos two_pos hR_pos)
  have hd₃_le : sliceModulus3 C₀ x δ ≤ η := by
    rw [sliceModulus3_def, dualSetDiam_le_iff hC₀_bdd isBounded_biUnion_unitDualSet]
    refine ⟨hη_pos.le, fun h₁ hh₁ h₂ hh₂ ↦ ?_⟩
    rw [(sub_add_sub_cancel h₁ f h₂).symm]
    have htri := dualSetSeminorm_add_le hC₀_bdd (h₁ - f) (f - h₂)
    rw [dualSetSeminorm_sub_comm C₀ h₁ f] at htri
    linarith [mem_dualSetBall_iff.mp (hU hh₁), mem_dualSetBall_iff.mp (hU hh₂)]
  have hd₁_lt : sliceModulus1 C x δ' < ε := by
    have h1 := sliceModulus1_mono_set hx_sph hC₀_bdd Set.subset_union_left (δ := δ')
    have h2 := sliceModulus1_le_sliceModulus3_of_norm_le hx_sph hC₀R hR_pos hδ'_pos
    rw [mul_div_cancel₀ δ (mul_pos two_pos hR_pos).ne'] at h2
    linarith [(min_le_right η₀ (ε / 2)).trans_lt (half_lt_self hε)]
  exact ⟨g, Set.mem_biUnion (mem_smoothSphere_iff.mpr
    ⟨δ', hδ'_pos, mem_smoothSphereDelta_iff.mpr ⟨hx_sph, hd₁_lt⟩⟩) hg_dual, hg_ball₁⟩

/-- Four-way equivalence characterising a strong $\mathcal{C}$-semidenting point $f \in S(X^*)$:
membership in $\mathrm{asympSupportSet}\;\mathcal{C}$, `IsStrongCSemidentingPoint 𝒞 f`,
closed-ball separation of $C + \beta B[0, 1]$ from $0$, and spherical-cap oscillation into
$B_C(f, \varepsilon)$. -/
theorem isStrongCSemidentingPoint_tfae {𝒞 : Set (Set X)} {f : StrongDual ℝ X}
    (h𝒞 : IsCompatibleClass 𝒞) (hf : f ∈ Metric.sphere (0 : StrongDual ℝ X) 1) :
    List.TFAE
      [f ∈ asympSupportSet 𝒞,
       IsStrongCSemidentingPoint 𝒞 f,
       ∀ β ≥ (0 : ℝ), ∀ ⦃C : Set X⦄, C ∈ 𝒞 → C.Nonempty → IsClosed C → Convex ℝ C →
         0 < sInf (f '' closure (C + β • Metric.closedBall (0 : X) 1)) →
         ∃ x₀ : X, ∃ r₀ > 0, C + β • Metric.closedBall (0 : X) 1 ⊆ Metric.closedBall x₀ r₀ ∧
           (0 : X) ∉ Metric.closedBall x₀ r₀,
       ∀ ε > 0, ∀ C ∈ 𝒞, ∃ δ > 0, ∃ x ∈ Metric.sphere (0 : X) 1,
         (⋃ z ∈ Metric.sphere (0 : X) 1 ∩ Metric.ball x δ, unitDualSet z) ⊆
           dualSetBall C f ε] := by
  tfae_have 1 → 2 := isStrongCSemidentingPoint_of_mem_asympSupportSet h𝒞 hf
  tfae_have 2 ↔ 3 := isStrongCSemidentingPoint_iff_exists_closedBall_superset_add_smul h𝒞 hf
  tfae_have 2 → 4 := fun hb ε hε C hC ↦ by
    obtain ⟨S, hSw, hSB⟩ := (isStrongCSemidentingPoint_iff.mp hb).2 C hC ε hε
    obtain ⟨x, hx_sph, δ, hδ, rfl⟩ := isWeakStarSlice_iff.mp hSw
    exact ⟨δ, hδ.1, x, hx_sph,
      (biUnion_unitDualSet_sphere_inter_ball_subset_weakStarSlice x δ).trans hSB⟩
  tfae_have 4 → 1 := mem_asympSupportSet_of_forall_exists_ball_unitDualSet_subset h𝒞
  tfae_finish

/-- Membership in $\mathrm{asympSupportSet}\;\mathcal{C}$ on $S(X^*)$ is equivalent to being a
strong $\mathcal{C}$-semidenting point. -/
theorem mem_asympSupportSet_iff_isStrongCSemidentingPoint {𝒞 : Set (Set X)} {f : StrongDual ℝ X}
    (h𝒞 : IsCompatibleClass 𝒞) (hf : f ∈ Metric.sphere (0 : StrongDual ℝ X) 1) :
    f ∈ asympSupportSet 𝒞 ↔ IsStrongCSemidentingPoint 𝒞 f :=
  (isStrongCSemidentingPoint_tfae h𝒞 hf).out 1 2

/-- For $f \in S(X^*)$, `IsStrongCSemidentingPoint 𝒞 f` is equivalent to spherical-cap oscillation
of $D$ into $B_C(f, \varepsilon)$ for all $\varepsilon > 0$ and $C \in \mathcal{C}$. -/
theorem isStrongCSemidentingPoint_iff_exists_ball_unitDualSet_subset {𝒞 : Set (Set X)}
    {f : StrongDual ℝ X} (h𝒞 : IsCompatibleClass 𝒞)
    (hf : f ∈ Metric.sphere (0 : StrongDual ℝ X) 1) :
    IsStrongCSemidentingPoint 𝒞 f ↔
      ∀ ε > 0, ∀ C ∈ 𝒞, ∃ δ > 0, ∃ x ∈ Metric.sphere (0 : X) 1,
        (⋃ z ∈ Metric.sphere (0 : X) 1 ∩ Metric.ball x δ, unitDualSet z) ⊆
          dualSetBall C f ε :=
  (isStrongCSemidentingPoint_tfae h𝒞 hf).out 2 4

end StrongCSemidenting

/-! ### Global Characterisations of the Strong $\mathcal{C}$-MIP and Slice-Density Variants -/

section StrongCMIPCharacterisations

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Four-way equivalence among the dual-sphere formulations of norm-$\tau_{\mathcal{C}}$
quasicontinuity of the duality map for any compatible class $\mathcal{C}$. -/
theorem isNormTauQuasicontinuous_tfae {𝒞 : Set (Set X)} (h𝒞 : IsCompatibleClass 𝒞) :
    List.TFAE
      [∀ f ∈ Metric.sphere (0 : StrongDual ℝ X) 1, IsStrongCSemidentingPoint 𝒞 f,
       ∀ ε > 0, ∀ C ∈ 𝒞,
         Metric.sphere (0 : StrongDual ℝ X) 1 ⊆
           @closure _ (compatTopology 𝒞) (⋃ x ∈ smoothSphere ε C, unitDualSet x),
       IsNormTauQuasicontinuous X 𝒞,
       ∀ ⦃A : Set X⦄, A ⊆ Metric.sphere (0 : X) 1 → Metric.sphere (0 : X) 1 ⊆ closure A →
         ∀ ⦃φ : X → StrongDual ℝ X⦄, IsSupportMapping φ →
           Metric.sphere (0 : StrongDual ℝ X) 1 ⊆ @closure _ (compatTopology 𝒞) (φ '' A)] := by
  tfae_have 1 ↔ 2 := by
    refine ⟨fun h1 ε hε C hC f hf ↦ ?_, fun h2 f hf ↦ ?_⟩
    · exact mem_asympSupportSet_iff.mp
        ((mem_asympSupportSet_iff_isStrongCSemidentingPoint h𝒞 hf).mpr (h1 f hf)) C hC ε hε
    · exact (mem_asympSupportSet_iff_isStrongCSemidentingPoint h𝒞 hf).mp
        (mem_asympSupportSet_iff.mpr fun C hC ε hε ↦ h2 ε hε C hC hf)
  tfae_have 1 ↔ 3 := by
    rw [isNormTauQuasicontinuous_iff]
    exact forall₂_congr fun f hf ↦
      isStrongCSemidentingPoint_iff_exists_ball_unitDualSet_subset h𝒞 hf
  tfae_have 3 → 4 := fun hd A hAsph hAdense φ hφ f hf ↦ by
    rw [mem_closure_compatTopology_iff h𝒞]
    intro C hC ε hε
    obtain ⟨δ, hδ, x, hx_sph, hsub⟩ := (isNormTauQuasicontinuous_iff.mp hd) f hf ε hε C hC
    obtain ⟨x₀, hx₀A, hdist⟩ := Metric.mem_closure_iff.mp (hAdense hx_sph) δ hδ
    exact ⟨φ x₀, ⟨x₀, hx₀A, rfl⟩, hsub (Set.mem_biUnion
      ⟨hAsph hx₀A, Metric.mem_ball.mpr (dist_comm x x₀ ▸ hdist)⟩
      (isSupportMapping_iff.mp hφ (hAsph hx₀A)))⟩
  tfae_have 4 → 3 := fun he ↦ by
    by_contra hnot; rw [isNormTauQuasicontinuous_iff] at hnot; push Not at hnot
    obtain ⟨f, hf, ε, hε, C, hC, hbad⟩ := hnot
    let A : Set X := {y ∈ Metric.sphere (0 : X) 1 |
      ∃ g ∈ unitDualSet y, ε ≤ dualSetSeminorm C (f - g)}
    have hAdense : Metric.sphere (0 : X) 1 ⊆ closure A := fun x hx ↦ by
      rw [Metric.mem_closure_iff]; intro δ hδ
      obtain ⟨g, hgU, hg_not⟩ := Set.not_subset.mp (hbad δ hδ x hx)
      rcases Set.mem_iUnion₂.mp hgU with ⟨z, ⟨hz_sph, hz_ball⟩, hg_dual⟩
      exact ⟨z, ⟨hz_sph, g, hg_dual, le_of_not_gt (mem_dualSetBall_iff.not.mp hg_not)⟩,
        dist_comm z x ▸ Metric.mem_ball.mp hz_ball⟩
    classical
    let φ : X → StrongDual ℝ X := fun y ↦ if hy : y ∈ A then hy.2.choose
      else if hys : y ∈ Metric.sphere (0 : X) 1 then (unitDualSet_nonempty hys).choose else 0
    have hφ : IsSupportMapping φ := isSupportMapping_iff.mpr fun y hys ↦ by
      dsimp [φ]; split_ifs with hy
      · exact hy.2.choose_spec.1
      · exact (unitDualSet_nonempty hys).choose_spec
    obtain ⟨_, ⟨y, hyA, rfl⟩, hy_ball⟩ :=
      (mem_closure_compatTopology_iff h𝒞).mp (he (Set.sep_subset _ _) hAdense hφ hf) C hC ε hε
    have hge : ε ≤ dualSetSeminorm C (f - φ y) := by
      dsimp [φ]; rw [dite_eq_left hyA]; exact hyA.2.choose_spec.2
    linarith [mem_dualSetBall_iff.mp hy_ball]
  tfae_finish

private lemma hasStrongCMIP_iff_forall_isStrongCSemidentingPoint_aux [Nontrivial X]
    {𝒞 : Set (Set X)} (h𝒞 : IsCompatibleClass 𝒞) :
    HasStrongCMIP X 𝒞 ↔
      ∀ f ∈ Metric.sphere (0 : StrongDual ℝ X) 1, IsStrongCSemidentingPoint 𝒞 f := by
  constructor
  · intro ha f hf
    refine isStrongCSemidentingPoint_of_exists_closedBall_superset_add_smul h𝒞 hf ?_
    intro β hβ C hC _ hCcl hCcv hpos
    let K : Set X := closure (C + β • Metric.closedBall (0 : X) 1)
    have hK_bdd : Bornology.IsBounded K :=
      ((h𝒞.isBounded hC).add (Metric.isBounded_closedBall.smul₀ β)).closure
    have h0_not : (0 : X) ∉ K := fun h0 ↦ by
      have hle : sInf (f '' K) ≤ 0 := by
        simpa using csInf_le (bddBelow_image_of_isBounded hK_bdd f) ⟨0, h0, map_zero f⟩
      linarith
    obtain ⟨x₀, r₀, hr₀, hK_sub, h0_ball⟩ :=
      isBallInter_iff_forall_notMem.mp (hasStrongCMIP_iff.mp ha hC hCcl hCcv hβ) 0 h0_not
    exact ⟨x₀, r₀, hr₀, subset_closure.trans hK_sub, h0_ball⟩
  · intro hb
    rw [hasStrongCMIP_iff_nonempty]
    intro C hC hCne _ hCcv β hβ
    rw [isBallInter_iff_forall_notMem]
    intro y hy
    obtain ⟨c₀, hc₀⟩ := hCne
    let tr := Homeomorph.subRight y
    let C' := C - {y}
    have hC'_mem : C' ∈ 𝒞 := h𝒞.sub_singleton_mem hC y
    have hC'_ne : C'.Nonempty := ⟨c₀ - y, c₀, hc₀, y, rfl, rfl⟩
    let S' := C' + β • Metric.closedBall (0 : X) 1
    have hS'_eq : S' = tr '' (C + β • Metric.closedBall (0 : X) 1) := by
      ext z; constructor
      · rintro ⟨_, ⟨c, hc, _, hcy, rfl⟩, v, hv, rfl⟩
        rw [Set.mem_singleton_iff.mp hcy]
        exact ⟨c + v, ⟨c, hc, v, hv, rfl⟩, by change (c + v) - y = c - y + v; abel⟩
      · rintro ⟨_, ⟨c, hc, v, hv, rfl⟩, rfl⟩
        exact ⟨c - y, ⟨c, hc, y, rfl, rfl⟩, v, hv, by change (c - y) + v = (c + v) - y; abel⟩
    have hK'_ne : (closure S').Nonempty := ⟨c₀ - y + β • (0 : X), subset_closure (Set.add_mem_add
      ⟨c₀, hc₀, y, rfl, rfl⟩ (Set.smul_mem_smul_set (Metric.mem_closedBall_self zero_le_one)))⟩
    have hC'_cv : Convex ℝ C' := by
      simpa [C', sub_eq_add_neg] using hCcv.add (convex_singleton (-y))
    have hK'_cv : Convex ℝ (closure S') :=
      (hC'_cv.add ((convex_closedBall (0 : X) 1).smul β)).closure
    have hK'_eq : closure S' = tr '' closure (C + β • Metric.closedBall (0 : X) 1) := by
      rw [hS'_eq, ← tr.image_closure]
    have h0_not : (0 : X) ∉ closure S' := fun h0 ↦ by
      rw [hK'_eq] at h0; obtain ⟨w, hw, hw0⟩ := h0; exact hy ((sub_eq_zero.mp hw0) ▸ hw)
    obtain ⟨f, hf_sph, α, hα, hf_gt⟩ :=
      exists_mem_sphere_forall_gt_of_zero_notMem hK'_ne isClosed_closure hK'_cv h0_not
    have hsInf : 0 < sInf (f '' closure S') := by
      obtain ⟨w₀, hw₀⟩ := hK'_ne
      exact hα.trans_le (le_csInf ⟨f w₀, Set.mem_image_of_mem f hw₀⟩
        fun _ ⟨z, hz, hfz⟩ ↦ hfz ▸ (hf_gt z hz).le)
    obtain ⟨x₀, r₀, hr₀, hS'_ball, h0_ball⟩ :=
      (hb f hf_sph).exists_closedBall_superset_add_smul h𝒞 hβ hC'_mem hC'_ne hsInf
    have hback := translate_closedBall_back (y := y)
      (closure_minimal hS'_ball Metric.isClosed_closedBall) h0_ball
    exact ⟨x₀ + y, r₀, hr₀, fun w hw ↦ hback.1 (hK'_eq.symm ▸ ⟨w, hw, rfl⟩), hback.2⟩

/-- Five-way characterisation of the strong $\mathcal{C}$-MIP in a nontrivial real normed space
$X$ for any compatible class $\mathcal{C}$. -/
theorem hasStrongCMIP_tfae [Nontrivial X] {𝒞 : Set (Set X)} (h𝒞 : IsCompatibleClass 𝒞) :
    List.TFAE
      [HasStrongCMIP X 𝒞,
       ∀ f ∈ Metric.sphere (0 : StrongDual ℝ X) 1, IsStrongCSemidentingPoint 𝒞 f,
       ∀ ε > 0, ∀ C ∈ 𝒞,
         Metric.sphere (0 : StrongDual ℝ X) 1 ⊆
           @closure _ (compatTopology 𝒞) (⋃ x ∈ smoothSphere ε C, unitDualSet x),
       IsNormTauQuasicontinuous X 𝒞,
       ∀ ⦃A : Set X⦄, A ⊆ Metric.sphere (0 : X) 1 → Metric.sphere (0 : X) 1 ⊆ closure A →
         ∀ ⦃φ : X → StrongDual ℝ X⦄, IsSupportMapping φ →
           Metric.sphere (0 : StrongDual ℝ X) 1 ⊆ @closure _ (compatTopology 𝒞) (φ '' A)] := by
  have hq := isNormTauQuasicontinuous_tfae h𝒞
  tfae_have 1 ↔ 2 := hasStrongCMIP_iff_forall_isStrongCSemidentingPoint_aux h𝒞
  tfae_have 2 ↔ 3 := hq.out 1 2
  tfae_have 2 ↔ 4 := hq.out 1 3
  tfae_have 4 ↔ 5 := hq.out 3 4
  tfae_finish

/-- In a nontrivial real normed space $X$, $X$ has the strong $\mathcal{C}$-MIP if and only if
every $f \in S(X^*)$ is a strong $\mathcal{C}$-semidenting point. -/
theorem hasStrongCMIP_iff_forall_isStrongCSemidentingPoint [Nontrivial X] {𝒞 : Set (Set X)}
    (h𝒞 : IsCompatibleClass 𝒞) :
    HasStrongCMIP X 𝒞 ↔
      ∀ f ∈ Metric.sphere (0 : StrongDual ℝ X) 1, IsStrongCSemidentingPoint 𝒞 f :=
  (hasStrongCMIP_tfae h𝒞).out 1 2

/-- In a nontrivial real normed space $X$, $X$ has the strong $\mathcal{C}$-MIP if and only if
the duality map on $X$ is norm-$\tau_{\mathcal{C}}$ quasicontinuous. -/
theorem hasStrongCMIP_iff_isNormTauQuasicontinuous [Nontrivial X] {𝒞 : Set (Set X)}
    (h𝒞 : IsCompatibleClass 𝒞) :
    HasStrongCMIP X 𝒞 ↔ IsNormTauQuasicontinuous X 𝒞 :=
  (hasStrongCMIP_tfae h𝒞).out 1 4

/-- In a nontrivial real normed space $X$, $X$ has the strong $\mathcal{C}$-MIP if and only if
every support mapping sends norm-dense subsets of $S(X)$ to $\tau_{\mathcal{C}}$-dense subsets of
$S(X^*)$. -/
theorem hasStrongCMIP_iff_forall_supportMapping_dense [Nontrivial X] {𝒞 : Set (Set X)}
    (h𝒞 : IsCompatibleClass 𝒞) :
    HasStrongCMIP X 𝒞 ↔
      ∀ ⦃A : Set X⦄, A ⊆ Metric.sphere (0 : X) 1 → Metric.sphere (0 : X) 1 ⊆ closure A →
        ∀ ⦃φ : X → StrongDual ℝ X⦄, IsSupportMapping φ →
          Metric.sphere (0 : StrongDual ℝ X) 1 ⊆ @closure _ (compatTopology 𝒞) (φ '' A) :=
  (hasStrongCMIP_tfae h𝒞).out 1 5

/-- Every $f \in S(X^*)$ is a strong $\mathcal{C}$-semidenting point if and only if for every
$\varepsilon > 0$ and $C \in \mathcal{C}$, the points of $S(X^*)$ lying in weak$^*$ slices of
$B(X^*)$ with $C$-diameter at most $\varepsilon$ are $\tau_{\mathcal{C}}$-dense in $S(X^*)$. -/
theorem forall_isStrongCSemidentingPoint_iff_dense_exists_weakStarSlice_diam_le
    {𝒞 : Set (Set X)} (h𝒞 : IsCompatibleClass 𝒞) :
    (∀ f ∈ Metric.sphere (0 : StrongDual ℝ X) 1, IsStrongCSemidentingPoint 𝒞 f) ↔
      ∀ ε > 0, ∀ C ∈ 𝒞, Metric.sphere (0 : StrongDual ℝ X) 1 ⊆
        @closure _ (compatTopology 𝒞)
          {g ∈ Metric.sphere (0 : StrongDual ℝ X) 1 |
            ∃ S, IsWeakStarSlice S ∧ g ∈ S ∧ dualSetDiam C S ≤ ε} := by
  constructor
  · intro hb ε hε C hC
    have himp := ((isNormTauQuasicontinuous_tfae h𝒞).out 1 2).mp hb
    refine (himp (ε / 2) (half_pos hε) C hC).trans (@closure_mono _ (compatTopology 𝒞) _ _ ?_)
    intro g hg
    rcases Set.mem_iUnion₂.mp hg with ⟨x, hx_sm, hg_dual⟩
    obtain ⟨δ, hδ, hx_delta⟩ := mem_smoothSphere_iff.mp hx_sm
    obtain ⟨hx_sph, hd₁⟩ := mem_smoothSphereDelta_iff.mp hx_delta
    let α := min (ε * δ / 4) (1 / 2)
    have hα_pos : 0 < α := lt_min (by positivity) (by norm_num)
    refine ⟨(mem_unitDualSet_iff.mp hg_dual).1, weakStarSlice x α,
      isWeakStarSlice_iff.mpr ⟨x, hx_sph, α, ⟨hα_pos, (min_le_right _ _).trans_lt (by norm_num)⟩,
        rfl⟩, unitDualSet_subset_weakStarSlice hα_pos hg_dual, ?_⟩
    rw [← sliceModulus2_def]
    have hle := sliceModulus2_le_sliceModulus1_add hx_sph (h𝒞.isBounded hC) hα_pos hδ
    have hquot : 2 * α / δ ≤ ε / 2 := by
      rw [div_le_iff₀ hδ]; linarith [min_le_left (ε * δ / 4) (1 / 2)]
    linarith
  · intro hd f hf
    refine isStrongCSemidentingPoint_iff.mpr ⟨hf, fun C hC ε hε ↦ ?_⟩
    obtain ⟨g, ⟨_, S, hSw, hgS, hdiam⟩, hg_ball⟩ :=
      (mem_closure_compatTopology_iff h𝒞).mp (hd (ε / 2) (half_pos hε) C hC hf) C hC
        (ε / 2) (half_pos hε)
    refine ⟨S, hSw, fun h hhS ↦ ?_⟩
    rw [mem_dualSetBall_iff, (sub_add_sub_cancel f g h).symm]
    have hgh :=
      (dualSetSeminorm_sub_le_dualSetDiam (h𝒞.isBounded hC) hSw.isBounded hgS hhS).trans hdiam
    linarith [dualSetSeminorm_add_le (h𝒞.isBounded hC) (f - g) (g - h),
      mem_dualSetBall_iff.mp hg_ball]

/-- If the $\mathcal{C}$-denting points of $B(X^*)$ are $\tau_{\mathcal{C}}$-dense in $S(X^*)$,
then every $f \in S(X^*)$ is a strong $\mathcal{C}$-semidenting point. -/
theorem forall_isStrongCSemidentingPoint_of_dense_isCDentingPoint {𝒞 : Set (Set X)}
    (h𝒞 : IsCompatibleClass 𝒞)
    (hd : Metric.sphere (0 : StrongDual ℝ X) 1 ⊆
      @closure _ (compatTopology 𝒞) {g : StrongDual ℝ X | IsCDentingPoint 𝒞 g}) :
    ∀ f ∈ Metric.sphere (0 : StrongDual ℝ X) 1, IsStrongCSemidentingPoint 𝒞 f := fun f hf ↦ by
  refine isStrongCSemidentingPoint_iff.mpr ⟨hf, fun C hC ε hε ↦ ?_⟩
  obtain ⟨g, hg_dent, hg_ball⟩ :=
    (mem_closure_compatTopology_iff h𝒞).mp (hd hf) C hC (ε / 2) (half_pos hε)
  obtain ⟨S, hSw, hgS, hdiam⟩ := (isCDentingPoint_iff.mp hg_dent).2 C hC (ε / 2) (half_pos hε)
  refine ⟨S, hSw, fun h hhS ↦ ?_⟩
  rw [mem_dualSetBall_iff, (sub_add_sub_cancel f g h).symm]
  have hgh :=
    (dualSetSeminorm_sub_le_dualSetDiam (h𝒞.isBounded hC) hSw.isBounded hgS hhS).trans_lt hdiam
  linarith [dualSetSeminorm_add_le (h𝒞.isBounded hC) (f - g) (g - h),
    mem_dualSetBall_iff.mp hg_ball]

/-- When every weak$^*$ slice of $B(X^*)$ contains a $\mathcal{C}$-denting point, every
$f \in S(X^*)$ is a strong $\mathcal{C}$-semidenting point if and only if the
$\mathcal{C}$-denting points of $B(X^*)$ are $\tau_{\mathcal{C}}$-dense in $S(X^*)$. -/
theorem forall_isStrongCSemidentingPoint_iff_dense_isCDentingPoint {𝒞 : Set (Set X)}
    (h𝒞 : IsCompatibleClass 𝒞)
    (hS : ∀ S, IsWeakStarSlice S → ∃ g ∈ S, IsCDentingPoint 𝒞 g) :
    (∀ f ∈ Metric.sphere (0 : StrongDual ℝ X) 1, IsStrongCSemidentingPoint 𝒞 f) ↔
      Metric.sphere (0 : StrongDual ℝ X) 1 ⊆
        @closure _ (compatTopology 𝒞) {g : StrongDual ℝ X | IsCDentingPoint 𝒞 g} := by
  refine ⟨fun hb f hf ↦ (mem_closure_compatTopology_iff h𝒞).mpr fun C hC ε hε ↦ ?_,
    forall_isStrongCSemidentingPoint_of_dense_isCDentingPoint h𝒞⟩
  obtain ⟨S, hSw, hSB⟩ := (isStrongCSemidentingPoint_iff.mp (hb f hf)).2 C hC ε hε
  obtain ⟨g, hgS, hg_dent⟩ := hS S hSw
  exact ⟨g, hg_dent, hSB hgS⟩

end StrongCMIPCharacterisations

/-! ### Semidenting Characterisation of the $\mathcal{C}$-MIP -/

section CMIPSemidenting

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- In a nontrivial real normed space $X$, $X$ has the $\mathcal{C}$-MIP if and only if every
$f \in S(X^*)$ is a $\mathcal{C}$-semidenting point. -/
theorem hasCMIP_iff_forall_isCSemidentingPoint [Nontrivial X] {𝒞 : Set (Set X)}
    (h𝒞 : IsCompatibleClass 𝒞) :
    HasCMIP X 𝒞 ↔ ∀ f ∈ Metric.sphere (0 : StrongDual ℝ X) 1, IsCSemidentingPoint 𝒞 f := by
  constructor
  · intro hd f hf
    rw [isCSemidentingPoint_iff]
    refine ⟨hf, fun A hA ε hε ↦ ?_⟩
    obtain ⟨R, A', D, C, z₀, y₀, hR_pos, hA_eq, hA'_mem, hA'_D, hD_mem, hD_cv, hD_symm, hD_sub,
      hfz₀, hz₀_D, hC_mem, hC_cl, hC_cv, hC_iff, hy₀_C, hy₀_eq, h0_not_C⟩ :=
      weakStarSlice_rescale_cut_setup h𝒞 hf hA hε
    obtain ⟨x₀, r₀, hr₀, hC_ball, h0_ball⟩ :=
      isBallInter_iff_forall_notMem.mp (hasCMIP_iff.mp hd hC_mem hC_cl hC_cv) 0 h0_not_C
    obtain ⟨S, hSw, hS_approx⟩ := phelps_slice_cut_approx h𝒞 hf hR_pos hε hA_eq hA'_mem hA'_D
      hD_mem hD_cv hD_symm hD_sub hfz₀ hz₀_D hC_iff hy₀_C hy₀_eq le_rfl (by linarith) hC_ball
      (by simpa using h0_ball)
    refine ⟨S, hSw, fun g hgS ↦ ?_⟩
    obtain ⟨hnf_pos, hng_pos, _, _, _, _, hA_lt⟩ := hS_approx g hgS
    let nf := dualSetSeminorm D f
    let ng := dualSetSeminorm D g
    refine mem_coneGen_iff.mpr ⟨ng / nf, (div_pos hng_pos hnf_pos).le, (nf / ng) • g, hA_lt, ?_⟩
    rw [smul_smul, div_mul_div_cancel₀ hnf_pos.ne', div_self hng_pos.ne', one_smul]
  · intro he
    rw [hasCMIP_iff_nonempty]
    intro C hC hCne hCcl hCcv
    rw [isBallInter_iff_forall_notMem]
    intro y hy
    obtain ⟨c₀, hc₀⟩ := hCne
    let tr := Homeomorph.subRight y
    let C' := C - {y}
    have hC'_mem : C' ∈ 𝒞 := h𝒞.sub_singleton_mem hC y
    have hC'_ne : C'.Nonempty := ⟨c₀ - y, c₀, hc₀, y, rfl, rfl⟩
    have hC'_img : tr '' C = C' := by
      ext z; simp only [C', tr, Set.mem_image, Homeomorph.coe_subRight, Set.mem_sub,
        Set.mem_singleton_iff]
      exact ⟨fun ⟨c, hc, h⟩ ↦ ⟨c, hc, y, rfl, h⟩, fun ⟨c, hc, _, rfl, h⟩ ↦ ⟨c, hc, h⟩⟩
    obtain ⟨f, hf_sph, α, hα, hf_gt⟩ := exists_mem_sphere_forall_gt_of_zero_notMem hC'_ne
      (hC'_img ▸ tr.isClosed_image.mpr hCcl)
      (by simpa [C', sub_eq_add_neg] using hCcv.add (convex_singleton (-y)))
      fun ⟨c, hc, _, rfl, hcy⟩ ↦ hy ((sub_eq_zero.mp hcy).symm ▸ hc)
    have hfn : ‖f‖ = 1 := mem_sphere_zero_iff_norm.mp hf_sph
    have hd_pos : 0 < Metric.infDist (0 : X) C' := lt_of_lt_of_le hα <|
      (Metric.le_infDist hC'_ne).mpr fun z hz ↦
        (dist_zero_left z).symm ▸ (hf_gt z hz).le.trans (apply_le_norm_of_norm_le_one hfn.le z)
    obtain ⟨S, hSw, hS_cone⟩ := (isCSemidentingPoint_iff.mp (he f hf_sph)).2 C' hC'_mem α hα
    have hS_pos : ∀ g ∈ S, ∀ z ∈ C', 0 < g z := fun g hgS z hz ↦ by
      obtain ⟨c, hc0, h, hh_ball, hch⟩ := mem_coneGen_iff.mp (hS_cone hgS)
      obtain ⟨x₀, _, δ, hδ, rfl⟩ := isWeakStarSlice_iff.mp hSw
      have hg_ne : g ≠ 0 := by
        rintro rfl; have hgt := (mem_weakStarSlice_iff.mp hgS).2; rw [zero_apply] at hgt
        linarith [hδ.2]
      have hc_ne : c ≠ 0 := by rintro rfl; rw [zero_smul] at hch; exact hg_ne hch.symm
      have hdiff := (abs_apply_le_dualSetSeminorm (h𝒞.isBounded hC'_mem) hz).trans_lt
        (mem_dualSetBall_iff.mp hh_ball)
      rw [sub_apply] at hdiff; rw [← hch, smul_apply, smul_eq_mul]
      exact mul_pos (lt_of_le_of_ne hc0 hc_ne.symm) (by linarith [hf_gt z hz, (abs_lt.mp hdiff).2])
    obtain ⟨x₀, r₀, hr₀, hC'_ball, h0_ball⟩ :=
      exists_closedBall_superset_zero_notMem (h𝒞.isBounded hC'_mem) hd_pos ⟨S, hSw, hS_pos⟩
    have hback := translate_closedBall_back (y := y) hC'_ball h0_ball
    exact ⟨x₀ + y, r₀, hr₀, fun c hc ↦ hback.1 ⟨c, hc, y, rfl, rfl⟩, hback.2⟩

end CMIPSemidenting

end Papers.arxiv_2301_01974
