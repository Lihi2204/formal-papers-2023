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

import Papers.arxiv_2301_01974.Moduli

/-!
# Uniform $\mathcal{C}$-Mazur Intersection Properties and Semidenting Characterisations

This module establishes the six-way characterisation of the strong $\mathcal{C}$-uniform Mazur
intersection property (strong $\mathcal{C}$-UMIP), the finite-dimensional reduction for strong
$\mathcal{K}$-UMIP, the uniform semidenting-slice characterisation of the $\mathcal{C}$-uniform
Mazur intersection property ($\mathcal{C}$-UMIP), and the hierarchy bridges connecting strong
$\mathcal{C}$-UMIP, $\mathcal{C}$-UMIP, strong $\mathcal{C}$-MIP, $\mathcal{C}$-MIP, and the
bounded-set class $\mathcal{B}$ in a real normed space $X$:

1. **Six-way characterisation of strong $\mathcal{C}$-UMIP** (`hasStrongCUMIP_tfae` and
   pairwise equivalences `hasStrongCUMIP_iff_forall_add_smul_closedBall`,
   `hasStrongCUMIP_iff_forall_closedBall`,
   `hasStrongCUMIP_iff_exists_eta_add_smul_closedBall`,
   `hasStrongCUMIP_iff_forall_unitDualSet_ball`,
   `hasStrongCUMIP_iff_forall_smoothSphereDelta`): equivalence of uniform closed-ball
   separation for fattened sets $C + \beta B[0, 1]$ (both universal-$\eta$ and existential-$\eta$
   forms), uniform closed-ball separation for $C$, uniform weak$^*$-slice inclusion into
   $B_C(f, \varepsilon)$, uniform spherical-neighbourhood support inclusion
   $D(S(X) \cap B(x, \delta)) \subseteq B_C(f, \varepsilon)$, and uniform directional smoothness
   support inclusion on $M_{\varepsilon, \delta, C}(X)$.
2. **Equivalence of strong $\mathcal{K}$-UMIP and strong $\mathcal{F}$-UMIP**
   (`hasStrongCUMIP_compactSubsets_iff_finiteDimSubsets`).
3. **Uniform semidenting characterisation of $\mathcal{C}$-UMIP**
   (`hasCUMIP_iff_forall_weakStarSlice_subset_coneGen`): equivalence between
   $\mathcal{C}$-UMIP and uniform inclusion of weak$^*$ slices of $B(X^*)$ into the nonnegative cone
   $\mathrm{cone}(B_C(f, \varepsilon))$ over unit-ball sets $C \in \mathcal{C}$ and functionals
   $f \in S(X^*)$.
4. **Uniform-to-nonuniform and $\mathcal{B}$-UMIP bridges**
   (`HasStrongCUMIP.hasCUMIP`, `HasStrongCUMIP.hasStrongCMIP`,
   `HasCUMIP.hasCMIP`, `hasStrongCUMIP_boundedSubsets_iff_hasCUMIP`).

## Main declarations

- `hasStrongCUMIP_tfae`: six-way equivalence characterising `HasStrongCUMIP X 𝒞` for a
  compatible class $\mathcal{C}$.
- `hasStrongCUMIP_iff_forall_add_smul_closedBall`,
  `hasStrongCUMIP_iff_forall_closedBall`,
  `hasStrongCUMIP_iff_exists_eta_add_smul_closedBall`,
  `hasStrongCUMIP_iff_forall_unitDualSet_ball`,
  `hasStrongCUMIP_iff_forall_smoothSphereDelta`: pairwise equivalences for strong
  $\mathcal{C}$-UMIP.
- `hasStrongCUMIP_compactSubsets_iff_finiteDimSubsets`: equivalence of strong
  $\mathcal{K}$-UMIP and strong $\mathcal{F}$-UMIP.
- `hasCUMIP_iff_forall_weakStarSlice_subset_coneGen`: cone-slice characterisation of
  `HasCUMIP X 𝒞` for a compatible class $\mathcal{C}$.
- `HasStrongCUMIP.hasCUMIP`, `HasStrongCUMIP.hasStrongCMIP`,
  `HasCUMIP.hasCMIP`, `hasStrongCUMIP_boundedSubsets_iff_hasCUMIP`:
  implications from strong to non-strong, uniform to non-uniform, and coincidence of strong
  $\mathcal{B}$-UMIP with $\mathcal{B}$-UMIP.

## Source correspondence

- `main.tex` (`arXiv:2301.01974v1`):
  - Section 4, Theorem 4.2 (, lines 440–576) and Definition 4.3 (lines 578–580):
    `hasStrongCUMIP_tfae`,
    `hasStrongCUMIP_iff_forall_add_smul_closedBall`,
    `hasStrongCUMIP_iff_forall_closedBall`,
    `hasStrongCUMIP_iff_exists_eta_add_smul_closedBall`,
    `hasStrongCUMIP_iff_forall_unitDualSet_ball`, and
    `hasStrongCUMIP_iff_forall_smoothSphereDelta`.
  - Section 4, Corollary 4.4 (lines 584–586):
    `hasStrongCUMIP_compactSubsets_iff_finiteDimSubsets`.
  - Section 4, Definition 4.5 (lines 590–592) and Theorem 4.6 (, lines 596–605):
    `hasCUMIP_iff_forall_weakStarSlice_subset_coneGen`.
  - Section 5, Summary diagram (lines 625–632):
    `HasStrongCUMIP.hasCUMIP`, `HasStrongCUMIP.hasStrongCMIP`,
    `HasCUMIP.hasCMIP`, and `hasStrongCUMIP_boundedSubsets_iff_hasCUMIP`.

## Formalization Notes

None.
-/

@[expose] public section

open Metric Set
open scoped Pointwise

namespace Papers.arxiv_2301_01974

/-! ### Quantitative Geometric and Dual Separation Helpers -/

section Helpers

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma abs_apply_le_norm_of_norm_le_one {f : StrongDual ℝ X} (hf : ‖f‖ ≤ 1) (z : X) :
    |f z| ≤ ‖z‖ := by
  calc
    |f z| = ‖f z‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖f‖ * ‖z‖ := f.le_opNorm z
    _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hf (norm_nonneg z)
    _ = ‖z‖ := one_mul ‖z‖

private lemma apply_le_norm_of_norm_le_one {f : StrongDual ℝ X} (hf : ‖f‖ ≤ 1) (z : X) :
    f z ≤ ‖z‖ :=
  (le_abs_self _).trans (abs_apply_le_norm_of_norm_le_one hf z)

private lemma exists_norm_eq_and_lt_apply {f : StrongDual ℝ X}
    (hf : f ∈ Metric.sphere (0 : StrongDual ℝ X) 1) {R c : ℝ} (hc : 0 < c) (hcR : c < R) :
    ∃ z₀ : X, ‖z₀‖ = R ∧ c < f z₀ := by
  have hR : 0 < R := hc.trans hcR
  have hnf : ‖f‖ = 1 := mem_sphere_zero_iff_norm.mp hf
  by_contra! hle
  have hbound : ‖f‖ ≤ c / R := by
    refine f.opNorm_le_bound (div_pos hc hR).le fun x ↦ ?_
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let z : X := (R / ‖x‖) • x
      have hnz : ‖z‖ = R := by
        dsimp [z]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hR hnx), div_mul_cancel₀ R hnx.ne']
      have hpos : (R / ‖x‖) * f x ≤ c := by simpa [z, smul_eq_mul] using hle z hnz
      have hneg : -((R / ‖x‖) * f x) ≤ c := by
        simpa [z, smul_eq_mul] using hle (-z) (by rw [norm_neg, hnz])
      have habs : (R / ‖x‖) * |f x| ≤ c := by
        rw [← abs_of_pos (div_pos hR hnx), ← abs_mul]
        exact abs_le.mpr ⟨by linarith, hpos⟩
      rw [Real.norm_eq_abs]
      exact (le_div_iff₀' (div_pos hR hnx)).mpr habs |>.trans_eq (by field_simp)
  linarith [(div_lt_one hR).mpr hcR]

private lemma exists_mem_sphere_forall_le_of_le_infDist {A : Set X} {r₀ : ℝ}
    (hAne : A.Nonempty) (hAcv : Convex ℝ A) (hr₀ : 0 < r₀) (hd : r₀ ≤ Metric.infDist (0 : X) A) :
    ∃ f ∈ Metric.sphere (0 : StrongDual ℝ X) 1, ∀ y ∈ A, r₀ ≤ f y := by
  have hdisj : Disjoint (Metric.ball (0 : X) r₀) A := Set.disjoint_left.mpr fun x hxB hxA ↦ by
    have hlt : dist 0 x < r₀ := by simpa [Metric.mem_ball, dist_comm] using hxB
    exact (hlt.trans_le (hd.trans (Metric.infDist_le_dist_of_mem hxA))).false
  obtain ⟨L, u, hLu, huA⟩ :=
    geometric_hahn_banach_open (convex_ball (0 : X) r₀) Metric.isOpen_ball hAcv hdisj
  have hu_pos : 0 < u := by simpa using hLu 0 (Metric.mem_ball_self hr₀)
  obtain ⟨y₀, hy₀⟩ := hAne
  have hL_ne : L ≠ 0 := fun h0 ↦ by have := huA y₀ hy₀; simp [h0] at this; linarith
  have hnL : 0 < ‖L‖ := norm_pos_iff.mpr hL_ne
  have hL_le : ‖L‖ ≤ u / r₀ := by
    refine L.opNorm_le_bound (div_pos hu_pos hr₀).le fun x ↦ ?_
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
      rw [Real.norm_eq_abs]
      by_contra! hgt
      have habs_pos : 0 < |L x| := (mul_nonneg (div_pos hu_pos hr₀).le hnx.le).trans_lt hgt
      have hmul_lt : u * ‖x‖ < r₀ * |L x| :=
        mul_comm |L x| r₀ ▸ (div_lt_iff₀ hr₀).mp (by rwa [mul_div_right_comm])
      have hquot_lt : u * ‖x‖ / |L x| < r₀ := (div_lt_iff₀ habs_pos).mpr (by linarith)
      let t : ℝ := (u * ‖x‖ / |L x| + r₀) / 2
      have ht_pos : 0 < t := by
        have : 0 ≤ u * ‖x‖ / |L x| := div_nonneg (mul_nonneg hu_pos.le hnx.le) habs_pos.le
        dsimp [t]; linarith
      have ht_lt : t < r₀ := by dsimp [t]; linarith
      have ht_gt : u * ‖x‖ < t * |L x| := (div_lt_iff₀ habs_pos).mp (by dsimp [t]; linarith)
      let a : X := (t / ‖x‖) • x
      have ha_norm : ‖a‖ = t := by
        dsimp [a]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos ht_pos hnx), div_mul_cancel₀ t hnx.ne']
      have hpos : (t / ‖x‖) * L x < u := by
        simpa [a, smul_eq_mul] using hLu a (by simpa [Metric.mem_ball, dist_zero_right, ha_norm])
      have hneg : -((t / ‖x‖) * L x) < u := by
        simpa [a, smul_eq_mul] using
          hLu (-a) (by simpa [Metric.mem_ball, dist_zero_right, norm_neg, ha_norm])
      have habs_lt : (t / ‖x‖) * |L x| < u := by
        rw [← abs_of_pos (div_pos ht_pos hnx), ← abs_mul]
        exact abs_lt.mpr ⟨by linarith, hpos⟩
      have := mul_lt_mul_of_pos_right habs_lt hnx
      rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hnx.ne'] at this
      linarith
  refine ⟨‖L‖⁻¹ • L, ?_, fun y hy ↦ ?_⟩
  · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnL),
      inv_mul_cancel₀ hnL.ne']
  · have h1 : r₀ * ‖L‖ ≤ L y := ((le_div_iff₀' hr₀).mp hL_le).trans (huA y hy)
    rw [smul_apply, smul_eq_mul]
    exact (le_inv_mul_iff₀ hnL).mpr (by linarith)

private lemma sub_le_infDist_add_smul_closedBall {S : Set X} {β : ℝ}
    (hSne : S.Nonempty) (hβ : 0 ≤ β) :
    Metric.infDist (0 : X) S - β ≤
      Metric.infDist (0 : X) (S + β • Metric.closedBall (0 : X) 1) := by
  rw [Metric.le_infDist (hSne.add ((Metric.nonempty_closedBall.mpr zero_le_one).smul_set))]
  rintro _ ⟨y, hy, _, ⟨u, hu, rfl⟩, rfl⟩
  have hy_dist : Metric.infDist (0 : X) S ≤ ‖y‖ :=
    (Metric.infDist_le_dist_of_mem hy).trans_eq (dist_zero_left y)
  have hu_norm : ‖β • u‖ ≤ β := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hβ]
    exact mul_le_of_le_one_right hβ (mem_closedBall_zero_iff.mp hu)
  rw [dist_zero_left]
  linarith [show ‖y‖ ≤ ‖y + β • u‖ + ‖β • u‖ by
    simpa [add_sub_cancel_right] using norm_sub_le (y + β • u) (β • u)]

private lemma add_le_infDist_of_le_infDist_add_smul_closedBall {S : Set X} {α ε₁ : ℝ}
    (hSne : S.Nonempty) (hα : 0 ≤ α) (hε₁ : 0 < ε₁)
    (hd : ε₁ ≤ Metric.infDist (0 : X) (S + α • Metric.closedBall (0 : X) 1)) :
    ε₁ + α ≤ Metric.infDist (0 : X) S := by
  rw [Metric.le_infDist hSne]
  intro y hy
  rw [dist_zero_left]
  rcases le_or_gt ‖y‖ α with hyα | hyα
  · exfalso
    have h0mem : (0 : X) ∈ S + α • Metric.closedBall (0 : X) 1 := by
      rcases eq_or_lt_of_le hα with rfl | hα_pos
      · have hy0 : y = 0 := norm_le_zero_iff.mp hyα
        subst hy0
        exact ⟨0, hy, 0, ⟨0, Metric.mem_closedBall_self zero_le_one, zero_smul ℝ 0⟩, add_zero 0⟩
      · have hu : -(α⁻¹ • y) ∈ Metric.closedBall (0 : X) 1 := by
          rw [mem_closedBall_zero_iff, norm_neg, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hα_pos)]
          exact (inv_mul_le_iff₀ hα_pos).mpr (by linarith)
        refine ⟨y, hy, α • -(α⁻¹ • y), Set.smul_mem_smul_set hu, ?_⟩
        dsimp only
        rw [smul_neg, smul_inv_smul₀ hα_pos.ne', add_neg_cancel]
    linarith [Metric.infDist_zero_of_mem h0mem]
  · have hny : 0 < ‖y‖ := hα.trans_lt hyα
    let u : X := -(‖y‖⁻¹ • y)
    have hu : u ∈ Metric.closedBall (0 : X) 1 := by
      rw [mem_closedBall_zero_iff, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hny), inv_mul_cancel₀ hny.ne']
    have hmem := Set.add_mem_add hy (Set.smul_mem_smul_set (a := α) hu)
    have hc_pos : 0 < 1 - α * ‖y‖⁻¹ :=
      sub_pos.mpr (div_eq_mul_inv α ‖y‖ ▸ (div_lt_one hny).mpr hyα)
    have hnorm : ‖y + α • u‖ = ‖y‖ - α := by
      rw [show y + α • u = (1 - α * ‖y‖⁻¹) • y by
        dsimp [u]; rw [sub_smul, one_smul, mul_smul, smul_neg, sub_eq_add_neg],
        norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos, sub_mul, one_mul,
        mul_assoc, inv_mul_cancel₀ hny.ne', mul_one]
    linarith [hd.trans ((Metric.infDist_le_dist_of_mem hmem).trans_eq (dist_zero_left _))]

private lemma inv_smul_subset_closedBall_one_and_infDist {S : Set X} {L ε : ℝ}
    (hL : 0 < L) (hSne : S.Nonempty) (hsubL : S ⊆ Metric.closedBall (0 : X) L)
    (hdist : ε ≤ Metric.infDist (0 : X) S) :
    L⁻¹ • S ⊆ Metric.closedBall (0 : X) 1 ∧ ε / L ≤ Metric.infDist (0 : X) (L⁻¹ • S) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL)]
    exact (inv_mul_le_one₀ hL).mpr (mem_closedBall_zero_iff.mp (hsubL hw))
  · rw [Metric.le_infDist hSne.smul_set]
    rintro _ ⟨w, hw, rfl⟩
    have hw_dist : ε ≤ ‖w‖ :=
      hdist.trans ((Metric.infDist_le_dist_of_mem hw).trans_eq (dist_zero_left w))
    rw [dist_zero_left, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL), ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right hw_dist hL.le

private lemma closedAbsConvexHull_superlevel_props {𝒞 : Set (Set X)} (h𝒞 : IsCompatibleClass 𝒞)
    {C : Set X} (hC : C ∈ 𝒞) (hCB : C ⊆ Metric.closedBall (0 : X) 1)
    {f : StrongDual ℝ X} (hf : f ∈ Metric.sphere (0 : StrongDual ℝ X) 1)
    {R R_diam c τ : ℝ} (hR : 1 ≤ R) (hRR : R ≤ R_diam) (hτ_pos : 0 < c) (hcR : c < R)
    (hτc : τ ≤ c) :
    ∃ z₀ : X,
      let D := closedAbsConvexHull ℝ (C ∪ {z₀})
      let A := {y ∈ D | τ ≤ f y}
      ‖z₀‖ = R ∧ c < f z₀ ∧ D ∈ 𝒞 ∧ D ⊆ Metric.closedBall (0 : X) R ∧
        C ⊆ D ∧ z₀ ∈ D ∧ Balanced ℝ D ∧ Convex ℝ D ∧ (∀ x ∈ D, -x ∈ D) ∧
        A ∈ 𝒞 ∧ z₀ ∈ A ∧ IsClosed A ∧ Convex ℝ A ∧
        Metric.diam A ≤ 2 * R_diam ∧ τ ≤ Metric.infDist (0 : X) A := by
  obtain ⟨z₀, hz₀_norm, hfz₀⟩ := exists_norm_eq_and_lt_apply hf hτ_pos hcR
  refine ⟨z₀, ?_⟩
  let D := closedAbsConvexHull ℝ (C ∪ {z₀})
  let A := {y ∈ D | τ ≤ f y}
  have hD_mem : D ∈ 𝒞 := h𝒞.closedAbsConvexHull_mem (h𝒞.union_singleton_mem hC z₀)
  have hDB : D ⊆ Metric.closedBall (0 : X) R :=
    closedAbsConvexHull_min (by rintro x (hxC | rfl); exacts
      [Metric.closedBall_subset_closedBall hR (hCB hxC), mem_closedBall_zero_iff.mpr hz₀_norm.le])
      ⟨balanced_closedBall_zero, convex_closedBall 0 R⟩ Metric.isClosed_closedBall
  have hCD : C ⊆ D := Set.subset_union_left.trans subset_closedAbsConvexHull
  have hz₀D : z₀ ∈ D := subset_closedAbsConvexHull (Or.inr rfl)
  have hD_bal : Balanced ℝ D := absConvex_convexClosedHull.1
  have hD_conv : Convex ℝ D := absConvex_convexClosedHull.2
  have hD_symm : ∀ x ∈ D, -x ∈ D := fun x hx ↦ by
    simpa using hD_bal (-1 : ℝ) (by norm_num) (Set.smul_mem_smul_set hx)
  have hz₀A : z₀ ∈ A := ⟨hz₀D, hτc.trans hfz₀.le⟩
  have hA_sub : A ⊆ Metric.closedBall (0 : X) R_diam :=
    (Set.sep_subset _ _).trans (hDB.trans (Metric.closedBall_subset_closedBall hRR))
  refine ⟨hz₀_norm, hfz₀, hD_mem, hDB, hCD, hz₀D, hD_bal, hD_conv, hD_symm,
    h𝒞.subset_mem hD_mem (Set.sep_subset _ _), hz₀A,
    isClosed_closedAbsConvexHull.inter (isClosed_le continuous_const f.continuous),
    hD_conv.inter ((convex_Ici τ).linear_preimage f.toLinearMap),
    (Metric.diam_mono hA_sub Metric.isBounded_closedBall).trans
      (Metric.diam_closedBall (x := (0 : X)) (zero_le_one.trans (hR.trans hRR))), ?_⟩
  rw [Metric.le_infDist ⟨z₀, hz₀A⟩]
  exact fun y hy ↦ (dist_zero_left y).symm ▸
    hy.2.trans (apply_le_norm_of_norm_le_one (mem_sphere_zero_iff_norm.mp hf).le y)

private lemma weakStarSlice_forall_gt_of_subset_closedBall {A : Set X} {x₀ : X}
    {K α γ r₁ : ℝ} (hK : 0 < K) (hα : 0 < α) (hα_lt : α < γ) (hr₁ : 0 ≤ r₁) (hr₁K : r₁ ≤ K)
    (hA_sub : A ⊆ Metric.closedBall x₀ r₁) (hnorm_x₀ : r₁ + γ ≤ ‖x₀‖) :
    ‖x₀‖⁻¹ • x₀ ∈ Metric.sphere (0 : X) 1 ∧
      ∀ g ∈ weakStarSlice (‖x₀‖⁻¹ • x₀) ((γ - α) / (K + γ)),
        ‖g‖ ≤ 1 ∧ ∀ y ∈ A, α < g y := by
  have hγ_pos : 0 < γ := hα.trans hα_lt
  have hrγ_pos : 0 < r₁ + γ := add_pos_of_nonneg_of_pos hr₁ hγ_pos
  have hnx₀ : 0 < ‖x₀‖ := hrγ_pos.trans_le hnorm_x₀
  let u₀ : X := ‖x₀‖⁻¹ • x₀
  have hu₀ : u₀ ∈ Metric.sphere (0 : X) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnx₀),
      inv_mul_cancel₀ hnx₀.ne']
  refine ⟨hu₀, fun g hg ↦ ?_⟩
  obtain ⟨hg_ball, hg_u₀⟩ := mem_weakStarSlice_iff.mp hg
  have hg_norm : ‖g‖ ≤ 1 := mem_closedBall_zero_iff.mp hg_ball
  have hKγ_pos : 0 < K + γ := add_pos hK hγ_pos
  have hfrac_le : (r₁ + α) / (r₁ + γ) ≤ 1 - (γ - α) / (K + γ) := by
    have heq : 1 - (γ - α) / (K + γ) = (K + α) / (K + γ) := by
      have := hKγ_pos.ne'; field_simp; ring
    rw [heq, div_le_div_iff₀ hrγ_pos hKγ_pos]
    nlinarith
  have h1 : (r₁ + α) / (r₁ + γ) < ‖x₀‖⁻¹ * g x₀ := by
    simpa [u₀, smul_eq_mul] using hfrac_le.trans_lt hg_u₀
  have h2 : ((r₁ + α) / (r₁ + γ)) * ‖x₀‖ < g x₀ := mul_comm ‖x₀‖ _ ▸ (lt_inv_mul_iff₀ hnx₀).mp h1
  have h3 : r₁ + α ≤ ((r₁ + α) / (r₁ + γ)) * ‖x₀‖ :=
    (div_mul_cancel₀ (r₁ + α) hrγ_pos.ne').symm.trans_le
      (mul_le_mul_of_nonneg_left hnorm_x₀ (div_nonneg (add_nonneg hr₁ hα.le) hrγ_pos.le))
  refine ⟨hg_norm, fun y hyA ↦ ?_⟩
  have hxy : ‖x₀ - y‖ ≤ r₁ := by simpa [Metric.mem_closedBall, dist_eq_norm'] using hA_sub hyA
  have hsub : g x₀ - g y ≤ r₁ :=
    ((map_sub g x₀ y).symm ▸ apply_le_norm_of_norm_le_one hg_norm (x₀ - y)).trans hxy
  linarith [h3.trans_lt h2]

private lemma weakStarSlice_subset_dualSetBall_of_ball_sep {C D : Set X} {z₀ x₀ : X}
    {f : StrongDual ℝ X} {ε ε₀ K γ r₁ : ℝ}
    (hε₀ : 0 < ε₀) (hε₀_le : ε₀ ≤ ε)
    (hDB : D ⊆ Metric.closedBall (0 : X) (1 + ε₀ / 2))
    (hCD : C ⊆ D) (hz₀D : z₀ ∈ D) (hD_conv : Convex ℝ D) (hD_bal : Balanced ℝ D)
    (hD_symm : ∀ x ∈ D, -x ∈ D)
    (hf : f ∈ Metric.sphere (0 : StrongDual ℝ X) 1) (hfz₀ : 1 + ε₀ / 4 < f z₀)
    (hK : 0 < K) (hα_lt : ε₀ / (4 + ε₀) < γ) (hr₁ : 0 ≤ r₁) (hr₁K : r₁ ≤ K)
    (hA_sub : {y ∈ D | ε₀ / 4 ≤ f y} ⊆ Metric.closedBall x₀ r₁)
    (hnorm_x₀ : r₁ + γ < ‖x₀‖) :
    ‖x₀‖⁻¹ • x₀ ∈ Metric.sphere (0 : X) 1 ∧
      weakStarSlice (‖x₀‖⁻¹ • x₀) ((γ - ε₀ / (4 + ε₀)) / (K + γ)) ⊆ dualSetBall C f ε := by
  let α : ℝ := ε₀ / (4 + ε₀)
  have hα_pos : 0 < α := div_pos hε₀ (by linarith)
  obtain ⟨hu₀, hslice_gt⟩ := weakStarSlice_forall_gt_of_subset_closedBall hK hα_pos hα_lt
    hr₁ hr₁K hA_sub hnorm_x₀.le
  refine ⟨hu₀, fun g hg ↦ ?_⟩
  obtain ⟨hg_norm, hg_pos_A⟩ := hslice_gt g hg
  have hD_bdd : Bornology.IsBounded D := Metric.isBounded_closedBall.subset hDB
  have hDR : ∀ y ∈ D, ‖y‖ ≤ 1 + ε₀ / 2 := fun y hy ↦ mem_closedBall_zero_iff.mp (hDB hy)
  have hnf_le : dualSetSeminorm D f ≤ 1 + ε₀ / 2 := by
    simpa [mem_sphere_zero_iff_norm.mp hf] using
      dualSetSeminorm_le_norm_mul hDR (by positivity) (f := f)
  have hng_le : dualSetSeminorm D g ≤ 1 + ε₀ / 2 :=
    (dualSetSeminorm_le_norm_mul hDR (by positivity)).trans
      (mul_le_of_le_one_right (by positivity) hg_norm)
  have hnf_gt : 1 < dualSetSeminorm D f :=
    (by linarith : 1 < f z₀).trans_le
      ((le_abs_self _).trans (abs_apply_le_dualSetSeminorm hD_bdd hz₀D))
  have hng_gt : 1 < dualSetSeminorm D g := by
    have hfz₀_pos : 0 < f z₀ := by linarith
    let t : ℝ := (ε₀ / 4) / f z₀
    have ht_pos : 0 < t := div_pos (by positivity) hfz₀_pos
    have ht_lt : t < 1 := (div_lt_one hfz₀_pos).mpr (by linarith)
    have htz₀_D : t • z₀ ∈ D :=
      hD_bal t (by rw [Real.norm_eq_abs, abs_of_pos ht_pos]; exact ht_lt.le)
        (Set.smul_mem_smul_set hz₀D)
    have hft : f (t • z₀) = ε₀ / 4 := by
      dsimp [t]; rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hfz₀_pos.ne']
    have hgt : α < t * g z₀ := by
      simpa [map_smul, smul_eq_mul] using hg_pos_A (t • z₀) ⟨htz₀_D, hft.symm.le⟩
    have hmul : α * f z₀ < (ε₀ / 4) * g z₀ := by
      have h1 := mul_lt_mul_of_pos_right hgt hfz₀_pos
      dsimp [t] at h1
      rwa [mul_right_comm, div_mul_cancel₀ _ hfz₀_pos.ne'] at h1
    have hid : α * (1 + ε₀ / 4) = ε₀ / 4 := by
      dsimp [α]; have : 4 + ε₀ ≠ 0 := by positivity
      field_simp
    have hα_prod : ε₀ / 4 < α * f z₀ := hid.symm.trans_lt (mul_lt_mul_of_pos_left hfz₀ hα_pos)
    have hgz₀_gt : 1 < g z₀ :=
      lt_of_mul_lt_mul_left (by linarith : (ε₀ / 4) * 1 < (ε₀ / 4) * g z₀) (by positivity)
    exact hgz₀_gt.trans_le ((le_abs_self _).trans (abs_apply_le_dualSetSeminorm hD_bdd hz₀D))
  let nf := dualSetSeminorm D f
  let ng := dualSetSeminorm D g
  have hng_pos : 0 < ng := zero_lt_one.trans hng_gt
  have hphelps : dualSetSeminorm D (f - (nf / ng) • g) ≤ ε₀ / 2 := by
    have h := dualSetSeminorm_sub_smul_le hD_bdd hD_conv hD_symm (zero_lt_one.trans hnf_gt)
      hng_pos (by positivity : 0 ≤ ε₀ / 4)
      (fun y hy hfy ↦ hα_pos.le.trans (hg_pos_A y ⟨hy, hfy⟩).le)
    linarith
  have hscale : dualSetSeminorm D ((nf / ng - 1) • g) < ε₀ / 2 := by
    rw [dualSetSeminorm_smul_right, show nf / ng - 1 = (nf - ng) / ng by
      rw [sub_div, div_self hng_pos.ne'], abs_div, abs_of_pos hng_pos,
      div_mul_cancel₀ _ hng_pos.ne']
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hsplit : f - g = (f - (nf / ng) • g) + (nf / ng - 1) • g := by module
  rw [mem_dualSetBall_iff]
  calc
    dualSetSeminorm C (f - g) ≤ dualSetSeminorm D (f - g) := dualSetSeminorm_mono hD_bdd hCD
    _ ≤ dualSetSeminorm D (f - (nf / ng) • g) + dualSetSeminorm D ((nf / ng - 1) • g) := by
      rw [hsplit]; exact dualSetSeminorm_add_le hD_bdd _ _
    _ < ε₀ / 2 + ε₀ / 2 := add_lt_add_of_le_of_lt hphelps hscale
    _ = ε₀ := add_halves ε₀
    _ ≤ ε := hε₀_le

private lemma rescale_closedBall_superset {S : Set X} {x : X} {L l r₁ : ℝ}
    (hL : 0 < L) (hl : 0 < l) (hr₁ : 0 < r₁) (hx : x ∈ Metric.sphere (0 : X) 1)
    (hsub : L⁻¹ • S ⊆ Metric.closedBall (l • x) r₁) :
    S ⊆ Metric.closedBall ((L * l) • x) (L * r₁) ∧
      L * (l - r₁) ≤ Metric.infDist (0 : X) (Metric.closedBall ((L * l) • x) (L * r₁)) := by
  refine ⟨fun w hw ↦ ?_, ?_⟩
  · have hdist_L : ‖L⁻¹ • w - l • x‖ ≤ r₁ := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hsub (Set.smul_mem_smul_set hw)
    rw [Metric.mem_closedBall, dist_eq_norm,
      show w - (L * l) • x = L • (L⁻¹ • w - l • x) by
        rw [smul_sub, smul_inv_smul₀ hL.ne', mul_smul],
      norm_smul, Real.norm_eq_abs, abs_of_pos hL]
    exact mul_le_mul_of_nonneg_left hdist_L hL.le
  · rw [infDist_zero_closedBall (mul_pos hL hr₁).le, norm_smul, Real.norm_eq_abs,
      abs_of_pos (mul_pos hL hl), mem_sphere_zero_iff_norm.mp hx, mul_one, ← mul_sub]
    exact le_max_left _ _

end Helpers

/-! ### Six-Way Characterisation of Strong $\mathcal{C}$-UMIP -/

section StrongCUMIP

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma hasStrongCUMIP_of_forall_closedBall {𝒞 : Set (Set X)} (h𝒞 : IsCompatibleClass 𝒞)
    (hb : ∀ ε > 0, ∀ M ≥ (2 : ℝ), ∀ η ∈ Set.Ioo 0 ε, ∃ K > 0,
      ∀ ⦃C : Set X⦄, C ∈ 𝒞 → IsClosed C → Convex ℝ C → Metric.diam C ≤ M →
        ε ≤ Metric.infDist 0 C →
        ∃ z₀ : X, ∃ r ∈ Set.Ioc 0 K,
          C ⊆ Metric.closedBall z₀ r ∧ η < Metric.infDist 0 (Metric.closedBall z₀ r)) :
    HasStrongCUMIP X 𝒞 := by
  rw [hasStrongCUMIP_iff]
  intro ε hε
  let ε₀ : ℝ := min ε 1
  have hε₀ : 0 < ε₀ := lt_min hε zero_lt_one
  have hε₀_le_one : ε₀ ≤ 1 := min_le_right ε 1
  let α : ℝ := ε₀ / (4 + ε₀)
  have hα_pos : 0 < α := div_pos hε₀ (by linarith)
  have hα_lt : α < ε₀ / 4 := div_lt_div_of_pos_left hε₀ (by norm_num) (by linarith)
  let η : ℝ := (α + ε₀ / 4) / 2
  have hη_Ioo : η ∈ Set.Ioo 0 (ε₀ / 4) := ⟨by dsimp [η]; linarith, by dsimp [η]; linarith⟩
  have hα_lt_η : α < η := by dsimp [η]; linarith
  obtain ⟨K, hK, HK⟩ := hb (ε₀ / 4) (by positivity) 4 (by norm_num) η hη_Ioo
  refine ⟨(η - α) / (K + η), div_pos (sub_pos.mpr hα_lt_η) (by linarith), fun C hC hCB f hf ↦ ?_⟩
  obtain ⟨z₀, _, hfz₀, _, hDB, hCD, hz₀D, hD_bal, hD_conv, hD_symm,
      hA_mem, _, hA_closed, hA_conv, hA_diam, hA_dist⟩ :=
    closedAbsConvexHull_superlevel_props h𝒞 hC hCB hf (R := 1 + ε₀ / 2) (R_diam := 2)
      (c := 1 + ε₀ / 4) (τ := ε₀ / 4) (by linarith) (by linarith) (by positivity)
      (by linarith) (by linarith)
  obtain ⟨x₀, r, hr, hA_ball, hη_dist⟩ :=
    HK hA_mem hA_closed hA_conv (hA_diam.trans_eq (by norm_num)) hA_dist
  rw [infDist_zero_closedBall hr.1.le] at hη_dist
  have hnorm_x₀ : r + η < ‖x₀‖ := by
    rcases le_or_gt (‖x₀‖ - r) 0 with hle | hgt
    · rw [max_eq_right hle] at hη_dist; linarith [hη_Ioo.1]
    · rw [max_eq_left hgt.le] at hη_dist; linarith
  obtain ⟨hu₀, hslice⟩ := weakStarSlice_subset_dualSetBall_of_ball_sep hε₀ (min_le_left ε 1)
    hDB hCD hz₀D hD_conv hD_bal hD_symm hf hfz₀ hK hα_lt_η hr.1.le hr.2 hA_ball hnorm_x₀
  exact ⟨_, hu₀, hslice⟩

private lemma hasStrongCUMIP_of_exists_eta_add_smul_closedBall {𝒞 : Set (Set X)}
    (h𝒞 : IsCompatibleClass 𝒞)
    (hc : ∀ ε > 0, ∀ β ≥ (0 : ℝ), ∀ M ≥ (2 : ℝ), ∃ K > 0, ∃ η ∈ Set.Ioo 0 ε,
      ∀ ⦃C : Set X⦄, C ∈ 𝒞 → IsClosed C → Convex ℝ C → Metric.diam C ≤ M →
        ε ≤ Metric.infDist 0 (C + β • Metric.closedBall 0 1) →
        ∃ z₀ : X, ∃ r ∈ Set.Ioc 0 K,
          C + β • Metric.closedBall 0 1 ⊆ Metric.closedBall z₀ r ∧
            η < Metric.infDist 0 (Metric.closedBall z₀ r)) :
    HasStrongCUMIP X 𝒞 := by
  rw [hasStrongCUMIP_iff]
  intro ε hε
  let ε₀ : ℝ := min ε 1
  have hε₀ : 0 < ε₀ := lt_min hε zero_lt_one
  have hε₀_le_one : ε₀ ≤ 1 := min_le_right ε 1
  let α : ℝ := ε₀ / (4 + ε₀)
  have hα_pos : 0 < α := div_pos hε₀ (by linarith)
  have hα_lt : α < ε₀ / 4 := div_lt_div_of_pos_left hε₀ (by norm_num) (by linarith)
  let β : ℝ := (α + ε₀ / 4) / 2
  have hβ_pos : 0 < β := by dsimp [β]; linarith
  have hα_lt_β : α < β := by dsimp [β]; linarith
  have hβ_lt : β < ε₀ / 4 := by dsimp [β]; linarith
  obtain ⟨K, hK, η, hη_Ioo, HK⟩ := hc (ε₀ / 4 - β) (sub_pos.mpr hβ_lt) β hβ_pos.le 4 (by norm_num)
  refine ⟨(β - α) / (K + β), div_pos (sub_pos.mpr hα_lt_β) (by linarith), fun C hC hCB f hf ↦ ?_⟩
  obtain ⟨z₀, hz₀_norm, hfz₀, _, hDB, hCD, hz₀D, hD_bal, hD_conv, hD_symm,
      hA_mem, hz₀A, hA_closed, hA_conv, hA_diam, hA_dist⟩ :=
    closedAbsConvexHull_superlevel_props h𝒞 hC hCB hf (R := 1 + ε₀ / 2) (R_diam := 2)
      (c := 1 + ε₀ / 4) (τ := ε₀ / 4) (by linarith) (by linarith) (by positivity)
      (by linarith) (by linarith)
  have hAB_dist := (sub_le_sub_right hA_dist β).trans
    (sub_le_infDist_add_smul_closedBall ⟨z₀, hz₀A⟩ hβ_pos.le)
  obtain ⟨x₀, r, hr, hAB_ball, hη_dist⟩ :=
    HK hA_mem hA_closed hA_conv (hA_diam.trans_eq (by norm_num)) hAB_dist
  have hβ_le_r : β ≤ r := by
    have hnz₀ : 0 < ‖z₀‖ := by linarith
    let u : X := ‖z₀‖⁻¹ • z₀
    have hu_norm : ‖u‖ = 1 := by
      dsimp [u]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnz₀), inv_mul_cancel₀ hnz₀.ne']
    have huB : u ∈ Metric.closedBall (0 : X) 1 := mem_closedBall_zero_iff.mpr hu_norm.le
    have hnuB : -u ∈ Metric.closedBall (0 : X) 1 := by
      rw [mem_closedBall_zero_iff, norm_neg, hu_norm]
    have hp := hAB_ball (Set.add_mem_add hz₀A (Set.smul_mem_smul_set huB))
    have hm := hAB_ball (Set.add_mem_add hz₀A (Set.smul_mem_smul_set hnuB))
    have h2β : 2 * β = dist (z₀ + β • u) (z₀ + β • (-u)) := by
      rw [dist_eq_norm, show (z₀ + β • u) - (z₀ + β • (-u)) = (2 * β) • u by
        rw [smul_neg, two_mul, add_smul]; abel,
        norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hu_norm, mul_one]
    linarith [dist_triangle (z₀ + β • u) x₀ (z₀ + β • (-u)),
      Metric.mem_closedBall.mp hp, dist_comm x₀ (z₀ + β • (-u)) ▸ Metric.mem_closedBall.mp hm]
  have hA_ball : {y ∈ closedAbsConvexHull ℝ (C ∪ {z₀}) | ε₀ / 4 ≤ f y} ⊆
      Metric.closedBall x₀ (r - β) := by
    rwa [subset_closedBall_iff_add_smul_closedBall_subset (sub_nonneg.mpr hβ_le_r) hβ_pos.le,
      sub_add_cancel]
  rw [infDist_zero_closedBall hr.1.le] at hη_dist
  have hnorm_x₀ : (r - β) + β < ‖x₀‖ := by
    rcases le_or_gt (‖x₀‖ - r) 0 with hle | hgt
    · rw [max_eq_right hle] at hη_dist; linarith [hη_Ioo.1]
    · rw [max_eq_left hgt.le] at hη_dist; linarith [hη_Ioo.1]
  obtain ⟨hu₀, hslice⟩ := weakStarSlice_subset_dualSetBall_of_ball_sep hε₀ (min_le_left ε 1)
    hDB hCD hz₀D hD_conv hD_bal hD_symm hf hfz₀ hK hα_lt_β
    (sub_nonneg.mpr hβ_le_r) (by linarith [hr.2]) hA_ball hnorm_x₀
  exact ⟨_, hu₀, hslice⟩

private lemma add_smul_closedBall_case_bounded {𝒞 : Set (Set X)} (h𝒞 : IsCompatibleClass 𝒞)
    {C : Set X} {ε β M η δ₀ : ℝ}
    (hε : 0 < ε) (hβ : 0 ≤ β) (hM : 2 ≤ M) (hη : η ∈ Set.Ioo 0 ε) (hδ₀ : 0 < δ₀)
    (Hδ₀ : ∀ ⦃C₁ : Set X⦄, C₁ ∈ 𝒞 → C₁ ⊆ Metric.closedBall 0 1 →
      ∀ ⦃f : StrongDual ℝ X⦄, f ∈ Metric.sphere 0 1 →
        ∃ x ∈ Metric.sphere (0 : X) 1,
          weakStarSlice x δ₀ ⊆
            dualSetBall C₁ f (ε / (M + ε + 2 * β) - η / (M + ε + 2 * β)))
    (hC : C ∈ 𝒞) (hC_ne : C.Nonempty) (hCv : Convex ℝ C)
    (hdist : ε ≤ Metric.infDist 0 (C + β • Metric.closedBall 0 1))
    (hsubL : C + β • Metric.closedBall (0 : X) 1 ⊆ Metric.closedBall (0 : X) (M + ε + 2 * β)) :
    let L := M + ε + 2 * β
    let δ := min δ₀ (1 / 2)
    ∃ z₀ : X, ∃ r ∈ Set.Ioc 0 ((L + ε) / δ),
      C + β • Metric.closedBall 0 1 ⊆ Metric.closedBall z₀ r ∧
        η < Metric.infDist 0 (Metric.closedBall z₀ r) := by
  let L : ℝ := M + ε + 2 * β
  have hL_pos : 0 < L := by dsimp [L]; linarith
  let ε₁ : ℝ := ε / L
  let η₁ : ℝ := η / L
  have hε₁_pos : 0 < ε₁ := div_pos hε hL_pos
  have hη₁_pos : 0 < η₁ := div_pos hη.1 hL_pos
  have hη₁_lt : η₁ < ε₁ := div_lt_div_of_pos_right hη.2 hL_pos
  let δ : ℝ := min δ₀ (1 / 2)
  have hδ_pos : 0 < δ := lt_min hδ₀ (by norm_num)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right δ₀ (1 / 2)
  have hδ_Ioo : δ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hδ_pos, by linarith⟩
  have h2δ_pos : 0 < 2 - δ := by linarith
  let K : ℝ := (L + ε) / δ
  let C₁ : Set X := L⁻¹ • C
  let α : ℝ := β / L
  have hα_nonneg : 0 ≤ α := div_nonneg hβ hL_pos.le
  let D : Set X := C₁ + α • Metric.closedBall (0 : X) 1
  have hD_eq : D = L⁻¹ • (C + β • Metric.closedBall (0 : X) 1) := by
    ext y; simp only [D, C₁, α, Set.mem_add, Set.mem_smul_set]
    exact ⟨fun ⟨_, ⟨c, hc, rfl⟩, _, ⟨u, hu, rfl⟩, hy⟩ ↦
        ⟨c + β • u, ⟨c, hc, β • u, ⟨u, hu, rfl⟩, rfl⟩, by
          rw [← hy, smul_add, smul_smul, div_eq_inv_mul]⟩,
      fun ⟨_, ⟨c, hc, _, ⟨u, hu, rfl⟩, rfl⟩, hy⟩ ↦
        ⟨L⁻¹ • c, ⟨c, hc, rfl⟩, (β / L) • u, ⟨u, hu, rfl⟩, by
          rw [← hy, smul_add, smul_smul, div_eq_inv_mul]⟩⟩
  have hCB_ne : (C + β • Metric.closedBall (0 : X) 1).Nonempty :=
    hC_ne.add ((Metric.nonempty_closedBall.mpr zero_le_one).smul_set)
  obtain ⟨hDB, hD_dist⟩ := inv_smul_subset_closedBall_one_and_infDist hL_pos hCB_ne hsubL hdist
  rw [← hD_eq] at hDB hD_dist
  have hC₁B : C₁ ⊆ Metric.closedBall (0 : X) 1 := fun y hy ↦
    hDB ⟨y, hy, 0, ⟨0, Metric.mem_closedBall_self zero_le_one, smul_zero α⟩, add_zero y⟩
  have hC₁_dist := add_le_infDist_of_le_infDist_add_smul_closedBall hC_ne.smul_set hα_nonneg
    hε₁_pos hD_dist
  obtain ⟨f, hf, hfC₁⟩ := exists_mem_sphere_forall_le_of_le_infDist hC_ne.smul_set (hCv.smul L⁻¹)
    (add_pos_of_pos_of_nonneg hε₁_pos hα_nonneg) hC₁_dist
  obtain ⟨x, hx, hslice₀⟩ := Hδ₀ (h𝒞.smul_mem hC L⁻¹) hC₁B hf
  have hslice := (weakStarSlice_mono (min_le_left δ₀ (1 / 2))).trans hslice₀
  let D' : Set X := D + η₁ • Metric.closedBall (0 : X) 1
  have hD_ne : D.Nonempty := hD_eq ▸ hCB_ne.smul_set
  have hD'_ne : D'.Nonempty := hD_ne.add ((Metric.nonempty_closedBall.mpr zero_le_one).smul_set)
  have hD'_sub : D' ⊆ Metric.closedBall (0 : X) (1 + η₁) := by
    rintro _ ⟨d, hdD, _, ⟨u, hu, rfl⟩, rfl⟩
    rw [mem_closedBall_zero_iff]
    have hu_le : ‖η₁ • u‖ ≤ η₁ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hη₁_pos]
      exact mul_le_of_le_one_right hη₁_pos.le (mem_closedBall_zero_iff.mp hu)
    linarith [norm_add_le d (η₁ • u), mem_closedBall_zero_iff.mp (hDB hdD)]
  have hD'_dist_pos : 0 < Metric.infDist (0 : X) D' := by
    linarith [sub_le_infDist_add_smul_closedBall hD_ne hη₁_pos.le]
  have hpos_D' : ∀ g ∈ weakStarSlice x δ, ∀ w ∈ D', 0 < g w := by
    intro g hg w hw
    have hg_norm : ‖g‖ ≤ 1 := mem_closedBall_zero_iff.mp (mem_weakStarSlice_iff.mp hg).1
    have hg_ball : dualSetSeminorm C₁ (f - g) < ε₁ - η₁ := mem_dualSetBall_iff.mp (hslice hg)
    rcases Set.mem_add.mp hw with ⟨d, hdD, _, ⟨u₂, hu₂, rfl⟩, rfl⟩
    rcases Set.mem_add.mp hdD with ⟨y, hyC₁, _, ⟨u₁, hu₁, rfl⟩, rfl⟩
    dsimp only
    have hfg_y : f y - g y < ε₁ - η₁ := ((le_abs_self ((f - g) y)).trans
      (abs_apply_le_dualSetSeminorm (Metric.isBounded_closedBall.subset hC₁B) hyC₁)).trans_lt
      hg_ball
    have hgu₁ : -1 ≤ g u₁ := by
      linarith [(abs_le.mp (abs_apply_le_norm_of_norm_le_one hg_norm u₁)).1,
        mem_closedBall_zero_iff.mp hu₁]
    have hgu₂ : -1 ≤ g u₂ := by
      linarith [(abs_le.mp (abs_apply_le_norm_of_norm_le_one hg_norm u₂)).1,
        mem_closedBall_zero_iff.mp hu₂]
    have heval : g (y + α • u₁ + η₁ • u₂) = g y + α * g u₁ + η₁ * g u₂ := by
      rw [map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    nlinarith [hfC₁ y hyC₁]
  let l : ℝ := (1 + ε₁) / δ
  have hl_bound : sSup ((fun w : X ↦ ‖w‖) '' D') / δ ≤ l :=
    div_le_div_of_nonneg_right (csSup_le (hD'_ne.image _) fun _ ⟨w, hw, hw_eq⟩ ↦
      hw_eq ▸ (mem_closedBall_zero_iff.mp (hD'_sub hw)).trans (by linarith)) hδ_pos.le
  have hD'_encl := subset_closedBall_smul_of_weakStarSlice_forall_pos
    (Metric.isBounded_closedBall.subset hD'_sub) hD'_dist_pos hx hδ_Ioo hpos_D' hl_bound
  let d' : ℝ := Metric.infDist (0 : X) D'
  let r₁ : ℝ := l - d' * δ / (2 - δ) - η₁
  have hd'_le : d' ≤ 1 + η₁ := by
    obtain ⟨w₀, hw₀⟩ := hD'_ne
    exact ((Metric.infDist_le_dist_of_mem hw₀).trans_eq (dist_zero_left w₀)).trans
      (mem_closedBall_zero_iff.mp (hD'_sub hw₀))
  have hd'_frac_le : d' * δ / (2 - δ) ≤ 1 + η₁ := (div_le_iff₀ h2δ_pos).mpr (by nlinarith)
  have hl_ge : 2 * (1 + ε₁) ≤ l := (le_div_iff₀ hδ_pos).mpr (by nlinarith)
  have hr₁_pos : 0 < r₁ := by dsimp [r₁]; linarith
  have hD_encl : D ⊆ Metric.closedBall (l • x) r₁ := by
    rwa [subset_closedBall_iff_add_smul_closedBall_subset hr₁_pos.le hη₁_pos.le, sub_add_cancel]
  have hpos_term : 0 < d' * δ / (2 - δ) := div_pos (mul_pos hD'_dist_pos hδ_pos) h2δ_pos
  have hr₁_le : r₁ ≤ K / L := by
    have hlK : l = K / L := by dsimp [l, K, ε₁]; have := hL_pos.ne'; have := hδ_pos.ne'; field_simp
    dsimp [r₁]; linarith
  obtain ⟨hCB_sub, hdist_rescaled⟩ := rescale_closedBall_superset hL_pos (by linarith : 0 < l)
    hr₁_pos hx (hD_eq ▸ hD_encl)
  refine ⟨(L * l) • x, L * r₁,
    ⟨mul_pos hL_pos hr₁_pos, (mul_le_mul_of_nonneg_left hr₁_le hL_pos.le).trans_eq
      (mul_div_cancel₀ K hL_pos.ne')⟩, hCB_sub, ?_⟩
  have hgt : η < L * (l - r₁) := by
    have : L * (η / L) = η := mul_div_cancel₀ η hL_pos.ne'
    linarith [mul_pos hL_pos hpos_term,
      show L * (l - r₁) = L * (d' * δ / (2 - δ)) + L * (η / L) by dsimp [r₁, η₁]; ring]
  exact hgt.trans_le hdist_rescaled

private lemma forall_add_smul_closedBall_of_hasStrongCUMIP {𝒞 : Set (Set X)}
    (h𝒞 : IsCompatibleClass 𝒞) (hd : HasStrongCUMIP X 𝒞) :
    ∀ ε > 0, ∀ β ≥ (0 : ℝ), ∀ M ≥ (2 : ℝ), ∀ η ∈ Set.Ioo 0 ε, ∃ K > 0,
      ∀ ⦃C : Set X⦄, C ∈ 𝒞 → IsClosed C → Convex ℝ C → Metric.diam C ≤ M →
        ε ≤ Metric.infDist 0 (C + β • Metric.closedBall 0 1) →
        ∃ z₀ : X, ∃ r ∈ Set.Ioc 0 K,
          C + β • Metric.closedBall 0 1 ⊆ Metric.closedBall z₀ r ∧
            η < Metric.infDist 0 (Metric.closedBall z₀ r) := by
  rw [hasStrongCUMIP_iff] at hd
  intro ε hε β hβ M hM η hη
  let L : ℝ := M + ε + 2 * β
  have hL_pos : 0 < L := by dsimp [L]; linarith
  obtain ⟨δ₀, hδ₀, Hδ₀⟩ := hd (ε / L - η / L) (sub_pos.mpr (div_lt_div_of_pos_right hη.2 hL_pos))
  let δ : ℝ := min δ₀ (1 / 2)
  have hδ_pos : 0 < δ := lt_min hδ₀ (by norm_num)
  have hδ_lt_one : δ < 1 := (min_le_right δ₀ (1 / 2)).trans_lt (by norm_num)
  let K : ℝ := (L + ε) / δ
  refine ⟨K, div_pos (by linarith) hδ_pos, fun C hC _ hCv hdiam hdist ↦ ?_⟩
  have hCB_ne : (C + β • Metric.closedBall (0 : X) 1).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, Metric.infDist_empty] at hdist; linarith
  have hC_ne : C.Nonempty := by rcases hCB_ne with ⟨_, c, hc, _, _, _⟩; exact ⟨c, hc⟩
  by_cases hsubL : C + β • Metric.closedBall (0 : X) 1 ⊆ Metric.closedBall (0 : X) L
  · exact add_smul_closedBall_case_bounded h𝒞 hε hβ hM hη hδ₀ Hδ₀ hC hC_ne hCv hdist hsubL
  · obtain ⟨z, hz_mem, hz_notB⟩ := Set.not_subset.mp hsubL
    have hz_gt : L < ‖z‖ := not_le.mp (mem_closedBall_zero_iff.not.mp hz_notB)
    let r : ℝ := M + 2 * β
    have hr_pos : 0 < r := by dsimp [r]; linarith
    have hr_le_K : r ≤ K := by
      have hLK : L + ε ≤ K :=
        (le_div_iff₀ hδ_pos).mpr (mul_le_of_le_one_right (by linarith) hδ_lt_one.le)
      dsimp [r, L] at hLK ⊢; linarith
    refine ⟨z, r, ⟨hr_pos, hr_le_K⟩, ?_, ?_⟩
    · rcases Set.mem_add.mp hz_mem with ⟨c₁, hc₁, _, ⟨u₁, hu₁, rfl⟩, rfl⟩
      rintro _ ⟨c₂, hc₂, _, ⟨u₂, hu₂, rfl⟩, rfl⟩
      have hcc : ‖c₂ - c₁‖ ≤ M :=
        dist_eq_norm c₂ c₁ ▸ (Metric.dist_le_diam_of_mem (h𝒞.isBounded hC) hc₂ hc₁).trans hdiam
      have hu₁_le : ‖β • u₁‖ ≤ β := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hβ]
        exact mul_le_of_le_one_right hβ (mem_closedBall_zero_iff.mp hu₁)
      have hu₂_le : ‖β • u₂‖ ≤ β := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hβ]
        exact mul_le_of_le_one_right hβ (mem_closedBall_zero_iff.mp hu₂)
      rw [Metric.mem_closedBall, dist_eq_norm,
        show (c₂ + β • u₂) - (c₁ + β • u₁) = (c₂ - c₁ + β • u₂) - β • u₁ by abel]
      dsimp [r]
      linarith [norm_sub_le (c₂ - c₁ + β • u₂) (β • u₁), norm_add_le (c₂ - c₁) (β • u₂)]
    · rw [infDist_zero_closedBall hr_pos.le]
      exact (by dsimp [r, L] at hz_gt ⊢; linarith [hη.2] : η < ‖z‖ - r).trans_le (le_max_left _ _)

private lemma unitDualSet_ball_of_hasStrongCUMIP {𝒞 : Set (Set X)} (h : HasStrongCUMIP X 𝒞) :
    ∀ ε > 0, ∃ δ > 0, ∀ ⦃C : Set X⦄, C ∈ 𝒞 → C ⊆ Metric.closedBall 0 1 →
      ∀ ⦃f : StrongDual ℝ X⦄, f ∈ Metric.sphere 0 1 →
        ∃ x ∈ Metric.sphere (0 : X) 1,
          (⋃ z ∈ Metric.sphere (0 : X) 1 ∩ Metric.ball x δ, unitDualSet z) ⊆
            dualSetBall C f ε := by
  rw [hasStrongCUMIP_iff] at h
  intro ε hε
  obtain ⟨δ, hδ, H⟩ := h ε hε
  refine ⟨δ, hδ, fun C hC hCB f hf ↦ ?_⟩
  obtain ⟨x, hx, hslice⟩ := H hC hCB hf
  exact ⟨x, hx, (biUnion_unitDualSet_sphere_inter_ball_subset_weakStarSlice x δ).trans hslice⟩

private lemma smoothSphereDelta_of_unitDualSet_ball {𝒞 : Set (Set X)}
    (h : ∀ ε > 0, ∃ δ > 0, ∀ ⦃C : Set X⦄, C ∈ 𝒞 → C ⊆ Metric.closedBall 0 1 →
      ∀ ⦃f : StrongDual ℝ X⦄, f ∈ Metric.sphere 0 1 →
        ∃ x ∈ Metric.sphere (0 : X) 1,
          (⋃ z ∈ Metric.sphere (0 : X) 1 ∩ Metric.ball x δ, unitDualSet z) ⊆
            dualSetBall C f ε) :
    ∀ ε > 0, ∃ δ > 0, ∀ ⦃C : Set X⦄, C ∈ 𝒞 → C ⊆ Metric.closedBall 0 1 →
      ∀ ⦃f : StrongDual ℝ X⦄, f ∈ Metric.sphere 0 1 →
        ∃ x ∈ smoothSphereDelta ε δ C, unitDualSet x ⊆ dualSetBall C f ε := by
  intro ε hε
  obtain ⟨δ₁, hδ₁, H₁⟩ := h (ε / 3) (by positivity)
  let δ : ℝ := δ₁ / 2
  have hδ : 0 < δ := half_pos hδ₁
  refine ⟨δ, hδ, fun C hC hCB f hf ↦ ?_⟩
  have hCbdd : Bornology.IsBounded C := Metric.isBounded_closedBall.subset hCB
  obtain ⟨x, hx, hU⟩ := H₁ hC hCB hf
  have hd3_le : sliceModulus3 C x δ₁ ≤ 2 * ε / 3 := by
    rw [sliceModulus3_def, dualSetDiam_le_iff hCbdd isBounded_biUnion_unitDualSet]
    refine ⟨by positivity, fun g₁ hg₁ g₂ hg₂ ↦ ?_⟩
    have htri := dualSetSeminorm_add_le hCbdd (g₁ - f) (f - g₂)
    rw [sub_add_sub_cancel, dualSetSeminorm_sub_comm C g₁ f] at htri
    linarith [mem_dualSetBall_iff.mp (hU hg₁), mem_dualSetBall_iff.mp (hU hg₂)]
  have hd1_lt : sliceModulus1 C x δ < ε := by
    have h1 := sliceModulus1_le_sliceModulus3 hx hCB hδ
    rw [show 2 * δ = δ₁ by exact mul_div_cancel₀ δ₁ two_ne_zero] at h1
    exact (h1.trans hd3_le).trans_lt (by linarith)
  exact ⟨x, mem_smoothSphereDelta_iff.mpr ⟨hx, hd1_lt⟩, fun g hg ↦
    dualSetBall_mono_radius (by linarith)
      (hU (Set.mem_biUnion ⟨hx, Metric.mem_ball_self hδ₁⟩ hg))⟩

private lemma hasStrongCUMIP_of_smoothSphereDelta {𝒞 : Set (Set X)}
    (h : ∀ ε > 0, ∃ δ > 0, ∀ ⦃C : Set X⦄, C ∈ 𝒞 → C ⊆ Metric.closedBall 0 1 →
      ∀ ⦃f : StrongDual ℝ X⦄, f ∈ Metric.sphere 0 1 →
        ∃ x ∈ smoothSphereDelta ε δ C, unitDualSet x ⊆ dualSetBall C f ε) :
    HasStrongCUMIP X 𝒞 := by
  rw [hasStrongCUMIP_iff]
  intro ε hε
  obtain ⟨δ₀, hδ₀, H₀⟩ := h (ε / 4) (by positivity)
  let δ : ℝ := ε * δ₀ / 8
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, fun C hC hCB f hf ↦ ?_⟩
  have hCbdd : Bornology.IsBounded C := Metric.isBounded_closedBall.subset hCB
  obtain ⟨x, hx_sm, hx_dual⟩ := H₀ hC hCB hf
  obtain ⟨hx, hd1_lt⟩ := mem_smoothSphereDelta_iff.mp hx_sm
  have hd2_lt : sliceModulus2 C x δ < ε / 2 := by
    have hle := sliceModulus2_le_sliceModulus1_add hx hCbdd hδ hδ₀
    have hquot : 2 * δ / δ₀ = ε / 4 := by dsimp [δ]; have := hδ₀.ne'; field_simp; ring
    linarith
  obtain ⟨g₀, hg₀⟩ := unitDualSet_nonempty hx
  refine ⟨x, hx, fun g hg ↦ mem_dualSetBall_iff.mpr ?_⟩
  have hg₀g := (dualSetSeminorm_sub_le_dualSetDiam hCbdd isBounded_weakStarSlice
    (unitDualSet_subset_weakStarSlice hδ hg₀) hg).trans_lt (sliceModulus2_def C x δ ▸ hd2_lt)
  have htri := dualSetSeminorm_add_le hCbdd (f - g₀) (g₀ - g)
  rw [sub_add_sub_cancel] at htri
  linarith [mem_dualSetBall_iff.mp (hx_dual hg₀)]

/-- Uniform weak$^*$-slice inclusion into $B_C(f, \varepsilon)$ is equivalent to uniform inclusion
of spherical-ball support sets $D(S(X) \cap B(x, \delta))$ into $B_C(f, \varepsilon)$ across all
unit-ball members $C \in \mathcal{C}$ and unit functionals $f \in S(X^*)$. -/
theorem hasStrongCUMIP_iff_forall_unitDualSet_ball {𝒞 : Set (Set X)} :
    HasStrongCUMIP X 𝒞 ↔
      ∀ ε > 0, ∃ δ > 0, ∀ ⦃C : Set X⦄, C ∈ 𝒞 → C ⊆ Metric.closedBall 0 1 →
        ∀ ⦃f : StrongDual ℝ X⦄, f ∈ Metric.sphere 0 1 →
          ∃ x ∈ Metric.sphere (0 : X) 1,
            (⋃ z ∈ Metric.sphere (0 : X) 1 ∩ Metric.ball x δ, unitDualSet z) ⊆
              dualSetBall C f ε :=
  ⟨unitDualSet_ball_of_hasStrongCUMIP,
    fun h ↦ hasStrongCUMIP_of_smoothSphereDelta (smoothSphereDelta_of_unitDualSet_ball h)⟩

/-- Uniform weak$^*$-slice inclusion into $B_C(f, \varepsilon)$ is equivalent to uniform existence
of a smooth-modulus point $x \in M_{\varepsilon, \delta, C}(X)$ whose support set $D(x)$ lies in
$B_C(f, \varepsilon)$ across all unit-ball members $C \in \mathcal{C}$ and unit functionals
$f \in S(X^*)$. -/
theorem hasStrongCUMIP_iff_forall_smoothSphereDelta {𝒞 : Set (Set X)} :
    HasStrongCUMIP X 𝒞 ↔
      ∀ ε > 0, ∃ δ > 0, ∀ ⦃C : Set X⦄, C ∈ 𝒞 → C ⊆ Metric.closedBall 0 1 →
        ∀ ⦃f : StrongDual ℝ X⦄, f ∈ Metric.sphere 0 1 →
          ∃ x ∈ smoothSphereDelta ε δ C, unitDualSet x ⊆ dualSetBall C f ε :=
  ⟨fun h ↦ smoothSphereDelta_of_unitDualSet_ball (unitDualSet_ball_of_hasStrongCUMIP h),
    hasStrongCUMIP_of_smoothSphereDelta⟩

/-- Six-way equivalence characterising the strong $\mathcal{C}$-uniform Mazur intersection property
for a compatible class $\mathcal{C}$ of bounded subsets of a real normed space $X$:
1. Uniform closed-ball separation of $C + \beta B[0, 1]$ for all $\varepsilon > 0$, $\beta \ge 0$,
   $M \ge 2$, and $0 < \eta < \varepsilon$.
2. Uniform closed-ball separation of $C$ for all $\varepsilon > 0$, $M \ge 2$, and
   $0 < \eta < \varepsilon$.
3. Uniform closed-ball separation of $C + \beta B[0, 1]$ for all $\varepsilon > 0$, $\beta \ge 0$,
   and $M \ge 2$ with some $0 < \eta < \varepsilon$.
4. `HasStrongCUMIP X 𝒞` (uniform weak$^*$-slice inclusion into $B_C(f, \varepsilon)$).
5. Uniform inclusion $D(S(X) \cap B(x, \delta)) \subseteq B_C(f, \varepsilon)$.
6. Uniform existence of $x \in M_{\varepsilon, \delta, C}(X)$ with
   $D(x) \subseteq B_C(f, \varepsilon)$. -/
theorem hasStrongCUMIP_tfae {𝒞 : Set (Set X)} (h𝒞 : IsCompatibleClass 𝒞) :
    List.TFAE
      [∀ ε > 0, ∀ β ≥ (0 : ℝ), ∀ M ≥ (2 : ℝ), ∀ η ∈ Set.Ioo 0 ε, ∃ K > 0,
        ∀ ⦃C : Set X⦄, C ∈ 𝒞 → IsClosed C → Convex ℝ C → Metric.diam C ≤ M →
          ε ≤ Metric.infDist 0 (C + β • Metric.closedBall 0 1) →
          ∃ z₀ : X, ∃ r ∈ Set.Ioc 0 K,
            C + β • Metric.closedBall 0 1 ⊆ Metric.closedBall z₀ r ∧
              η < Metric.infDist 0 (Metric.closedBall z₀ r),
      ∀ ε > 0, ∀ M ≥ (2 : ℝ), ∀ η ∈ Set.Ioo 0 ε, ∃ K > 0,
        ∀ ⦃C : Set X⦄, C ∈ 𝒞 → IsClosed C → Convex ℝ C → Metric.diam C ≤ M →
          ε ≤ Metric.infDist 0 C →
          ∃ z₀ : X, ∃ r ∈ Set.Ioc 0 K,
            C ⊆ Metric.closedBall z₀ r ∧ η < Metric.infDist 0 (Metric.closedBall z₀ r),
      ∀ ε > 0, ∀ β ≥ (0 : ℝ), ∀ M ≥ (2 : ℝ), ∃ K > 0, ∃ η ∈ Set.Ioo 0 ε,
        ∀ ⦃C : Set X⦄, C ∈ 𝒞 → IsClosed C → Convex ℝ C → Metric.diam C ≤ M →
          ε ≤ Metric.infDist 0 (C + β • Metric.closedBall 0 1) →
          ∃ z₀ : X, ∃ r ∈ Set.Ioc 0 K,
            C + β • Metric.closedBall 0 1 ⊆ Metric.closedBall z₀ r ∧
              η < Metric.infDist 0 (Metric.closedBall z₀ r),
      HasStrongCUMIP X 𝒞,
      ∀ ε > 0, ∃ δ > 0, ∀ ⦃C : Set X⦄, C ∈ 𝒞 → C ⊆ Metric.closedBall 0 1 →
        ∀ ⦃f : StrongDual ℝ X⦄, f ∈ Metric.sphere 0 1 →
          ∃ x ∈ Metric.sphere (0 : X) 1,
            (⋃ z ∈ Metric.sphere (0 : X) 1 ∩ Metric.ball x δ, unitDualSet z) ⊆
              dualSetBall C f ε,
      ∀ ε > 0, ∃ δ > 0, ∀ ⦃C : Set X⦄, C ∈ 𝒞 → C ⊆ Metric.closedBall 0 1 →
        ∀ ⦃f : StrongDual ℝ X⦄, f ∈ Metric.sphere 0 1 →
          ∃ x ∈ smoothSphereDelta ε δ C, unitDualSet x ⊆ dualSetBall C f ε] := by
  tfae_have 1 → 2 := by
    intro ha ε hε M hM η hη
    obtain ⟨K, hK, HK⟩ := ha ε hε 0 le_rfl M hM η hη
    have h0B : (0 : ℝ) • Metric.closedBall (0 : X) 1 = 0 :=
      Set.zero_smul_set (Metric.nonempty_closedBall.mpr zero_le_one)
    refine ⟨K, hK, fun C hC hCl hCv hdiam hdist ↦ ?_⟩
    simpa [h0B] using HK hC hCl hCv hdiam (by simpa [h0B] using hdist)
  tfae_have 2 → 4 := hasStrongCUMIP_of_forall_closedBall h𝒞
  tfae_have 1 → 3 := by
    intro ha ε hε β hβ M hM
    have hη : ε / 2 ∈ Set.Ioo 0 ε := ⟨half_pos hε, half_lt_self hε⟩
    obtain ⟨K, hK, HK⟩ := ha ε hε β hβ M hM (ε / 2) hη
    exact ⟨K, hK, ε / 2, hη, HK⟩
  tfae_have 3 → 4 := hasStrongCUMIP_of_exists_eta_add_smul_closedBall h𝒞
  tfae_have 4 → 1 := forall_add_smul_closedBall_of_hasStrongCUMIP h𝒞
  tfae_have 4 ↔ 5 := hasStrongCUMIP_iff_forall_unitDualSet_ball
  tfae_have 4 ↔ 6 := hasStrongCUMIP_iff_forall_smoothSphereDelta
  tfae_finish

/-- For a compatible class $\mathcal{C}$, strong $\mathcal{C}$-UMIP is equivalent to uniform
closed-ball separation of fattened sets $C + \beta B[0, 1]$ for every $\varepsilon > 0$,
$\beta \ge 0$, $M \ge 2$, and $0 < \eta < \varepsilon$. -/
theorem hasStrongCUMIP_iff_forall_add_smul_closedBall {𝒞 : Set (Set X)}
    (h𝒞 : IsCompatibleClass 𝒞) :
    HasStrongCUMIP X 𝒞 ↔
      ∀ ε > 0, ∀ β ≥ (0 : ℝ), ∀ M ≥ (2 : ℝ), ∀ η ∈ Set.Ioo 0 ε, ∃ K > 0,
        ∀ ⦃C : Set X⦄, C ∈ 𝒞 → IsClosed C → Convex ℝ C → Metric.diam C ≤ M →
          ε ≤ Metric.infDist 0 (C + β • Metric.closedBall 0 1) →
          ∃ z₀ : X, ∃ r ∈ Set.Ioc 0 K,
            C + β • Metric.closedBall 0 1 ⊆ Metric.closedBall z₀ r ∧
              η < Metric.infDist 0 (Metric.closedBall z₀ r) :=
  (hasStrongCUMIP_tfae h𝒞).out 4 1

/-- For a compatible class $\mathcal{C}$, strong $\mathcal{C}$-UMIP is equivalent to uniform
closed-ball separation of closed convex sets $C \in \mathcal{C}$ for every $\varepsilon > 0$,
$M \ge 2$, and $0 < \eta < \varepsilon$. -/
theorem hasStrongCUMIP_iff_forall_closedBall {𝒞 : Set (Set X)} (h𝒞 : IsCompatibleClass 𝒞) :
    HasStrongCUMIP X 𝒞 ↔
      ∀ ε > 0, ∀ M ≥ (2 : ℝ), ∀ η ∈ Set.Ioo 0 ε, ∃ K > 0,
        ∀ ⦃C : Set X⦄, C ∈ 𝒞 → IsClosed C → Convex ℝ C → Metric.diam C ≤ M →
          ε ≤ Metric.infDist 0 C →
          ∃ z₀ : X, ∃ r ∈ Set.Ioc 0 K,
            C ⊆ Metric.closedBall z₀ r ∧ η < Metric.infDist 0 (Metric.closedBall z₀ r) :=
  (hasStrongCUMIP_tfae h𝒞).out 4 2

/-- For a compatible class $\mathcal{C}$, strong $\mathcal{C}$-UMIP is equivalent to uniform
closed-ball separation of fattened sets $C + \beta B[0, 1]$ for every $\varepsilon > 0$,
$\beta \ge 0$, and $M \ge 2$ with an existential gap $0 < \eta < \varepsilon$. -/
theorem hasStrongCUMIP_iff_exists_eta_add_smul_closedBall {𝒞 : Set (Set X)}
    (h𝒞 : IsCompatibleClass 𝒞) :
    HasStrongCUMIP X 𝒞 ↔
      ∀ ε > 0, ∀ β ≥ (0 : ℝ), ∀ M ≥ (2 : ℝ), ∃ K > 0, ∃ η ∈ Set.Ioo 0 ε,
        ∀ ⦃C : Set X⦄, C ∈ 𝒞 → IsClosed C → Convex ℝ C → Metric.diam C ≤ M →
          ε ≤ Metric.infDist 0 (C + β • Metric.closedBall 0 1) →
          ∃ z₀ : X, ∃ r ∈ Set.Ioc 0 K,
            C + β • Metric.closedBall 0 1 ⊆ Metric.closedBall z₀ r ∧
              η < Metric.infDist 0 (Metric.closedBall z₀ r) :=
  (hasStrongCUMIP_tfae h𝒞).out 4 3

/-- In any real normed space $X$, the strong $\mathcal{K}$-UMIP (for relatively norm-compact
subsets) and the strong $\mathcal{F}$-UMIP (for bounded subsets with finite-dimensional span)
coincide. -/
theorem hasStrongCUMIP_compactSubsets_iff_finiteDimSubsets :
    HasStrongCUMIP X (compactSubsets X) ↔ HasStrongCUMIP X (finiteDimSubsets X) := by
  refine ⟨HasStrongCUMIP.mono_anti finiteDimSubsets_subset_compactSubsets, fun hF ↦ ?_⟩
  rw [hasStrongCUMIP_iff] at hF ⊢
  intro ε hε
  obtain ⟨δ, hδ, HF⟩ := hF (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun C hC hCB f hf ↦ ?_⟩
  obtain ⟨F, hF_mem, hFB, happrox⟩ :=
    exists_finiteDimSubsets_subset_closedBall_dualSetBall_subset hC hCB hε
  obtain ⟨x, hx, hslice⟩ := HF hF_mem hFB hf
  exact ⟨x, hx, fun g hg ↦ happrox hf (weakStarSlice_subset_closedBall x δ hg) (hslice hg)⟩

end StrongCUMIP

/-! ### Uniform Semidenting Characterisation of $\mathcal{C}$-UMIP -/

section CUMIP

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma forall_weakStarSlice_subset_coneGen_of_hasCUMIP {𝒞 : Set (Set X)}
    (h𝒞 : IsCompatibleClass 𝒞) (h : HasCUMIP X 𝒞) :
    ∀ ε > 0, ∃ δ > 0, ∀ ⦃C : Set X⦄, C ∈ 𝒞 → C ⊆ Metric.closedBall 0 1 →
      ∀ ⦃f : StrongDual ℝ X⦄, f ∈ Metric.sphere 0 1 →
        ∃ x ∈ Metric.sphere (0 : X) 1, weakStarSlice x δ ⊆ coneGen (dualSetBall C f ε) := by
  rw [hasCUMIP_iff] at h
  intro ε hε
  let ε₀ : ℝ := min (ε / 4) (1 / 4)
  have hε₀ : 0 < ε₀ := lt_min (by positivity) (by norm_num)
  have hε₀_le_quarter : ε₀ ≤ 1 / 4 := min_le_right (ε / 4) (1 / 4)
  have hε₀_le_ε4 : ε₀ ≤ ε / 4 := min_le_left (ε / 4) (1 / 4)
  obtain ⟨K, hK, η, hη, _, HK⟩ := h ε₀ hε₀ 2 le_rfl
  let δ : ℝ := (η / 2) / (K + η)
  have hδ_eq : (η - η / 2) / (K + η) = δ := by dsimp [δ]; ring
  refine ⟨δ, div_pos (half_pos hη) (add_pos hK hη), fun C hC hCB f hf ↦ ?_⟩
  obtain ⟨z₀, _, hfz₀, _, hDB, hCD, hz₀D, _, hD_conv, hD_symm,
      hA_mem, hz₀A, hA_closed, hA_conv, hA_diam, hA_dist⟩ :=
    closedAbsConvexHull_superlevel_props h𝒞 hC hCB hf (R := 1) (R_diam := 1)
      (c := 1 / 2) (τ := ε₀) le_rfl le_rfl (by norm_num) (by norm_num) (by linarith)
  let D := closedAbsConvexHull ℝ (C ∪ {z₀})
  have hD_bdd : Bornology.IsBounded D := Metric.isBounded_closedBall.subset hDB
  obtain ⟨x₀, r, hr, hrK, hA_ball, hη_dist⟩ :=
    HK hA_mem ⟨z₀, hz₀A⟩ hA_closed hA_conv (hA_diam.trans_eq (by norm_num)) hA_dist
  rw [infDist_zero_closedBall hr.le] at hη_dist
  have hnorm_x₀ : r + η ≤ ‖x₀‖ := by
    rcases le_or_gt (‖x₀‖ - r) 0 with hle | hgt
    · rw [max_eq_right hle] at hη_dist; linarith
    · rw [max_eq_left hgt.le] at hη_dist; linarith
  obtain ⟨hu₀, hslice_gt⟩ := weakStarSlice_forall_gt_of_subset_closedBall hK (half_pos hη)
    (half_lt_self hη) hr.le hrK hA_ball hnorm_x₀
  rw [hδ_eq] at hslice_gt
  refine ⟨_, hu₀, fun g hg ↦ ?_⟩
  obtain ⟨_, hg_pos_A⟩ := hslice_gt g hg
  have hnf_pos : 0 < dualSetSeminorm D f :=
    (by linarith : 0 < f z₀).trans_le
      ((le_abs_self _).trans (abs_apply_le_dualSetSeminorm hD_bdd hz₀D))
  have hng_pos : 0 < dualSetSeminorm D g :=
    (half_pos hη).trans ((hg_pos_A z₀ hz₀A).trans_le
      ((le_abs_self _).trans (abs_apply_le_dualSetSeminorm hD_bdd hz₀D)))
  let nf := dualSetSeminorm D f
  let ng := dualSetSeminorm D g
  have hphelps := dualSetSeminorm_sub_smul_le hD_bdd hD_conv hD_symm
    hnf_pos hng_pos hε₀.le (fun y hy hfy ↦ (half_pos hη).le.trans (hg_pos_A y ⟨hy, hfy⟩).le)
  let p : StrongDual ℝ X := (nf / ng) • g
  have hp_ball : p ∈ dualSetBall C f ε := mem_dualSetBall_iff.mpr
    (((dualSetSeminorm_mono hD_bdd hCD).trans hphelps).trans_lt (by linarith))
  refine mem_coneGen_iff.mpr ⟨ng / nf, div_nonneg hng_pos.le hnf_pos.le, p, hp_ball, ?_⟩
  dsimp [p]; rw [smul_smul, div_mul_div_cancel₀ hnf_pos.ne', div_self hng_pos.ne', one_smul]

private lemma hasCUMIP_of_forall_weakStarSlice_subset_coneGen {𝒞 : Set (Set X)}
    (h𝒞 : IsCompatibleClass 𝒞)
    (h : ∀ ε > 0, ∃ δ > 0, ∀ ⦃C : Set X⦄, C ∈ 𝒞 → C ⊆ Metric.closedBall 0 1 →
      ∀ ⦃f : StrongDual ℝ X⦄, f ∈ Metric.sphere 0 1 →
        ∃ x ∈ Metric.sphere (0 : X) 1, weakStarSlice x δ ⊆ coneGen (dualSetBall C f ε)) :
    HasCUMIP X 𝒞 := by
  rw [hasCUMIP_iff]
  intro ε hε M hM
  let L : ℝ := M + ε
  have hL_pos : 0 < L := by dsimp [L]; linarith
  let ε₁ : ℝ := ε / L
  have hε₁_pos : 0 < ε₁ := div_pos hε hL_pos
  obtain ⟨δ₀, hδ₀, Hδ₀⟩ := h (ε₁ / 2) (half_pos hε₁_pos)
  let δ : ℝ := min δ₀ (1 / 2)
  have hδ_pos : 0 < δ := lt_min hδ₀ (by norm_num)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right δ₀ (1 / 2)
  have hδ_Ioo : δ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hδ_pos, by linarith⟩
  have h2δ_pos : 0 < 2 - δ := by linarith
  let K : ℝ := (L + ε) / δ
  let η : ℝ := ε * δ / (2 - δ)
  refine ⟨K, div_pos (by linarith) hδ_pos, η, div_pos (mul_pos hε hδ_pos) h2δ_pos,
    (div_le_iff₀ h2δ_pos).mpr (by nlinarith), fun C hC hC_ne _ hCv hdiam hdist ↦ ?_⟩
  by_cases hsubL : C ⊆ Metric.closedBall (0 : X) L
  · let C₁ : Set X := L⁻¹ • C
    have hC₁_ne : C₁.Nonempty := hC_ne.smul_set
    obtain ⟨hC₁B, hC₁_dist⟩ :=
      inv_smul_subset_closedBall_one_and_infDist hL_pos hC_ne hsubL hdist
    have hC₁_bdd : Bornology.IsBounded C₁ := Metric.isBounded_closedBall.subset hC₁B
    obtain ⟨f, hf, hfC₁⟩ :=
      exists_mem_sphere_forall_le_of_le_infDist hC₁_ne (hCv.smul L⁻¹) hε₁_pos hC₁_dist
    obtain ⟨x, hx, hslice₀⟩ := Hδ₀ (h𝒞.smul_mem hC L⁻¹) hC₁B hf
    have hslice := (weakStarSlice_mono (min_le_left δ₀ (1 / 2))).trans hslice₀
    have hpos_C₁ : ∀ g ∈ weakStarSlice x δ, ∀ y ∈ C₁, 0 < g y := by
      intro g hg y hy
      have hgx_pos : 0 < g x := by linarith [(mem_weakStarSlice_iff.mp hg).2]
      obtain ⟨c, hc, p, hp, rfl⟩ := mem_coneGen_iff.mp (hslice hg)
      have hc_pos : 0 < c := (eq_or_lt_of_le hc).resolve_left fun h0 ↦ by simp [← h0] at hgx_pos
      have hfp : f y - p y < ε₁ / 2 := ((le_abs_self ((f - p) y)).trans
        (abs_apply_le_dualSetSeminorm hC₁_bdd hy)).trans_lt (mem_dualSetBall_iff.mp hp)
      rw [smul_apply, smul_eq_mul]
      exact mul_pos hc_pos (by linarith [hfC₁ y hy])
    let l : ℝ := (1 + ε₁) / δ
    have hl_bound : sSup ((fun y : X ↦ ‖y‖) '' C₁) / δ ≤ l :=
      div_le_div_of_nonneg_right (csSup_le (hC₁_ne.image _) fun _ ⟨y, hy, hy_eq⟩ ↦
        hy_eq ▸ (mem_closedBall_zero_iff.mp (hC₁B hy)).trans (by linarith)) hδ_pos.le
    have hC₁_encl := subset_closedBall_smul_of_weakStarSlice_forall_pos hC₁_bdd
      (hε₁_pos.trans_le hC₁_dist) hx hδ_Ioo hpos_C₁ hl_bound
    let d₁ : ℝ := Metric.infDist (0 : X) C₁
    let r₁ : ℝ := l - d₁ * δ / (2 - δ)
    have hd₁_le : d₁ ≤ 1 := by
      obtain ⟨y₀, hy₀⟩ := hC₁_ne
      exact ((Metric.infDist_le_dist_of_mem hy₀).trans_eq (dist_zero_left y₀)).trans
        (mem_closedBall_zero_iff.mp (hC₁B hy₀))
    have hd₁_frac_le : d₁ * δ / (2 - δ) ≤ 1 :=
      (div_le_iff₀ h2δ_pos).mpr (by nlinarith [Metric.infDist_nonneg (x := (0 : X)) (s := C₁)])
    have hl_ge : 2 * (1 + ε₁) ≤ l := (le_div_iff₀ hδ_pos).mpr (by nlinarith)
    have hr₁_pos : 0 < r₁ := by dsimp [r₁]; linarith
    have hr₁_le : r₁ ≤ K / L := by
      have hlK : l = K / L := by
        dsimp [l, K, ε₁]; have := hL_pos.ne'; have := hδ_pos.ne'; field_simp
      have := div_nonneg (mul_nonneg (Metric.infDist_nonneg (x := (0 : X)) (s := C₁)) hδ_pos.le)
        h2δ_pos.le
      dsimp [r₁]; linarith
    obtain ⟨hC_sub, hdist_rescaled⟩ := rescale_closedBall_superset hL_pos (by linarith : 0 < l)
      hr₁_pos hx hC₁_encl
    refine ⟨(L * l) • x, L * r₁, mul_pos hL_pos hr₁_pos,
      (mul_le_mul_of_nonneg_left hr₁_le hL_pos.le).trans_eq (mul_div_cancel₀ K hL_pos.ne'),
      hC_sub, ?_⟩
    have h1 : ε₁ * δ / (2 - δ) ≤ d₁ * δ / (2 - δ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC₁_dist hδ_pos.le) h2δ_pos.le
    have h2 : L * (ε₁ * δ / (2 - δ)) = η := by
      dsimp [η, ε₁]; have := hL_pos.ne'; field_simp
    exact (h2 ▸ show L * (ε₁ * δ / (2 - δ)) ≤ L * (l - r₁) by
      rw [show l - r₁ = d₁ * δ / (2 - δ) by dsimp [r₁]; ring]
      exact mul_le_mul_of_nonneg_left h1 hL_pos.le).trans hdist_rescaled
  · obtain ⟨z, hz_mem, hz_notB⟩ := Set.not_subset.mp hsubL
    have hz_gt : L < ‖z‖ := not_le.mp (mem_closedBall_zero_iff.not.mp hz_notB)
    have hM_pos : 0 < M := by linarith
    have hM_le_K : M ≤ K := by
      have hLK : L + ε ≤ K :=
        (le_div_iff₀ hδ_pos).mpr (mul_le_of_le_one_right (by linarith) hδ_Ioo.2.le)
      dsimp [L] at hLK; linarith
    have hη_le : η ≤ ε := (div_le_iff₀ h2δ_pos).mpr (by nlinarith)
    refine ⟨z, M, hM_pos, hM_le_K, fun y hy ↦ Metric.mem_closedBall.mpr
      ((Metric.dist_le_diam_of_mem (h𝒞.isBounded hC) hy hz_mem).trans hdiam), ?_⟩
    rw [infDist_zero_closedBall hM_pos.le]
    exact (by dsimp [L] at hz_gt; linarith : η ≤ ‖z‖ - M).trans (le_max_left _ _)

/-- For a compatible class $\mathcal{C}$ of bounded subsets of a real normed space $X$, $X$ has the
$\mathcal{C}$-uniform Mazur intersection property ($\mathcal{C}$-UMIP) if and only if for every
$\varepsilon > 0$ there exists $\delta > 0$ such that for every $C \in \mathcal{C}$ with
$C \subseteq B[0, 1]$ and every $f \in S(X^*)$, some $x \in S(X)$ satisfies
$S(B(X^*), x, \delta) \subseteq \mathrm{cone}(B_C(f, \varepsilon))$. -/
theorem hasCUMIP_iff_forall_weakStarSlice_subset_coneGen {𝒞 : Set (Set X)}
    (h𝒞 : IsCompatibleClass 𝒞) :
    HasCUMIP X 𝒞 ↔
      ∀ ε > 0, ∃ δ > 0, ∀ ⦃C : Set X⦄, C ∈ 𝒞 → C ⊆ Metric.closedBall 0 1 →
        ∀ ⦃f : StrongDual ℝ X⦄, f ∈ Metric.sphere 0 1 →
          ∃ x ∈ Metric.sphere (0 : X) 1, weakStarSlice x δ ⊆ coneGen (dualSetBall C f ε) :=
  ⟨forall_weakStarSlice_subset_coneGen_of_hasCUMIP h𝒞,
    hasCUMIP_of_forall_weakStarSlice_subset_coneGen h𝒞⟩

end CUMIP

/-! ### Uniform-to-Nonuniform and $\mathcal{B}$-UMIP Bridges -/

section BridgesMetric

variable {X : Type*} [NormedAddCommGroup X]

private lemma notMem_closedBall_add_of_pos_infDist {z₀ y : X} {r : ℝ}
    (hpos : 0 < Metric.infDist (0 : X) (Metric.closedBall z₀ r)) :
    y ∉ Metric.closedBall (z₀ + y) r := fun hyB ↦ by
  have h0B : (0 : X) ∈ Metric.closedBall z₀ r := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hyB ⊢
    rwa [show (0 : X) - z₀ = y - (z₀ + y) by abel]
  linarith [Metric.infDist_zero_of_mem h0B]

end BridgesMetric

section Bridges

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma add_neg_singleton_props {𝒞 : Set (Set X)} (h𝒞 : IsCompatibleClass 𝒞)
    {C : Set X} (hC : C ∈ 𝒞) (hCne : C.Nonempty) (hCl : IsClosed C) (hCv : Convex ℝ C) (y : X) :
    C + {-y} ∈ 𝒞 ∧ (C + {-y}).Nonempty ∧ IsClosed (C + {-y}) ∧ Convex ℝ (C + {-y}) := by
  have heq : C + {-y} = (fun x : X ↦ x + y) ⁻¹' C := by ext x; simp
  exact ⟨h𝒞.add_singleton_mem hC (-y), hCne.add (Set.singleton_nonempty (-y)),
    heq ▸ hCl.preimage (continuous_add_const y), hCv.add (convex_singleton (-y))⟩

/-- For a compatible class $\mathcal{C}$, the strong $\mathcal{C}$-uniform Mazur intersection
property implies the $\mathcal{C}$-uniform Mazur intersection property. -/
theorem HasStrongCUMIP.hasCUMIP {𝒞 : Set (Set X)} (h𝒞 : IsCompatibleClass 𝒞)
    (h : HasStrongCUMIP X 𝒞) : HasCUMIP X 𝒞 := by
  rw [hasCUMIP_iff_forall_weakStarSlice_subset_coneGen h𝒞]
  rw [hasStrongCUMIP_iff] at h
  intro ε hε
  obtain ⟨δ, hδ, H⟩ := h ε hε
  refine ⟨δ, hδ, fun C hC hCB f hf ↦ ?_⟩
  obtain ⟨x, hx, hslice⟩ := H hC hCB hf
  exact ⟨x, hx, hslice.trans subset_coneGen⟩

/-- In a nontrivial real normed space $X$, for any compatible class $\mathcal{C}$, the strong
$\mathcal{C}$-uniform Mazur intersection property implies the strong $\mathcal{C}$-Mazur
intersection property. -/
theorem HasStrongCUMIP.hasStrongCMIP [Nontrivial X] {𝒞 : Set (Set X)} (h𝒞 : IsCompatibleClass 𝒞)
    (h : HasStrongCUMIP X 𝒞) : HasStrongCMIP X 𝒞 := by
  rw [hasStrongCMIP_iff_nonempty]
  have ha := (hasStrongCUMIP_iff_forall_add_smul_closedBall h𝒞).mp h
  intro C hC hCne hCl hCv β hβ
  rw [isBallInter_iff_forall_notMem]
  intro y hy
  obtain ⟨hC'_mem, hC'_ne, hC'_closed, hC'_conv⟩ :=
    add_neg_singleton_props h𝒞 hC hCne hCl hCv y
  let S' : Set X := (C + {-y}) + β • Metric.closedBall (0 : X) 1
  have hS'_ne : S'.Nonempty :=
    hC'_ne.add ((Metric.nonempty_closedBall.mpr zero_le_one).smul_set)
  have h0_not_cl : (0 : X) ∉ closure S' := fun h0 ↦ by
    have himg : (fun z : X ↦ z + y) '' S' ⊆ C + β • Metric.closedBall (0 : X) 1 := by
      rintro _ ⟨_, ⟨_, ⟨c, hc, u, hu, rfl⟩, v, hv, rfl⟩, rfl⟩
      rw [Set.mem_singleton_iff.mp hu]
      exact ⟨c, hc, v, hv, by module⟩
    exact hy (closure_mono himg
      (image_closure_subset_closure_image (continuous_add_const y) ⟨0, h0, zero_add y⟩))
  have hε : 0 < Metric.infDist (0 : X) S' :=
    Metric.infDist_nonneg.lt_of_ne' ((Metric.mem_closure_iff_infDist_zero hS'_ne).not.mp h0_not_cl)
  obtain ⟨K, _, HK⟩ := ha _ hε β hβ (max 2 (Metric.diam (C + {-y}))) (le_max_left 2 _)
    (Metric.infDist (0 : X) S' / 2) ⟨half_pos hε, half_lt_self hε⟩
  obtain ⟨z₀, r, hr, hS'_sub, hη_dist⟩ :=
    HK hC'_mem hC'_closed hC'_conv (le_max_right 2 _) le_rfl
  refine ⟨z₀ + y, r, hr.1, closure_minimal ?_ Metric.isClosed_closedBall,
    notMem_closedBall_add_of_pos_infDist ((half_pos hε).trans hη_dist)⟩
  rintro _ ⟨c, hc, v, hv, rfl⟩
  have hmem' : (c + -y) + v ∈ Metric.closedBall z₀ r :=
    hS'_sub ⟨c + -y, ⟨c, hc, -y, rfl, rfl⟩, v, hv, rfl⟩
  rw [Metric.mem_closedBall, dist_eq_norm] at hmem' ⊢
  rwa [show (c + v) - (z₀ + y) = ((c + -y) + v) - z₀ by abel]

/-- In a nontrivial real normed space $X$, for any compatible class $\mathcal{C}$, the
$\mathcal{C}$-uniform Mazur intersection property implies the $\mathcal{C}$-Mazur intersection
property. -/
theorem HasCUMIP.hasCMIP [Nontrivial X] {𝒞 : Set (Set X)} (h𝒞 : IsCompatibleClass 𝒞)
    (h : HasCUMIP X 𝒞) : HasCMIP X 𝒞 := by
  rw [hasCMIP_iff_nonempty]
  rw [hasCUMIP_iff] at h
  intro C hC hCne hCl hCv
  rw [isBallInter_iff_forall_notMem]
  intro y hy
  obtain ⟨hC'_mem, hC'_ne, hC'_closed, hC'_conv⟩ :=
    add_neg_singleton_props h𝒞 hC hCne hCl hCv y
  have h0_not_cl : (0 : X) ∉ closure (C + {-y}) := by
    rw [hC'_closed.closure_eq, show C + {-y} = (fun x : X ↦ x + y) ⁻¹' C by ext x; simp,
      mem_preimage, zero_add]
    exact hy
  have hε : 0 < Metric.infDist (0 : X) (C + {-y}) :=
    Metric.infDist_nonneg.lt_of_ne' ((Metric.mem_closure_iff_infDist_zero hC'_ne).not.mp h0_not_cl)
  obtain ⟨K, _, η, hη, _, HK⟩ := h _ hε (max 2 (Metric.diam (C + {-y}))) (le_max_left 2 _)
  obtain ⟨z₀, r, hr, _, hC'_sub, hη_dist⟩ :=
    HK hC'_mem hC'_ne hC'_closed hC'_conv (le_max_right 2 _) le_rfl
  refine ⟨z₀ + y, r, hr, fun c hc ↦ ?_, notMem_closedBall_add_of_pos_infDist (hη.trans_le hη_dist)⟩
  have hmem' : c + -y ∈ Metric.closedBall z₀ r := hC'_sub ⟨c, hc, -y, rfl, rfl⟩
  rw [Metric.mem_closedBall, dist_eq_norm] at hmem' ⊢
  rwa [show c - (z₀ + y) = (c + -y) - z₀ by abel]

/-- For the compatible class $\mathcal{B}$ of all norm-bounded subsets of $X$, the strong
$\mathcal{B}$-uniform Mazur intersection property and the $\mathcal{B}$-uniform Mazur intersection
property coincide. -/
theorem hasStrongCUMIP_boundedSubsets_iff_hasCUMIP :
    HasStrongCUMIP X (boundedSubsets X) ↔ HasCUMIP X (boundedSubsets X) := by
  refine ⟨HasStrongCUMIP.hasCUMIP isCompatibleClass_boundedSubsets, fun h ↦ ?_⟩
  have hcone := (hasCUMIP_iff_forall_weakStarSlice_subset_coneGen
    isCompatibleClass_boundedSubsets).mp h
  rw [hasStrongCUMIP_iff]
  intro ε hε
  let ε' : ℝ := min (ε / 3) (1 / 2)
  have hε' : 0 < ε' := lt_min (by positivity) (by norm_num)
  have hε'_le_ε3 : ε' ≤ ε / 3 := min_le_left (ε / 3) (1 / 2)
  obtain ⟨δ₀, hδ₀, H₀⟩ := hcone ε' hε'
  let δ : ℝ := min δ₀ ε'
  refine ⟨δ, lt_min hδ₀ hε', fun C _ hCB f hf ↦ ?_⟩
  obtain ⟨x, hx, hslice₀⟩ :=
    H₀ (mem_boundedSubsets_iff.mpr Metric.isBounded_closedBall) Subset.rfl hf
  have hnx : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
  have hnf : ‖f‖ = 1 := mem_sphere_zero_iff_norm.mp hf
  refine ⟨x, hx, fun g hg ↦ ?_⟩
  obtain ⟨hg_ball, hg_x⟩ := mem_weakStarSlice_iff.mp hg
  have hg_norm_le : ‖g‖ ≤ 1 := mem_closedBall_zero_iff.mp hg_ball
  have hg_norm_gt : 1 - ε' < ‖g‖ := by
    have hδ_le : δ ≤ ε' := min_le_right δ₀ ε'
    have hgx_le : g x ≤ ‖g‖ :=
      (le_abs_self (g x)).trans (Real.norm_eq_abs (g x) ▸ (g.le_opNorm x).trans_eq (by simp [hnx]))
    linarith
  obtain ⟨c, hc, p, hp, rfl⟩ := mem_coneGen_iff.mp
    (hslice₀ (weakStarSlice_mono (min_le_left δ₀ ε') hg))
  rw [mem_dualSetBall_iff, dualSetSeminorm_closedBall_zero_one] at hp
  have hp_norm_bounds : 1 - ε' < ‖p‖ ∧ ‖p‖ < 1 + ε' := by
    have h1 := norm_sub_norm_le f p
    have h2 := norm_sub_rev p f ▸ norm_sub_norm_le p f
    exact ⟨by linarith, by linarith⟩
  have hpg : ‖p - c • p‖ < 2 * ε' := by
    have hc_norm : ‖c • p‖ = c * ‖p‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
    have hid : |1 - c| * ‖p‖ = |‖p‖ - c * ‖p‖| := by
      rw [← abs_of_nonneg (norm_nonneg p), ← abs_mul, sub_mul, one_mul,
        abs_of_nonneg (norm_nonneg p)]
    rw [show p - c • p = (1 - c) • p by module,
      norm_smul, Real.norm_eq_abs, hid, ← hc_norm]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hfg : ‖f - c • p‖ < ε := by
    have htri : ‖f - c • p‖ ≤ ‖f - p‖ + ‖p - c • p‖ := by
      simpa using norm_add_le (f - p) (p - c • p)
    linarith
  exact mem_dualSetBall_iff.mpr (((dualSetSeminorm_mono Metric.isBounded_closedBall hCB).trans_eq
    (dualSetSeminorm_closedBall_zero_one _)).trans_lt hfg)

end Bridges

end Papers.arxiv_2301_01974
