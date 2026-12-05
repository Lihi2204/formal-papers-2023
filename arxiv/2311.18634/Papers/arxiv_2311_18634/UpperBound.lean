module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillaume Aubrun, Jing Bai, "Maximal
   exponent of the Lorentz cones", arXiv:2311.18634, https://arxiv.org/abs/2311.18634, DOI:
   https://doi.org/10.5802/crmath.649. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_18634.Defs
public import Mathlib.Logic.Function.Const
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Upper Bound on the Affine Maximal Exponent of the Unit Ball

This module formalizes Section 2 of Aubrun and Bai, *Maximal exponent of the Lorentz cones*
(`arXiv:2311.18634`), using standard Lean axioms only:

## Main declarations

* `lemma_nonconstant`: a nonconstant `B_n`-positive affine map sends `int(B_n)` into `int(B_n)`.
* `lemma_subsphere`: for any ellipsoid `E ⊆ B_n`, the contact set `E ∩ S^{n-1}` is a subsphere,
  proved via an explicit Lorentz boost in `PO(1, n)` reducing to the origin-symmetric case.
* `subsphere_finrank_lt_of_ssubset` and `subsphere_strict_chain_empty`: strict chains of
  subspheres in `S^{n-1}` have length at most `n + 1`.
* `affinePrimitivityIndex_unitBall_le` and `affineMaximalExponent_unitBall_le`: every
  `B_n`-primitive affine map satisfies `γ_aff(B_n, Φ) ≤ n + 1`, hence `γ_aff(B_n) ≤ n + 1`.

## Source correspondence

* Section 2 (`section:upperbound`, `main.tex:196-271`): Lemma 3 (`nonconstant`,
  `main.tex:200-202`), Lemma 4 (`lemma:subsphere`, `main.tex:245-247`), and the contact-set
  descent upper bound (`main.tex:261-270`).

## Formalization Notes

* None.
-/

namespace Papers.arxiv_2311_18634

public section

noncomputable section

open scoped RealInnerProductSpace

/-! ### Nonconstant positive affine maps preserve the interior -/

/-- If an affine map `Φ : ℝ^n → ℝ^n` is `B_n`-positive and nonconstant, then
`Φ(int(B_n)) ⊆ int(B_n)`. -/
theorem lemma_nonconstant {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n)}
    (hpos : IsAffinePositive (unitBall n) Φ) (hnc : ¬ Function.IsConst Φ) :
    Set.MapsTo Φ (interior (unitBall n)) (interior (unitBall n)) := by
  rw [isAffinePositive_iff] at hpos
  intro x hx
  rw [mem_interior_unitBall_iff] at hx ⊢
  have hΦx_le : ‖Φ x‖ ≤ 1 := mem_unitBall_iff.mp (hpos x (mem_unitBall_iff.mpr hx.le))
  by_contra hnot
  push Not at hnot
  have hΦx_eq : ‖Φ x‖ = 1 := le_antisymm hΦx_le hnot
  set r : ℝ := 1 - ‖x‖
  have hr : 0 < r := sub_pos.mpr hx
  have hsmall : ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ < r → Φ.linear v = 0 := by
    intro v hv
    have h1 : ‖Φ x + Φ.linear v‖ ≤ 1 := by
      have hxv : x + v ∈ unitBall n := mem_unitBall_iff.mpr (by linarith [norm_add_le x v])
      have heq : Φ (x + v) = Φ x + Φ.linear v := by
        simpa [vadd_eq_add, add_comm] using Φ.map_vadd x v
      simpa [heq] using mem_unitBall_iff.mp (hpos (x + v) hxv)
    have h2 : ‖Φ x - Φ.linear v‖ ≤ 1 := by
      have hxv : x - v ∈ unitBall n := mem_unitBall_iff.mpr (by linarith [norm_sub_le x v])
      have heq : Φ (x - v) = Φ x - Φ.linear v := by
        simpa [vadd_eq_add, sub_eq_add_neg, add_comm] using Φ.map_vadd x (-v)
      simpa [heq] using mem_unitBall_iff.mp (hpos (x - v) hxv)
    have hpara := parallelogram_law_with_norm ℝ (Φ x) (Φ.linear v)
    have hsq : ‖Φ.linear v‖ ^ 2 ≤ 0 := by
      nlinarith [hΦx_eq, norm_nonneg (Φ x + Φ.linear v), norm_nonneg (Φ x - Φ.linear v)]
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (Φ.linear v)])
  have hlin : ∀ w : EuclideanSpace ℝ (Fin n), Φ.linear w = 0 := fun w ↦ by
    by_cases hw : w = 0
    · simp [hw]
    · have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
      have ht : 0 < (r / 2) / ‖w‖ := div_pos (half_pos hr) hwn
      have htw : ‖((r / 2) / ‖w‖) • w‖ < r := by
        rw [norm_smul, Real.norm_of_nonneg ht.le, div_mul_cancel₀ (r / 2) hwn.ne']; linarith
      exact (smul_eq_zero.mp (by rw [← map_smul]; exact hsmall _ htw)).resolve_left ht.ne'
  apply hnc; rw [Function.isConst_iff]; intro y z
  have hsub : Φ y - Φ z = Φ.linear (y - z) := by
    simpa [vsub_eq_sub] using (Φ.linear_apply_vsub y z).symm
  rw [hlin (y - z)] at hsub; exact sub_eq_zero.mp hsub

/-! ### Subsphere characterizations and origin-symmetric ellipsoids -/

private lemma isSubsphere_of_eq_inter_affineSubspace {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))}
    (S : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)))
    (hA : A = unitSphere n ∩ (S : Set (EuclideanSpace ℝ (Fin n)))) :
    IsSubsphere n A := by
  rw [isSubsphere_def]
  refine ⟨by rw [hA]; exact Set.inter_subset_left, Set.Subset.antisymm ?_ ?_⟩
  · exact Set.subset_inter (by rw [hA]; exact Set.inter_subset_left) (subset_affineSpan ℝ A)
  · have hspan : affineSpan ℝ A ≤ S := by rw [affineSpan_le, hA]; exact Set.inter_subset_right
    exact (Set.inter_subset_inter_right _ hspan).trans hA.symm.subset

private lemma isSubsphere_iff_exists_submodule {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} :
    IsSubsphere n A ↔
      ∃ U : Submodule ℝ (ℝ × EuclideanSpace ℝ (Fin n)),
        A = {x ∈ unitSphere n | ((1 : ℝ), x) ∈ U} := by
  constructor
  · intro hA
    rw [isSubsphere_def] at hA
    by_cases hne : A.Nonempty
    · obtain ⟨p₀, hp₀⟩ := hne
      have hp₀S : p₀ ∈ affineSpan ℝ A := subset_affineSpan ℝ A hp₀
      let U : Submodule ℝ (ℝ × EuclideanSpace ℝ (Fin n)) :=
        { carrier := {q | q.2 - q.1 • p₀ ∈ (affineSpan ℝ A).direction}
          zero_mem' := by simp
          add_mem' := fun {a b} ha hb ↦ by
            change (a.2 + b.2) - (a.1 + b.1) • p₀ ∈ (affineSpan ℝ A).direction
            rw [show (a.2 + b.2) - (a.1 + b.1) • p₀ =
                (a.2 - a.1 • p₀) + (b.2 - b.1 • p₀) by rw [add_smul]; abel]
            exact Submodule.add_mem _ ha hb
          smul_mem' := fun c {a} ha ↦ by
            change c • a.2 - (c * a.1) • p₀ ∈ (affineSpan ℝ A).direction
            rw [show c • a.2 - (c * a.1) • p₀ = c • (a.2 - a.1 • p₀) by rw [smul_sub, mul_smul]]
            exact Submodule.smul_mem _ c ha }
      refine ⟨U, ?_⟩
      ext x; rw [hA.2]; simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_ofPred_eq]
      refine and_congr_right fun _ ↦ ?_
      change x ∈ affineSpan ℝ A ↔ x - (1 : ℝ) • p₀ ∈ (affineSpan ℝ A).direction
      rw [one_smul]; exact (AffineSubspace.vsub_right_mem_direction_iff_mem hp₀S x).symm
    · rw [Set.not_nonempty_iff_eq_empty] at hne; exact ⟨⊥, by ext x; simp [hne]⟩
  · rintro ⟨U, hU⟩
    let S : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)) :=
      { carrier := {x | ((1 : ℝ), x) ∈ U}
        smul_vsub_vadd_mem' := fun c p₁ p₂ p₃ hp₁ hp₂ hp₃ ↦ by
          change ((1 : ℝ), c • (p₁ - p₂) + p₃) ∈ U
          rw [show ((1 : ℝ), c • (p₁ - p₂) + p₃) =
              c • (((1 : ℝ), p₁) - ((1 : ℝ), p₂)) + ((1 : ℝ), p₃) by ext <;> simp]
          exact U.add_mem (U.smul_mem c (U.sub_mem hp₁ hp₂)) hp₃ }
    exact isSubsphere_of_eq_inter_affineSubspace S hU

private lemma isSubsphere_of_subsingleton {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hsub : A ⊆ unitSphere n) (hss : A.Subsingleton) :
    IsSubsphere n A := by
  rcases hss.eq_empty_or_singleton with rfl | ⟨p, rfl⟩
  · exact isSubsphere_of_eq_inter_affineSubspace ⊥ (by simp)
  · rw [isSubsphere_def]
    refine ⟨hsub, ?_⟩
    ext x
    simp only [Set.mem_singleton_iff, Set.mem_inter_iff, SetLike.mem_coe,
      AffineSubspace.mem_affineSpan_singleton]
    exact ⟨fun h ↦ by subst h; exact ⟨hsub rfl, rfl⟩, fun h ↦ h.2⟩

private lemma linear_norm_le_of_maps_unitBall {n : ℕ}
    {T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)}
    (hT : T '' unitBall n ⊆ unitBall n) (w : EuclideanSpace ℝ (Fin n)) :
    ‖T w‖ ≤ ‖w‖ := by
  by_cases hw : w = 0
  · simp [hw]
  · have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hu : ‖w‖⁻¹ • w ∈ unitBall n := by
      rw [mem_unitBall_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwn.le),
        inv_mul_cancel₀ hwn.ne']
    have hTu : ‖T (‖w‖⁻¹ • w)‖ ≤ 1 := mem_unitBall_iff.mp (hT ⟨_, hu, rfl⟩)
    rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwn.le)] at hTu
    have hmul := mul_le_mul_of_nonneg_left hTu hwn.le
    rwa [← mul_assoc, mul_inv_cancel₀ hwn.ne', one_mul, mul_one] at hmul

private lemma adjoint_norm_le_of_maps_unitBall {n : ℕ}
    {T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)}
    (hT : T '' unitBall n ⊆ unitBall n) (y : EuclideanSpace ℝ (Fin n)) :
    ‖LinearMap.adjoint T y‖ ≤ ‖y‖ := by
  have hsq : ‖LinearMap.adjoint T y‖ ^ 2 ≤ ‖y‖ * ‖LinearMap.adjoint T y‖ := by
    calc ‖LinearMap.adjoint T y‖ ^ 2
        = ⟪LinearMap.adjoint T y, LinearMap.adjoint T y⟫ := (real_inner_self_eq_norm_sq _).symm
      _ = ⟪y, T (LinearMap.adjoint T y)⟫ := LinearMap.adjoint_inner_left T _ _
      _ ≤ ‖y‖ * ‖T (LinearMap.adjoint T y)‖ := real_inner_le_norm _ _
      _ ≤ ‖y‖ * ‖LinearMap.adjoint T y‖ := by gcongr; exact linear_norm_le_of_maps_unitBall hT _
  by_cases h0 : ‖LinearMap.adjoint T y‖ = 0
  · rw [h0]; exact norm_nonneg y
  · have hpos : 0 < ‖LinearMap.adjoint T y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

/-- If a linear map `T : ℝ^n → ℝ^n` maps `B_n` into `B_n`, then
`T(B_n) ∩ S^{n-1} = ker(T ∘ T* - id) ∩ S^{n-1}`, and in particular it is a subsphere. -/
theorem lemma_subsphere_linear {n : ℕ}
    {T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)}
    (hT : T '' unitBall n ⊆ unitBall n) :
    T '' unitBall n ∩ unitSphere n =
      (LinearMap.ker (T.comp (LinearMap.adjoint T) - LinearMap.id) :
        Set (EuclideanSpace ℝ (Fin n))) ∩ unitSphere n ∧
      IsSubsphere n (T '' unitBall n ∩ unitSphere n) := by
  have heq :
      T '' unitBall n ∩ unitSphere n =
        (LinearMap.ker (T.comp (LinearMap.adjoint T) - LinearMap.id) :
          Set (EuclideanSpace ℝ (Fin n))) ∩ unitSphere n := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_image, mem_unitBall_iff, mem_unitSphere_iff,
      SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.id_apply, sub_eq_zero]
    constructor
    · rintro ⟨⟨u, hu, rfl⟩, hTu⟩
      refine ⟨?_, hTu⟩
      have hadj : ‖LinearMap.adjoint T (T u)‖ ≤ 1 :=
        (adjoint_norm_le_of_maps_unitBall hT _).trans hTu.le
      have hdiff : ‖LinearMap.adjoint T (T u) - u‖ ^ 2 ≤ 0 := by
        rw [norm_sub_sq_real, LinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq, hTu]
        nlinarith [norm_nonneg (LinearMap.adjoint T (T u)), norm_nonneg u]
      have hzero : LinearMap.adjoint T (T u) - u = 0 :=
        norm_eq_zero.mp (by nlinarith [norm_nonneg (LinearMap.adjoint T (T u) - u)])
      rw [sub_eq_zero.mp hzero]
    · rintro ⟨hker, hy⟩
      exact ⟨⟨LinearMap.adjoint T y,
        (adjoint_norm_le_of_maps_unitBall hT y).trans hy.le, hker⟩, hy⟩
  refine ⟨heq, ?_⟩
  let K := LinearMap.ker (T.comp (LinearMap.adjoint T) - LinearMap.id)
  refine isSubsphere_of_eq_inter_affineSubspace K.toAffineSubspace ?_
  rw [heq, Set.inter_comm]; rfl

/-- If an affine image `Φ(B_n) ⊆ B_n` meets `S^{n-1}` in a pair of antipodal points `p` and `-p`,
then `Φ` is centered at the origin (`Φ 0 = 0`). -/
theorem center_eq_zero_of_antipodal_mem {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n)}
    (hΦ : Φ '' unitBall n ⊆ unitBall n) {p : EuclideanSpace ℝ (Fin n)}
    (hp : p ∈ Φ '' unitBall n ∩ unitSphere n)
    (hnp : -p ∈ Φ '' unitBall n ∩ unitSphere n) :
    Φ 0 = 0 := by
  obtain ⟨⟨u, hu, hpu⟩, hpS⟩ := hp
  obtain ⟨⟨v, hv, hnv⟩, _⟩ := hnp
  rw [mem_unitBall_iff] at hu hv; rw [mem_unitSphere_iff] at hpS
  have hΦ_eq : ∀ w : EuclideanSpace ℝ (Fin n), Φ w = Φ 0 + Φ.linear w := fun w ↦ by
    simpa [vadd_eq_add, add_comm] using Φ.map_vadd (0 : EuclideanSpace ℝ (Fin n)) w
  have h1 : ‖(2 : ℝ) • Φ 0 - p‖ ≤ 1 := by
    have h : Φ (-u) = (2 : ℝ) • Φ 0 - p := by
      rw [hΦ_eq (-u), map_neg, ← hpu, hΦ_eq u, two_smul]; abel
    have hmu : -u ∈ unitBall n := by rw [mem_unitBall_iff, norm_neg]; exact hu
    exact h ▸ mem_unitBall_iff.mp (hΦ ⟨-u, hmu, rfl⟩)
  have h2 : ‖(2 : ℝ) • Φ 0 + p‖ ≤ 1 := by
    have h : Φ (-v) = (2 : ℝ) • Φ 0 + p := by
      have hneg : Φ.linear v = -p - Φ 0 := by rw [← hnv, hΦ_eq v]; abel
      rw [hΦ_eq (-v), map_neg, hneg, two_smul]; abel
    have hmv : -v ∈ unitBall n := by rw [mem_unitBall_iff, norm_neg]; exact hv
    exact h ▸ mem_unitBall_iff.mp (hΦ ⟨-v, hmv, rfl⟩)
  have hpara := parallelogram_law_with_norm ℝ ((2 : ℝ) • Φ 0) p
  have h1sq : ‖(2 : ℝ) • Φ 0 - p‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg ((2 : ℝ) • Φ 0 - p)]
  have h2sq : ‖(2 : ℝ) • Φ 0 + p‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg ((2 : ℝ) • Φ 0 + p)]
  have hsq : ‖(2 : ℝ) • Φ 0‖ ^ 2 ≤ 0 := by nlinarith [hpS]
  have h20 : (2 : ℝ) • Φ 0 = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg ((2 : ℝ) • Φ 0)])
  exact (smul_eq_zero.mp h20).resolve_left two_ne_zero

/-! ### Explicit Lorentz boost and projective automorphisms of the unit ball -/

private def lorentzBoost {n : ℕ} (m : EuclideanSpace ℝ (Fin n)) :
    (ℝ × EuclideanSpace ℝ (Fin n)) →ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin n)) where
  toFun q :=
    let s := √(1 - ‖m‖ ^ 2)
    ((q.1 - ⟪m, q.2⟫) / s, q.2 + (⟪m, q.2⟫ / (s * (1 + s)) - q.1 / s) • m)
  map_add' q₁ q₂ := by
    set s := √(1 - ‖m‖ ^ 2)
    refine Prod.ext (by simp only [Prod.fst_add, Prod.snd_add, inner_add_right]; ring) ?_
    simp only [Prod.fst_add, Prod.snd_add, inner_add_right]
    rw [show (⟪m, q₁.2⟫ + ⟪m, q₂.2⟫) / (s * (1 + s)) - (q₁.1 + q₂.1) / s =
        (⟪m, q₁.2⟫ / (s * (1 + s)) - q₁.1 / s) +
          (⟪m, q₂.2⟫ / (s * (1 + s)) - q₂.1 / s) by ring, add_smul]
    abel
  map_smul' c q := by
    set s := √(1 - ‖m‖ ^ 2)
    refine Prod.ext (by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      RingHom.id_apply, inner_smul_right]; ring) ?_
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply, inner_smul_right]
    rw [show c * ⟪m, q.2⟫ / (s * (1 + s)) - c * q.1 / s =
        c * (⟪m, q.2⟫ / (s * (1 + s)) - q.1 / s) by ring, mul_smul, ← smul_add]

private lemma sqrt_one_sub_sq {n : ℕ} {m : EuclideanSpace ℝ (Fin n)} (hm : ‖m‖ < 1) :
    0 < √(1 - ‖m‖ ^ 2) ∧ √(1 - ‖m‖ ^ 2) ^ 2 = 1 - ‖m‖ ^ 2 := by
  have h : 0 < 1 - ‖m‖ ^ 2 := by nlinarith [norm_nonneg m]
  exact ⟨Real.sqrt_pos.mpr h, Real.sq_sqrt h.le⟩

private lemma lorentzBoost_quad {n : ℕ} {m : EuclideanSpace ℝ (Fin n)} (hm : ‖m‖ < 1)
    (q : ℝ × EuclideanSpace ℝ (Fin n)) :
    (lorentzBoost m q).1 ^ 2 - ‖(lorentzBoost m q).2‖ ^ 2 = q.1 ^ 2 - ‖q.2‖ ^ 2 := by
  set s := √(1 - ‖m‖ ^ 2); obtain ⟨hs_pos, hs_sq⟩ := sqrt_one_sub_sq hm
  have hne : s ≠ 0 := hs_pos.ne'; have hne1 : 1 + s ≠ 0 := (by linarith : 0 < 1 + s).ne'
  set u := ⟪m, q.2⟫; set α := u / (s * (1 + s)) - q.1 / s
  change ((q.1 - u) / s) ^ 2 - ‖q.2 + α • m‖ ^ 2 = q.1 ^ 2 - ‖q.2‖ ^ 2
  rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right,
    real_inner_comm, show ‖m‖ ^ 2 = 1 - s ^ 2 by linarith,
    show α = (u - (1 + s) * q.1) / (s * (1 + s)) by simp only [α]; field_simp]
  field_simp; ring

private lemma lorentzBoost_comp_neg {n : ℕ} {m : EuclideanSpace ℝ (Fin n)} (hm : ‖m‖ < 1)
    (q : ℝ × EuclideanSpace ℝ (Fin n)) :
    lorentzBoost (-m) (lorentzBoost m q) = q := by
  set s := √(1 - ‖m‖ ^ 2); obtain ⟨hs_pos, hs_sq⟩ := sqrt_one_sub_sq hm
  have hne : s ≠ 0 := hs_pos.ne'; have hne1 : 1 + s ≠ 0 := (by linarith : 0 < 1 + s).ne'
  set u := ⟪m, q.2⟫; set α := u / (s * (1 + s)) - q.1 / s
  set t' := (q.1 - u) / s; set z' := q.2 + α • m
  have hinner : ⟪m, z'⟫ = u + α * (1 - s ^ 2) := by
    simp only [z', inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
      show ‖m‖ ^ 2 = 1 - s ^ 2 by linarith]; rfl
  change ((t' - ⟪-m, z'⟫) / √(1 - ‖-m‖ ^ 2),
    z' + (⟪-m, z'⟫ / (√(1 - ‖-m‖ ^ 2) * (1 + √(1 - ‖-m‖ ^ 2))) -
      t' / √(1 - ‖-m‖ ^ 2)) • (-m)) = q
  rw [show √(1 - ‖-m‖ ^ 2) = s by rw [norm_neg]]
  refine Prod.ext (by simp only [inner_neg_left, hinner, t', α]; field_simp; ring) ?_
  simp only [inner_neg_left, hinner, smul_neg, z']
  rw [show -(u + α * (1 - s ^ 2)) / (s * (1 + s)) - t' / s = α by
    simp only [t', α]; field_simp; ring]
  abel

private lemma lorentzBoost_fst_pos {n : ℕ} {m z : EuclideanSpace ℝ (Fin n)} (hm : ‖m‖ < 1)
    {t : ℝ} (ht : 0 < t) (hz : ‖z‖ ≤ t) :
    0 < (lorentzBoost m (t, z)).1 := by
  change 0 < (t - ⟪m, z⟫) / √(1 - ‖m‖ ^ 2)
  apply div_pos _ (sqrt_one_sub_sq hm).1
  have hcs := real_inner_le_norm m z
  have hmz : ‖m‖ * ‖z‖ ≤ ‖m‖ * t := mul_le_mul_of_nonneg_left hz (norm_nonneg m)
  nlinarith

private def projAuto {n : ℕ} (m z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ((lorentzBoost m (1, z)).1)⁻¹ • (lorentzBoost m (1, z)).2

private lemma projAuto_pair {n : ℕ} {m z : EuclideanSpace ℝ (Fin n)} (hm : ‖m‖ < 1)
    (hz : z ∈ unitBall n) :
    ((1 : ℝ), projAuto m z) = (lorentzBoost m (1, z)).1⁻¹ • lorentzBoost m (1, z) := by
  have ht := lorentzBoost_fst_pos hm zero_lt_one (mem_unitBall_iff.mp hz)
  exact Prod.ext (by simp [inv_mul_cancel₀ ht.ne']) rfl

private lemma projAuto_mem_unitBall {n : ℕ} {m z : EuclideanSpace ℝ (Fin n)} (hm : ‖m‖ < 1)
    (hz : z ∈ unitBall n) :
    projAuto m z ∈ unitBall n := by
  rw [mem_unitBall_iff] at hz ⊢
  have ht := lorentzBoost_fst_pos hm zero_lt_one hz
  have hq := lorentzBoost_quad hm (1, z)
  have hnorm : ‖(lorentzBoost m (1, z)).2‖ ≤ (lorentzBoost m (1, z)).1 := by
    nlinarith [norm_nonneg z, norm_nonneg (lorentzBoost m (1, z)).2]
  simp only [projAuto, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
  rwa [inv_mul_le_iff₀ ht, mul_one]

private lemma projAuto_mem_unitSphere {n : ℕ} {m z : EuclideanSpace ℝ (Fin n)} (hm : ‖m‖ < 1)
    (hz : z ∈ unitSphere n) :
    projAuto m z ∈ unitSphere n := by
  rw [mem_unitSphere_iff] at hz ⊢
  have ht := lorentzBoost_fst_pos hm zero_lt_one hz.le
  have hq := lorentzBoost_quad hm (1, z)
  have hnorm : ‖(lorentzBoost m (1, z)).2‖ = (lorentzBoost m (1, z)).1 := by
    nlinarith [hz, norm_nonneg (lorentzBoost m (1, z)).2]
  simp only [projAuto, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le), hnorm,
    inv_mul_cancel₀ ht.ne']

private lemma projAuto_invol_neg {n : ℕ} {m z : EuclideanSpace ℝ (Fin n)} (hm : ‖m‖ < 1)
    (hz : z ∈ unitBall n) :
    projAuto (-m) (projAuto m z) = z := by
  have ht := lorentzBoost_fst_pos hm zero_lt_one (mem_unitBall_iff.mp hz)
  have hinv : lorentzBoost (-m) ((1 : ℝ), projAuto m z) =
      (lorentzBoost m (1, z)).1⁻¹ • ((1 : ℝ), z) := by
    rw [projAuto_pair hm hz, map_smul, lorentzBoost_comp_neg hm]
  change ((lorentzBoost (-m) (1, projAuto m z)).1)⁻¹ •
      (lorentzBoost (-m) (1, projAuto m z)).2 = z
  rw [hinv]; simp [smul_smul, mul_inv_cancel₀ ht.ne']

private lemma projAuto_antipodal {n : ℕ} {x x' : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ unitSphere n) (hx' : x' ∈ unitSphere n) (hne : x ≠ x') :
    let m : EuclideanSpace ℝ (Fin n) := (2 : ℝ)⁻¹ • (x + x')
    ‖m‖ < 1 ∧ projAuto m x' = -projAuto m x := by
  rw [mem_unitSphere_iff] at hx hx'
  set m : EuclideanSpace ℝ (Fin n) := (2 : ℝ)⁻¹ • (x + x') with hm_def
  have hpara := parallelogram_law_with_norm ℝ x x'
  have hdiff : 0 < ‖x - x'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hmn : ‖m‖ = (2 : ℝ)⁻¹ * ‖x + x'‖ := by
    rw [hm_def, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hm_lt : ‖m‖ < 1 := by
    have hsum_sq : ‖x + x'‖ ^ 2 < 4 := by nlinarith [hx, hx', hdiff]
    have hmsq : ‖m‖ ^ 2 < 1 := by rw [hmn]; nlinarith [hsum_sq]
    nlinarith [norm_nonneg m]
  refine ⟨hm_lt, ?_⟩
  set s := √(1 - ‖m‖ ^ 2); obtain ⟨hs_pos, hs_sq⟩ := sqrt_one_sub_sq hm_lt
  have hm_sq : ‖m‖ ^ 2 = (1 + ⟪x, x'⟫) / 2 := by
    rw [hmn, mul_pow, norm_add_sq_real, hx, hx']; ring
  have hmx : ⟪m, x⟫ = ‖m‖ ^ 2 := by
    rw [hm_sq, hm_def, inner_smul_left, inner_add_left, real_inner_self_eq_norm_sq, hx,
      real_inner_comm x' x]; simp only [conj_trivial]; ring
  have hmx' : ⟪m, x'⟫ = ‖m‖ ^ 2 := by
    rw [hm_sq, hm_def, inner_smul_left, inner_add_left, real_inner_self_eq_norm_sq, hx']
    simp only [conj_trivial]; ring
  have hcoeff : ‖m‖ ^ 2 / (s * (1 + s)) - 1 / s = -1 := by
    rw [show ‖m‖ ^ 2 = 1 - s ^ 2 by linarith]
    have hne_s : s ≠ 0 := hs_pos.ne'; have hne_s1 : 1 + s ≠ 0 := (by linarith : 0 < 1 + s).ne'
    field_simp; ring
  have hfst_val : (1 - ‖m‖ ^ 2) / s = s := by
    rw [← hs_sq, sq, mul_div_cancel_right₀ s hs_pos.ne']
  have hLx : lorentzBoost m (1, x) = (s, x - m) := by
    change ((1 - ⟪m, x⟫) / s, x + (⟪m, x⟫ / (s * (1 + s)) - 1 / s) • m) = (s, x - m)
    rw [hmx, hfst_val, hcoeff, neg_one_smul, sub_eq_add_neg]
  have hLx' : lorentzBoost m (1, x') = (s, x' - m) := by
    change ((1 - ⟪m, x'⟫) / s, x' + (⟪m, x'⟫ / (s * (1 + s)) - 1 / s) • m) = (s, x' - m)
    rw [hmx', hfst_val, hcoeff, neg_one_smul, sub_eq_add_neg]
  simp only [projAuto, hLx, hLx', show x' - m = -(x - m) by rw [hm_def]; module, smul_neg]

private lemma projAuto_isEllipsoid {n : ℕ} {m : EuclideanSpace ℝ (Fin n)} (hm : ‖m‖ < 1)
    {Φ : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n)}
    (hΦ : Φ '' unitBall n ⊆ unitBall n) :
    IsEllipsoid n (projAuto m '' (Φ '' unitBall n)) := by
  let F : (ℝ × EuclideanSpace ℝ (Fin n)) →ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin n)) :=
    { toFun := fun q ↦ (q.1, q.1 • Φ 0 + Φ.linear q.2)
      map_add' := fun q₁ q₂ ↦ Prod.ext rfl (by
        simp only [Prod.fst_add, Prod.snd_add, add_smul, map_add]; abel)
      map_smul' := fun c q ↦ Prod.ext rfl (by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply,
          mul_smul, map_smul, smul_add]) }
  let M := (lorentzBoost m).comp F
  set s := √(1 - ‖m‖ ^ 2) with hs_def
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by nlinarith [norm_nonneg m])
  set a : ℝ := (1 - ⟪m, Φ 0⟫) / s
  set w : EuclideanSpace ℝ (Fin n) := s⁻¹ • LinearMap.adjoint Φ.linear m
  have hM_fst : ∀ q : ℝ × EuclideanSpace ℝ (Fin n), (M q).1 = a * q.1 - ⟪w, q.2⟫ := fun q ↦ by
    change (q.1 - ⟪m, q.1 • Φ 0 + Φ.linear q.2⟫) / s = a * q.1 - ⟪w, q.2⟫
    simp only [a, w, inner_add_right, inner_smul_right, inner_smul_left, conj_trivial,
      LinearMap.adjoint_inner_left]; ring
  have hM1 : ∀ u : EuclideanSpace ℝ (Fin n), M (1, u) = lorentzBoost m (1, Φ u) := fun u ↦ by
    change lorentzBoost m (1, (1 : ℝ) • Φ 0 + Φ.linear u) = lorentzBoost m (1, Φ u)
    rw [one_smul, show Φ 0 + Φ.linear u = Φ u by
      simpa [vadd_eq_add, add_comm] using (Φ.map_vadd (0 : EuclideanSpace ℝ (Fin n)) u).symm]
  have ha_pos : 0 < a := by
    have h0n : ‖Φ 0‖ ≤ 1 := mem_unitBall_iff.mp (hΦ ⟨0, by simp, rfl⟩)
    have hcs := real_inner_le_norm m (Φ 0)
    exact div_pos (by nlinarith [norm_nonneg m]) hs_pos
  have hw_lt : ‖w‖ < a := by
    by_cases hw : w = 0
    · rw [hw, norm_zero]; exact ha_pos
    · have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
      set u := ‖w‖⁻¹ • w
      have hu : u ∈ unitBall n := by
        rw [mem_unitBall_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwn.le),
          inv_mul_cancel₀ hwn.ne']
      have hpos : 0 < (M (1, u)).1 := by
        rw [hM1 u]
        exact lorentzBoost_fst_pos hm zero_lt_one (mem_unitBall_iff.mp (hΦ ⟨u, hu, rfl⟩))
      rw [hM_fst (1, u)] at hpos
      have hwu : ⟪w, u⟫ = ‖w‖ := by
        simp only [u, inner_smul_right, real_inner_self_eq_norm_sq, sq]; field_simp [hwn.ne']
      linarith
  set v : EuclideanSpace ℝ (Fin n) := a⁻¹ • w
  have hv_lt : ‖v‖ < 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha_pos.le),
      inv_mul_lt_iff₀ ha_pos, mul_one]
    exact hw_lt
  set sv := √(1 - ‖v‖ ^ 2) with hsv_def
  have hsv_pos : 0 < sv := Real.sqrt_pos.mpr (by nlinarith [norm_nonneg v])
  have hnv : ‖-v‖ < 1 := by rw [norm_neg]; exact hv_lt
  have hMv_fst : ∀ y : EuclideanSpace ℝ (Fin n),
      (M (lorentzBoost (-v) (1, y))).1 = a * sv := fun y ↦ by
    set q := lorentzBoost (-v) (1, y)
    have hlv : (q.1 - ⟪v, q.2⟫) / sv = 1 := by
      have h := lorentzBoost_comp_neg hnv (1, y); rw [neg_neg] at h
      exact congrArg Prod.fst h
    have hsub : q.1 - ⟪v, q.2⟫ = sv := (div_eq_one_iff_eq hsv_pos.ne').mp hlv
    rw [hM_fst q, show ⟪w, q.2⟫ = a * ⟪v, q.2⟫ by
      simp only [v, inner_smul_left, conj_trivial]; field_simp [ha_pos.ne']]
    nlinarith
  let N := M.comp (lorentzBoost (-v))
  let Ψ : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun y ↦ (a * sv)⁻¹ • (N (1, y)).2
      linear :=
        { toFun := fun y ↦ (a * sv)⁻¹ • (N (0, y)).2
          map_add' := fun y₁ y₂ ↦ by
            rw [show ((0 : ℝ), y₁ + y₂) = ((0 : ℝ), y₁) + ((0 : ℝ), y₂) by ext <;> simp,
              map_add, Prod.snd_add, smul_add]
          map_smul' := fun c y ↦ by
            rw [show ((0 : ℝ), c • y) = c • ((0 : ℝ), y) by ext <;> simp,
              map_smul, Prod.smul_snd, smul_comm]; rfl }
      map_vadd' := fun x y ↦ by
        change (a * sv)⁻¹ • (N (1, y + x)).2 =
          (a * sv)⁻¹ • (N (0, y)).2 + (a * sv)⁻¹ • (N (1, x)).2
        rw [show ((1 : ℝ), y + x) = ((0 : ℝ), y) + ((1 : ℝ), x) by ext <;> simp,
          map_add, Prod.snd_add, smul_add] }
  rw [isEllipsoid_def]
  refine ⟨Ψ, ?_⟩
  have hpoint : ∀ y ∈ unitBall n, projAuto m (Φ (projAuto (-v) y)) = Ψ y := by
    intro y hy
    set q := lorentzBoost (-v) (1, y)
    have ht : 0 < q.1 := lorentzBoost_fst_pos hnv zero_lt_one (mem_unitBall_iff.mp hy)
    have hMq : lorentzBoost m (1, Φ (projAuto (-v) y)) = q.1⁻¹ • M q := by
      rw [← hM1, projAuto_pair hnv hy, map_smul]
    change ((lorentzBoost m (1, Φ (projAuto (-v) y))).1)⁻¹ •
        (lorentzBoost m (1, Φ (projAuto (-v) y))).2 = Ψ y
    rw [hMq]
    have hfst_eq : (M q).1 = a * sv := hMv_fst y
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_inv_rev, inv_inv, smul_smul]
    rw [hfst_eq, show (a * sv)⁻¹ * q.1 * q.1⁻¹ = (a * sv)⁻¹ by field_simp [ht.ne']]
    rfl
  ext z
  exact ⟨fun ⟨_, ⟨u, hu, rfl⟩, h⟩ ↦ h ▸ ⟨projAuto v u, projAuto_mem_unitBall hv_lt hu, by
      rw [← hpoint _ (projAuto_mem_unitBall hv_lt hu), projAuto_invol_neg hv_lt hu]⟩,
    fun ⟨y, hy, h⟩ ↦ h ▸ ⟨Φ (projAuto (-v) y),
      ⟨projAuto (-v) y, projAuto_mem_unitBall hnv hy, rfl⟩, hpoint y hy⟩⟩

private lemma isSubsphere_of_projAuto_image {n : ℕ} {m : EuclideanSpace ℝ (Fin n)}
    (hm : ‖m‖ < 1) {A : Set (EuclideanSpace ℝ (Fin n))} (hA : A ⊆ unitSphere n)
    (himg : IsSubsphere n (projAuto m '' A)) :
    IsSubsphere n A := by
  rw [isSubsphere_iff_exists_submodule] at himg ⊢
  obtain ⟨U, hU⟩ := himg
  refine ⟨U.comap (lorentzBoost m), ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq, Submodule.mem_comap]
  constructor
  · intro hx
    have hxS : x ∈ unitSphere n := hA hx
    have hxB : x ∈ unitBall n := mem_unitBall_iff.mpr (mem_unitSphere_iff.mp hxS).le
    have h1mx : ((1 : ℝ), projAuto m x) ∈ U := by
      have hmx : projAuto m x ∈ projAuto m '' A := ⟨x, hx, rfl⟩
      rw [hU] at hmx; exact hmx.2
    have ht := lorentzBoost_fst_pos hm zero_lt_one (mem_unitBall_iff.mp hxB)
    have hpair : lorentzBoost m (1, x) = (lorentzBoost m (1, x)).1 • ((1 : ℝ), projAuto m x) := by
      rw [projAuto_pair hm hxB, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
    exact ⟨hxS, hpair ▸ U.smul_mem _ h1mx⟩
  · rintro ⟨hxS, hLx⟩
    have hxB : x ∈ unitBall n := mem_unitBall_iff.mpr (mem_unitSphere_iff.mp hxS).le
    have hmem : projAuto m x ∈ projAuto m '' A := by
      rw [hU]
      exact ⟨projAuto_mem_unitSphere hm hxS, (projAuto_pair hm hxB).symm ▸ U.smul_mem _ hLx⟩
    obtain ⟨y, hyA, hyx⟩ := hmem
    have hyB : y ∈ unitBall n := mem_unitBall_iff.mpr (mem_unitSphere_iff.mp (hA hyA)).le
    have heq : y = x := by rw [← projAuto_invol_neg hm hyB, hyx, projAuto_invol_neg hm hxB]
    rwa [← heq]

/-! ### Ellipsoid-sphere contact sets are subspheres -/

/-- If `E ⊆ B_n` is an ellipsoid, then `E ∩ S^{n-1}` is a subsphere. -/
theorem lemma_subsphere {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin n))}
    (hE : IsEllipsoid n E) (hsub : E ⊆ unitBall n) :
    IsSubsphere n (E ∩ unitSphere n) := by
  by_cases hss : (E ∩ unitSphere n).Subsingleton
  · exact isSubsphere_of_subsingleton Set.inter_subset_right hss
  · rw [Set.not_subsingleton_iff] at hss
    obtain ⟨x, hx, x', hx', hne⟩ := hss
    rw [isEllipsoid_def] at hE; obtain ⟨Φ, rfl⟩ := hE
    set m : EuclideanSpace ℝ (Fin n) := (2 : ℝ)⁻¹ • (x + x')
    have ⟨hm, hant⟩ := projAuto_antipodal hx.2 hx'.2 hne
    have hEll := projAuto_isEllipsoid hm hsub
    rw [isEllipsoid_def] at hEll; obtain ⟨Ψ, hΨeq⟩ := hEll
    have hΨsub : Ψ '' unitBall n ⊆ unitBall n := by
      rw [← hΨeq]; rintro _ ⟨z, hz, rfl⟩; exact projAuto_mem_unitBall hm (hsub hz)
    have hpx : projAuto m x ∈ Ψ '' unitBall n ∩ unitSphere n := by
      rw [← hΨeq]; exact ⟨⟨x, hx.1, rfl⟩, projAuto_mem_unitSphere hm hx.2⟩
    have hnpx : -projAuto m x ∈ Ψ '' unitBall n ∩ unitSphere n := by
      rw [← hant, ← hΨeq]; exact ⟨⟨x', hx'.1, rfl⟩, projAuto_mem_unitSphere hm hx'.2⟩
    have hΨ0 : Ψ 0 = 0 := center_eq_zero_of_antipodal_mem hΨsub hpx hnpx
    have hΨlin : Ψ '' unitBall n = Ψ.linear '' unitBall n := by
      ext y; simp only [Set.mem_image]
      refine exists_congr fun u ↦ and_congr_right fun _ ↦ ?_
      rw [show Ψ u = Ψ.linear u by
        simpa [vadd_eq_add, hΨ0] using Ψ.map_vadd (0 : EuclideanSpace ℝ (Fin n)) u]
    have hF_sub : IsSubsphere n (Ψ '' unitBall n ∩ unitSphere n) := by
      rw [hΨlin]; exact (lemma_subsphere_linear (hΨlin ▸ hΨsub)).2
    have himg : projAuto m '' (Φ '' unitBall n ∩ unitSphere n) =
        Ψ '' unitBall n ∩ unitSphere n := by
      rw [← hΨeq]; ext y
      refine ⟨fun ⟨z, ⟨hzE, hzS⟩, h⟩ ↦ h ▸ ⟨⟨z, hzE, rfl⟩, projAuto_mem_unitSphere hm hzS⟩,
        fun ⟨⟨z, hzE, h⟩, hyS⟩ ↦ ?_⟩
      subst h
      have hzS : z ∈ unitSphere n := by
        have h' := projAuto_mem_unitSphere (m := -m) (by rw [norm_neg]; exact hm) hyS
        rwa [projAuto_invol_neg hm (hsub hzE)] at h'
      exact ⟨z, ⟨hzE, hzS⟩, rfl⟩
    rw [← himg] at hF_sub
    exact isSubsphere_of_projAuto_image hm Set.inter_subset_right hF_sub

/-- For a nonconstant `B_n`-positive affine map `Φ`, the contact set `C(Φ) = S^{n-1} ∩ Φ(S^{n-1})`
equals `Φ(B_n) ∩ S^{n-1}`. -/
theorem contactSet_eq_image_inter_sphere {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n)}
    (hpos : IsAffinePositive (unitBall n) Φ) (hnc : ¬ Function.IsConst Φ) :
    contactSet n Φ = Φ '' unitBall n ∩ unitSphere n := by
  ext y
  simp only [mem_contactSet_iff, Set.mem_inter_iff, Set.mem_image]
  refine ⟨fun ⟨hyS, x, hxS, h⟩ ↦
      ⟨⟨x, mem_unitBall_iff.mpr (mem_unitSphere_iff.mp hxS).le, h⟩, hyS⟩,
    fun ⟨⟨x, hxB, h⟩, hyS⟩ ↦ ?_⟩
  subst h; refine ⟨hyS, x, ?_, rfl⟩
  rw [mem_unitSphere_iff]; rw [mem_unitBall_iff] at hxB
  by_contra hne
  have hint := lemma_nonconstant hpos hnc (mem_interior_unitBall_iff.mpr (lt_of_le_of_ne hxB hne))
  rw [mem_interior_unitBall_iff] at hint; rw [mem_unitSphere_iff] at hyS; linarith

/-- For any `B_n`-positive affine map `Φ`, the contact set `C(Φ)` is a subsphere. -/
theorem isSubsphere_contactSet {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n)}
    (hpos : IsAffinePositive (unitBall n) Φ) :
    IsSubsphere n (contactSet n Φ) := by
  by_cases hconst : Function.IsConst Φ
  · refine isSubsphere_of_subsingleton (fun x hx ↦ (mem_contactSet_iff.mp hx).1) ?_
    intro x hx y hy
    obtain ⟨_, a, _, rfl⟩ := mem_contactSet_iff.mp hx
    obtain ⟨_, b, _, rfl⟩ := mem_contactSet_iff.mp hy
    exact hconst.eq a b
  · rw [contactSet_eq_image_inter_sphere hpos hconst]
    refine lemma_subsphere (isEllipsoid_image_unitBall n Φ) ?_
    rintro _ ⟨x, hx, rfl⟩; exact isAffinePositive_iff.mp hpos x hx

/-! ### Strict descent of contact sets and upper bound on `γ_aff(B_n)` -/

private lemma isAffinePositive_affineIterate {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n)}
    (hpos : IsAffinePositive (unitBall n) Φ) (k : ℕ) :
    IsAffinePositive (unitBall n) (affineIterate Φ k) := by
  rw [isAffinePositive_iff] at hpos ⊢
  induction k with
  | zero => intro x hx; simpa using hx
  | succ k ih => intro x hx; rw [affineIterate_succ, AffineMap.comp_apply]; exact hpos _ (ih x hx)

/-- The contact sets `C(Φ^k)` of a `B_n`-positive affine map `Φ` form a decreasing sequence. -/
theorem contactSet_iterate_antitone {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n)}
    (hpos : IsAffinePositive (unitBall n) Φ) (k : ℕ) :
    contactSet n (affineIterate Φ (k + 1)) ⊆ contactSet n (affineIterate Φ k) := by
  intro x hx
  obtain ⟨hxS, y, hyS, hyx⟩ := mem_contactSet_iff.mp hx
  rw [affineIterate_succ', AffineMap.comp_apply] at hyx
  by_cases hkc : Function.IsConst (affineIterate Φ k)
  · exact mem_contactSet_iff.mpr ⟨hxS, y, hyS, by rw [hkc.eq y (Φ y), hyx]⟩
  · rw [contactSet_eq_image_inter_sphere (isAffinePositive_affineIterate hpos k) hkc]
    exact ⟨⟨Φ y, isAffinePositive_iff.mp hpos y
      (mem_unitBall_iff.mpr (mem_unitSphere_iff.mp hyS).le), hyx⟩, hxS⟩

private lemma contactSet_iterate_subset_of_le {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n)}
    (hpos : IsAffinePositive (unitBall n) Φ) {i j : ℕ} (hij : i ≤ j) :
    contactSet n (affineIterate Φ j) ⊆ contactSet n (affineIterate Φ i) := by
  induction hij with
  | refl => exact Set.Subset.rfl
  | step _ ih => exact (contactSet_iterate_antitone hpos _).trans ih

/-- If `Φ` is `B_n`-primitive and `C(Φ^{k+1}) = C(Φ^k)`, then `C(Φ^k) = ∅`. -/
theorem contactSet_iterate_eq_empty_of_eq {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n)}
    (hΦ : IsAffinePrimitive (unitBall n) Φ) {k : ℕ}
    (heq : contactSet n (affineIterate Φ (k + 1)) = contactSet n (affineIterate Φ k)) :
    contactSet n (affineIterate Φ k) = ∅ := by
  obtain ⟨hpos, m, hm_pos, hm_sp⟩ := isAffinePrimitive_iff.mp hΦ
  rw [isStrictlyAffinePositive_iff] at hm_sp
  by_cases hconst : Function.IsConst Φ
  · rw [← heq, Set.eq_empty_iff_forall_notMem]; intro x hx
    obtain ⟨hxS, y, _, hyx⟩ := mem_contactSet_iff.mp hx
    rw [affineIterate_succ, AffineMap.comp_apply] at hyx
    have hm0 : affineIterate Φ m 0 ∈ interior (unitBall n) := hm_sp 0 (by simp)
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
    rw [affineIterate_succ, AffineMap.comp_apply] at hm0
    have heq_x : x = Φ (affineIterate Φ m' 0) := by rw [← hyx]; exact hconst.eq _ _
    rw [heq_x, mem_unitSphere_iff] at hxS; rw [mem_interior_unitBall_iff] at hm0; linarith
  · have hstep : ∀ j : ℕ,
        contactSet n (affineIterate Φ (j + 1)) = contactSet n (affineIterate Φ j) →
          contactSet n (affineIterate Φ (j + 2)) = contactSet n (affineIterate Φ (j + 1)) := by
      intro j hj
      refine Set.Subset.antisymm (contactSet_iterate_antitone hpos (j + 1)) fun x hx ↦ ?_
      obtain ⟨hxS, y, hyS, hyx⟩ := mem_contactSet_iff.mp hx
      rw [affineIterate_succ, AffineMap.comp_apply] at hyx
      have hjB : affineIterate Φ j y ∈ unitBall n :=
        isAffinePositive_iff.mp (isAffinePositive_affineIterate hpos j) y
          (mem_unitBall_iff.mpr (mem_unitSphere_iff.mp hyS).le)
      have hjS : affineIterate Φ j y ∈ unitSphere n := by
        rw [mem_unitSphere_iff]; rw [mem_unitBall_iff] at hjB; by_contra hne
        have hint := lemma_nonconstant hpos hconst
          (mem_interior_unitBall_iff.mpr (lt_of_le_of_ne hjB hne))
        rw [hyx, mem_interior_unitBall_iff] at hint; rw [mem_unitSphere_iff] at hxS; linarith
      have hmem_j : affineIterate Φ j y ∈ contactSet n (affineIterate Φ (j + 1)) := by
        rw [hj]; exact mem_contactSet_iff.mpr ⟨hjS, y, hyS, rfl⟩
      obtain ⟨_, z, hzS, hzy⟩ := mem_contactSet_iff.mp hmem_j
      exact mem_contactSet_iff.mpr ⟨hxS, z, hzS, by
        rw [affineIterate_succ, AffineMap.comp_apply, hzy, hyx]⟩
    have hconst_seq : ∀ d : ℕ,
        contactSet n (affineIterate Φ (k + d)) = contactSet n (affineIterate Φ k) := fun d ↦ by
      induction d with
      | zero => rfl
      | succ d ih =>
        cases d with
        | zero => exact heq
        | succ d' =>
          have ih1 : contactSet n (affineIterate Φ (k + d')) =
              contactSet n (affineIterate Φ k) :=
            Set.Subset.antisymm (contactSet_iterate_subset_of_le hpos (by omega))
              (ih ▸ contactSet_iterate_subset_of_le hpos (by omega))
          have h2 := hstep (k + d') (by rw [show k + d' + 1 = k + (d' + 1) by omega, ih, ih1])
          rw [show k + (d' + 1 + 1) = k + d' + 2 by omega, h2,
            show k + d' + 1 = k + (d' + 1) by omega, ih]
    rw [← hconst_seq m, Set.eq_empty_iff_forall_notMem]; intro x hx
    obtain ⟨hxS, y, hyS, hyx⟩ := mem_contactSet_iff.mp hx
    rw [add_comm, affineIterate_add, AffineMap.comp_apply] at hyx
    have hky : affineIterate Φ k y ∈ unitBall n :=
      isAffinePositive_iff.mp (isAffinePositive_affineIterate hpos k) y
        (mem_unitBall_iff.mpr (mem_unitSphere_iff.mp hyS).le)
    have hint : x ∈ interior (unitBall n) := hyx ▸ hm_sp _ hky
    rw [mem_interior_unitBall_iff] at hint; rw [mem_unitSphere_iff] at hxS; linarith

/-- If `A` and `B` are subspheres in `S^{n-1}` with `A` nonempty and `A ⊂ B`, then the affine
dimension of `A` is strictly smaller than the affine dimension of `B`. -/
theorem subsphere_finrank_lt_of_ssubset {n : ℕ}
    {A B : Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsSubsphere n A) (hB : IsSubsphere n B)
    (hAne : A.Nonempty) (hAB : A ⊂ B) :
    Module.finrank ℝ (affineSpan ℝ A).direction <
      Module.finrank ℝ (affineSpan ℝ B).direction := by
  have hle : (affineSpan ℝ A).direction ≤ (affineSpan ℝ B).direction :=
    AffineSubspace.direction_le (affineSpan_mono ℝ hAB.subset)
  refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle fun hdir ↦ ?_)
  obtain ⟨p, hpA⟩ := hAne
  have hpSA : p ∈ affineSpan ℝ A := subset_affineSpan ℝ A hpA
  have hpSB : p ∈ affineSpan ℝ B := subset_affineSpan ℝ B (hAB.subset hpA)
  have hspan_eq : affineSpan ℝ A = affineSpan ℝ B := by
    ext x; rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hpSA,
      ← AffineSubspace.vsub_right_mem_direction_iff_mem hpSB, hdir]
  rw [isSubsphere_def] at hA hB
  exact hAB.ne (by rw [hA.2, hspan_eq, ← hB.2])

/-- Any strictly decreasing chain `A_{n+1} ⊂ A_n ⊂ ... ⊂ A_0` of subspheres in `S^{n-1}` must
terminate at `A_{n+1} = ∅`. -/
theorem subsphere_strict_chain_empty {n : ℕ}
    {A : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    (hsub : ∀ k ≤ n + 1, IsSubsphere n (A k))
    (hstrict : ∀ k ≤ n, A (k + 1) ⊂ A k) :
    A (n + 1) = ∅ := by
  by_contra hne
  have hne' : (A (n + 1)).Nonempty := Set.nonempty_iff_ne_empty.mpr hne
  have hne_all : ∀ k ≤ n + 1, (A k).Nonempty := fun k hk ↦ by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
    induction d generalizing k with
    | zero => rwa [show k = n + 1 by omega]
    | succ d ih => exact (ih (k + 1) (by omega) (by omega)).mono (hstrict k (by omega)).subset
  set d : ℕ → ℕ := fun k ↦ Module.finrank ℝ (affineSpan ℝ (A k)).direction
  have hdesc : ∀ m ≤ n + 1, d m + m ≤ d 0 := fun m hm ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have hlt : d (m + 1) < d m := subsphere_finrank_lt_of_ssubset (hsub (m + 1) hm)
        (hsub m (by omega)) (hne_all (m + 1) hm) (hstrict m (by omega))
      have hm_le := ih (by omega); omega
  have htop : d 0 ≤ n := (Submodule.finrank_le (affineSpan ℝ (A 0)).direction).trans (by simp)
  have hbot := hdesc (n + 1) le_rfl; omega

/-- If `n ≥ 1` and a `B_n`-positive affine map `Φ` has empty contact set `C(Φ) = ∅`, then `Φ` is
strictly `B_n`-positive. -/
theorem isStrictlyAffinePositive_of_contactSet_empty {n : ℕ} (hn : 1 ≤ n)
    {Φ : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n)}
    (hpos : IsAffinePositive (unitBall n) Φ) (hempty : contactSet n Φ = ∅) :
    IsStrictlyAffinePositive (unitBall n) Φ := by
  rw [isStrictlyAffinePositive_iff]; intro x hx
  have hnot_sphere : ∀ y ∈ unitSphere n, ‖Φ y‖ < 1 := fun y hyS ↦ by
    have hle : ‖Φ y‖ ≤ 1 := mem_unitBall_iff.mp (isAffinePositive_iff.mp hpos y
      (mem_unitBall_iff.mpr (mem_unitSphere_iff.mp hyS).le))
    refine lt_of_le_of_ne hle fun h1 ↦ ?_
    have hmem : Φ y ∈ contactSet n Φ :=
      mem_contactSet_iff.mpr ⟨mem_unitSphere_iff.mpr h1, y, hyS, rfl⟩
    rw [hempty] at hmem; exact hmem
  by_cases hconst : Function.IsConst Φ
  · let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
    have heS : e ∈ unitSphere n := by rw [mem_unitSphere_iff]; simp [e]
    rw [mem_interior_unitBall_iff, hconst.eq x e]; exact hnot_sphere e heS
  · rw [mem_unitBall_iff] at hx
    rcases lt_or_eq_of_le hx with hlt | heq
    · exact lemma_nonconstant hpos hconst (mem_interior_unitBall_iff.mpr hlt)
    · exact mem_interior_unitBall_iff.mpr (hnot_sphere x (mem_unitSphere_iff.mpr heq))

/-- Upper bound on the affine primitivity index of the Euclidean unit ball: every `B_n`-primitive
affine map `Φ : ℝ^n → ℝ^n` satisfies `γ_aff(B_n, Φ) ≤ n + 1`. -/
theorem affinePrimitivityIndex_unitBall_le {n : ℕ} (hn : 1 ≤ n)
    {Φ : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n)}
    (hΦ : IsAffinePrimitive (unitBall n) Φ) :
    affinePrimitivityIndex (unitBall n) Φ ≤ n + 1 := by
  have hpos : IsAffinePositive (unitBall n) Φ := (isAffinePrimitive_iff.mp hΦ).1
  refine affinePrimitivityIndex_le (Nat.succ_pos n) (isStrictlyAffinePositive_of_contactSet_empty
    hn (isAffinePositive_affineIterate hpos (n + 1)) ?_)
  set A : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k ↦ contactSet n (affineIterate Φ k)
  by_cases hstrict : ∀ k ≤ n, A (k + 1) ⊂ A k
  · exact subsphere_strict_chain_empty
      (fun k _ ↦ isSubsphere_contactSet (isAffinePositive_affineIterate hpos k)) hstrict
  · push Not at hstrict
    obtain ⟨k, hk, hns⟩ := hstrict
    have heq : A (k + 1) = A k := by
      by_contra hne; exact hns (lt_of_le_of_ne (contactSet_iterate_antitone hpos k) hne)
    have hempty_k : A k = ∅ := contactSet_iterate_eq_empty_of_eq hΦ heq
    have hsub_n1 : A (n + 1) ⊆ A k := contactSet_iterate_subset_of_le hpos (by omega)
    rw [hempty_k, Set.subset_empty_iff] at hsub_n1; exact hsub_n1

/-- Upper bound on the affine maximal exponent of the Euclidean unit ball:
`γ_aff(B_n) ≤ n + 1` for every `n ≥ 1`. -/
theorem affineMaximalExponent_unitBall_le {n : ℕ} (hn : 1 ≤ n) :
    affineMaximalExponent (unitBall n) ≤ (n + 1 : ℕ) := by
  rw [affineMaximalExponent_le_iff]; intro Φ hΦ
  exact_mod_cast affinePrimitivityIndex_unitBall_le hn hΦ

end

end

end Papers.arxiv_2311_18634
