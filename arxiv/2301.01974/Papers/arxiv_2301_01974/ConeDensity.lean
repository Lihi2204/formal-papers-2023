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

public import Papers.arxiv_2301_01974.StrongCMIP

import Mathlib.Tactic.TFAE
import Papers.arxiv_2301_01974.Moduli
import TauCeti.Analysis.Normed.Module.Dual.BishopPhelps

/-!
# Cone-Density Chain for $\mathcal{C}$-MIP, Canonical Smoothness, and `Unit` Disproofs

Cone-density characterisations of the $\mathcal{C}$-Mazur intersection property
($\mathcal{C}$-MIP), consequences for the canonical compatible classes $\mathcal{K}$ and
$\mathcal{F}$ and for $\mathcal{C}$-smooth norms, and degenerate-space counterexamples on
`Unit`:

1. **$\mathcal{C}$-MIP implication chain and equivalences**: $\mathcal{C}$-denting cone
   density, $H$-cone density, disjoint closed-ball separation, `HasCMIP`,
   $\mathcal{C}$-semidenting points, support-mapping cone density, Remark 2.7, and condition
   $(a')$.
2. **Canonical classes $\mathcal{K}, \mathcal{F}$ and $\mathcal{C}$-smoothness**:
   three-way equivalence among strong $\mathcal{K}$-MIP, strong $\mathcal{F}$-MIP, and
   weak$^*$ density of $\mathrm{ext}(B(X^*))$ in $S(X^*)$, plus
   $\mathcal{C}$-smoothness $\implies$ strong $\mathcal{C}$-MIP.
3. **Degenerate space disproofs on `Unit`**: compiling counterexamples on $X = \{0\}$ for
   Theorem 2.6, Theorem 3.5, Corollary 3.7, and Corollary 3.8.

## Main declarations

- `dense_coneGen_asympSupportSet_of_dense_coneGen_isCDentingPoint`,
  `exists_disjoint_closedBall_of_dense_coneGen_asympSupportSet`,
  `hasCMIP_of_exists_disjoint_closedBall`,
  `dense_coneGen_supportMapping_of_forall_isCSemidentingPoint`,
  `dense_coneGen_isCDentingPoint_of_dense_sphere`,
  `hasCMIP_tfae_of_dense_isCDentingPoint_support`,
  `hasCMIP_iff_dense_coneGen_isCDentingPoint_of_forall_weakStarSlice`,
  `hasCMIP_of_dense_coneGen_isStrongCSemidentingPoint`,
  `hasCMIP_iff_dense_coneGen_isStrongCSemidentingPoint`.
- `hasStrongCMIP_compactSubsets_tfae`,
  `hasStrongCMIP_compactSubsets_iff_finiteDimSubsets`,
  `hasStrongCMIP_compactSubsets_iff_weakStar_dense_extremePoints`,
  `IsCSmoothNorm.smoothSphere_eq_sphere`, `IsCSmoothNorm.hasStrongCMIP`.
- `not_hasCMIP_unit_of_forall_isCSemidentingPoint`,
  `not_dense_coneGen_supportMapping_unit`,
  `not_hasStrongCMIP_unit_of_forall_isStrongCSemidentingPoint`,
  `not_hasStrongCMIP_compactSubsets_unit`,
  `isCSmoothNorm_and_not_hasStrongCMIP_unit`.

## Source correspondence

- `main.tex` (`arXiv:2301.01974v1`):
  - Section 2, Theorem 2.6 (, lines 218–232) and Remark 2.7 (lines 234–236).
  - Section 3, Corollary 3.7 (lines 396–403), Condition $(a')$ (lines 407–410), and Corollary 3.8
    (lines 413–415).
- Formalization note on `[Nontrivial X]`: on the zero normed space `Unit`, closed balls ($r > 0$)
  equal `Unit` so $\emptyset \in \mathcal{C}$ is not an intersection of closed balls while sphere
  hypotheses on $S(X) = S(X^*) = \emptyset$ hold vacuously; `[Nontrivial X]` is therefore included
  where needed, with sharpness witnessed on `Unit` in the final section of this module.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Metric Set
open scoped Pointwise Topology

namespace Papers.arxiv_2301_01974

section Helpers

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma bddBelow_image_of_isBounded {K : Set X} (hK : Bornology.IsBounded K)
    (f : StrongDual ℝ X) : BddBelow (f '' K) := by
  obtain ⟨R, _, hKR⟩ := hK.exists_pos_norm_le
  refine ⟨-(‖f‖ * R), ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have h1 : |f y| ≤ ‖f‖ * R := (Real.norm_eq_abs _).symm ▸
    (f.le_opNorm y).trans (mul_le_mul_of_nonneg_left (hKR y hy) (norm_nonneg f))
  linarith [neg_le_of_abs_le h1]

private lemma bddAbove_image_of_isBounded {K : Set X} (hK : Bornology.IsBounded K)
    (f : StrongDual ℝ X) : BddAbove (f '' K) := by
  obtain ⟨R, _, hKR⟩ := hK.exists_pos_norm_le
  refine ⟨‖f‖ * R, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have h1 : |f y| ≤ ‖f‖ * R := (Real.norm_eq_abs _).symm ▸
    (f.le_opNorm y).trans (mul_le_mul_of_nonneg_left (hKR y hy) (norm_nonneg f))
  exact (le_abs_self (f y)).trans h1

private lemma dense_coneGen_of_forall_isCSemidentingPoint_aux [Nontrivial X]
    {𝒞 : Set (Set X)} (h𝒞 : IsCompatibleClass 𝒞)
    (he : ∀ f ∈ Metric.sphere (0 : StrongDual ℝ X) 1, IsCSemidentingPoint 𝒞 f)
    {G : Set (StrongDual ℝ X)} (hG_sph : G ⊆ Metric.sphere (0 : StrongDual ℝ X) 1)
    (hG_slice : ∀ S, IsWeakStarSlice S → ∃ g ∈ S, g ∈ G) :
    @Dense _ (compatTopology 𝒞) (coneGen G) := by
  let _ : TopologicalSpace (StrongDual ℝ X) := compatTopology 𝒞
  refine dense_iff_closure_eq.mpr (Set.eq_univ_of_forall fun f₀ ↦ ?_)
  rcases eq_or_ne f₀ 0 with rfl | hf₀_ne
  · obtain ⟨v, hv⟩ := exists_ne (0 : X)
    have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hu_sph : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : X) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnv),
        inv_mul_cancel₀ hnv.ne']
    obtain ⟨g, _, hgG⟩ := hG_slice _
      (isWeakStarSlice_iff.mpr ⟨_, hu_sph, 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩)
    exact subset_closure (zero_mem_coneGen_of_nonempty ⟨g, hgG⟩)
  · have hr : 0 < ‖f₀‖ := norm_pos_iff.mpr hf₀_ne
    let f : StrongDual ℝ X := ‖f₀‖⁻¹ • f₀
    have hf_sph : f ∈ Metric.sphere (0 : StrongDual ℝ X) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
        inv_mul_cancel₀ hr.ne']
    rw [mem_closure_compatTopology_iff h𝒞]
    intro C hC ε hε
    obtain ⟨S, hSw, hS_cone⟩ :=
      (isCSemidentingPoint_iff.mp (he f hf_sph)).2 C hC (ε / ‖f₀‖) (div_pos hε hr)
    obtain ⟨g, hgS, hgG⟩ := hG_slice S hSw
    obtain ⟨c, hc0, h, hh_ball, hch⟩ := mem_coneGen_iff.mp (hS_cone hgS)
    have hg_norm : ‖g‖ = 1 := mem_sphere_zero_iff_norm.mp (hG_sph hgG)
    have hc_ne : c ≠ 0 := by rintro rfl; rw [zero_smul] at hch; simp [← hch] at hg_norm
    refine ⟨(‖f₀‖ / c) • g, mem_coneGen_iff.mpr ⟨‖f₀‖ / c,
      (div_pos hr (lt_of_le_of_ne hc0 hc_ne.symm)).le, g, hgG, rfl⟩, ?_⟩
    have hdiff : f₀ - (‖f₀‖ / c) • g = ‖f₀‖ • (f - h) := by
      rw [show (‖f₀‖ / c) • g = ‖f₀‖ • h by rw [← hch, smul_smul, div_mul_cancel₀ ‖f₀‖ hc_ne]]
      nth_rw 1 [(smul_inv_smul₀ hr.ne' f₀).symm]; rw [smul_sub]
    rw [mem_dualSetBall_iff, hdiff, dualSetSeminorm_smul_right, abs_of_pos hr]
    exact (mul_lt_mul_of_pos_left (mem_dualSetBall_iff.mp hh_ball) hr).trans_eq
      (mul_div_cancel₀ ε hr.ne')


private lemma subset_closedBall_smul_of_sliceModulus1_lt {A : Set X} {x₀ : X}
    {g : StrongDual ℝ X} {t δ ε : ℝ} (hx₀ : x₀ ∈ Metric.sphere (0 : X) 1)
    (hA : Bornology.IsBounded A) (hg_norm : ‖g‖ = 1) (hgx₀ : g x₀ = 1)
    (ht : t ∈ Set.Ioo 0 δ) (hd₁ : sliceModulus1 A x₀ δ < ε)
    {z : X} (hzA : z ∈ A) (hgz : 2 * ε < g z) :
    z ∈ Metric.closedBall (t⁻¹ • x₀) (t⁻¹ - ε) := by
  have hsum : ‖x₀ + t • z‖ + ‖x₀ - t • z‖ < 2 + t * ε := by
    have h1 := (div_lt_iff₀ ht.1).mp ((div_le_sliceModulus1 hx₀ hA ht hzA).trans_lt hd₁); linarith
  have hplus : 1 + t * g z ≤ ‖x₀ + t • z‖ := by
    have h1 : g (x₀ + t • z) ≤ ‖x₀ + t • z‖ := (le_abs_self _).trans
      ((Real.norm_eq_abs _).symm ▸ (g.le_opNorm _).trans_eq (by rw [hg_norm, one_mul]))
    rwa [map_add, map_smul, smul_eq_mul, hgx₀] at h1
  have htz : 2 * (t * ε) < t * g z := by nlinarith [ht.1, hgz]
  have hminus : ‖x₀ - t • z‖ ≤ 1 - t * ε := by linarith
  rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev,
    show t⁻¹ • x₀ - z = t⁻¹ • (x₀ - t • z) by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ ht.1.ne', one_smul],
    norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht.1)]
  calc
    t⁻¹ * ‖x₀ - t • z‖ ≤ t⁻¹ * (1 - t * ε) := mul_le_mul_of_nonneg_left hminus (inv_pos.mpr ht.1).le
    _ = t⁻¹ - ε := by rw [mul_sub, mul_one, ← mul_assoc, inv_mul_cancel₀ ht.1.ne', one_mul]


end Helpers

/-! ### Implications and Equivalences for the $\mathcal{C}$-MIP -/

section CMIPCharacterisations

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- If the cone generated by $\mathcal{C}$-denting points of $B(X^*)$ is
$\tau_{\mathcal{C}}$-dense in $X^*$, then the cone generated by
$H = \mathrm{asympSupportSet}\;\mathcal{C}$ is $\tau_{\mathcal{C}}$-dense in $X^*$. -/
theorem dense_coneGen_asympSupportSet_of_dense_coneGen_isCDentingPoint {𝒞 : Set (Set X)}
    (h𝒞 : IsCompatibleClass 𝒞)
    (hd : @Dense _ (compatTopology 𝒞) (coneGen {f : StrongDual ℝ X | IsCDentingPoint 𝒞 f})) :
    @Dense _ (compatTopology 𝒞) (coneGen (asympSupportSet 𝒞)) := by
  let _ : TopologicalSpace (StrongDual ℝ X) := compatTopology 𝒞
  refine hd.mono (coneGen_mono fun f hf ↦ ?_)
  exact (mem_asympSupportSet_iff_isStrongCSemidentingPoint h𝒞 (isCDentingPoint_iff.mp hf).1).mpr
    (hf.isStrongCSemidentingPoint h𝒞)

/-- If $\mathrm{cone}(\mathrm{asympSupportSet}\;\mathcal{C})$ is $\tau_{\mathcal{C}}$-dense in
$X^*$, then any two nonempty closed convex sets $C_1, C_2 \in \mathcal{C}$ strictly separated by a
functional $f \in X^*$ ($\sup f(C_1) < \inf f(C_2)$) are contained in disjoint closed balls. -/
theorem exists_disjoint_closedBall_of_dense_coneGen_asympSupportSet {𝒞 : Set (Set X)}
    (h𝒞 : IsCompatibleClass 𝒞)
    (hd : @Dense _ (compatTopology 𝒞) (coneGen (asympSupportSet 𝒞)))
    ⦃C₁ C₂ : Set X⦄ (hC₁ : C₁ ∈ 𝒞) (hC₁ne : C₁.Nonempty) (_ : IsClosed C₁)
    (_ : Convex ℝ C₁) (hC₂ : C₂ ∈ 𝒞) (hC₂ne : C₂.Nonempty) (_ : IsClosed C₂)
    (_ : Convex ℝ C₂) (hsep : ∃ f : StrongDual ℝ X, sSup (f '' C₁) < sInf (f '' C₂)) :
    ∃ z₁ z₂ : X, ∃ r₁ > 0, ∃ r₂ > 0,
      Disjoint (Metric.closedBall z₁ r₁) (Metric.closedBall z₂ r₂) ∧
      C₁ ⊆ Metric.closedBall z₁ r₁ ∧ C₂ ⊆ Metric.closedBall z₂ r₂ := by
  obtain ⟨f, hf_sep⟩ := hsep
  let a : ℝ := sSup (f '' C₁)
  let b : ℝ := sInf (f '' C₂)
  let m : ℝ := (a + b) / 2
  let γ : ℝ := (b - a) / 4
  have hγ_pos : 0 < γ := by dsimp [γ]; linarith
  obtain ⟨p₁, hp₁⟩ := hC₁ne
  obtain ⟨p₂, hp₂⟩ := hC₂ne
  have hfp₁_le : f p₁ ≤ a :=
    le_csSup (bddAbove_image_of_isBounded (h𝒞.isBounded hC₁) f) ⟨p₁, hp₁, rfl⟩
  have hfp₂_ge : b ≤ f p₂ :=
    csInf_le (bddBelow_image_of_isBounded (h𝒞.isBounded hC₂) f) ⟨p₂, hp₂, rfl⟩
  have hden_pos : 0 < f p₂ - f p₁ := by linarith
  let w : X := p₁ + ((m - f p₁) / (f p₂ - f p₁)) • (p₂ - p₁)
  have hfw : f w = m := by
    dsimp [w]; rw [map_add, map_smul, map_sub, smul_eq_mul, div_mul_cancel₀ _ hden_pos.ne']; ring
  let C₁' : Set X := C₁ - {w}
  let C₂' : Set X := C₂ - {w}
  have hC₁'_mem : C₁' ∈ 𝒞 := h𝒞.sub_singleton_mem hC₁ w
  have hC₂'_mem : C₂' ∈ 𝒞 := h𝒞.sub_singleton_mem hC₂ w
  have hfC₁' : ∀ z ∈ C₁', f z ≤ -2 * γ := by
    rintro _ ⟨c, hc, _, rfl, rfl⟩
    have hfc := le_csSup (bddAbove_image_of_isBounded (h𝒞.isBounded hC₁) f) ⟨c, hc, rfl⟩
    rw [map_sub, hfw]; dsimp [m, γ]; linarith
  have hfC₂' : ∀ z ∈ C₂', 2 * γ ≤ f z := by
    rintro _ ⟨c, hc, _, rfl, rfl⟩
    have hfc := csInf_le (bddBelow_image_of_isBounded (h𝒞.isBounded hC₂) f) ⟨c, hc, rfl⟩
    rw [map_sub, hfw]; dsimp [m, γ]; linarith
  let A : Set X := (C₁' ∪ -C₁') ∪ (C₂' ∪ -C₂')
  have hA_mem : A ∈ 𝒞 := h𝒞.union_mem (h𝒞.union_mem hC₁'_mem (h𝒞.neg_mem hC₁'_mem))
    (h𝒞.union_mem hC₂'_mem (h𝒞.neg_mem hC₂'_mem))
  have hA_bdd : Bornology.IsBounded A := h𝒞.isBounded hA_mem
  have hf_cl : f ∈ @closure _ (compatTopology 𝒞) (coneGen (asympSupportSet 𝒞)) := by
    let _ : TopologicalSpace (StrongDual ℝ X) := compatTopology 𝒞; rw [hd.closure_eq]; trivial
  obtain ⟨φ, hφ_cone, hφ_ball⟩ :=
    (mem_closure_compatTopology_iff h𝒞).mp hf_cl A hA_mem (γ / 2) (half_pos hγ_pos)
  obtain ⟨c, hc0, h, hh_asymp, hch⟩ := mem_coneGen_iff.mp hφ_cone
  have hφ_err : dualSetSeminorm A (f - c • h) < γ / 2 := by
    simpa [hch] using mem_dualSetBall_iff.mp hφ_ball
  have hc_pos : 0 < c := by
    by_contra! hc_le
    have herr : |f (p₂ - w)| < γ / 2 := by
      simpa [le_antisymm hc_le hc0] using
        (abs_apply_le_dualSetSeminorm hA_bdd (Or.inr (Or.inl ⟨p₂, hp₂, w, rfl, rfl⟩))).trans_lt
          hφ_err
    linarith [hfC₂' (p₂ - w) ⟨p₂, hp₂, w, rfl, rfl⟩, le_abs_self (f (p₂ - w))]
  let ε : ℝ := γ / (2 * c)
  have hε_pos : 0 < ε := div_pos hγ_pos (mul_pos two_pos hc_pos)
  obtain ⟨g, hg_mem, hg_ball⟩ := (mem_closure_compatTopology_iff h𝒞).mp
    (mem_asympSupportSet_iff.mp hh_asymp A hA_mem ε hε_pos) A hA_mem ε hε_pos
  rcases Set.mem_iUnion₂.mp hg_mem with ⟨x₀, hx₀_sm, hg_dual⟩
  obtain ⟨δ, hδ_pos, hx₀_delta⟩ := mem_smoothSphere_iff.mp hx₀_sm
  obtain ⟨hx₀_sph, hd₁⟩ := mem_smoothSphereDelta_iff.mp hx₀_delta
  have hx₀_norm : ‖x₀‖ = 1 := mem_sphere_zero_iff_norm.mp hx₀_sph
  obtain ⟨hg_sph, hgx₀⟩ := mem_unitDualSet_iff.mp hg_dual
  have hg_norm : ‖g‖ = 1 := mem_sphere_zero_iff_norm.mp hg_sph
  have hg_err : dualSetSeminorm A (h - g) < ε := mem_dualSetBall_iff.mp hg_ball
  have hfg_bound : ∀ z ∈ A, |f z - c * g z| < γ := fun z hzA ↦ by
    have h1 : |f z - c * h z| < γ / 2 := by
      simpa [sub_apply, smul_apply, smul_eq_mul] using
        (abs_apply_le_dualSetSeminorm hA_bdd hzA).trans_lt hφ_err
    have h2' := mul_lt_mul_of_pos_left
      ((abs_apply_le_dualSetSeminorm hA_bdd hzA).trans_lt hg_err) hc_pos
    have heq : c * ε = γ / 2 := by dsimp [ε]; field_simp [hc_pos.ne']
    have h2 : |c * (h z - g z)| < γ / 2 := by
      rw [abs_mul, abs_of_pos hc_pos, ← sub_apply]; linarith
    rw [abs_lt] at h1 h2 ⊢
    have hsplit : f z - c * g z = (f z - c * h z) + c * (h z - g z) := by ring
    exact ⟨by linarith, by linarith⟩
  have hgC₂' : ∀ z ∈ C₂', 2 * ε < g z := fun z hz ↦ by
    have hlt := (abs_lt.mp (hfg_bound z (Or.inr (Or.inl hz)))).2
    have hdiv := (div_lt_iff₀' hc_pos).mpr (by linarith [hfC₂' z hz] : γ < c * g z)
    have heq2 : 2 * ε = γ / c := by dsimp [ε]; field_simp [hc_pos.ne']
    linarith
  have hgC₁' : ∀ z ∈ C₁', g z < -2 * ε := fun z hz ↦ by
    have hlt := (abs_lt.mp (hfg_bound z (Or.inl (Or.inl hz)))).1
    have hdiv := (lt_div_iff₀' hc_pos).mpr (by linarith [hfC₁' z hz] : c * g z < -γ)
    have hneg : -2 * ε = (-γ) / c := by dsimp [ε]; field_simp [hc_pos.ne']
    linarith
  let t : ℝ := min (δ / 2) (1 / (2 * ε))
  have ht_pos : 0 < t := lt_min (half_pos hδ_pos) (by positivity)
  have ht_lt_δ : t < δ := (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  let l : ℝ := t⁻¹
  let r : ℝ := l - ε
  have hl_pos : 0 < l := inv_pos.mpr ht_pos
  have hr_pos : 0 < r := by
    have h1 : t * ε ≤ (1 / (2 * ε)) * ε := mul_le_mul_of_nonneg_right (min_le_right _ _) hε_pos.le
    have h2 : (1 / (2 * ε)) * ε = 1 / 2 := by field_simp [hε_pos.ne']
    dsimp [r, l]; rw [sub_pos, inv_eq_one_div, lt_div_iff₀ ht_pos]; linarith
  have hC₂'_sub : C₂' ⊆ Metric.closedBall (l • x₀) r := fun z hz ↦
    subset_closedBall_smul_of_sliceModulus1_lt hx₀_sph hA_bdd hg_norm hgx₀ ⟨ht_pos, ht_lt_δ⟩
      hd₁ (Or.inr (Or.inl hz)) (hgC₂' z hz)
  have hC₁'_sub : C₁' ⊆ Metric.closedBall (-(l • x₀)) r := fun z hz ↦ by
    have hneg_mem := subset_closedBall_smul_of_sliceModulus1_lt hx₀_sph hA_bdd hg_norm hgx₀
      ⟨ht_pos, ht_lt_δ⟩ hd₁ (Or.inl (Or.inr (Set.neg_mem_neg.mpr hz)))
      (by rw [map_neg]; linarith [hgC₁' z hz])
    rw [Metric.mem_closedBall, dist_eq_norm] at hneg_mem ⊢
    rwa [show z - -(l • x₀) = -((-z) - l • x₀) by abel, norm_neg]
  refine ⟨-(l • x₀) + w, l • x₀ + w, r, hr_pos, r, hr_pos,
    Metric.closedBall_disjoint_closedBall ?_, fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · have hdist : dist (-(l • x₀) + w) (l • x₀ + w) = 2 * l := by
      rw [dist_eq_norm, show (-(l • x₀) + w) - (l • x₀ + w) = (-(2 * l)) • x₀ by
        rw [neg_smul, two_mul, add_smul]; abel, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_pos (mul_pos two_pos hl_pos), hx₀_norm, mul_one]
    dsimp [r]; linarith
  · have hmem := hC₁'_sub ⟨c, hc, w, rfl, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm] at hmem ⊢
    rwa [show c - (-(l • x₀) + w) = (c - w) - -(l • x₀) by abel]
  · have hmem := hC₂'_sub ⟨c, hc, w, rfl, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm] at hmem ⊢
    rwa [show c - (l • x₀ + w) = (c - w) - l • x₀ by abel]

/-- If any two nonempty closed convex members $C_1, C_2 \in \mathcal{C}$ strictly separated by a
functional are contained in disjoint closed balls, then a nontrivial normed space $X$ has the
$\mathcal{C}$-MIP. -/
theorem hasCMIP_of_exists_disjoint_closedBall [Nontrivial X] {𝒞 : Set (Set X)}
    (h𝒞 : IsCompatibleClass 𝒞)
    (hc : ∀ ⦃C₁ C₂ : Set X⦄, C₁ ∈ 𝒞 → C₁.Nonempty → IsClosed C₁ → Convex ℝ C₁ →
      C₂ ∈ 𝒞 → C₂.Nonempty → IsClosed C₂ → Convex ℝ C₂ →
      (∃ f : StrongDual ℝ X, sSup (f '' C₁) < sInf (f '' C₂)) →
      ∃ z₁ z₂ : X, ∃ r₁ > 0, ∃ r₂ > 0,
        Disjoint (Metric.closedBall z₁ r₁) (Metric.closedBall z₂ r₂) ∧
        C₁ ⊆ Metric.closedBall z₁ r₁ ∧ C₂ ⊆ Metric.closedBall z₂ r₂) :
    HasCMIP X 𝒞 := by
  rw [hasCMIP_iff_nonempty]
  intro C hC hCne hCcl hCcv
  rw [isBallInter_iff_forall_notMem]
  intro y hy
  obtain ⟨f, u, hfu, huy⟩ := geometric_hahn_banach_closed_point hCcv hCcl hy
  have hsep : sSup (f '' C) < sInf (f '' {y}) := by
    have hsup := csSup_le (hCne.image f) (by rintro _ ⟨c, hcC, rfl⟩; exact (hfu c hcC).le)
    simp only [Set.image_singleton, csInf_singleton]; linarith
  obtain ⟨z₁, z₂, r₁, hr₁, _, _, hdisj, hCsub, hysub⟩ :=
    hc hC hCne hCcl hCcv (h𝒞.singleton_mem y) ⟨y, rfl⟩ isClosed_singleton (convex_singleton y)
      ⟨f, hsep⟩
  exact ⟨z₁, r₁, hr₁, hCsub, Set.disjoint_right.mp hdisj (hysub rfl)⟩


/-- In a nontrivial real normed space $X$, if every $f \in S(X^*)$ is a $\mathcal{C}$-semidenting
point, then for every norm-dense $A \subseteq S(X)$ and every support mapping $\varphi$,
$\mathrm{cone}(\varphi(A))$ is $\tau_{\mathcal{C}}$-dense in $X^*$. -/
theorem dense_coneGen_supportMapping_of_forall_isCSemidentingPoint [Nontrivial X]
    {𝒞 : Set (Set X)} (h𝒞 : IsCompatibleClass 𝒞)
    (he : ∀ f ∈ Metric.sphere (0 : StrongDual ℝ X) 1, IsCSemidentingPoint 𝒞 f)
    ⦃A : Set X⦄ (hAsph : A ⊆ Metric.sphere (0 : X) 1)
    (hAdense : Metric.sphere (0 : X) 1 ⊆ closure A)
    ⦃φ : X → StrongDual ℝ X⦄ (hφ : IsSupportMapping φ) :
    @Dense _ (compatTopology 𝒞) (coneGen (φ '' A)) := by
  refine dense_coneGen_of_forall_isCSemidentingPoint_aux h𝒞 he
    (fun _ ⟨_, ha, hfa⟩ ↦ hfa ▸ (mem_unitDualSet_iff.mp (isSupportMapping_iff.mp hφ (hAsph ha))).1)
    fun S hSw ↦ ?_
  obtain ⟨x, hx_sph, δ, hδ, rfl⟩ := isWeakStarSlice_iff.mp hSw
  obtain ⟨a, haA, hax⟩ := Metric.mem_closure_iff.mp (hAdense hx_sph) δ hδ.1
  have ha_mem : φ a ∈ ⋃ z ∈ Metric.sphere (0 : X) 1 ∩ Metric.ball x δ, unitDualSet z :=
    Set.mem_biUnion ⟨hAsph haA, Metric.mem_ball.mpr (dist_comm x a ▸ hax)⟩
      (isSupportMapping_iff.mp hφ (hAsph haA))
  exact ⟨φ a, biUnion_unitDualSet_sphere_inter_ball_subset_weakStarSlice x δ ha_mem, ⟨a, haA, rfl⟩⟩

/-- If the set $\{x \in S(X) : D(x) \text{ contains a }\mathcal{C}\text{-denting point}\}$ is
norm-dense in $S(X)$ and every norm-dense subset $A \subseteq S(X)$ and support mapping $\varphi$
yields $\tau_{\mathcal{C}}$-dense $\mathrm{cone}(\varphi(A))$, then the cone generated by
$\mathcal{C}$-denting points of $B(X^*)$ is $\tau_{\mathcal{C}}$-dense in $X^*$. -/
theorem dense_coneGen_isCDentingPoint_of_dense_sphere {𝒞 : Set (Set X)}
    (hd : Metric.sphere (0 : X) 1 ⊆
      closure {x ∈ Metric.sphere (0 : X) 1 | ∃ g ∈ unitDualSet x, IsCDentingPoint 𝒞 g})
    (hf : ∀ ⦃A : Set X⦄, A ⊆ Metric.sphere (0 : X) 1 → Metric.sphere (0 : X) 1 ⊆ closure A →
      ∀ ⦃φ : X → StrongDual ℝ X⦄, IsSupportMapping φ →
        @Dense _ (compatTopology 𝒞) (coneGen (φ '' A))) :
    @Dense _ (compatTopology 𝒞) (coneGen {f : StrongDual ℝ X | IsCDentingPoint 𝒞 f}) := by
  let A : Set X := {x ∈ Metric.sphere (0 : X) 1 | ∃ g ∈ unitDualSet x, IsCDentingPoint 𝒞 g}
  classical
  let φ : X → StrongDual ℝ X := fun x ↦ if hx : x ∈ A then hx.2.choose
    else if hxs : x ∈ Metric.sphere (0 : X) 1 then (unitDualSet_nonempty hxs).choose else 0
  have hφ : IsSupportMapping φ := isSupportMapping_iff.mpr fun x hxs ↦ by
    dsimp [φ]; split_ifs with hx
    · exact hx.2.choose_spec.1
    · exact (unitDualSet_nonempty hxs).choose_spec
  let _ : TopologicalSpace (StrongDual ℝ X) := compatTopology 𝒞
  refine (hf (Set.sep_subset _ _) hd hφ).mono (coneGen_mono ?_)
  rintro _ ⟨x, hxA, rfl⟩; dsimp [φ]; rw [dite_eq_left hxA]; exact hxA.2.choose_spec.2

/-- When $\{x \in S(X) : D(x) \text{ contains a }\mathcal{C}\text{-denting point}\}$ is
norm-dense in $S(X)$ on a nontrivial real normed space $X$, all six conditions for the
$\mathcal{C}$-MIP are equivalent. -/
theorem hasCMIP_tfae_of_dense_isCDentingPoint_support [Nontrivial X] {𝒞 : Set (Set X)}
    (h𝒞 : IsCompatibleClass 𝒞)
    (hd : Metric.sphere (0 : X) 1 ⊆
      closure {x ∈ Metric.sphere (0 : X) 1 | ∃ g ∈ unitDualSet x, IsCDentingPoint 𝒞 g}) :
    List.TFAE
      [@Dense _ (compatTopology 𝒞) (coneGen {f : StrongDual ℝ X | IsCDentingPoint 𝒞 f}),
       @Dense _ (compatTopology 𝒞) (coneGen (asympSupportSet 𝒞)),
       ∀ ⦃C₁ C₂ : Set X⦄, C₁ ∈ 𝒞 → C₁.Nonempty → IsClosed C₁ → Convex ℝ C₁ →
         C₂ ∈ 𝒞 → C₂.Nonempty → IsClosed C₂ → Convex ℝ C₂ →
         (∃ f : StrongDual ℝ X, sSup (f '' C₁) < sInf (f '' C₂)) →
         ∃ z₁ z₂ : X, ∃ r₁ > 0, ∃ r₂ > 0,
           Disjoint (Metric.closedBall z₁ r₁) (Metric.closedBall z₂ r₂) ∧
           C₁ ⊆ Metric.closedBall z₁ r₁ ∧ C₂ ⊆ Metric.closedBall z₂ r₂,
       HasCMIP X 𝒞,
       ∀ f ∈ Metric.sphere (0 : StrongDual ℝ X) 1, IsCSemidentingPoint 𝒞 f,
       ∀ ⦃A : Set X⦄, A ⊆ Metric.sphere (0 : X) 1 → Metric.sphere (0 : X) 1 ⊆ closure A →
         ∀ ⦃φ : X → StrongDual ℝ X⦄, IsSupportMapping φ →
           @Dense _ (compatTopology 𝒞) (coneGen (φ '' A))] := by
  tfae_have 1 → 2 := dense_coneGen_asympSupportSet_of_dense_coneGen_isCDentingPoint h𝒞
  tfae_have 2 → 3 := fun h _ _ hC₁ ↦
    exists_disjoint_closedBall_of_dense_coneGen_asympSupportSet h𝒞 h hC₁
  tfae_have 3 → 4 := hasCMIP_of_exists_disjoint_closedBall h𝒞
  tfae_have 4 ↔ 5 := hasCMIP_iff_forall_isCSemidentingPoint h𝒞
  tfae_have 5 → 6 := dense_coneGen_supportMapping_of_forall_isCSemidentingPoint h𝒞
  tfae_have 6 → 1 := dense_coneGen_isCDentingPoint_of_dense_sphere hd
  tfae_finish

/-- If every weak$^*$ slice of $B(X^*)$ contains a $\mathcal{C}$-denting point on a nontrivial
real normed space $X$, then $X$ has the $\mathcal{C}$-MIP if and only if
$\mathrm{cone}(\{\mathcal{C}\text{-denting points of }B(X^*)\})$ is $\tau_{\mathcal{C}}$-dense in
$X^*$. -/
theorem hasCMIP_iff_dense_coneGen_isCDentingPoint_of_forall_weakStarSlice [Nontrivial X]
    {𝒞 : Set (Set X)} (h𝒞 : IsCompatibleClass 𝒞)
    (hS : ∀ S, IsWeakStarSlice S → ∃ g ∈ S, IsCDentingPoint 𝒞 g) :
    HasCMIP X 𝒞 ↔
      @Dense _ (compatTopology 𝒞) (coneGen {f : StrongDual ℝ X | IsCDentingPoint 𝒞 f}) := by
  refine ⟨fun h ↦ dense_coneGen_of_forall_isCSemidentingPoint_aux h𝒞
    ((hasCMIP_iff_forall_isCSemidentingPoint h𝒞).mp h)
    (fun _ hg ↦ (isCDentingPoint_iff.mp hg).1) hS, fun hd ↦ ?_⟩
  exact hasCMIP_of_exists_disjoint_closedBall h𝒞
    (exists_disjoint_closedBall_of_dense_coneGen_asympSupportSet h𝒞
      (dense_coneGen_asympSupportSet_of_dense_coneGen_isCDentingPoint h𝒞 hd))

/-- If the cone generated by strong $\mathcal{C}$-semidenting points of $B(X^*)$ is
$\tau_{\mathcal{C}}$-dense in $X^*$ on a nontrivial real normed space $X$, then $X$ has the
$\mathcal{C}$-MIP. -/
theorem hasCMIP_of_dense_coneGen_isStrongCSemidentingPoint [Nontrivial X] {𝒞 : Set (Set X)}
    (h𝒞 : IsCompatibleClass 𝒞)
    (hd : @Dense _ (compatTopology 𝒞)
      (coneGen {f : StrongDual ℝ X | IsStrongCSemidentingPoint 𝒞 f})) :
    HasCMIP X 𝒞 := by
  have hdH : @Dense _ (compatTopology 𝒞) (coneGen (asympSupportSet 𝒞)) := by
    let _ : TopologicalSpace (StrongDual ℝ X) := compatTopology 𝒞
    refine hd.mono (coneGen_mono fun f hf ↦ ?_)
    exact (mem_asympSupportSet_iff_isStrongCSemidentingPoint h𝒞
      (isStrongCSemidentingPoint_iff.mp hf).1).mpr hf
  exact hasCMIP_of_exists_disjoint_closedBall h𝒞
    (exists_disjoint_closedBall_of_dense_coneGen_asympSupportSet h𝒞 hdH)

/-- When every weak$^*$ slice of $B(X^*)$ contains a strong $\mathcal{C}$-semidenting point on a
nontrivial real normed space $X$, $X$ has the $\mathcal{C}$-MIP if and only if
$\mathrm{cone}(\{\text{strong }\mathcal{C}\text{-semidenting points of }B(X^*)\})$ is
$\tau_{\mathcal{C}}$-dense in $X^*$. -/
theorem hasCMIP_iff_dense_coneGen_isStrongCSemidentingPoint [Nontrivial X] {𝒞 : Set (Set X)}
    (h𝒞 : IsCompatibleClass 𝒞)
    (hS : ∀ S, IsWeakStarSlice S → ∃ g ∈ S, IsStrongCSemidentingPoint 𝒞 g) :
    HasCMIP X 𝒞 ↔
      @Dense _ (compatTopology 𝒞)
        (coneGen {f : StrongDual ℝ X | IsStrongCSemidentingPoint 𝒞 f}) := by
  refine ⟨fun h ↦ dense_coneGen_of_forall_isCSemidentingPoint_aux h𝒞
    ((hasCMIP_iff_forall_isCSemidentingPoint h𝒞).mp h)
    (fun _ hg ↦ (isStrongCSemidentingPoint_iff.mp hg).1) hS,
    hasCMIP_of_dense_coneGen_isStrongCSemidentingPoint h𝒞⟩

end CMIPCharacterisations

/-! ### Consequences for $\mathcal{K}$, $\mathcal{F}$, and $\mathcal{C}$-Smooth Norms -/

section CanonicalClassesAndSmoothness

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- In a nontrivial real Banach space $X$, the following are equivalent:
1. $X$ has the strong $\mathcal{K}$-MIP (`compactSubsets X`);
2. $X$ has the strong $\mathcal{F}$-MIP (`finiteDimSubsets X`);
3. the extreme points of the dual closed unit ball $B(X^*)$ are weak$^*$-dense in $S(X^*)$. -/
theorem hasStrongCMIP_compactSubsets_tfae [CompleteSpace X] [Nontrivial X] :
    List.TFAE
      [HasStrongCMIP X (compactSubsets X),
       HasStrongCMIP X (finiteDimSubsets X),
       Metric.sphere (0 : StrongDual ℝ X) 1 ⊆
         StrongDual.toWeakDual ⁻¹'
           closure (StrongDual.toWeakDual ''
             (Metric.closedBall (0 : StrongDual ℝ X) 1).extremePoints ℝ)] := by
  let E : Set (StrongDual ℝ X) := (Metric.closedBall (0 : StrongDual ℝ X) 1).extremePoints ℝ
  have hE_bdd : Bornology.IsBounded E := Metric.isBounded_closedBall.subset extremePoints_subset
  tfae_have 1 → 2 := fun h ↦ h.mono_anti finiteDimSubsets_subset_compactSubsets
  tfae_have 2 → 3 := fun hF f hf ↦ by
    have hsemi := ((hasStrongCMIP_iff_forall_isStrongCSemidentingPoint
      isCompatibleClass_finiteDimSubsets).mp hF) f hf
    refine mem_closure_compatTopology_finiteDimSubsets_iff.mp
      ((mem_closure_compatTopology_iff isCompatibleClass_finiteDimSubsets).mpr fun C hC ε hε ↦ ?_)
    obtain ⟨S, hSw, hSB⟩ := (isStrongCSemidentingPoint_iff.mp hsemi).2 C hC ε hε
    obtain ⟨e, heE, heS⟩ := exists_mem_extremePoints_of_isWeakStarSlice hSw
    exact ⟨e, heE, hSB heS⟩
  tfae_have 3 → 1 := fun hE_dense ↦
    (hasStrongCMIP_iff_forall_isStrongCSemidentingPoint isCompatibleClass_compactSubsets).mpr
      (forall_isStrongCSemidentingPoint_of_dense_isCDentingPoint isCompatibleClass_compactSubsets
        fun f hf ↦ (@closure_mono _ (compatTopology (compactSubsets X)) _ _
          (fun _ he ↦ isCDentingPoint_compactSubsets_of_mem_extremePoints he))
          ((mem_closure_compatTopology_compactSubsets_iff_weakStar_of_isBounded hE_bdd).mpr
            (hE_dense hf)))
  tfae_finish

/-- In a nontrivial real Banach space $X$, the strong $\mathcal{K}$-MIP and the strong
$\mathcal{F}$-MIP are equivalent. -/
theorem hasStrongCMIP_compactSubsets_iff_finiteDimSubsets [CompleteSpace X] [Nontrivial X] :
    HasStrongCMIP X (compactSubsets X) ↔ HasStrongCMIP X (finiteDimSubsets X) :=
  hasStrongCMIP_compactSubsets_tfae.out 1 2

/-- In a nontrivial real Banach space $X$, $X$ has the strong $\mathcal{K}$-MIP if and only if
the extreme points of $B(X^*)$ are weak$^*$-dense in $S(X^*)$. -/
theorem hasStrongCMIP_compactSubsets_iff_weakStar_dense_extremePoints
    [CompleteSpace X] [Nontrivial X] :
    HasStrongCMIP X (compactSubsets X) ↔
      Metric.sphere (0 : StrongDual ℝ X) 1 ⊆
        StrongDual.toWeakDual ⁻¹'
          closure (StrongDual.toWeakDual ''
            (Metric.closedBall (0 : StrongDual ℝ X) 1).extremePoints ℝ) :=
  hasStrongCMIP_compactSubsets_tfae.out 1 3

/-- If the norm on $X$ is $\mathcal{C}$-smooth for a compatible class $\mathcal{C}$, then
$M_{\varepsilon, C}(X) = S(X)$ for every $\varepsilon > 0$ and $C \in \mathcal{C}$. -/
theorem IsCSmoothNorm.smoothSphere_eq_sphere {𝒞 : Set (Set X)} (h𝒞 : IsCompatibleClass 𝒞)
    (hs : IsCSmoothNorm X 𝒞) {ε : ℝ} (hε : 0 < ε) {C : Set X} (hC : C ∈ 𝒞) :
    smoothSphere ε C = Metric.sphere (0 : X) 1 := by
  refine Subset.antisymm (smoothSphere_subset_sphere ε C) fun x hx_sph ↦ ?_
  have hnx : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx_sph
  obtain ⟨f, hf⟩ := (isCSmoothNorm_iff.mp hs) x hx_sph
  obtain ⟨δ, hδ, hfδ⟩ := hf C hC (ε / 3) (by positivity)
  refine mem_smoothSphere_iff.mpr ⟨δ, hδ, mem_smoothSphereDelta_iff.mpr ⟨hx_sph,
    lt_of_le_of_lt ((sliceModulus1_le_iff hx_sph (h𝒞.isBounded hC)).mpr
      ⟨by positivity, fun l hl y hy ↦ ?_⟩) (by linarith : 2 * ε / 3 < ε)⟩⟩
  have hl_pos : 0 < l := hl.1
  have hl_abs : 0 < |l| ∧ |l| < δ :=
    ⟨abs_pos.mpr hl_pos.ne', by simpa [abs_of_pos hl_pos] using hl.2⟩
  have h1 := hfδ l hl_abs.1 hl_abs.2 y hy
  have h2 := hfδ (-l) (by simpa [abs_neg] using hl_abs.1) (by simpa [abs_neg] using hl_abs.2) y hy
  rw [hnx] at h1; rw [hnx, neg_smul, ← sub_eq_add_neg] at h2
  have heq : (‖x + l • y‖ + ‖x - l • y‖ - 2) / l =
      ((‖x + l • y‖ - 1) / l - f y) + (f y - (‖x - l • y‖ - 1) / (-l)) := by
    field_simp [hl_pos.ne']; ring
  linarith [(abs_lt.mp h1).2, (abs_lt.mp h2).1]

/-- Every nontrivial real Banach space $X$ with a $\mathcal{C}$-smooth norm for a compatible
class $\mathcal{C}$ has the strong $\mathcal{C}$-MIP. -/
theorem IsCSmoothNorm.hasStrongCMIP [CompleteSpace X] [Nontrivial X] {𝒞 : Set (Set X)}
    (h𝒞 : IsCompatibleClass 𝒞) (hs : IsCSmoothNorm X 𝒞) :
    HasStrongCMIP X 𝒞 := by
  refine ((hasStrongCMIP_tfae h𝒞).out 1 3).mpr fun ε hε C hC ↦ ?_
  rw [hs.smoothSphere_eq_sphere h𝒞 hε hC]
  intro f hf_sph
  have hfn : ‖f‖ = 1 := mem_sphere_zero_iff_norm.mp hf_sph
  have hcl_norm : f ∈ closure (⋃ x ∈ Metric.sphere (0 : X) 1, unitDualSet x) := by
    rw [Metric.mem_closure_iff]; intro η hη
    let η' : ℝ := min η (1 / 2)
    have hη' : 0 < η' := lt_min hη (by norm_num)
    obtain ⟨g, ⟨x₀, hx₀_le, hgx₀⟩, hg_dist⟩ := Metric.mem_closure_iff.mp
      ((TauCeti.dense_setOf_exists_norm_apply_eq_norm (𝕜 := ℝ) (E := X)).closure_eq ▸
        Set.mem_univ f) (η' / 2) (half_pos hη')
    have hfd : ‖f - g‖ < η' / 2 := by simpa [dist_eq_norm, norm_sub_rev] using hg_dist
    have hng_pos : 0 < ‖g‖ := by
      have htri : ‖f‖ ≤ ‖f - g‖ + ‖g‖ := by simpa using norm_add_le (f - g) g
      linarith [min_le_right η (1 / 2)]
    have hnx₀ : ‖x₀‖ = 1 := le_antisymm hx₀_le <|
      le_of_mul_le_mul_left (by simpa using hgx₀ ▸ g.le_opNorm x₀) hng_pos
    let x : X := if 0 ≤ g x₀ then x₀ else -x₀
    have hx_sph : x ∈ Metric.sphere (0 : X) 1 := by dsimp [x]; split_ifs <;> simp [hnx₀]
    have hgx_eq : g x = ‖g‖ := by
      rw [Real.norm_eq_abs] at hgx₀; dsimp [x]; split_ifs with hsign
      · rwa [abs_of_nonneg hsign] at hgx₀
      · rw [map_neg, ← abs_of_neg (lt_of_not_ge hsign)]; exact hgx₀
    let g₁ : StrongDual ℝ X := ‖g‖⁻¹ • g
    have hg₁_dual : g₁ ∈ unitDualSet x := mem_unitDualSet_iff.mpr
      ⟨mem_sphere_zero_iff_norm.mpr (by rw [norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hng_pos), inv_mul_cancel₀ hng_pos.ne']),
       by dsimp [g₁]; rw [smul_apply, smul_eq_mul, hgx_eq, inv_mul_cancel₀ hng_pos.ne']⟩
    have hgg₁ : ‖g - g₁‖ = |‖g‖ - 1| := by
      rw [show g - g₁ = (1 - ‖g‖⁻¹) • g by dsimp [g₁]; rw [sub_smul, one_smul], norm_smul,
        Real.norm_eq_abs]
      exact ((congrArg _ (abs_of_pos hng_pos).symm).trans (abs_mul _ _).symm).trans
        (by rw [sub_mul, one_mul, inv_mul_cancel₀ hng_pos.ne', abs_sub_comm])
    have hdiff_g : |‖g‖ - 1| < η' / 2 := by
      have htri := abs_norm_sub_norm_le f g; rw [hfn, abs_sub_comm] at htri; exact htri.trans_lt hfd
    refine ⟨g₁, Set.mem_biUnion hx_sph hg₁_dual, ?_⟩
    rw [dist_eq_norm]
    calc
      ‖f - g₁‖ ≤ ‖f - g‖ + ‖g - g₁‖ := norm_sub_le_norm_sub_add_norm_sub f g g₁
      _ = ‖f - g‖ + |‖g‖ - 1| := by rw [hgg₁]
      _ < η' / 2 + η' / 2 := add_lt_add hfd hdiff_g
      _ ≤ η := (add_halves η').trans_le (min_le_left _ _)
  exact closure_subset_closure_compatTopology hcl_norm

end CanonicalClassesAndSmoothness

/-! ### Degenerate Banach Space Disproofs on `Unit` -/

section UnitCounterexamples

private lemma unit_sphere_eq_empty : Metric.sphere (0 : Unit) 1 = ∅ := by
  ext x; simp [Subsingleton.elim x 0]

private lemma unit_dual_sphere_eq_empty : Metric.sphere (0 : StrongDual ℝ Unit) 1 = ∅ := by
  ext f; simp [Subsingleton.elim f 0]

private lemma unit_not_isBallInter_empty : ¬ IsBallInter (∅ : Set Unit) := fun h ↦ by
  have hmem : (() : Unit) ∈ (∅ : Set Unit) := by
    rw [← h, Set.mem_sInter]; rintro B ⟨⟨x, r, hr, rfl⟩, _⟩
    rw [Metric.mem_closedBall, dist_eq_zero.mpr (Subsingleton.elim () x)]; exact hr.le
  exact hmem

/-- On `Unit`, every $f \in S(X^*)$ is vacuously a $\mathcal{C}$-semidenting point, yet
`HasCMIP Unit (boundedSubsets Unit)` fails because $\emptyset$ is not a ball intersection. -/
theorem not_hasCMIP_unit_of_forall_isCSemidentingPoint :
    (∀ f ∈ Metric.sphere (0 : StrongDual ℝ Unit) 1,
      IsCSemidentingPoint (boundedSubsets Unit) f) ∧ ¬ HasCMIP Unit (boundedSubsets Unit) :=
  ⟨fun _ hf ↦ False.elim (by simp [unit_dual_sphere_eq_empty] at hf), fun h ↦
    unit_not_isBallInter_empty
      (hasCMIP_iff.mp h isCompatibleClass_boundedSubsets.empty_mem isClosed_empty convex_empty)⟩

/-- On `Unit`, $A = \emptyset \subseteq S(X)$ is dense in $S(X) = \emptyset$, yet
$\mathrm{cone}(\varphi(A)) = \emptyset$ is not dense in $X^*$. -/
theorem not_dense_coneGen_supportMapping_unit :
    (∀ f ∈ Metric.sphere (0 : StrongDual ℝ Unit) 1,
      IsCSemidentingPoint (boundedSubsets Unit) f) ∧
      ∃ A : Set Unit, A ⊆ Metric.sphere (0 : Unit) 1 ∧ Metric.sphere (0 : Unit) 1 ⊆ closure A ∧
        ∃ φ : Unit → StrongDual ℝ Unit, IsSupportMapping φ ∧
          ¬ @Dense _ (compatTopology (boundedSubsets Unit)) (coneGen (φ '' A)) := by
  refine ⟨not_hasCMIP_unit_of_forall_isCSemidentingPoint.1, ∅, Set.empty_subset _,
    by rw [unit_sphere_eq_empty]; exact Set.empty_subset _, fun _ ↦ 0,
    isSupportMapping_iff.mpr fun _ hx ↦ by simp at hx, fun hd ↦ ?_⟩
  have h0 : (0 : StrongDual ℝ Unit) ∈ @closure _ (compatTopology (boundedSubsets Unit)) ∅ := by
    simpa using hd (0 : StrongDual ℝ Unit)
  simp at h0

/-- On `Unit`, every $f \in S(X^*)$ is vacuously a strong $\mathcal{C}$-semidenting point, yet
`HasStrongCMIP Unit (boundedSubsets Unit)` fails. -/
theorem not_hasStrongCMIP_unit_of_forall_isStrongCSemidentingPoint :
    (∀ f ∈ Metric.sphere (0 : StrongDual ℝ Unit) 1,
      IsStrongCSemidentingPoint (boundedSubsets Unit) f) ∧
      ¬ HasStrongCMIP Unit (boundedSubsets Unit) :=
  ⟨fun _ hf ↦ False.elim (by simp [unit_dual_sphere_eq_empty] at hf),
    fun h ↦ not_hasCMIP_unit_of_forall_isCSemidentingPoint.2 h.hasCMIP⟩

/-- On `Unit`, $\mathrm{ext}(B(X^*))$ is vacuously weak$^*$-dense in $S(X^*) = \emptyset$, yet
`HasStrongCMIP Unit (compactSubsets Unit)` fails. -/
theorem not_hasStrongCMIP_compactSubsets_unit :
    (Metric.sphere (0 : StrongDual ℝ Unit) 1 ⊆
      StrongDual.toWeakDual ⁻¹' closure (StrongDual.toWeakDual ''
        (Metric.closedBall (0 : StrongDual ℝ Unit) 1).extremePoints ℝ)) ∧
      ¬ HasStrongCMIP Unit (compactSubsets Unit) :=
  ⟨by rw [unit_dual_sphere_eq_empty]; exact Set.empty_subset _, fun h ↦
    unit_not_isBallInter_empty (hasCMIP_iff.mp h.hasCMIP
      (isCompatibleClass_compactSubsets (X := Unit)).empty_mem isClosed_empty convex_empty)⟩

/-- On `Unit`, the norm is vacuously $\mathcal{B}$-smooth, yet
`HasStrongCMIP Unit (boundedSubsets Unit)` fails. -/
theorem isCSmoothNorm_and_not_hasStrongCMIP_unit :
    IsCSmoothNorm Unit (boundedSubsets Unit) ∧ ¬ HasStrongCMIP Unit (boundedSubsets Unit) :=
  ⟨isCSmoothNorm_iff.mpr fun _ hx ↦ by simp at hx,
    not_hasStrongCMIP_unit_of_forall_isStrongCSemidentingPoint.2⟩

end UnitCounterexamples

end Papers.arxiv_2301_01974
