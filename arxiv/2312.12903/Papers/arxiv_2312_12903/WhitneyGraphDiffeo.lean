module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifei Duan, Yongqiang Cai, "A Minimal
   Control Family of Dynamical Systems for Universal Approximation", arXiv:2312.12903 (v1),
   https://arxiv.org/abs/2312.12903. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_12903.Defs

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Calculus.Sard.LowDimension
import TauCeti.Geometry.Manifold.Diffeomorph.NormedSpace
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
import TauCeti.Geometry.Manifold.SmoothIsotopy.Extension
import TauCeti.Geometry.Manifold.SmoothIsotopy.Trans

/-!
# Whitney Graph Diffeomorphism Approximation

Formalization of the ambient Whitney graph diffeomorphism approximation pillar from Section 4.5 of
Yifei Duan and Yongqiang Cai, *A Minimal Control Family of Dynamical Systems for Universal
Approximation* (`arXiv:2312.12903v1`, `root.tex:947-950`, citing
`\cite[P.26]{Hirsch1976Differential}`): for $d \ge \max(2 n_x + 1, n_y)$, any continuous map
$f \in C(\mathcal{K}, \mathbb{R}^{n_y})$ on a compact set $\mathcal{K} \subset \mathbb{R}^{n_x}$
can be uniformly approximated on $\mathcal{K}$ by $\beta \circ \Phi \circ \alpha$ for linear
maps $\alpha : \mathbb{R}^{n_x} \to \mathbb{R}^d$, $\beta : \mathbb{R}^d \to \mathbb{R}^{n_y}$,
and an orientation-preserving diffeomorphism $\Phi \in \mathrm{Diff}_0(\mathbb{R}^d)$.

## Main declarations

* `exists_linear_diffZero_approx_continuousOn`: uniform approximation of continuous maps on compact
  sets by $\beta \circ \Phi \circ \alpha$ with $\Phi \in \mathrm{Diff}_0(\mathbb{R}^d)$ for
  $d \ge \max(2 n_x + 1, n_y)$.

## Source correspondence

* `root.tex` (`arXiv:2312.12903v1`, Section 4.5, `root.tex:947-950`):
  `exists_linear_diffZero_approx_continuousOn`.

## Formalization Notes

None in this module.
-/

public section

open Set Filter Topology Metric MeasureTheory TauCeti
open scoped Manifold ContDiff NNReal ENNReal

namespace Papers.arxiv_2312_12903

private lemma det_fderiv_diffeomorph_ne_zero {d : ℕ}
    (Φ : Vec d ≃ₘ^∞⟮𝓘(ℝ, Vec d), 𝓘(ℝ, Vec d)⟯ Vec d) (x : Vec d) :
    (fderiv ℝ Φ x).det ≠ 0 := by
  intro hdet
  have hinv := Φ.fderiv_apply_fderiv_symm_apply (by simp) (Φ x)
  have hprod : (fderiv ℝ Φ x).toLinearMap ∘ₗ (fderiv ℝ Φ.symm (Φ x)).toLinearMap =
      LinearMap.id := LinearMap.ext fun v ↦ by
    simpa [Φ.symm_apply_apply x] using hinv v
  have hdet1 : LinearMap.det ((fderiv ℝ Φ x).toLinearMap ∘ₗ
      (fderiv ℝ Φ.symm (Φ x)).toLinearMap) = 1 := by rw [hprod, LinearMap.det_id]
  rw [LinearMap.det_comp] at hdet1
  change (fderiv ℝ Φ x).det * (fderiv ℝ Φ.symm (Φ x)).det = 1 at hdet1
  rw [hdet, zero_mul] at hdet1
  exact zero_ne_one hdet1

private lemma diffeotopy_final_mem_diffZero {d : ℕ}
    (Φ : TauCeti.Diffeotopy 𝓘(ℝ, Vec d) ∞ (Vec d)) :
    Φ.final ∈ DiffZero d ∞ := by
  rw [mem_diffZero_iff]
  intro y
  let o := TauCeti.Manifold.Orientation.model (I := 𝓘(ℝ, Vec d))
    (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.orientation (by simp)
  have hop := Φ.isOrientationPreserving_final (by simp) o
  by_contra hle
  push Not at hle
  have hlt := lt_of_le_of_ne hle (det_fderiv_diffeomorph_ne_zero Φ.final y)
  exact o.not_isOrientationPreservingAt_and_isOrientationReversingAt o Φ.final y
    ⟨hop y, o.isOrientationReversingAt_of_det_fderiv_neg hlt⟩

/-! ### Section 4: Whitney Graph Diffeomorphism Approximation -/

private lemma exists_contDiff_approx_compact {n_x n_y : ℕ} {K : Set (Vec n_x)} (hK : IsCompact K)
    {f : Vec n_x → Vec n_y} (hf : ContinuousOn f K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ fApprox : Vec n_x → Vec n_y,
      ContDiff ℝ ∞ fApprox ∧ ∀ x ∈ K, supVecNorm (f x - fApprox x) ≤ δ := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let A : Subalgebra ℝ C(K, ℝ) :=
    { carrier := { g : C(K, ℝ) | ∃ h : Vec n_x → ℝ, ContDiff ℝ ∞ h ∧ ∀ x : K, g x = h x }
      mul_mem' := by
        rintro _ _ ⟨h₁, hh₁, heq₁⟩ ⟨h₂, hh₂, heq₂⟩
        exact ⟨h₁ * h₂, hh₁.mul hh₂, fun x ↦ by simp [heq₁ x, heq₂ x]⟩
      one_mem' := ⟨fun _ ↦ 1, contDiff_const, fun _ ↦ rfl⟩
      add_mem' := by
        rintro _ _ ⟨h₁, hh₁, heq₁⟩ ⟨h₂, hh₂, heq₂⟩
        exact ⟨h₁ + h₂, hh₁.add hh₂, fun x ↦ by simp [heq₁ x, heq₂ x]⟩
      zero_mem' := ⟨fun _ ↦ 0, contDiff_const, fun _ ↦ rfl⟩
      algebraMap_mem' := fun r ↦ ⟨fun _ ↦ r, contDiff_const, fun _ ↦ rfl⟩ }
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    have hex : ∃ i : Fin n_x, (x : Vec n_x) i ≠ (y : Vec n_x) i := by
      by_contra hall; push Not at hall; exact Subtype.coe_ne_coe.mpr hxy (PiLp.ext hall)
    obtain ⟨i, hi⟩ := hex
    let proj_i : Vec n_x →L[ℝ] ℝ := EuclideanSpace.proj i
    let g_i : C(K, ℝ) :=
      (⟨⇑proj_i, proj_i.continuous⟩ : C(Vec n_x, ℝ)).comp ⟨Subtype.val, continuous_subtype_val⟩
    have hg_i : g_i ∈ A := ⟨proj_i, proj_i.contDiff, fun _ ↦ rfl⟩
    exact ⟨⇑g_i, ⟨g_i, hg_i, rfl⟩, hi⟩
  have hcoord : ∀ j : Fin n_y, ∃ h_j : Vec n_x → ℝ,
      ContDiff ℝ ∞ h_j ∧ ∀ x ∈ K, |f x j - h_j x| ≤ δ := by
    intro j
    have hcont_j : Continuous (fun x : K ↦ f x j) :=
      (EuclideanSpace.proj j).continuous.comp (continuousOn_iff_continuous_domRestrict.mp hf)
    obtain ⟨⟨g, h_j, hh_smooth, hh_eq⟩, hg_close⟩ :=
      ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints A hsep _ hcont_j δ hδ
    refine ⟨h_j, hh_smooth, fun x hx ↦ ?_⟩
    have h1 := hg_close ⟨x, hx⟩
    rw [Real.norm_eq_abs, hh_eq ⟨x, hx⟩, abs_sub_comm] at h1
    exact h1.le
  choose h hh_smooth hh_close using hcoord
  let toLpCLM : (Fin n_y → ℝ) →L[ℝ] Vec n_y :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n_y ↦ ℝ)).symm.toContinuousLinearMap
  exact ⟨fun x ↦ toLpCLM (fun j ↦ h j x),
    toLpCLM.contDiff.comp (contDiff_pi.mpr hh_smooth),
    fun x hx ↦ (supVecNorm_le_iff _ hδ.le).mpr fun j ↦ hh_close j x hx⟩

private lemma isProperMap_of_coercive {n_x d : ℕ} {f : Vec n_x → Vec d} (hf : Continuous f)
    {c C : ℝ} (hc : 0 < c) (hcoerc : ∀ x, c * ‖x‖ ≤ ‖f x‖ + C) :
    IsProperMap f := by
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨hf, fun K hK ↦ ?_⟩
  rw [Metric.isCompact_iff_isClosed_bounded]
  refine ⟨hK.isClosed.preimage hf, ?_⟩
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : Vec d)
  rw [isBounded_iff_forall_norm_le]
  refine ⟨(max R 0 + C) / c, fun x hx ↦ ?_⟩
  have hfx := hR hx
  rw [Metric.mem_closedBall, dist_zero_right] at hfx
  rw [le_div_iff₀ hc]
  nlinarith [hcoerc x, le_max_left R 0, le_max_right R 0]

private lemma exists_pos_bound_of_injective_clm {n_x d : ℕ} (L : Vec n_x →L[ℝ] Vec d)
    (hLinj : Function.Injective L) :
    ∃ c > 0, ∀ x : Vec n_x, c * ‖x‖ ≤ ‖L x‖ := by
  rcases Nat.eq_zero_or_pos n_x with rfl | hnx
  · refine ⟨1, zero_lt_one, fun x ↦ ?_⟩
    have hx0 : x = 0 := Subsingleton.elim x 0
    simp [hx0]
  · let e₀ : Vec n_x := EuclideanSpace.single ⟨0, hnx⟩ 1
    have hne : (Metric.sphere (0 : Vec n_x) 1).Nonempty := ⟨e₀, by
      rw [Metric.mem_sphere, dist_zero_right]
      simp [e₀]⟩
    obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_sphere (0 : Vec n_x) 1).exists_isMinOn hne
      (continuous_norm.comp L.continuous).continuousOn
    rw [Metric.mem_sphere, dist_zero_right] at hx₀
    have hc_pos : 0 < ‖L x₀‖ := norm_pos_iff.mpr fun h0 ↦ by
      have : x₀ = 0 := hLinj (h0.trans (map_zero L).symm)
      simp [this] at hx₀
    refine ⟨‖L x₀‖, hc_pos, fun x ↦ ?_⟩
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · have hunit : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Vec n_x) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
      have hle := hmin hunit
      dsimp only [Function.comp_def, Set.mem_ofPred_eq] at hle
      rw [map_smul, norm_smul, Real.norm_of_nonneg (by positivity),
        le_inv_mul_iff₀ (norm_pos_iff.mpr hx)] at hle
      linarith

private lemma isSmoothEmbedding_of_injective_clm {n_x d : ℕ} (L : Vec n_x →L[ℝ] Vec d)
    (hLinj : Function.Injective L) :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, Vec n_x) 𝓘(ℝ, Vec d) ∞ L := by
  have himm : Manifold.IsImmersion 𝓘(ℝ, Vec n_x) 𝓘(ℝ, Vec d) ∞ L := by
    rw [TauCeti.isImmersion_iff_forall_isImmersionAt]
    intro x
    rw [L.contDiff.contDiffOn.isImmersionAt_iff_injective_fderiv isOpen_univ (mem_univ x) (by simp)]
    simpa [L.fderiv] using hLinj
  obtain ⟨c, hc, hbound⟩ := exists_pos_bound_of_injective_clm L hLinj
  exact himm.isSmoothEmbedding_of_isProperMap hLinj
    (isProperMap_of_coercive L.continuous hc (C := 0) fun x ↦ by linarith [hbound x])

private noncomputable def partialLinMap {n_x d : ℕ} (k : ℕ) (hk : k ≤ n_x)
    (w : Fin k → Vec d) : Vec n_x →L[ℝ] Vec d :=
  ∑ i : Fin k, (EuclideanSpace.proj ⟨i.1, lt_of_lt_of_le i.2 hk⟩).smulRight (w i)

private lemma partialLinMap_apply {n_x d : ℕ} (k : ℕ) (hk : k ≤ n_x)
    (w : Fin k → Vec d) (x : Vec n_x) :
    partialLinMap k hk w x = ∑ i : Fin k, x ⟨i.1, lt_of_lt_of_le i.2 hk⟩ • w i := by
  simp [partialLinMap]

private lemma exists_linear_perturbation_isSmoothEmbedding {n_x d : ℕ}
    (hd : 2 * n_x + 1 ≤ d) {γ₀ : Vec n_x → Vec d} (hγ₀ : ContDiff ℝ ∞ γ₀)
    {R_supp η : ℝ} (hR_supp : 0 < R_supp) (hη : 0 < η)
    (hsupp : ∀ x ∉ Metric.closedBall (0 : Vec n_x) R_supp, γ₀ x = 0) :
    ∃ w : Fin n_x → Vec d,
      (∀ i, ‖w i‖ ≤ η) ∧
      Manifold.IsSmoothEmbedding 𝓘(ℝ, Vec n_x) 𝓘(ℝ, Vec d) ∞
        (fun x ↦ γ₀ x + partialLinMap n_x le_rfl w x) := by
  let subK (k : ℕ) : Set (Vec n_x) := { v | ∀ j : Fin n_x, k ≤ j.1 → v j = 0 }
  have hind : ∀ k (hk : k ≤ n_x), ∃ w : Fin k → Vec d,
      (∀ i, ‖w i‖ ≤ η) ∧
      (∀ x y : Vec n_x, x - y ∈ subK k →
        γ₀ x + partialLinMap k hk w x = γ₀ y + partialLinMap k hk w y → x = y) ∧
      (∀ x : Vec n_x, ∀ v ∈ subK k,
        fderiv ℝ (fun z ↦ γ₀ z + partialLinMap k hk w z) x v = 0 → v = 0) ∧
      (∀ v ∈ subK k, partialLinMap k hk w v = 0 → v = 0) := by
    intro k
    induction k with
    | zero => exact fun _ ↦ ⟨Fin.elim0, fun i ↦ i.elim0,
        fun x y hsub _ ↦ PiLp.ext fun j ↦ sub_eq_zero.mp (hsub j (Nat.zero_le _)),
        fun _ v hv _ ↦ PiLp.ext fun j ↦ hv j (Nat.zero_le _),
        fun v hv _ ↦ PiLp.ext fun j ↦ hv j (Nat.zero_le _)⟩
    | succ k ih =>
      intro hk1
      have hk : k ≤ n_x := le_of_lt hk1
      obtain ⟨w, hw_bound, hw_inj, hw_imm, hw_lin⟩ := ih hk
      let idx : Fin n_x := ⟨k, hk1⟩
      let γk : Vec n_x → Vec d := fun z ↦ γ₀ z + partialLinMap k hk w z
      have hγk_smooth : ContDiff ℝ ∞ γk := hγ₀.add (partialLinMap k hk w).contDiff
      have hγk_diff : Differentiable ℝ γk := hγk_smooth.differentiable (by simp)
      have hγk_fdiff : Differentiable ℝ (fderiv ℝ γk) :=
        (hγk_smooth.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp)
      have hdim2 : Module.finrank ℝ (Vec n_x × Vec n_x) < Module.finrank ℝ (Vec d) := by
        simp only [Module.finrank_prod, finrank_euclideanSpace_fin]; omega
      have hdim1 : Module.finrank ℝ (Vec n_x) < Module.finrank ℝ (Vec d) := by
        simp only [finrank_euclideanSpace_fin]; omega
      let projIdx : Vec n_x →L[ℝ] ℝ := EuclideanSpace.proj idx
      let f_inj : Vec n_x × Vec n_x → Vec d :=
        fun p ↦ -((projIdx p.1 - projIdx p.2)⁻¹ • (γk p.1 - γk p.2))
      let U_inj : Set (Vec n_x × Vec n_x) := { p | p.1 idx ≠ p.2 idx }
      have hf_inj_diff : DifferentiableOn ℝ f_inj U_inj := fun p hp ↦
        ((((projIdx.differentiableAt.comp p differentiableAt_fst).sub
          (projIdx.differentiableAt.comp p differentiableAt_snd)).inv (sub_ne_zero.mpr hp)).smul
          ((hγk_diff.differentiableAt.comp p differentiableAt_fst).sub
            (hγk_diff.differentiableAt.comp p differentiableAt_snd))).neg.differentiableWithinAt
      let f_imm : Vec n_x × Vec n_x → Vec d :=
        fun p ↦ -((projIdx p.2)⁻¹ • fderiv ℝ γk p.1 p.2)
      let U_imm : Set (Vec n_x × Vec n_x) := { p | p.2 idx ≠ 0 }
      have hf_imm_diff : DifferentiableOn ℝ f_imm U_imm := fun p hp ↦
        (((projIdx.differentiableAt.comp p differentiableAt_snd).inv hp).smul
          ((hγk_fdiff.differentiableAt.comp p differentiableAt_fst).clm_apply
            differentiableAt_snd)).neg.differentiableWithinAt
      let f_lin : Vec n_x → Vec d := fun v ↦ -((projIdx v)⁻¹ • partialLinMap k hk w v)
      let U_lin : Set (Vec n_x) := { v | v idx ≠ 0 }
      have hf_lin_diff : DifferentiableOn ℝ f_lin U_lin := fun v hv ↦
        ((projIdx.differentiableAt.inv hv).smul
          (partialLinMap k hk w).differentiableAt).neg.differentiableWithinAt
      let bad : Set (Vec d) := (f_inj '' U_inj) ∪ (f_imm '' U_imm) ∪ (f_lin '' U_lin)
      have hbad_null : volume bad = 0 := measure_union_null
        (measure_union_null
          (hf_inj_diff.addHaar_image_eq_zero_of_finrank_lt_finrank volume hdim2)
          (hf_imm_diff.addHaar_image_eq_zero_of_finrank_lt_finrank volume hdim2))
        (hf_lin_diff.addHaar_image_eq_zero_of_finrank_lt_finrank volume hdim1)
      have hne_ball : (Metric.closedBall (0 : Vec d) η \ bad).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
        exact not_lt_of_ge ((measure_mono hemp).trans_eq hbad_null)
          (Metric.measure_closedBall_pos volume (0 : Vec d) hη)
      obtain ⟨u, hu_ball, hu_not⟩ := hne_ball
      simp only [bad, mem_union, mem_image, not_or, not_exists, not_and] at hu_not
      let w' : Fin (k + 1) → Vec d := Fin.snoc w u
      have hL_step : ∀ v : Vec n_x, partialLinMap (k + 1) hk1 w' v =
          partialLinMap k hk w v + v idx • u := fun v ↦ by
        simp only [partialLinMap_apply, w', Fin.sum_univ_castSucc, Fin.snoc_castSucc,
          Fin.snoc_last, Fin.val_castSucc, Fin.val_last, idx]
      refine ⟨w', ?_, ?_, ?_, ?_⟩
      · intro i
        induction i using Fin.lastCases with
        | last => simpa [w', Fin.snoc_last, Metric.mem_closedBall, dist_zero_right] using hu_ball
        | cast i' => simpa [w', Fin.snoc_castSucc] using hw_bound i'
      · intro x y hsub heq
        simp only [hL_step, ← add_assoc] at heq
        by_cases hidx : x idx = y idx
        · have hsub_k : x - y ∈ subK k := fun j hj ↦
            (Nat.eq_or_lt_of_le hj).elim
              (fun h ↦ by have hj_eq : j = idx := Fin.ext h.symm; rw [hj_eq]; simp [hidx])
              (hsub j)
          rw [hidx] at heq; exact hw_inj x y hsub_k (add_right_cancel heq)
        · exfalso; apply hu_not.1.1 (x, y) hidx
          have h2 : γk x - γk y = -((x idx - y idx) • u) := eq_neg_of_add_eq_zero_left (by
            rw [sub_smul]
            calc (γk x - γk y) + (x idx • u - y idx • u)
                = (γk x + x idx • u) - (γk y + y idx • u) := by abel
              _ = 0 := sub_eq_zero.mpr heq)
          calc f_inj (x, y) = -((x idx - y idx)⁻¹ • (-((x idx - y idx) • u))) := by
                simp only [f_inj, projIdx, PiLp.proj_apply]
                rw [h2]
            _ = u := by
                rw [smul_neg, neg_neg, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hidx), one_smul]
      · intro x v hv hfd0
        have heq_fn : (fun z ↦ γ₀ z + partialLinMap (k + 1) hk1 w' z) =
            fun z ↦ γk z + z idx • u := funext fun z ↦ by simp [γk, hL_step, add_assoc]
        have hadd : HasFDerivAt (fun z ↦ γk z + z idx • u)
            (fderiv ℝ γk x + projIdx.smulRight u) x :=
          ((hγk_diff.differentiableAt (x := x)).hasFDerivAt).add
            ((projIdx.hasFDerivAt (x := x)).smul_const u)
        rw [heq_fn, hadd.fderiv] at hfd0
        simp only [add_apply, ContinuousLinearMap.smulRight_apply,
          projIdx, PiLp.proj_apply] at hfd0
        by_cases hidx : v idx = 0
        · rw [hidx, zero_smul, add_zero] at hfd0
          exact hw_imm x v (fun j hj ↦ (Nat.eq_or_lt_of_le hj).elim
            (fun h ↦ by have hj_eq : j = idx := Fin.ext h.symm; rw [hj_eq]; exact hidx)
            (hv j)) hfd0
        · exfalso; apply hu_not.1.2 (x, v) hidx
          have h2 : fderiv ℝ γk x v = -(v idx • u) := eq_neg_of_add_eq_zero_left hfd0
          calc f_imm (x, v) = -((v idx)⁻¹ • (-(v idx • u))) := by
                simp only [f_imm, projIdx, PiLp.proj_apply]
                rw [h2]
            _ = u := by rw [smul_neg, neg_neg, smul_smul, inv_mul_cancel₀ hidx, one_smul]
      · intro v hv hL0
        rw [hL_step] at hL0
        by_cases hidx : v idx = 0
        · rw [hidx, zero_smul, add_zero] at hL0
          exact hw_lin v (fun j hj ↦ (Nat.eq_or_lt_of_le hj).elim
            (fun h ↦ by have hj_eq : j = idx := Fin.ext h.symm; rw [hj_eq]; exact hidx)
            (hv j)) hL0
        · exfalso; apply hu_not.2 v hidx
          have h2 : partialLinMap k hk w v = -(v idx • u) := eq_neg_of_add_eq_zero_left hL0
          calc f_lin v = -((v idx)⁻¹ • (-(v idx • u))) := by
                simp only [f_lin, projIdx, PiLp.proj_apply]
                rw [h2]
            _ = u := by rw [smul_neg, neg_neg, smul_smul, inv_mul_cancel₀ hidx, one_smul]
  obtain ⟨w, hw_bound, hw_inj, hw_imm, hw_lin⟩ := hind n_x le_rfl
  let γ : Vec n_x → Vec d := fun x ↦ γ₀ x + partialLinMap n_x le_rfl w x
  have hγ_smooth' : ContDiff ℝ ∞ γ := hγ₀.add (partialLinMap n_x le_rfl w).contDiff
  have hsub_all : ∀ v : Vec n_x, v ∈ subK n_x := fun _ j hj ↦ (Nat.not_le_of_lt j.2 hj).elim
  have hγ_imm : Manifold.IsImmersion 𝓘(ℝ, Vec n_x) 𝓘(ℝ, Vec d) ∞ γ := by
    rw [TauCeti.isImmersion_iff_forall_isImmersionAt]
    intro x
    rw [hγ_smooth'.contDiffOn.isImmersionAt_iff_injective_fderiv isOpen_univ (mem_univ x) (by simp)]
    exact fun v₁ v₂ heq ↦
      sub_eq_zero.mp (hw_imm x (v₁ - v₂) (hsub_all _) (by rw [map_sub, sub_eq_zero]; exact heq))
  have hL_inj : Function.Injective (partialLinMap n_x le_rfl w) := fun v₁ v₂ heq ↦
    sub_eq_zero.mp (hw_lin (v₁ - v₂) (hsub_all _) (by rw [map_sub, sub_eq_zero]; exact heq))
  obtain ⟨c_lin, hc_lin_pos, hc_lin⟩ :=
    exists_pos_bound_of_injective_clm (partialLinMap n_x le_rfl w) hL_inj
  refine ⟨w, hw_bound, hγ_imm.isSmoothEmbedding_of_isProperMap
    (fun x y heq ↦ hw_inj x y (hsub_all _) heq)
    (isProperMap_of_coercive hγ_smooth'.continuous hc_lin_pos (C := c_lin * R_supp) fun x ↦ ?_)⟩
  by_cases hx : x ∈ Metric.closedBall (0 : Vec n_x) R_supp
  · rw [Metric.mem_closedBall, dist_zero_right] at hx
    have h1 := mul_le_mul_of_nonneg_left hx hc_lin_pos.le
    nlinarith [norm_nonneg (γ x)]
  · have hγ_eq : γ x = partialLinMap n_x le_rfl w x := by simp [γ, hsupp x hx]
    rw [hγ_eq]; nlinarith [hc_lin x]

private noncomputable def linOfCols {n_x d : ℕ} (v : Fin n_x → Vec d) : Vec n_x →L[ℝ] Vec d :=
  ∑ j : Fin n_x, (EuclideanSpace.proj j).smulRight (v j)

private lemma exists_notMem_two_submodules {d : ℕ} (U V : Submodule ℝ (Vec d))
    (hU : Module.finrank ℝ U < d) (hV : Module.finrank ℝ V < d) :
    ∃ z : Vec d, z ∉ U ∧ z ∉ V := by
  have hU_ne : U ≠ ⊤ := fun htop ↦ by
    have : Module.finrank ℝ U = d := by rw [htop, finrank_top, finrank_euclideanSpace_fin]
    omega
  have hV_ne : V ≠ ⊤ := fun htop ↦ by
    have : Module.finrank ℝ V = d := by rw [htop, finrank_top, finrank_euclideanSpace_fin]
    omega
  obtain ⟨u, hu⟩ : ∃ u : Vec d, u ∉ U := by
    by_contra hall; push Not at hall; exact hU_ne (eq_top_iff.mpr fun x _ ↦ hall x)
  obtain ⟨v, hv⟩ : ∃ v : Vec d, v ∉ V := by
    by_contra hall; push Not at hall; exact hV_ne (eq_top_iff.mpr fun x _ ↦ hall x)
  by_cases huV : u ∈ V
  · by_cases hvU : v ∈ U
    · refine ⟨u + v, fun hmem ↦ hu ?_, fun hmem ↦ hv ?_⟩
      · simpa using U.sub_mem hmem hvU
      · simpa using V.sub_mem hmem huV
    · exact ⟨v, hvU, hv⟩
  · exact ⟨u, hu, huV⟩

private lemma exists_complementary_frame {n_x d : ℕ} (hd : 2 * n_x + 1 ≤ d)
    {v w : Fin n_x → Vec d} (hv : LinearIndependent ℝ v) (hw : LinearIndependent ℝ w) :
    ∃ z : Fin n_x → Vec d,
      LinearIndependent ℝ (Sum.elim v z) ∧ LinearIndependent ℝ (Sum.elim w z) := by
  have hind : ∀ k (hk : k ≤ n_x), ∃ z : Fin k → Vec d,
      LinearIndependent ℝ (Sum.elim v z) ∧ LinearIndependent ℝ (Sum.elim w z) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨Fin.elim0, ?_, ?_⟩
      · rw [Fintype.linearIndependent_iff] at hv ⊢
        intro c hc i
        rcases i with i | i
        · exact hv (fun j ↦ c (Sum.inl j)) (by simpa [Fintype.sum_sum_type] using hc) i
        · exact i.elim0
      · rw [Fintype.linearIndependent_iff] at hw ⊢
        intro c hc i
        rcases i with i | i
        · exact hw (fun j ↦ c (Sum.inl j)) (by simpa [Fintype.sum_sum_type] using hc) i
        · exact i.elim0
    | succ k ih =>
      intro hk1
      obtain ⟨z, hzv, hzw⟩ := ih (le_of_lt hk1)
      let U : Submodule ℝ (Vec d) := Submodule.span ℝ (Set.range (Sum.elim v z))
      let V : Submodule ℝ (Vec d) := Submodule.span ℝ (Set.range (Sum.elim w z))
      have hU_lt : Module.finrank ℝ U < d := by
        change Module.finrank ℝ (Submodule.span ℝ (Set.range (Sum.elim v z))) < d
        have h1 := finrank_span_le_card (R := ℝ) (Set.range (Sum.elim v z))
        have h1' : (Set.range (Sum.elim v z)).toFinset.card ≤ Fintype.card (Fin n_x ⊕ Fin k) := by
          rw [Set.toFinset_range]; exact Finset.card_image_le
        have h2 : Fintype.card (Fin n_x ⊕ Fin k) = n_x + k := by simp
        omega
      have hV_lt : Module.finrank ℝ V < d := by
        change Module.finrank ℝ (Submodule.span ℝ (Set.range (Sum.elim w z))) < d
        have h1 := finrank_span_le_card (R := ℝ) (Set.range (Sum.elim w z))
        have h1' : (Set.range (Sum.elim w z)).toFinset.card ≤ Fintype.card (Fin n_x ⊕ Fin k) := by
          rw [Set.toFinset_range]; exact Finset.card_image_le
        have h2 : Fintype.card (Fin n_x ⊕ Fin k) = n_x + k := by simp
        omega
      obtain ⟨u, huU, huV⟩ := exists_notMem_two_submodules U V hU_lt hV_lt
      have h_snoc : ∀ (f : Fin n_x → Vec d) (hfz : LinearIndependent ℝ (Sum.elim f z))
          (hu : u ∉ Submodule.span ℝ (Set.range (Sum.elim f z))),
          LinearIndependent ℝ (Sum.elim f (Fin.snoc z u)) := by
        intro f hfz hu
        rw [Fintype.linearIndependent_iff] at hfz ⊢
        intro c hc
        rw [Fintype.sum_sum_type, Fin.sum_univ_castSucc, ← add_assoc] at hc
        simp only [Sum.elim_inl, Sum.elim_inr, Fin.snoc_castSucc, Fin.snoc_last] at hc
        have hcu : c (Sum.inr (Fin.last k)) = 0 := by
          by_contra hne
          apply hu
          have h1 : c (Sum.inr (Fin.last k)) • u =
              -(∑ x : Fin n_x, c (Sum.inl x) • f x + ∑ i : Fin k, c (Sum.inr i.castSucc) • z i) :=
            eq_neg_of_add_eq_zero_right hc
          have hu_eq : u = -(c (Sum.inr (Fin.last k)))⁻¹ •
              (∑ x : Fin n_x, c (Sum.inl x) • f x + ∑ i : Fin k, c (Sum.inr i.castSucc) • z i) := by
            calc u = (c (Sum.inr (Fin.last k)))⁻¹ • (c (Sum.inr (Fin.last k)) • u) := by
                  rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
              _ = _ := by rw [h1, smul_neg, neg_smul]
          rw [hu_eq]
          refine Submodule.smul_mem _ _ (Submodule.add_mem _
            (Submodule.sum_mem _ fun x _ ↦ Submodule.smul_mem _ _
              (Submodule.subset_span ⟨Sum.inl x, rfl⟩))
            (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
              (Submodule.subset_span ⟨Sum.inr i, rfl⟩)))
        rw [hcu, zero_smul, add_zero] at hc
        let c' : Fin n_x ⊕ Fin k → ℝ :=
          Sum.elim (fun x ↦ c (Sum.inl x)) (fun i ↦ c (Sum.inr i.castSucc))
        have hsum' : ∑ s : Fin n_x ⊕ Fin k, c' s • Sum.elim f z s = 0 := by
          simpa [c', Fintype.sum_sum_type] using hc
        have h0 := hfz c' hsum'
        intro s
        rcases s with x | i
        · exact h0 (Sum.inl x)
        · induction i using Fin.lastCases with
          | last => exact hcu
          | cast i' => exact h0 (Sum.inr i')
      exact ⟨Fin.snoc z u, h_snoc v hzv huU, h_snoc w hzw huV⟩
  exact hind n_x le_rfl

private lemma smoothIsotopic_linOfCols_of_complementary {n_x d : ℕ}
    {v z : Fin n_x → Vec d} (hvz : LinearIndependent ℝ (Sum.elim v z)) :
    TauCeti.SmoothIsotopic
      (⟨linOfCols v, (linOfCols v).contDiff.contMDiff⟩ :
        C^∞⟮𝓘(ℝ, Vec n_x), Vec n_x; 𝓘(ℝ, Vec d), Vec d⟯)
      (⟨linOfCols z, (linOfCols z).contDiff.contMDiff⟩ :
        C^∞⟮𝓘(ℝ, Vec n_x), Vec n_x; 𝓘(ℝ, Vec d), Vec d⟯) := by
  let G : ℝ × Vec n_x → Vec d := fun q ↦ (1 - q.1) • linOfCols v q.2 + q.1 • linOfCols z q.2
  have hG_smooth : ContDiff ℝ ∞ G :=
    ((contDiff_const.sub contDiff_fst).smul ((linOfCols v).contDiff.comp contDiff_snd)).add
      (contDiff_fst.smul ((linOfCols z).contDiff.comp contDiff_snd))
  refine TauCeti.smoothIsotopic_def.mpr ⟨TauCeti.SmoothIsotopy.ofContDiff G hG_smooth
    (fun x ↦ by simp [G]) (fun x ↦ by simp [G]) fun t _ ↦ ?_⟩
  have hslice : (fun x ↦ G (t, x)) = linOfCols (fun j ↦ (1 - t) • v j + t • z j) := by
    funext x
    simp only [G, linOfCols, sum_apply, ContinuousLinearMap.smulRight_apply, PiLp.proj_apply,
      smul_add, smul_smul, Finset.smul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_comm (1 - t), mul_comm t]
  rw [hslice]
  refine isSmoothEmbedding_of_injective_clm _ fun x y heq ↦ ?_
  have h0 : ∑ j : Fin n_x, ((1 - t) * (x - y) j) • v j +
      ∑ j : Fin n_x, (t * (x - y) j) • z j = 0 := by
    have h1 : linOfCols (fun j ↦ (1 - t) • v j + t • z j) (x - y) = 0 := by
      rw [map_sub, sub_eq_zero]; exact heq
    simp only [linOfCols, sum_apply, ContinuousLinearMap.smulRight_apply, PiLp.proj_apply,
      smul_add, smul_smul, Finset.sum_add_distrib] at h1
    simpa [mul_comm] using h1
  rw [Fintype.linearIndependent_iff] at hvz
  let c : Fin n_x ⊕ Fin n_x → ℝ :=
    Sum.elim (fun j ↦ (1 - t) * (x - y) j) (fun j ↦ t * (x - y) j)
  have hc_sum : ∑ s : Fin n_x ⊕ Fin n_x, c s • Sum.elim v z s = 0 := by
    simpa [c, Fintype.sum_sum_type] using h0
  have hc0 := hvz c hc_sum
  refine sub_eq_zero.mp (PiLp.ext fun j ↦ ?_)
  have h1 : (1 - t) * (x - y) j = 0 := hc0 (Sum.inl j)
  have h2 : t * (x - y) j = 0 := hc0 (Sum.inr j)
  rcases eq_or_ne t 0 with rfl | ht0
  · simpa using h1
  · exact (mul_eq_zero.mp h2).resolve_left ht0

private lemma exists_diffZero_carry_linear_to_embedding {n_x d : ℕ} (hd : 2 * n_x + 1 ≤ d)
    {K : Set (Vec n_x)} (hK : IsCompact K) (α : Vec n_x →L[ℝ] Vec d)
    (hα_inj : Function.Injective α) {γ : Vec n_x → Vec d}
    (hγ_emb : Manifold.IsSmoothEmbedding 𝓘(ℝ, Vec n_x) 𝓘(ℝ, Vec d) ∞ γ) :
    ∃ Φ ∈ DiffZero d ∞, ∀ x ∈ K, Φ (α x) = γ x := by
  have hγ_smooth : ContDiff ℝ ∞ γ := contMDiff_iff_contDiff.mp hγ_emb.contMDiff
  let L₀ : Vec n_x →L[ℝ] Vec d := fderiv ℝ γ 0
  have hL₀_inj : Function.Injective L₀ :=
    (hγ_smooth.contDiffOn.isImmersionAt_iff_injective_fderiv isOpen_univ (mem_univ 0)
      (by simp)).mp (hγ_emb.isImmersion.isImmersionAt 0)
  let f_α : C^∞⟮𝓘(ℝ, Vec n_x), Vec n_x; 𝓘(ℝ, Vec d), Vec d⟯ := ⟨α, α.contDiff.contMDiff⟩
  let f_L₀ : C^∞⟮𝓘(ℝ, Vec n_x), Vec n_x; 𝓘(ℝ, Vec d), Vec d⟯ := ⟨L₀, L₀.contDiff.contMDiff⟩
  let f_γ0 : C^∞⟮𝓘(ℝ, Vec n_x), Vec n_x; 𝓘(ℝ, Vec d), Vec d⟯ :=
    ⟨fun x ↦ γ x - γ 0, (hγ_smooth.sub contDiff_const).contMDiff⟩
  let f_γ : C^∞⟮𝓘(ℝ, Vec n_x), Vec n_x; 𝓘(ℝ, Vec d), Vec d⟯ := ⟨γ, hγ_smooth.contMDiff⟩
  have hiso_lin : TauCeti.SmoothIsotopic f_α f_L₀ := by
    let e_basis : Fin n_x → Vec n_x := fun j ↦ EuclideanSpace.single j 1
    have hlinOfCols_eq : ∀ (L : Vec n_x →L[ℝ] Vec d),
        linOfCols (fun j ↦ L (e_basis j)) = L := fun L ↦ by
      ext x
      have hx : x = ∑ j : Fin n_x, x j • e_basis j := PiLp.ext fun i ↦ by
        simp [e_basis, EuclideanSpace.single, Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hx, map_sum]
      simp [linOfCols, map_smul]
    have hcols_indep : ∀ (L : Vec n_x →L[ℝ] Vec d),
        Function.Injective L → LinearIndependent ℝ (fun j ↦ L (e_basis j)) := by
      intro L hLinj
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have h0 : L (∑ j : Fin n_x, c j • e_basis j) = 0 := by rw [map_sum]; simpa [map_smul] using hc
      have hx0 := hLinj (h0.trans (map_zero L).symm)
      intro j
      have hj := congrFun (congrArg WithLp.ofLp hx0) j
      simpa [e_basis, EuclideanSpace.single, Finset.sum_apply, Pi.single_apply] using hj
    obtain ⟨z, hzv, hzw⟩ :=
      exists_complementary_frame hd (hcols_indep α hα_inj) (hcols_indep L₀ hL₀_inj)
    have hα_eq : f_α = ⟨linOfCols (fun j ↦ α (e_basis j)),
        (linOfCols (fun j ↦ α (e_basis j))).contDiff.contMDiff⟩ :=
      ContMDiffMap.ext fun x ↦ by simp [f_α, hlinOfCols_eq α]
    have hL₀_eq : f_L₀ = ⟨linOfCols (fun j ↦ L₀ (e_basis j)),
        (linOfCols (fun j ↦ L₀ (e_basis j))).contDiff.contMDiff⟩ :=
      ContMDiffMap.ext fun x ↦ by simp [f_L₀, hlinOfCols_eq L₀]
    rw [hα_eq, hL₀_eq]
    exact (smoothIsotopic_linOfCols_of_complementary hzv).trans
      (smoothIsotopic_linOfCols_of_complementary hzw).symm le_rfl
  have hiso_rad : TauCeti.SmoothIsotopic f_L₀ f_γ0 := by
    let radIso (t : ℝ) (x : Vec n_x) : Vec d := ∫ s in Set.Ioc (0 : ℝ) 1, fderiv ℝ γ ((s * t) • x) x
    have hrad_smooth : ContDiff ℝ ∞ (fun p : ℝ × Vec n_x ↦ radIso p.1 p.2) := by
      let μ : Measure (Set.Icc (0 : ℝ) 1) := volume.comap Subtype.val
      have hw : Integrable (fun _ : Set.Icc (0 : ℝ) 1 ↦ (1 : ℝ)) μ :=
        (integrableOn_iff_comap_subtypeVal measurableSet_Icc).mp
          (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne))
      let F : (ℝ × Vec n_x) × ℝ → Vec d := fun q ↦ fderiv ℝ γ ((q.2 * q.1.1) • q.1.2) q.1.2
      have hF : ContDiff ℝ ∞ F :=
        ((hγ_smooth.fderiv_right (by simp)).comp
          ((contDiff_snd.mul (contDiff_fst.comp contDiff_fst)).smul
            (contDiff_snd.comp contDiff_fst))).clm_apply (contDiff_snd.comp contDiff_fst)
      have hcd := TauCeti.contDiffOn_integral_smul_of_contDiffOn (μ := μ) hw continuous_subtype_val
        isOpen_univ hF.contDiffOn (U := Set.univ) (fun _ _ _ ↦ trivial)
      rw [← contDiffOn_univ]
      refine hcd.congr fun p _ ↦ ?_
      have hsub := MeasureTheory.integral_subtype_comap (μ := volume)
        (measurableSet_Icc : MeasurableSet (Set.Icc (0 : ℝ) 1)) (fun s ↦ F (p, s))
      dsimp only [radIso]
      simp only [one_smul]
      rw [← MeasureTheory.integral_Icc_eq_integral_Ioc]
      exact hsub.symm
    have hrad_zero : ∀ x, radIso 0 x = L₀ x := fun x ↦ by
      dsimp only [radIso, L₀]
      rw [← intervalIntegral.integral_of_le zero_le_one]
      simp [intervalIntegral.integral_const]
    have hrad_ne : ∀ t : ℝ, t ≠ 0 → ∀ x, radIso t x = t⁻¹ • (γ (t • x) - γ 0) := by
      intro t ht x
      have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun s ↦ γ ((s * t) • x)) (t • fderiv ℝ γ ((s * t) • x) x) s := fun s _ ↦ by
        have h1 : HasDerivAt (fun s : ℝ ↦ (s * t) • x) (t • x) s := by
          simpa using ((hasDerivAt_id s).mul_const t).smul_const x
        have h2 :=
          ((hγ_smooth.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt s h1
        simpa [Function.comp_def, map_smul] using h2
      have hint : IntervalIntegrable (fun s : ℝ ↦ t • fderiv ℝ γ ((s * t) • x) x) volume 0 1 :=
        Continuous.intervalIntegrable (Continuous.const_smul
          (((hγ_smooth.continuous_fderiv (by simp)).comp
            ((continuous_id.mul continuous_const).smul continuous_const)).clm_apply
            continuous_const) t) 0 1
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
      rw [intervalIntegral.integral_smul] at hftc
      simp only [one_mul, zero_mul, zero_smul] at hftc
      have hrad_eq : radIso t x = ∫ s in (0 : ℝ)..1, fderiv ℝ γ ((s * t) • x) x :=
        (intervalIntegral.integral_of_le zero_le_one).symm
      rw [hrad_eq, ← inv_smul_smul₀ ht (∫ s in (0 : ℝ)..1, fderiv ℝ γ ((s * t) • x) x), hftc]
    refine TauCeti.smoothIsotopic_def.mpr ⟨TauCeti.SmoothIsotopy.ofContDiff
      (fun q : ℝ × Vec n_x ↦ radIso q.1 q.2) hrad_smooth
      (fun x ↦ hrad_zero x) (fun x ↦ by simp [f_γ0, hrad_ne 1 one_ne_zero]) fun t _ ↦ ?_⟩
    rcases eq_or_ne t 0 with rfl | ht0
    · have heq : (fun x ↦ radIso 0 x) = L₀ := funext hrad_zero
      rw [heq]; exact isSmoothEmbedding_of_injective_clm L₀ hL₀_inj
    · let φ_pre := Diffeomorph.smulAdd ∞ t (0 : Vec n_x) ht0
      let φ_post := Diffeomorph.smulAdd ∞ t⁻¹ (-(t⁻¹ • γ 0)) (inv_ne_zero ht0)
      have heq : (fun x ↦ radIso t x) =
          (φ_post : Vec d → Vec d) ∘ γ ∘ (φ_pre : Vec n_x → Vec n_x) := by
        ext x; simp [hrad_ne t ht0, φ_pre, φ_post, Diffeomorph.smulAdd_apply, sub_eq_add_neg]
      rw [heq]
      exact TauCeti.isSmoothEmbedding_diffeomorph_comp
        (TauCeti.isSmoothEmbedding_comp_diffeomorph φ_pre hγ_emb) φ_post
  have hiso_trans : TauCeti.SmoothIsotopic f_γ0 f_γ := by
    let transIso (t : ℝ) (x : Vec n_x) : Vec d := γ x - (1 - t) • γ 0
    have htrans_smooth : ContDiff ℝ ∞ (fun q : ℝ × Vec n_x ↦ transIso q.1 q.2) :=
      (hγ_smooth.comp contDiff_snd).sub ((contDiff_const.sub contDiff_fst).smul contDiff_const)
    refine TauCeti.smoothIsotopic_def.mpr ⟨TauCeti.SmoothIsotopy.ofContDiff
      (fun q : ℝ × Vec n_x ↦ transIso q.1 q.2) htrans_smooth
      (fun x ↦ by simp [f_γ0, transIso]) (fun x ↦ by simp [f_γ, transIso]) fun t _ ↦ ?_⟩
    let φ_shift := Diffeomorph.smulAdd ∞ (1 : ℝ) (-((1 - t) • γ 0)) one_ne_zero
    have heq : (fun x ↦ transIso t x) = (φ_shift : Vec d → Vec d) ∘ γ := by
      ext x; simp [transIso, φ_shift, Diffeomorph.smulAdd_apply, sub_eq_add_neg]
    rw [heq]
    exact TauCeti.isSmoothEmbedding_diffeomorph_comp hγ_emb φ_shift
  obtain ⟨F_iso⟩ := TauCeti.smoothIsotopic_def.mp
    ((hiso_lin.trans hiso_rad le_rfl).trans hiso_trans le_rfl)
  obtain ⟨Φ_dt, -, -, -, hΦ_apply⟩ := F_iso.exists_diffeotopy_final_apply_eq hK le_top le_top
  exact ⟨Φ_dt.final, diffeotopy_final_mem_diffZero Φ_dt, fun x hx ↦ hΦ_apply x hx⟩

private noncomputable def coordEmbed {m d : ℕ} (hmd : m ≤ d) : Vec m →L[ℝ] Vec d :=
  ∑ i : Fin m, (EuclideanSpace.proj i).smulRight
    (EuclideanSpace.single ⟨i.1, lt_of_lt_of_le i.2 hmd⟩ 1)

private noncomputable def coordProj {m d : ℕ} (hmd : m ≤ d) : Vec d →L[ℝ] Vec m :=
  ∑ i : Fin m, (EuclideanSpace.proj ⟨i.1, lt_of_lt_of_le i.2 hmd⟩).smulRight
    (EuclideanSpace.single i 1)

private lemma coordProj_coordEmbed {m d : ℕ} (hmd : m ≤ d) (y : Vec m) :
    coordProj hmd (coordEmbed hmd y) = y := by
  refine PiLp.ext fun j ↦ ?_
  have h1 : ∀ z : Vec d, (coordProj hmd z) j = z ⟨j.1, lt_of_lt_of_le j.2 hmd⟩ := fun z ↦ by
    simp [coordProj, Pi.single_apply]
  rw [h1]
  simp only [coordEmbed, sum_apply, ContinuousLinearMap.smulRight_apply, PiLp.proj_apply,
    EuclideanSpace.single, WithLp.ofLp_sum, WithLp.ofLp_smul, PiLp.ofLp_single, Finset.sum_apply,
    Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hne
    rw [ite_eq_right_iff]
    intro heq
    exact absurd (Fin.ext (congrArg Fin.val heq).symm : i = j) hne
  · intro hnot; exact (hnot (Finset.mem_univ _)).elim

private lemma coordEmbed_injective {m d : ℕ} (hmd : m ≤ d) :
    Function.Injective (coordEmbed hmd) := fun x y heq ↦ by
  have h := congrArg (coordProj hmd) heq
  rwa [coordProj_coordEmbed, coordProj_coordEmbed] at h

/-- **Fixed-projection Whitney graph diffeomorphism approximation** (`root.tex:947-950`, citing
`\cite[P.26]{Hirsch1976Differential}`): for $d \ge \max(2 n_x + 1, n_y)$, there exist fixed
linear maps $\alpha : \mathbb{R}^{n_x} \to \mathbb{R}^d$ and
$\beta : \mathbb{R}^d \to \mathbb{R}^{n_y}$ (with $\beta$ surjective) independent of
$\mathcal{K}$, $f$, and $\varepsilon$ such that any continuous function
$f \in C(\mathcal{K}, \mathbb{R}^{n_y})$ on a compact set $\mathcal{K} \subset \mathbb{R}^{n_x}$
can be uniformly approximated on $\mathcal{K}$ by $\beta \circ \Phi \circ \alpha$ for an
orientation-preserving diffeomorphism $\Phi \in \mathrm{Diff}_0(\mathbb{R}^d)$. -/
theorem exists_fixed_linear_diffZero_approx_continuousOn {n_x n_y d : ℕ}
    (hd1 : 2 * n_x + 1 ≤ d) (hd2 : n_y ≤ d) :
    ∃ (α : Vec n_x →ₗ[ℝ] Vec d) (β : Vec d →ₗ[ℝ] Vec n_y),
      Function.Surjective β ∧
      ∀ {K : Set (Vec n_x)}, IsCompact K →
        ∀ {f : Vec n_x → Vec n_y}, ContinuousOn f K →
          ∀ {ε : ℝ}, 0 < ε →
            ∃ Φ : Vec d ≃ₘ^∞⟮𝓘(ℝ, Vec d), 𝓘(ℝ, Vec d)⟯ Vec d,
              Φ ∈ DiffZero d ∞ ∧ ∀ x ∈ K, supVecNorm (f x - β (Φ (α x))) ≤ ε := by
  let α_clm := coordEmbed (by omega : n_x ≤ d)
  let β_clm := coordProj hd2
  let embedY := coordEmbed hd2
  refine ⟨α_clm.toLinearMap, β_clm.toLinearMap,
    fun y ↦ ⟨embedY y, coordProj_coordEmbed hd2 y⟩, fun {K} hK {f} hf {ε} hε ↦ ?_⟩
  obtain ⟨fApprox, hf_smooth, hf_close⟩ :=
    exists_contDiff_approx_compact hK hf (by linarith : 0 < ε / 3)
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : Vec n_x)
  let R := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  let ρ : ContDiffBump (0 : Vec n_x) := ⟨R, R + 1, hR_pos, lt_add_one R⟩
  let γ₀ : Vec n_x → Vec d := fun x ↦ ρ x • embedY (fApprox x)
  have hγ₀_smooth : ContDiff ℝ ∞ γ₀ := ρ.contDiff.smul (embedY.contDiff.comp hf_smooth)
  have hγ₀_supp : ∀ x ∉ Metric.closedBall (0 : Vec n_x) (R + 1), γ₀ x = 0 := fun x hx ↦ by
    rw [Metric.mem_closedBall, not_le] at hx; simp [γ₀, ρ.zero_of_le_dist hx.le]
  let η : ℝ := ε / (3 * ((n_x : ℝ) * (‖β_clm‖ + 1) * R + 1))
  have hη_pos : 0 < η := div_pos hε (by positivity)
  obtain ⟨w, hw_bound, hγ_emb⟩ := exists_linear_perturbation_isSmoothEmbedding
    hd1 hγ₀_smooth (by positivity : 0 < R + 1) hη_pos hγ₀_supp
  obtain ⟨Φ, hΦ_mem, hΦ_eq⟩ := exists_diffZero_carry_linear_to_embedding
    hd1 hK α_clm (coordEmbed_injective _) hγ_emb
  refine ⟨Φ, hΦ_mem, fun x hx ↦ ?_⟩
  have hxR : x ∈ Metric.closedBall (0 : Vec n_x) R :=
    Metric.closedBall_subset_closedBall (le_max_left R₀ 1) (hR₀ hx)
  have hx_norm : ‖x‖ ≤ R := by rwa [Metric.mem_closedBall, dist_zero_right] at hxR
  have hΦx : Φ (α_clm x) = embedY (fApprox x) + partialLinMap n_x le_rfl w x := by
    have h1 := hΦ_eq x hx
    dsimp only [γ₀] at h1
    rw [ρ.one_of_mem_closedBall hxR, one_smul] at h1
    exact h1
  have hβ_diff : β_clm (Φ (α_clm x)) - fApprox x = β_clm (partialLinMap n_x le_rfl w x) := by
    rw [hΦx, map_add, coordProj_coordEmbed, add_sub_cancel_left]
  have hsum_bound : supVecNorm (β_clm (partialLinMap n_x le_rfl w x)) ≤ ε / 3 := by
    calc supVecNorm (β_clm (partialLinMap n_x le_rfl w x))
        ≤ ‖β_clm (partialLinMap n_x le_rfl w x)‖ := supVecNorm_le_norm _
      _ ≤ ‖β_clm‖ * ‖partialLinMap n_x le_rfl w x‖ := β_clm.le_opNorm _
      _ ≤ ‖β_clm‖ * ∑ i : Fin n_x, ‖x i • w i‖ := by
          rw [partialLinMap_apply]
          exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
      _ ≤ ‖β_clm‖ * ((n_x : ℝ) * (R * η)) := by
          have hsum : ∑ i : Fin n_x, ‖x i • w i‖ ≤ (n_x : ℝ) * (R * η) := by
            calc ∑ i : Fin n_x, ‖x i • w i‖
                ≤ ∑ _i : Fin n_x, R * η := Finset.sum_le_sum fun i _ ↦ by
                  rw [norm_smul, Real.norm_eq_abs]
                  exact mul_le_mul ((abs_apply_le_supVecNorm x i).trans
                    ((supVecNorm_le_norm x).trans hx_norm)) (hw_bound i) (norm_nonneg _) hR_pos.le
              _ = (n_x : ℝ) * (R * η) := by simp
          exact mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
      _ ≤ (‖β_clm‖ + 1) * ((n_x : ℝ) * (R * η)) := by
          have hnn : 0 ≤ (n_x : ℝ) * (R * η) := by positivity
          nlinarith
      _ = η * ((n_x : ℝ) * (‖β_clm‖ + 1) * R) := by ring
      _ ≤ η * ((n_x : ℝ) * (‖β_clm‖ + 1) * R + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hη_pos.le
      _ = ε / 3 := by dsimp only [η]; field_simp
  calc supVecNorm (f x - β_clm.toLinearMap (Φ (α_clm.toLinearMap x)))
      ≤ supVecNorm (f x - fApprox x) + supVecNorm (fApprox x - β_clm (Φ (α_clm x))) := by
        have h1 : f x - β_clm (Φ (α_clm x)) =
            (f x - fApprox x) + (fApprox x - β_clm (Φ (α_clm x))) := by abel
        change supVecNorm (f x - β_clm (Φ (α_clm x))) ≤ _
        rw [h1, supVecNorm_def, supVecNorm_def, supVecNorm_def]
        simp only [WithLp.ofLp_add]
        exact norm_add_le _ _
    _ ≤ ε / 3 + ε / 3 := by
        rw [← neg_sub (β_clm (Φ (α_clm x))) (fApprox x), supVecNorm_neg, hβ_diff]
        linarith [hf_close x hx]
    _ ≤ ε := by linarith

/-- **Whitney graph diffeomorphism approximation** (`root.tex:947-950`, citing
`\cite[P.26]{Hirsch1976Differential}`): for $d \ge \max(2 n_x + 1, n_y)$, any continuous function
$f \in C(\mathcal{K}, \mathbb{R}^{n_y})$ on a compact set $\mathcal{K} \subset \mathbb{R}^{n_x}$
can be uniformly approximated on $\mathcal{K}$ by $\beta \circ \Phi \circ \alpha$ for linear
maps $\alpha : \mathbb{R}^{n_x} \to \mathbb{R}^d$, $\beta : \mathbb{R}^d \to \mathbb{R}^{n_y}$,
and an orientation-preserving diffeomorphism $\Phi \in \mathrm{Diff}_0(\mathbb{R}^d)$. -/
theorem exists_linear_diffZero_approx_continuousOn {n_x n_y d : ℕ}
    (hd1 : 2 * n_x + 1 ≤ d) (hd2 : n_y ≤ d)
    {K : Set (Vec n_x)} (hK : IsCompact K) {f : Vec n_x → Vec n_y}
    (hf : ContinuousOn f K) {ε : ℝ} (hε : 0 < ε) :
    ∃ (α : Vec n_x →ₗ[ℝ] Vec d) (β : Vec d →ₗ[ℝ] Vec n_y)
      (Φ : Vec d ≃ₘ^∞⟮𝓘(ℝ, Vec d), 𝓘(ℝ, Vec d)⟯ Vec d),
      Φ ∈ DiffZero d ∞ ∧ ∀ x ∈ K, supVecNorm (f x - β (Φ (α x))) ≤ ε := by
  obtain ⟨α, β, -, h⟩ := exists_fixed_linear_diffZero_approx_continuousOn hd1 hd2
  exact ⟨α, β, h hK hf hε⟩

end Papers.arxiv_2312_12903
