module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifei Duan, Yongqiang Cai, "A Minimal
   Control Family of Dynamical Systems for Universal Approximation", arXiv:2312.12903 (v2),
   https://arxiv.org/abs/2312.12903. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_12903.Defs
public import Papers.arxiv_2312_12903.WhitneyGraphDiffeo

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Calculus.Sard.LowDimension
import TauCeti.Geometry.Manifold.Diffeomorph.Perturbation

/-!
# Ambient Diffeomorphism Approximation of Continuous Functions

Formalization of the Brenier–Gangbo $L^p$ density pillar from Section 4.4 of Yifei Duan and
Yongqiang Cai, *A Minimal Control Family of Dynamical Systems for Universal Approximation*
(`arXiv:2312.12903v2`, `root.tex`, line 935, citing
`\cite{Brenier2003Approximation}`): for $d \ge 2$ and $1 \le p < \infty$, the
orientation-preserving diffeomorphism group $\mathrm{Diff}_0(\mathbb{R}^d)$ is dense in
$C(\Omega, \mathbb{R}^d)$ with respect to the $L^p(\Omega)$ norm on any compact set
$\Omega \subset \mathbb{R}^d$. (The ambient Whitney graph diffeomorphism approximation from
Section 4.5 is formalized separately in `WhitneyGraphDiffeo.lean`.)

## Main declarations

* `exists_diffZero_lp_approx_of_continuousOn`: $L^p(\Omega)$-density of
  $\mathrm{Diff}_0(\mathbb{R}^d)$ in $C(\Omega, \mathbb{R}^d)$ for $d \ge 2$ and $1 \le p$.

## Source correspondence

* `root.tex` (`arXiv:2312.12903v2`):
  - Section 4.4 (`root.tex:935`): `exists_diffZero_lp_approx_of_continuousOn`.

## Formalization Notes

None in this module.
-/

public section

open Set Filter Topology Metric MeasureTheory TauCeti
open scoped Manifold ContDiff NNReal ENNReal

namespace Papers.arxiv_2312_12903

/-! ### Section 1: Orientation-Preserving Diffeomorphisms and Perturbations -/

private lemma one_mem_diffZero (d : ℕ) :
    (Diffeomorph.refl 𝓘(ℝ, Vec d) (Vec d) ∞) ∈ DiffZero d ∞ := by
  rw [mem_diffZero_iff]
  intro x
  have hid : (Diffeomorph.refl 𝓘(ℝ, Vec d) (Vec d) ∞ : Vec d → Vec d) = id := rfl
  simp [hid, ContinuousLinearMap.det]

private lemma mul_mem_diffZero {d : ℕ}
    {Φ Ψ : Vec d ≃ₘ^∞⟮𝓘(ℝ, Vec d), 𝓘(ℝ, Vec d)⟯ Vec d}
    (hΦ : Φ ∈ DiffZero d ∞) (hΨ : Ψ ∈ DiffZero d ∞) :
    Φ * Ψ ∈ DiffZero d ∞ := by
  rw [mem_diffZero_iff] at hΦ hΨ ⊢
  intro x
  have hcomp : (Φ * Ψ : Vec d → Vec d) = (Φ : Vec d → Vec d) ∘ (Ψ : Vec d → Vec d) := rfl
  rw [hcomp, fderiv_comp x (Φ.contDiff.differentiable (by simp)).differentiableAt
    (Ψ.contDiff.differentiable (by simp)).differentiableAt]
  change LinearMap.det ((fderiv ℝ Φ (Ψ x)).toLinearMap ∘ₗ (fderiv ℝ Ψ x).toLinearMap) > 0
  rw [LinearMap.det_comp]
  exact mul_pos (hΦ (Ψ x)) (hΨ x)

private lemma det_id_add_pos_of_opNorm_lt_one {d : ℕ} {A : Vec d →L[ℝ] Vec d} (hA : ‖A‖ < 1) :
    0 < (ContinuousLinearMap.id ℝ (Vec d) + A).det := by
  let f : ℝ → ℝ := fun t ↦ (ContinuousLinearMap.id ℝ (Vec d) + t • A).det
  have hf_cont : Continuous f := ContinuousLinearMap.continuous_det.comp
    (continuous_const.add (continuous_id.smul continuous_const))
  have hf_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≠ 0 := by
    intro t ht hft
    have hnorm : ‖-(t • A)‖ < 1 := by
      rw [norm_neg, norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg A) ht.2).trans_lt hA
    let u := Units.oneSub (-(t • A)) hnorm
    have hu : (u : Vec d →L[ℝ] Vec d).toLinearMap ∘ₗ
        (↑u⁻¹ : Vec d →L[ℝ] Vec d).toLinearMap = LinearMap.id := LinearMap.ext fun v ↦ by
      change ((u * u⁻¹ : Vec d →L[ℝ] Vec d)) v = v
      rw [Units.mul_inv]
      rfl
    have hdet1 : LinearMap.det ((u : Vec d →L[ℝ] Vec d).toLinearMap ∘ₗ
        (↑u⁻¹ : Vec d →L[ℝ] Vec d).toLinearMap) = 1 := by rw [hu, LinearMap.det_id]
    rw [LinearMap.det_comp] at hdet1
    have hu_eq : (u : Vec d →L[ℝ] Vec d) = ContinuousLinearMap.id ℝ (Vec d) + t • A := by
      change (1 : Vec d →L[ℝ] Vec d) - -(t • A) = _
      rw [sub_neg_eq_add]; rfl
    rw [hu_eq] at hdet1
    change f t * (↑u⁻¹ : Vec d →L[ℝ] Vec d).det = 1 at hdet1
    rw [hft, zero_mul] at hdet1
    exact zero_ne_one hdet1
  by_contra hle
  push Not at hle
  have hf0 : f 0 = 1 := by simp [f, ContinuousLinearMap.det]
  have hf1 : f 1 ≤ 0 := by simpa [f] using hle
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' zero_le_one hf_cont.continuousOn
    ⟨hf1, by simp [hf0]⟩
  exact hf_ne t ht hft

private lemma exists_diffZero_add_of_lipschitzWith {d : ℕ} {u : Vec d → Vec d}
    (hu : ContDiff ℝ ∞ u) {K : ℝ≥0} (hlip : LipschitzWith K u) (hK : K < 1) :
    ∃ φ ∈ DiffZero d ∞, ∀ x, φ x = x + u x := by
  obtain ⟨φ, hφ⟩ := ContDiff.exists_diffeomorph_apply_eq_add_of_lipschitzWith
    hu (by simp) hlip hK
  refine ⟨φ, ?_, hφ⟩
  rw [mem_diffZero_iff]
  intro x
  have hderiv :=
    ((hasFDerivAt_id x).add (hu.differentiable (by simp)).differentiableAt.hasFDerivAt).fderiv
  have heq : fderiv ℝ φ x = fderiv ℝ (id + u) x :=
    Filter.EventuallyEq.fderiv_eq (Filter.Eventually.of_forall hφ)
  rw [heq, hderiv]
  exact det_id_add_pos_of_opNorm_lt_one
    ((norm_fderiv_le_of_lipschitz ℝ hlip).trans_lt (by exact_mod_cast hK))

/-! ### Section 2: Point-Pushing Diffeomorphisms and Multi-Ball Transport -/

private lemma exists_midpoint_disjoint_segment_finset {d : ℕ} (hd : 2 ≤ d)
    (S : Finset (Vec d)) {a b : Vec d} (ha : a ∉ S) (hb : b ∉ S) :
    ∃ m : Vec d, (∀ s ∈ S, s ∉ segment ℝ a m) ∧ (∀ s ∈ S, s ∉ segment ℝ m b) := by
  have hdim : Module.finrank ℝ ℝ < Module.finrank ℝ (Vec d) := by
    simp only [Module.finrank_self, finrank_euclideanSpace_fin]; omega
  let bad : Set (Vec d) :=
    (⋃ s ∈ S, range (fun t : ℝ ↦ a + t • (s - a))) ∪
    (⋃ s ∈ S, range (fun t : ℝ ↦ b + t • (s - b)))
  have hnull_pt : ∀ p : Vec d, volume (⋃ s ∈ S, range (fun t : ℝ ↦ p + t • (s - p))) = 0 := fun p ↦
    nonpos_iff_eq_zero.mp ((measure_biUnion_finset_le S _).trans (le_of_eq (Finset.sum_eq_zero
      fun s _ ↦ ((differentiable_const p).add
        (differentiable_id.smul_const (s - p))).addHaar_range_eq_zero_of_finrank_lt_finrank
          volume hdim)))
  have hbad_null : volume bad = 0 := measure_union_null (hnull_pt a) (hnull_pt b)
  have hdiff_ne : (Set.univ \ bad).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    exact (Measure.measure_univ_pos.mpr (NeZero.ne (volume : Measure (Vec d)))).ne'
      (nonpos_iff_eq_zero.mp ((measure_mono hemp).trans_eq hbad_null))
  obtain ⟨m, -, hm⟩ := hdiff_ne
  simp only [bad, mem_union, mem_iUnion, exists_prop, mem_range, not_or, not_exists, not_and] at hm
  refine ⟨m, fun s hs ⟨u, v, _, _, huv, heq⟩ ↦ ?_, fun s hs ⟨u, v, _, _, huv, heq⟩ ↦ ?_⟩
  · rcases eq_or_ne v 0 with rfl | hv
    · simp only [add_zero] at huv; subst huv
      simp only [one_smul, zero_smul, add_zero] at heq; exact ha (heq ▸ hs)
    · apply hm.1 s hs v⁻¹
      have hu : u = 1 - v := by linarith
      rw [hu, sub_smul, one_smul] at heq
      have hdiff : s - a = v • (m - a) := by rw [← heq, smul_sub]; abel
      rw [hdiff, smul_smul, inv_mul_cancel₀ hv, one_smul, add_sub_cancel]
  · rcases eq_or_ne u 0 with rfl | hu
    · simp only [zero_add] at huv; subst huv
      simp only [zero_smul, one_smul, zero_add] at heq; exact hb (heq ▸ hs)
    · apply hm.2 s hs u⁻¹
      have hv : v = 1 - u := by linarith
      rw [hv, sub_smul, one_smul] at heq
      have hdiff : s - b = u • (m - b) := by rw [← heq, smul_sub]; abel
      rw [hdiff, smul_smul, inv_mul_cancel₀ hu, one_smul, add_sub_cancel]

private lemma exists_diffZero_translate_segment_avoiding {d : ℕ}
    (S : Finset (Vec d)) {p q : Vec d} (hseg : ∀ s ∈ S, s ∉ segment ℝ p q) :
    ∃ (r R_sup : ℝ), 0 < r ∧ 0 < R_sup ∧
      ∃ Φ ∈ DiffZero d ∞,
        (∀ x ∈ Metric.closedBall p r, Φ x = x + (q - p)) ∧
        (∀ s ∈ S, Φ s = s) ∧
        (∀ x ∉ Metric.closedBall (0 : Vec d) R_sup, Φ x = x) := by
  have hex_rout : ∃ r_out > 0, ∀ s ∈ S, ∀ z ∈ segment ℝ p q, r_out ≤ dist s z := by
    rcases S.eq_empty_or_nonempty with rfl | hS
    · exact ⟨1, zero_lt_one, fun _ hs ↦ (Finset.notMem_empty _ hs).elim⟩
    · refine ⟨(S.inf' hS fun s ↦ Metric.infDist s (segment ℝ p q)), ?_, fun s hs z hz ↦ ?_⟩
      · change 0 < S.inf' hS fun s ↦ Metric.infDist s (segment ℝ p q)
        rw [Finset.lt_inf'_iff]
        intro s hs
        have hseg_comp : IsCompact (segment ℝ p q) := by
          rw [segment_eq_image]
          exact isCompact_Icc.image
            (((continuous_const.sub continuous_id).smul continuous_const).add
              (continuous_id.smul continuous_const))
        rw [← IsClosed.notMem_iff_infDist_pos hseg_comp.isClosed ⟨p, left_mem_segment ℝ p q⟩]
        exact hseg s hs
      · exact (Finset.inf'_le _ hs).trans (Metric.infDist_le_dist_of_mem hz)
  obtain ⟨r_out, hr_out_pos, hr_out_le⟩ := hex_rout
  let r_in : ℝ := r_out / 2
  let ρ₀ : ContDiffBump (0 : Vec d) := ⟨r_in, r_out, half_pos hr_out_pos, half_lt_self hr_out_pos⟩
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport ρ₀.hasCompactSupport
    (ρ₀.contDiff (n := 1)) one_ne_zero
  let stepMax : ℝ := min (r_in / 2) (1 / (2 * ((L : ℝ) + 1)))
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (‖q - p‖ / stepMax)
  let N : ℕ := max N₀ 1
  have hN_pos : (0 : ℝ) < (N : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_right N₀ 1))
  let w : Vec d := (1 / (N : ℝ)) • (q - p)
  have hw_lt : ‖w‖ < stepMax := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div_mul_eq_div, div_lt_iff₀ hN_pos]
    have hstep_pos : 0 < stepMax := by positivity
    have h2 := (div_lt_iff₀ hstep_pos).mp hN₀
    have h3 : (N₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (le_max_left N₀ 1)
    nlinarith
  let R_sup : ℝ := ‖p‖ + ‖q - p‖ + r_out + 1
  let z : ℕ → Vec d := fun k ↦ p + ((k : ℝ) / (N : ℝ)) • (q - p)
  have hz_seg : ∀ k ≤ N, z k ∈ segment ℝ p q := fun k hk ↦
    ⟨1 - (k : ℝ) / (N : ℝ), (k : ℝ) / (N : ℝ),
      sub_nonneg.mpr ((div_le_one hN_pos).mpr (Nat.cast_le.mpr hk)),
      by positivity, by ring, by rw [sub_smul, one_smul]; simp only [z]; rw [smul_sub]; abel⟩
  have hstep : ∀ k ≤ N, ∃ φ_k ∈ DiffZero d ∞,
      (∀ x ∈ Metric.closedBall (z k) (r_in / 2), φ_k x = x + w) ∧
      (∀ s ∈ S, φ_k s = s) ∧
      (∀ x ∉ Metric.closedBall (0 : Vec d) R_sup, φ_k x = x) := by
    intro k hk
    let u_k : Vec d → Vec d := fun x ↦ ρ₀ (x - z k) • w
    have hu_lip : LipschitzWith (L * ‖w‖₊) u_k := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      rw [dist_eq_norm, ← sub_smul, norm_smul, NNReal.coe_mul, coe_nnNorm, mul_right_comm]
      have h1 := hL.dist_le_mul (x - z k) (y - z k)
      rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_right] at h1
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg w)
    have hK_lt : L * ‖w‖₊ < 1 := by
      rw [← NNReal.coe_lt_coe, NNReal.coe_mul, coe_nnNorm, NNReal.coe_one]
      have hw1 : ‖w‖ ≤ 1 / (2 * ((L : ℝ) + 1)) := (hw_lt.trans_le (min_le_right _ _)).le
      calc (L : ℝ) * ‖w‖ ≤ (L : ℝ) * (1 / (2 * ((L : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left hw1 L.coe_nonneg
        _ < 1 := by rw [mul_one_div, div_lt_one (by positivity)]; linarith [L.coe_nonneg]
    obtain ⟨φ_k, hφ_mem, hφ_eq⟩ := exists_diffZero_add_of_lipschitzWith
      ((ρ₀.contDiff.comp (contDiff_id.sub contDiff_const)).smul contDiff_const) hu_lip hK_lt
    refine ⟨φ_k, hφ_mem, fun x hx ↦ ?_, fun s hs ↦ ?_, fun x hx ↦ ?_⟩
    · rw [hφ_eq]
      change x + ρ₀ (x - z k) • w = x + w
      have hx' : x - z k ∈ Metric.closedBall (0 : Vec d) r_in := by
        rw [Metric.mem_closedBall, dist_eq_norm] at hx ⊢
        rw [sub_zero]
        dsimp only [r_in] at hx ⊢
        linarith
      rw [ρ₀.one_of_mem_closedBall hx', one_smul]
    · rw [hφ_eq]
      change s + ρ₀ (s - z k) • w = s
      have hs_not : r_out ≤ dist (s - z k) 0 := by
        rw [dist_zero_right, ← dist_eq_norm]; exact hr_out_le s hs (z k) (hz_seg k hk)
      rw [ρ₀.zero_of_le_dist hs_not, zero_smul, add_zero]
    · rw [hφ_eq]
      change x + ρ₀ (x - z k) • w = x
      have hz_norm : ‖z k‖ ≤ ‖p‖ + ‖q - p‖ := by
        have hkN_nn : 0 ≤ (k : ℝ) / (N : ℝ) := by positivity
        have hdiv : (k : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (Nat.cast_le.mpr hk)
        calc ‖z k‖ ≤ ‖p‖ + ((k : ℝ) / (N : ℝ)) * ‖q - p‖ := by
              simpa [norm_smul, Real.norm_of_nonneg hkN_nn]
                using norm_add_le p (((k : ℝ) / (N : ℝ)) • (q - p))
          _ ≤ ‖p‖ + 1 * ‖q - p‖ := by nlinarith [norm_nonneg (q - p)]
          _ = ‖p‖ + ‖q - p‖ := by ring
      have hx_not : r_out ≤ dist (x - z k) 0 := by
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
        rw [dist_zero_right]
        have htri : ‖x‖ ≤ ‖x - z k‖ + ‖z k‖ := by
          simpa [sub_add_cancel] using norm_add_le (x - z k) (z k)
        linarith
      rw [ρ₀.zero_of_le_dist hx_not, zero_smul, add_zero]
  choose φ_step hφ_mem hφ_trans hφ_fix hφ_supp using hstep
  have hind : ∀ m ≤ N, ∃ Ψ ∈ DiffZero d ∞,
      (∀ x ∈ Metric.closedBall p (r_in / 2), Ψ x = x + ((m : ℝ) / (N : ℝ)) • (q - p)) ∧
      (∀ s ∈ S, Ψ s = s) ∧
      (∀ x ∉ Metric.closedBall (0 : Vec d) R_sup, Ψ x = x) := by
    intro m
    induction m with
    | zero => exact fun _ ↦ ⟨Diffeomorph.refl 𝓘(ℝ, Vec d) (Vec d) ∞, one_mem_diffZero d,
        fun _ _ ↦ by simp, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
    | succ m ih =>
      intro hm1
      have hm : m ≤ N := le_of_lt hm1
      obtain ⟨Ψ_m, hΨ_mem, hΨ_trans, hΨ_fix, hΨ_supp⟩ := ih hm
      refine ⟨φ_step m hm * Ψ_m, mul_mem_diffZero (hφ_mem m hm) hΨ_mem, ?_, ?_, ?_⟩
      · intro x hx
        change φ_step m hm (Ψ_m x) = _
        rw [hΨ_trans x hx]
        have hmem_zm : x + ((m : ℝ) / (N : ℝ)) • (q - p) ∈ Metric.closedBall (z m) (r_in / 2) := by
          rw [Metric.mem_closedBall, dist_eq_norm] at hx ⊢
          have hsub : (x + ((m : ℝ) / (N : ℝ)) • (q - p)) - z m = x - p := by simp only [z]; abel
          rwa [hsub]
        rw [hφ_trans m hm _ hmem_zm]
        simp only [w, Nat.cast_add, Nat.cast_one, add_div, add_smul]; abel
      · intro s hs; change φ_step m hm (Ψ_m s) = s; rw [hΨ_fix s hs, hφ_fix m hm s hs]
      · intro x hx; change φ_step m hm (Ψ_m x) = x; rw [hΨ_supp x hx, hφ_supp m hm x hx]
  obtain ⟨Φ, hΦ_mem, hΦ_trans, hΦ_fix, hΦ_supp⟩ := hind N le_rfl
  exact ⟨r_in / 2, R_sup, by positivity, by positivity, Φ, hΦ_mem,
    fun x hx ↦ by rw [hΦ_trans x hx, div_self hN_pos.ne', one_smul], hΦ_fix, hΦ_supp⟩

private lemma exists_diffZero_transport_balls {d : ℕ} (hd : 2 ≤ d) (m : ℕ)
    (a c : Fin m → Vec d) (ha_inj : Function.Injective a) (hc_inj : Function.Injective c)
    (hdisj : ∀ i j, a i ≠ c j) {η : ℝ} (hη : 0 < η) :
    ∃ (r R_sup : ℝ), 0 < r ∧ 0 < R_sup ∧
      ∃ Φ ∈ DiffZero d ∞,
        (∀ i, ∀ x ∈ Metric.closedBall (a i) r, supVecNorm (Φ x - c i) ≤ η) ∧
        (∀ x ∉ Metric.closedBall (0 : Vec d) R_sup, Φ x = x) := by
  have hind : ∀ k ≤ m, ∃ (R_k : ℝ), 0 < R_k ∧
      ∃ Φ_k ∈ DiffZero d ∞,
        (∀ i : Fin m, i.1 < k → Φ_k (a i) = c i) ∧
        (∀ j : Fin m, k ≤ j.1 → Φ_k (a j) = a j) ∧
        (∀ x ∉ Metric.closedBall (0 : Vec d) R_k, Φ_k x = x) := by
    intro k
    induction k with
    | zero => exact fun _ ↦ ⟨1, zero_lt_one, Diffeomorph.refl 𝓘(ℝ, Vec d) (Vec d) ∞,
        one_mem_diffZero d, fun _ hi ↦ (Nat.not_lt_zero _ hi).elim, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
    | succ k ih =>
      intro hk1
      obtain ⟨R_k, hR_k, Φ_k, hΦ_k_mem, hΦ_k_done, hΦ_k_todo, hΦ_k_supp⟩ := ih (le_of_lt hk1)
      let idx : Fin m := ⟨k, hk1⟩
      let S_k : Finset (Vec d) :=
        (Finset.univ.filter (fun i : Fin m ↦ i.1 < k)).image c ∪
        (Finset.univ.filter (fun j : Fin m ↦ k < j.1)).image a
      have ha_not : a idx ∉ S_k := by
        simp only [S_k, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and, not_or, not_exists, not_and]
        refine ⟨fun i _ heq ↦ hdisj idx i heq.symm, fun j hj heq ↦ ?_⟩
        have hj_eq : j = idx := ha_inj heq
        rw [hj_eq] at hj
        exact Nat.lt_irrefl k hj
      have hc_not : c idx ∉ S_k := by
        simp only [S_k, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and, not_or, not_exists, not_and]
        refine ⟨fun i hi heq ↦ ?_, fun j _ heq ↦ hdisj j idx heq⟩
        have hi_eq : i = idx := hc_inj heq
        rw [hi_eq] at hi
        exact Nat.lt_irrefl k hi
      obtain ⟨mid, hm1, hm2⟩ := exists_midpoint_disjoint_segment_finset hd S_k ha_not hc_not
      obtain ⟨r₁, R₁, hr₁, _, ψ₁, hψ₁_mem, hψ₁_trans, hψ₁_fix, hψ₁_supp⟩ :=
        exists_diffZero_translate_segment_avoiding S_k hm1
      obtain ⟨r₂, R₂, hr₂, _, ψ₂, hψ₂_mem, hψ₂_trans, hψ₂_fix, hψ₂_supp⟩ :=
        exists_diffZero_translate_segment_avoiding S_k hm2
      refine ⟨max R_k (max R₁ R₂), lt_max_of_lt_left hR_k, (ψ₂ * ψ₁) * Φ_k,
        mul_mem_diffZero (mul_mem_diffZero hψ₂_mem hψ₁_mem) hΦ_k_mem, ?_, ?_, ?_⟩
      · intro i hi
        change ψ₂ (ψ₁ (Φ_k (a i))) = c i
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hilt | hieq
        · have hmem : c i ∈ S_k := Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hilt⟩, rfl⟩)
          rw [hΦ_k_done i hilt, hψ₁_fix _ hmem, hψ₂_fix _ hmem]
        · have hidx_eq : i = idx := Fin.ext hieq; subst hidx_eq
          rw [hΦ_k_todo idx le_rfl, hψ₁_trans _ (Metric.mem_closedBall_self hr₁.le)]
          have hmem_m : a idx + (mid - a idx) ∈ Metric.closedBall mid r₂ := by
            simpa [add_sub_cancel_left] using (Metric.mem_closedBall_self (x := mid) hr₂.le)
          rw [hψ₂_trans _ hmem_m]; abel
      · intro j hj
        change ψ₂ (ψ₁ (Φ_k (a j))) = a j
        have hmem : a j ∈ S_k := Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩)
        rw [hΦ_k_todo j (Nat.le_of_succ_le hj), hψ₁_fix _ hmem, hψ₂_fix _ hmem]
      · intro x hx
        change ψ₂ (ψ₁ (Φ_k x)) = x
        rw [hΦ_k_supp x fun h ↦ hx (Metric.closedBall_subset_closedBall (le_max_left _ _) h),
          hψ₁_supp x fun h ↦ hx (Metric.closedBall_subset_closedBall
            ((le_max_left R₁ R₂).trans (le_max_right _ _)) h),
          hψ₂_supp x fun h ↦ hx (Metric.closedBall_subset_closedBall
            ((le_max_right R₁ R₂).trans (le_max_right _ _)) h)]
  obtain ⟨R_sup, hR_sup, Φ, hΦ_mem, hΦ_done, -, hΦ_supp⟩ := hind m le_rfl
  have hΦ_cont : Continuous (Φ : Vec d → Vec d) := Φ.continuous
  have hcont_i : ∀ i : Fin m, ∃ r_i > 0, ∀ x ∈ Metric.closedBall (a i) r_i, ‖Φ x - c i‖ ≤ η := by
    intro i
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (hΦ_cont.continuousAt (x := a i)) η hη
    refine ⟨δ / 2, half_pos hδ, fun x hx ↦ ?_⟩
    have hdist := hball (lt_of_le_of_lt (Metric.mem_closedBall.mp hx) (half_lt_self hδ))
    rw [dist_eq_norm, hΦ_done i i.2] at hdist
    exact hdist.le
  choose r_i hr_i_pos hr_i_bound using hcont_i
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · exact ⟨1, R_sup, zero_lt_one, hR_sup, Φ, hΦ_mem, fun i ↦ i.elim0, hΦ_supp⟩
  · have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
    refine ⟨(Finset.univ : Finset (Fin m)).inf' hne r_i, R_sup,
      (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hr_i_pos i, hR_sup, Φ, hΦ_mem,
      fun i x hx ↦ ?_, hΦ_supp⟩
    exact (supVecNorm_le_norm _).trans (hr_i_bound i x
      (Metric.closedBall_subset_closedBall (Finset.inf'_le r_i (Finset.mem_univ i)) hx))

/-! ### Section 3: Brenier–Gangbo $L^p$ Density of $\mathrm{Diff}_0(\mathbb{R}^d)$ -/

private noncomputable def cubeCenter {d N : ℕ} (M : ℝ) (α : Fin d → Fin N) : Vec d :=
  WithLp.toLp 2 fun j : Fin d ↦ -M + ((α j : ℝ) + 1 / 2) * (2 * M / (N : ℝ))

private def cubeBox {d N : ℕ} (M θ : ℝ) (α : Fin d → Fin N) : Set (Vec d) :=
  { x | ∀ j : Fin d, |x j - cubeCenter M α j| ≤ (1 - θ) * (M / (N : ℝ)) }

private lemma cubeBox_eq_preimage_Icc {d N : ℕ} (M θ : ℝ) (α : Fin d → Fin N) :
    cubeBox M θ α = (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
      Set.Icc (fun j ↦ cubeCenter M α j - (1 - θ) * (M / (N : ℝ)))
              (fun j ↦ cubeCenter M α j + (1 - θ) * (M / (N : ℝ))) := by
  ext x
  have hsymm : (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm x = WithLp.ofLp x := rfl
  simp only [cubeBox, Set.mem_ofPred_eq, mem_preimage, hsymm, Set.mem_Icc, Pi.le_def]
  exact ⟨fun h ↦ ⟨fun j ↦ by linarith [(abs_le.mp (h j)).1],
    fun j ↦ by linarith [(abs_le.mp (h j)).2]⟩,
    fun ⟨h1, h2⟩ j ↦ abs_le.mpr ⟨by linarith [h1 j], by linarith [h2 j]⟩⟩

private lemma volume_cubeBox {d N : ℕ} {M θ : ℝ} (hM : 0 ≤ M) (hθ : θ ≤ 1)
    (hN : 0 < N) (α : Fin d → Fin N) :
    (volume (cubeBox M θ α)).toReal = (2 * (1 - θ) * (M / (N : ℝ))) ^ d := by
  rw [cubeBox_eq_preimage_Icc]
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin d)
  rw [hmp.measure_preimage_emb (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding]
  have hle : (fun j : Fin d ↦ cubeCenter M α j - (1 - θ) * (M / (N : ℝ))) ≤
      (fun j : Fin d ↦ cubeCenter M α j + (1 - θ) * (M / (N : ℝ))) := fun j ↦ by
    have hnn : 0 ≤ (1 - θ) * (M / (N : ℝ)) := by positivity
    linarith
  rw [Real.volume_Icc_pi_toReal hle]
  have hside : ∀ j : Fin d, (cubeCenter M α j + (1 - θ) * (M / (N : ℝ))) -
      (cubeCenter M α j - (1 - θ) * (M / (N : ℝ))) = 2 * (1 - θ) * (M / (N : ℝ)) := fun _ ↦ by ring
  simp [hside]

private lemma cubeCenter_injective {d N : ℕ} {M : ℝ} (hM : 0 < M) (hN : 0 < N) :
    Function.Injective (cubeCenter (d := d) (N := N) M) := by
  intro α β heq
  ext j
  have hj := congrFun (congrArg WithLp.ofLp heq) j
  simp only [cubeCenter, WithLp.ofLp_toLp] at hj
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hstep : 0 < 2 * M / (N : ℝ) := div_pos (by linarith) hN_pos
  have h1 : ((α j : ℝ) + 1 / 2) * (2 * M / (N : ℝ)) =
      ((β j : ℝ) + 1 / 2) * (2 * M / (N : ℝ)) := by linarith
  exact Nat.cast_injective (by linarith [mul_right_cancel₀ hstep.ne' h1] : (α j : ℝ) = (β j : ℝ))

private lemma exists_distinct_targets {d : ℕ} (hd : 1 ≤ d) (m : ℕ)
    (raw : Fin m → Vec d) (avoid : Finset (Vec d)) {η : ℝ} (hη : 0 < η) :
    ∃ c : Fin m → Vec d,
      Function.Injective c ∧ (∀ i, c i ∉ avoid) ∧ (∀ i, supVecNorm (c i - raw i) ≤ η) := by
  have hind : ∀ k (hk : k ≤ m), ∃ c_k : Fin k → Vec d,
      Function.Injective c_k ∧ (∀ i : Fin k, c_k i ∉ avoid) ∧
      (∀ i : Fin k, supVecNorm (c_k i - raw ⟨i.1, lt_of_lt_of_le i.2 hk⟩) ≤ η) := by
    intro k
    induction k with
    | zero => exact fun _ ↦ ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    | succ k ih =>
      intro hk1
      obtain ⟨c_k, hc_inj, hc_avoid, hc_close⟩ := ih (le_of_lt hk1)
      let idx : Fin m := ⟨k, hk1⟩
      let S : Finset (Vec d) := avoid ∪ Finset.univ.image c_k
      let e₀ : Vec d := EuclideanSpace.single ⟨0, hd⟩ 1
      let line : ℝ → Vec d := fun t ↦ raw idx + t • e₀
      have hline_inj : Function.Injective line := fun t₁ t₂ heq ↦ by
        have h0 := congrFun (congrArg WithLp.ofLp heq) ⟨0, hd⟩
        simpa [line, e₀, EuclideanSpace.single, WithLp.ofLp_toLp] using h0
      obtain ⟨_, ⟨t, ht_icc, rfl⟩, ht_not⟩ :=
        ((Set.Icc_infinite hη).image hline_inj.injOn).sdiff S.finite_toSet |>.nonempty
      simp only [Finset.mem_coe, S, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
        true_and, not_or, not_exists] at ht_not
      refine ⟨Fin.snoc c_k (line t), ?_, ?_, ?_⟩
      · intro i j heq
        induction i using Fin.lastCases with
        | last =>
          induction j using Fin.lastCases with
          | last => rfl
          | cast j' =>
            rw [Fin.snoc_last, Fin.snoc_castSucc] at heq
            exact (ht_not.2 j' heq.symm).elim
        | cast i' =>
          induction j using Fin.lastCases with
          | last =>
            rw [Fin.snoc_castSucc, Fin.snoc_last] at heq
            exact (ht_not.2 i' heq).elim
          | cast j' =>
            rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at heq
            exact congrArg Fin.castSucc (hc_inj heq)
      · intro i
        induction i using Fin.lastCases with
        | last => rw [Fin.snoc_last]; exact ht_not.1
        | cast i' => rw [Fin.snoc_castSucc]; exact hc_avoid i'
      · intro i
        induction i using Fin.lastCases with
        | last =>
          rw [Fin.snoc_last]
          refine (supVecNorm_le_iff _ hη.le).mpr fun j ↦ ?_
          simp only [line, idx, e₀, EuclideanSpace.single, WithLp.ofLp_sub, WithLp.ofLp_add,
            WithLp.ofLp_smul, PiLp.ofLp_single, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
            Pi.single_apply, smul_eq_mul]
          have hraw0 :
              (raw ⟨k, hk1⟩).ofLp j = (raw ⟨(Fin.last k : Fin (k + 1)).1, hk1⟩).ofLp j := rfl
          rw [hraw0, add_sub_cancel_left]
          split_ifs
          · rw [mul_one, abs_of_nonneg ht_icc.1]; exact ht_icc.2
          · simp [hη.le]
        | cast i' => rw [Fin.snoc_castSucc]; exact hc_close i'
  exact hind m le_rfl

private lemma exists_contDiff_gridContract1D {N : ℕ} (hN : 1 ≤ N)
    {M θ r_target : ℝ} (hM : 0 < M) (hθ_pos : 0 < θ) (hθ_half : θ ≤ 1 / 2)
    (hr_pos : 0 < r_target) (hr_lt : r_target < (1 - θ) * (M / (N : ℝ))) :
    ∃ (e1d : ℝ ≃ ℝ) (w : ℝ → ℝ),
      ContDiff ℝ ∞ e1d ∧ ContDiff ℝ ∞ e1d.symm ∧
      (∀ t : ℝ, HasDerivAt e1d (w t) t) ∧
      (∀ t : ℝ, 0 < w t) ∧
      (∀ t ≤ -M, e1d t = t) ∧
      (∀ t ≥ M, e1d t = t) ∧
      (∀ (m : Fin N) (t : ℝ),
        |t - (-M + ((m : ℝ) + 1 / 2) * (2 * M / (N : ℝ)))| ≤ (1 - θ) * (M / (N : ℝ)) →
        |e1d t - (-M + ((m : ℝ) + 1 / 2) * (2 * M / (N : ℝ)))| ≤ r_target) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let h : ℝ := M / (N : ℝ)
  have hh_pos : 0 < h := div_pos hM hN_pos
  let r_in : ℝ := (1 - θ) * h
  let r_out : ℝ := (1 - θ / 2) * h
  have hr_in_pos : 0 < r_in := mul_pos (by linarith) hh_pos
  have hr_in_lt_out : r_in < r_out := mul_lt_mul_of_pos_right (by linarith) hh_pos
  have hr_out_nn : 0 ≤ r_out := hr_in_pos.le.trans hr_in_lt_out.le
  have hθh_nn : 0 ≤ (θ / 2) * h := by positivity
  let α : ℝ := r_target / r_in
  have hα_pos : 0 < α := div_pos hr_pos hr_in_pos
  have hα_lt_one : α < 1 := (div_lt_one hr_in_pos).mpr hr_lt
  let ρ₀ : ContDiffBump (0 : ℝ) := ⟨r_in, r_out, hr_in_pos, hr_in_lt_out⟩
  let χ : ℝ → ℝ := fun s ↦ ρ₀ s * ρ₀ (-s)
  have hχ_smooth : ContDiff ℝ ∞ χ := ρ₀.contDiff.mul (ρ₀.contDiff.comp contDiff_neg)
  have hχ_even : ∀ s, χ (-s) = χ s := fun s ↦ by simp [χ, mul_comm]
  have hχ_nonneg : ∀ s, 0 ≤ χ s := fun s ↦ mul_nonneg ρ₀.nonneg ρ₀.nonneg
  have hχ_le_one : ∀ s, χ s ≤ 1 := fun s ↦
    calc ρ₀ s * ρ₀ (-s) ≤ ρ₀ s * 1 := mul_le_mul_of_nonneg_left ρ₀.le_one ρ₀.nonneg
      _ ≤ 1 := by simpa using (ρ₀.le_one (x := s))
  have hχ_one : ∀ s, |s| ≤ r_in → χ s = 1 := fun s hs ↦ by
    have hs1 : s ∈ Metric.closedBall (0 : ℝ) r_in := by
      rwa [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    have hs2 : -s ∈ Metric.closedBall (0 : ℝ) r_in := by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_neg]; exact hs
    simp [χ, ρ₀.one_of_mem_closedBall hs1, ρ₀.one_of_mem_closedBall hs2]
  have hχ_zero : ∀ s, r_out ≤ |s| → χ s = 0 := fun s hs ↦ by
    have hs1 : r_out ≤ dist s 0 := by rwa [Real.dist_eq, sub_zero]
    simp [χ, ρ₀.zero_of_le_dist hs1]
  let mid : ℝ := (r_in + r_out) / 2
  let rad : ℝ := (r_out - r_in) / 2
  have hrad_pos : 0 < rad := by dsimp only [rad]; linarith
  let β₀ : ContDiffBump mid := ⟨rad / 2, rad, half_pos hrad_pos, half_lt_self hrad_pos⟩
  have hβ_supp : ∀ s, (s ≤ r_in ∨ r_out ≤ s) → β₀ s = 0 := fun s hs ↦ by
    apply β₀.zero_of_le_dist
    rw [Real.dist_eq]
    rcases hs with hle | hge
    · rw [abs_of_nonpos (by dsimp only [mid]; linarith)]
      change rad ≤ -(s - mid)
      dsimp only [mid, rad]; linarith
    · rw [abs_of_nonneg (by dsimp only [mid]; linarith)]
      change rad ≤ s - mid
      dsimp only [mid, rad]; linarith
  let I_β : ℝ := ∫ s in (0 : ℝ)..r_out, β₀ s
  have hI_β_pos : 0 < I_β := by
    refine intervalIntegral.integral_pos (by linarith) β₀.continuous.continuousOn
      (fun s _ ↦ β₀.nonneg)
      ⟨mid, ⟨by dsimp only [mid]; linarith, by dsimp only [mid]; linarith⟩, ?_⟩
    rw [β₀.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))]
    exact zero_lt_one
  let c₀ : ℝ := (1 - α) * ∫ s in (0 : ℝ)..r_out, χ s
  have hc₀_nonneg : 0 ≤ c₀ :=
    mul_nonneg (by linarith) (intervalIntegral.integral_nonneg (by linarith) fun s _ ↦ hχ_nonneg s)
  let δw : ℝ → ℝ := fun s ↦ -(1 - α) * χ s + (c₀ / I_β) * (β₀ s + β₀ (-s))
  have hδw_smooth : ContDiff ℝ ∞ δw :=
    (contDiff_const.mul hχ_smooth).add
      (contDiff_const.mul
        ((β₀.contDiff (n := (⊤ : ℕ∞))).add ((β₀.contDiff (n := (⊤ : ℕ∞))).comp contDiff_neg)))
  have hδw_even : ∀ s, δw (-s) = δw s := fun s ↦ by
    dsimp only [δw]; rw [hχ_even, neg_neg, add_comm (β₀ (-s))]
  have hδw_lower : ∀ s, α ≤ 1 + δw s := fun s ↦ by
    have h1 : (1 - α) * χ s ≤ (1 - α) * 1 := mul_le_mul_of_nonneg_left (hχ_le_one s) (by linarith)
    have h2 : 0 ≤ (c₀ / I_β) * (β₀ s + β₀ (-s)) :=
      mul_nonneg (div_nonneg hc₀_nonneg hI_β_pos.le) (add_nonneg β₀.nonneg β₀.nonneg)
    dsimp only [δw]; linarith
  have hδw_zero : ∀ s, r_out ≤ |s| → δw s = 0 := fun s hs ↦ by
    have h1 := hχ_zero s hs
    have h2 : β₀ s = 0 := hβ_supp s ((le_abs.mp hs).symm.imp (fun h' ↦ by linarith) id)
    have h3 : β₀ (-s) = 0 := hβ_supp (-s) ((le_abs.mp hs).imp (fun h' ↦ by linarith) id)
    simp [δw, h1, h2, h3]
  have hδw_inner : ∀ s, |s| ≤ r_in → 1 + δw s = α := fun s hs ↦ by
    have h1 := hχ_one s hs
    have h2 : β₀ s = 0 := hβ_supp s (Or.inl (abs_le.mp hs).2)
    have h3 : β₀ (-s) = 0 := hβ_supp (-s) (Or.inl (by linarith [(abs_le.mp hs).1]))
    dsimp only [δw]; rw [h1, h2, h3]; ring
  have hδw_int_half : ∫ s in (0 : ℝ)..r_out, δw s = 0 := by
    have hcongr : ∫ s in (0 : ℝ)..r_out, δw s =
        ∫ s in (0 : ℝ)..r_out, (-(1 - α) * χ s + (c₀ / I_β) * β₀ s) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le hr_out_nn] at hs
      have hneg : β₀ (-s) = 0 := hβ_supp (-s) (Or.inl (by linarith [hs.1]))
      simp [δw, hneg]
    rw [hcongr, intervalIntegral.integral_add
      ((contDiff_const.mul hχ_smooth).continuous.intervalIntegrable _ _)
      ((contDiff_const.mul (β₀.contDiff (n := (⊤ : ℕ∞)))).continuous.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    change -(1 - α) * (∫ s in (0 : ℝ)..r_out, χ s) + (c₀ / I_β) * I_β = 0
    rw [div_mul_cancel₀ _ hI_β_pos.ne']
    dsimp only [c₀]; ring
  have hδw_int_zero : ∫ s in (-r_out)..0, δw s = 0 := by
    have hcongr : ∫ s in (-r_out)..0, δw s = ∫ s in (-r_out)..0, δw (-s) :=
      intervalIntegral.integral_congr fun s _ ↦ (hδw_even s).symm
    have h1 := intervalIntegral.integral_comp_neg (f := δw) (a := -r_out) (b := 0)
    simp only [neg_zero, neg_neg] at h1
    rw [hcongr, h1, hδw_int_half]
  have hδw_int_full : ∫ s in (-r_out)..r_out, δw s = 0 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hδw_smooth.continuous.intervalIntegrable (-r_out) 0)
      (hδw_smooth.continuous.intervalIntegrable 0 r_out), hδw_int_zero, hδw_int_half, add_zero]
  let c1d : Fin N → ℝ := fun m ↦ -M + ((m : ℝ) + 1 / 2) * (2 * M / (N : ℝ))
  have hc1d_bounds : ∀ m : Fin N, -M + (θ / 2) * h ≤ c1d m - r_out ∧
      c1d m + r_out ≤ M - (θ / 2) * h := fun m ↦ by
    have h2h : 2 * M / (N : ℝ) = 2 * h := by dsimp only [h]; ring
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m.1
    have hm_le : (m : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt m.2
    have hNh : (N : ℝ) * h = M := mul_div_cancel₀ M hN_pos.ne'
    dsimp only [c1d, r_out]
    rw [h2h]
    constructor
    · nlinarith
    · nlinarith
  have hc1d_mono : StrictMono c1d := fun m₁ m₂ hlt ↦ by
    have h2h : 2 * M / (N : ℝ) = 2 * h := by dsimp only [h]; ring
    have h1 : (m₁ : ℝ) < (m₂ : ℝ) := Nat.cast_lt.mpr hlt
    dsimp only [c1d]; rw [h2h]
    linarith [mul_lt_mul_of_pos_right h1 (by positivity : 0 < 2 * h)]
  have hc1d_sep : ∀ m₁ m₂ : Fin N, m₁ ≠ m₂ → 2 * h ≤ |c1d m₁ - c1d m₂| := fun m₁ m₂ hne ↦ by
    have h2h : 2 * M / (N : ℝ) = 2 * h := by dsimp only [h]; ring
    have hdiff : c1d m₁ - c1d m₂ = ((m₁ : ℝ) - (m₂ : ℝ)) * (2 * h) := by
      dsimp only [c1d]; rw [h2h]; ring
    rw [hdiff, abs_mul, abs_of_pos (by positivity : 0 < 2 * h)]
    have hval_ne : m₁.1 ≠ m₂.1 := fun h' ↦ hne (Fin.ext h')
    have hone_le : (1 : ℝ) ≤ |(m₁ : ℝ) - (m₂ : ℝ)| := by
      rcases Nat.lt_or_gt_of_ne hval_ne with hlt | hgt
      · have h1 : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        rw [abs_of_neg (by linarith)]; linarith
      · have h1 : (m₂ : ℝ) + 1 ≤ (m₁ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        rw [abs_of_pos (by linarith)]; linarith
    nlinarith
  let w : ℝ → ℝ := fun t ↦ 1 + ∑ m : Fin N, δw (t - c1d m)
  have hw_smooth : ContDiff ℝ ∞ w :=
    contDiff_const.add (ContDiff.sum fun m _ ↦ hδw_smooth.comp (contDiff_id.sub contDiff_const))
  have hw_lower : ∀ t : ℝ, α ≤ w t := fun t ↦ by
    by_cases hex : ∃ m : Fin N, |t - c1d m| < r_out
    · obtain ⟨m₀, hm₀⟩ := hex
      have hsum_eq : ∑ m : Fin N, δw (t - c1d m) = δw (t - c1d m₀) := by
        refine Finset.sum_eq_single m₀ (fun m _ hne ↦ hδw_zero _ ?_)
          (fun h' ↦ (h' (Finset.mem_univ _)).elim)
        have hsep := hc1d_sep m m₀ hne
        have htri : |c1d m - c1d m₀| ≤ |t - c1d m| + |t - c1d m₀| := by
          rw [abs_sub_comm t (c1d m), ← sub_add_sub_cancel (c1d m) t (c1d m₀)]
          exact abs_add_le _ _
        dsimp only [r_out] at hm₀ ⊢
        linarith
      dsimp only [w]; rw [hsum_eq]; exact hδw_lower _
    · push Not at hex
      have hsum0 : ∑ m : Fin N, δw (t - c1d m) = 0 :=
        Finset.sum_eq_zero fun m _ ↦ hδw_zero _ (hex m)
      dsimp only [w]; rw [hsum0, add_zero]; exact hα_lt_one.le
  have hw_outside : ∀ t : ℝ, M ≤ |t| → w t = 1 := fun t ht ↦ by
    have hsum0 : ∑ m : Fin N, δw (t - c1d m) = 0 := by
      refine Finset.sum_eq_zero fun m _ ↦ hδw_zero _ ?_
      obtain ⟨hlo, hhi⟩ := hc1d_bounds m
      rcases le_abs.mp ht with hpos | hneg
      · rw [abs_of_nonneg (by linarith [hθh_nn])]; linarith [hθh_nn]
      · rw [abs_of_nonpos (by linarith [hθh_nn])]; linarith [hθh_nn]
    dsimp only [w]; rw [hsum0, add_zero]
  let g : ℝ → ℝ := fun t ↦ (∫ s in (-M)..t, w s) - M
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (w t) t := fun t ↦
    (intervalIntegral.integral_hasDerivAt_right (hw_smooth.continuous.intervalIntegrable _ _)
      (hw_smooth.continuous.stronglyMeasurableAtFilter _ _)
      hw_smooth.continuous.continuousAt).sub_const M
  have hg_smooth : ContDiff ℝ ∞ g := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun t ↦ (hg_deriv t).differentiableAt, ?_⟩
    have hdeq : deriv g = w := funext fun t ↦ (hg_deriv t).deriv
    rwa [hdeq]
  have hint_zero_on : ∀ {a b : ℝ} {φ : ℝ → ℝ}, Continuous φ →
      (∀ u ∈ Set.uIoc a b, φ u = 0) → ∫ u in a..b, φ u = 0 := by
    intro a b φ _ hzero
    have hcongr : ∫ u in a..b, φ u = ∫ _ in a..b, (0 : ℝ) :=
      intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall hzero)
    rw [hcongr, intervalIntegral.integral_const, smul_zero]
  have hcont_sum_fn : ∀ (s : Finset (Fin N)) (f : Fin N → ℝ → ℝ),
      (∀ m ∈ s, Continuous (f m)) → Continuous (fun x ↦ ∑ m ∈ s, f m x) := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact continuous_const
    | @insert m s hm ih =>
      simp only [Finset.sum_insert hm]
      exact (hf m (Finset.mem_insert_self m s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
  have hint_sum : ∀ (a b : ℝ) (s : Finset (Fin N)) (f : Fin N → ℝ → ℝ),
      (∀ m ∈ s, Continuous (f m)) →
      ∫ x in a..b, ∑ m ∈ s, f m x = ∑ m ∈ s, ∫ x in a..b, f m x := by
    intro a b s f hf
    induction s using Finset.induction_on with
    | empty => simp
    | @insert m s hm ih =>
      simp only [Finset.sum_insert hm]
      have hcont_s : Continuous (fun x ↦ ∑ i ∈ s, f i x) :=
        hcont_sum_fn s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      rw [intervalIntegral.integral_add
        ((hf m (Finset.mem_insert_self m s)).intervalIntegrable a b)
        (hcont_s.intervalIntegrable a b),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]
  have hint_δw_supp : ∀ {a b : ℝ} (m : Fin N), a ≤ c1d m - r_out → c1d m + r_out ≤ b →
      ∫ s in a..b, δw (s - c1d m) = 0 := by
    intro a b m ha hb
    have hshift := intervalIntegral.integral_comp_sub_right (f := δw) (a := a) (b := b) (d := c1d m)
    rw [hshift]
    have hsub1 : a - c1d m ≤ -r_out := by linarith
    have hsub2 : r_out ≤ b - c1d m := by linarith
    have h_l : ∫ u in (a - c1d m)..(-r_out), δw u = 0 := by
      refine hint_zero_on hδw_smooth.continuous fun u hu ↦ hδw_zero u ?_
      rw [Set.uIoc_of_le hsub1] at hu
      rw [abs_of_nonpos (by linarith [hu.2])]; linarith [hu.2]
    have h_r : ∫ u in r_out..(b - c1d m), δw u = 0 := by
      refine hint_zero_on hδw_smooth.continuous fun u hu ↦ hδw_zero u ?_
      rw [Set.uIoc_of_le hsub2] at hu
      rw [abs_of_nonneg (by linarith [hu.1])]; linarith [hu.1]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hδw_smooth.continuous.intervalIntegrable _ _)
      (hδw_smooth.continuous.intervalIntegrable _ _),
      ← intervalIntegral.integral_add_adjacent_intervals
      (hδw_smooth.continuous.intervalIntegrable _ _)
      (hδw_smooth.continuous.intervalIntegrable _ _),
      h_l, hδw_int_full, h_r, zero_add, add_zero]
  have hg_le_negM : ∀ t ≤ -M, g t = t := fun t ht ↦ by
    have hcongr : ∫ s in (-M)..t, w s = ∫ _ in (-M)..t, (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun s hs ↦ hw_outside s ?_
      rw [Set.uIcc_of_ge ht] at hs
      rw [abs_of_nonpos (by linarith [hs.2])]; linarith [hs.2]
    dsimp only [g]; rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]; ring
  have hg_M : g M = M := by
    have hcont_sum : Continuous (fun s ↦ ∑ m : Fin N, δw (s - c1d m)) :=
      hcont_sum_fn Finset.univ (fun m s ↦ δw (s - c1d m)) fun m _ ↦
        hδw_smooth.continuous.comp (continuous_id.sub continuous_const)
    have hint_w : ∫ s in (-M)..M, w s =
        (∫ _ in (-M)..M, (1 : ℝ)) + ∑ m : Fin N, ∫ s in (-M)..M, δw (s - c1d m) := by
      have hw_eq : w = fun s ↦ (1 : ℝ) + ∑ m : Fin N, δw (s - c1d m) := rfl
      rw [hw_eq, intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
        (hcont_sum.intervalIntegrable _ _),
        hint_sum (-M) M Finset.univ (fun m s ↦ δw (s - c1d m)) fun m _ ↦
          hδw_smooth.continuous.comp (continuous_id.sub continuous_const)]
    have hsum0 : ∑ m : Fin N, ∫ s in (-M)..M, δw (s - c1d m) = 0 :=
      Finset.sum_eq_zero fun m _ ↦ hint_δw_supp m
        (by linarith [(hc1d_bounds m).1, hθh_nn]) (by linarith [(hc1d_bounds m).2, hθh_nn])
    dsimp only [g]
    rw [hint_w, hsum0, add_zero, intervalIntegral.integral_const, smul_eq_mul, mul_one]; ring
  have hg_ge_M : ∀ t ≥ M, g t = t := fun t ht ↦ by
    have hsplit : g t = g M + ∫ s in M..t, w s := by
      dsimp only [g]
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hw_smooth.continuous.intervalIntegrable (-M) M)
        (hw_smooth.continuous.intervalIntegrable M t)]
      ring
    have hcongr : ∫ s in M..t, w s = ∫ _ in M..t, (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun s hs ↦ hw_outside s ?_
      rw [Set.uIcc_of_le ht] at hs
      rw [abs_of_nonneg (by linarith [hs.1])]; linarith [hs.1]
    rw [hsplit, hg_M, hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]; ring
  have hg_mono : StrictMono g := strictMono_of_deriv_pos fun t ↦ by
    rw [(hg_deriv t).deriv]; exact lt_of_lt_of_le hα_pos (hw_lower t)
  have hg_surj : Function.Surjective g := fun y ↦ by
    let a := min (-M) y
    let b := max M y
    have hab : a ≤ b := (min_le_left _ _).trans (by linarith [le_max_left M y])
    have hy : y ∈ Set.Icc (g a) (g b) := by
      rw [hg_le_negM a (min_le_left _ _), hg_ge_M b (le_max_left _ _)]
      exact ⟨min_le_right _ _, le_max_right _ _⟩
    obtain ⟨t, _, ht⟩ := intermediate_value_Icc hab hg_smooth.continuous.continuousOn hy
    exact ⟨t, ht⟩
  let e1d : ℝ ≃ ℝ := Equiv.ofBijective g ⟨hg_mono.injective, hg_surj⟩
  have he1d_symm_smooth : ContDiff ℝ ∞ e1d.symm := by
    rw [contDiff_iff_contDiffAt]
    intro y
    let a := e1d.symm y
    have hga : g a = y := e1d.apply_symm_apply y
    let f' : ℝ ≃L[ℝ] ℝ :=
      ContinuousLinearEquiv.unitsEquivAut ℝ
        (Units.mk0 (w a) (lt_of_lt_of_le hα_pos (hw_lower a)).ne')
    have hfd : HasFDerivAt g (f' : ℝ →L[ℝ] ℝ) a := by
      convert (hg_deriv a).hasFDerivAt using 1
      ext
      simp [f', ContinuousLinearEquiv.unitsEquivAut_apply]
    have hcont_loc : ContDiffAt ℝ ∞ (hg_smooth.contDiffAt.localInverse hfd (by simp)) (g a) :=
      hg_smooth.contDiffAt.to_localInverse hfd (by simp)
    have hev : (hg_smooth.contDiffAt.localInverse hfd (by simp)) =ᶠ[𝓝 (g a)] e1d.symm :=
      (hg_smooth.contDiffAt.hasStrictFDerivAt hfd (by simp)).eventually_right_inverse.mono
        fun z hz ↦ e1d.eq_symm_apply.mpr hz
    have hcont : ContDiffAt ℝ ∞ e1d.symm (g a) := hcont_loc.congr_of_eventuallyEq hev.symm
    rwa [hga] at hcont
  have hg_center : ∀ m : Fin N, g (c1d m) = c1d m := fun m ↦ by
    have hcont_sum : Continuous (fun s ↦ ∑ m' : Fin N, δw (s - c1d m')) :=
      hcont_sum_fn Finset.univ (fun m' s ↦ δw (s - c1d m')) fun m' _ ↦
        hδw_smooth.continuous.comp (continuous_id.sub continuous_const)
    have hint_w : ∫ s in (-M)..(c1d m), w s =
        (∫ _ in (-M)..(c1d m), (1 : ℝ)) + ∑ m' : Fin N, ∫ s in (-M)..(c1d m), δw (s - c1d m') := by
      have hw_eq : w = fun s ↦ (1 : ℝ) + ∑ m' : Fin N, δw (s - c1d m') := rfl
      rw [hw_eq, intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
        (hcont_sum.intervalIntegrable _ _),
        hint_sum (-M) (c1d m) Finset.univ (fun m' s ↦ δw (s - c1d m')) fun m' _ ↦
          hδw_smooth.continuous.comp (continuous_id.sub continuous_const)]
    have hsum0 : ∑ m' : Fin N, ∫ s in (-M)..(c1d m), δw (s - c1d m') = 0 := by
      refine Finset.sum_eq_zero fun m' _ ↦ ?_
      rcases lt_trichotomy m'.1 m.1 with hlt | heq | hgt
      · have hlt_c : c1d m' < c1d m := hc1d_mono hlt
        have hsep := hc1d_sep m' m (fun h' ↦ hlt.ne (congrArg Fin.val h'))
        have hub : c1d m' + r_out ≤ c1d m := by
          rw [abs_of_neg (by linarith)] at hsep
          dsimp only [r_out]; linarith
        exact hint_δw_supp m' (by linarith [(hc1d_bounds m').1, hθh_nn]) hub
      · have hm_eq : m' = m := Fin.ext heq; subst hm_eq
        rw [intervalIntegral.integral_comp_sub_right
            (f := δw) (a := -M) (b := c1d m') (d := c1d m'),
          sub_self]
        have hsub1 : -M - c1d m' ≤ -r_out := by linarith [(hc1d_bounds m').1, hθh_nn]
        have h_l : ∫ u in (-M - c1d m')..(-r_out), δw u = 0 := by
          refine hint_zero_on hδw_smooth.continuous fun u hu ↦ hδw_zero u ?_
          rw [Set.uIoc_of_le hsub1] at hu
          rw [abs_of_nonpos (by linarith [hu.2])]; linarith [hu.2]
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hδw_smooth.continuous.intervalIntegrable _ _)
          (hδw_smooth.continuous.intervalIntegrable _ _),
          h_l, hδw_int_zero, add_zero]
      · have hgt_c : c1d m < c1d m' := hc1d_mono hgt
        have hsep := hc1d_sep m m' (fun h' ↦ hgt.ne (congrArg Fin.val h'))
        have hlb : c1d m ≤ c1d m' - r_out := by
          rw [abs_of_neg (by linarith)] at hsep
          dsimp only [r_out]; linarith
        refine hint_zero_on (hδw_smooth.continuous.comp (continuous_id.sub continuous_const))
          fun s hs ↦ hδw_zero _ ?_
        rw [Set.uIoc_of_le (by linarith [(hc1d_bounds m).1, hlb, hθh_nn, hr_out_nn])] at hs
        rw [abs_of_nonpos (by linarith [hs.2])]; linarith [hs.2]
    dsimp only [g]
    rw [hint_w, hsum0, add_zero, intervalIntegral.integral_const, smul_eq_mul, mul_one]; ring
  have hg_contract : ∀ (m : Fin N) (t : ℝ), |t - c1d m| ≤ r_in → |g t - c1d m| ≤ r_target := by
    intro m t ht
    have hsplit : g t - c1d m = ∫ s in (c1d m)..t, w s := by
      have h1 : g t - g (c1d m) = ∫ s in (c1d m)..t, w s := by
        dsimp only [g]
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (hw_smooth.continuous.intervalIntegrable (μ := volume) (-M) (c1d m))
          (hw_smooth.continuous.intervalIntegrable (μ := volume) (c1d m) t)
        linarith
      rwa [hg_center m] at h1
    have hcongr : ∫ s in (c1d m)..t, w s = ∫ _ in (c1d m)..t, α := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hs_in : |s - c1d m| ≤ r_in := by
        rcases le_total (c1d m) t with hle | hge
        · rw [Set.uIcc_of_le hle] at hs
          rw [abs_le] at ht ⊢
          constructor <;> linarith [hs.1, hs.2]
        · rw [Set.uIcc_of_ge hge] at hs
          rw [abs_le] at ht ⊢
          constructor <;> linarith [hs.1, hs.2]
      have hsum_eq : ∑ m' : Fin N, δw (s - c1d m') = δw (s - c1d m) := by
        refine Finset.sum_eq_single m (fun m' _ hne ↦ hδw_zero _ ?_)
          (fun h' ↦ (h' (Finset.mem_univ _)).elim)
        have hsep := hc1d_sep m' m hne
        have htri : |c1d m' - c1d m| ≤ |s - c1d m'| + |s - c1d m| := by
          rw [abs_sub_comm s (c1d m'), ← sub_add_sub_cancel (c1d m') s (c1d m)]
          exact abs_add_le _ _
        have hθh_nn : 0 ≤ (θ / 2) * h := by positivity
        have hθh2_nn : 0 ≤ θ * h := by positivity
        dsimp only [r_in, r_out] at hs_in ⊢
        linarith
      dsimp only [w]; rw [hsum_eq]; exact hδw_inner _ hs_in
    rw [hsplit, hcongr, intervalIntegral.integral_const, smul_eq_mul, abs_mul,
      abs_of_pos hα_pos, mul_comm]
    calc α * |t - c1d m| ≤ α * r_in := mul_le_mul_of_nonneg_left ht hα_pos.le
      _ = r_target := div_mul_cancel₀ _ hr_in_pos.ne'
  exact ⟨e1d, w, hg_smooth, he1d_symm_smooth, hg_deriv,
    fun t ↦ lt_of_lt_of_le hα_pos (hw_lower t), hg_le_negM, hg_ge_M, hg_contract⟩

private lemma exists_diffZero_contract_cubeGrid {d N : ℕ} (hN : 1 ≤ N)
    {M θ r_target : ℝ} (hM : 0 < M) (hθ_pos : 0 < θ) (hθ_half : θ ≤ 1 / 2)
    (hr_pos : 0 < r_target) (hr_lt : r_target < (1 - θ) * (M / (N : ℝ))) :
    ∃ Ψ ∈ DiffZero d ∞,
      (∀ (idx : Fin d → Fin N) (x : Vec d),
        (∀ j : Fin d, |x j - cubeCenter M idx j| ≤ (1 - θ) * (M / (N : ℝ))) →
        ∀ j : Fin d, |Ψ x j - cubeCenter M idx j| ≤ r_target) ∧
      (∀ x : Vec d, ‖Ψ x‖ ≤ Real.sqrt d * (‖x‖ + M)) := by
  obtain ⟨e1d, w, hg_smooth, he1d_symm_smooth, hg_deriv, hw_pos, hg_le_negM, hg_ge_M,
      hg_contract⟩ :=
    exists_contDiff_gridContract1D hN hM hθ_pos hθ_half hr_pos hr_lt
  have hg_mono : StrictMono e1d := strictMono_of_deriv_pos fun t ↦ by
    rw [(hg_deriv t).deriv]; exact hw_pos t
  have hg_M : e1d M = M := hg_ge_M M le_rfl
  let toLpCLE : (Fin d → ℝ) ≃L[ℝ] Vec d :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm
  let ofLpCLE : Vec d ≃L[ℝ] (Fin d → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)
  let Ψ_equiv : Vec d ≃ Vec d :=
    { toFun := fun x ↦ toLpCLE (fun j : Fin d ↦ e1d (ofLpCLE x j))
      invFun := fun y ↦ toLpCLE (fun j : Fin d ↦ e1d.symm (ofLpCLE y j))
      left_inv := fun x ↦ by
        apply ofLpCLE.injective
        ext j
        simp [ofLpCLE, toLpCLE]
      right_inv := fun y ↦ by
        apply ofLpCLE.injective
        ext j
        simp [ofLpCLE, toLpCLE] }
  have hΨ_to : ContDiff ℝ ∞ Ψ_equiv :=
    toLpCLE.contDiff.comp (contDiff_pi.mpr fun j ↦
      hg_smooth.comp ((ContinuousLinearMap.proj j).contDiff.comp ofLpCLE.contDiff))
  have hΨ_inv : ContDiff ℝ ∞ Ψ_equiv.symm :=
    toLpCLE.contDiff.comp (contDiff_pi.mpr fun j ↦
      he1d_symm_smooth.comp ((ContinuousLinearMap.proj j).contDiff.comp ofLpCLE.contDiff))
  let Ψ : Vec d ≃ₘ^∞⟮𝓘(ℝ, Vec d), 𝓘(ℝ, Vec d)⟯ Vec d :=
    Diffeomorph.mk Ψ_equiv hΨ_to.contMDiff hΨ_inv.contMDiff
  refine ⟨Ψ, ?_, ?_, ?_⟩
  · rw [mem_diffZero_iff]
    intro x
    let D_mat : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal fun j : Fin d ↦ w (x j)
    let A : Vec d →ₗ[ℝ] Vec d := (fderiv ℝ Ψ x).toLinearMap
    let eCLE : Vec d ≃ₗ[ℝ] (Fin d → ℝ) := ofLpCLE.toLinearEquiv
    have hfd_apply : ∀ v : Vec d, fderiv ℝ Ψ x v =
        toLpCLE (fun j : Fin d ↦ w (x j) * ofLpCLE v j) := by
      intro v
      have hcomp : HasFDerivAt (fun z : Vec d ↦ toLpCLE (fun j : Fin d ↦ e1d (ofLpCLE z j)))
          (toLpCLE.toContinuousLinearMap.comp
            (ContinuousLinearMap.pi fun j : Fin d ↦
              (ContinuousLinearMap.toSpanSingleton ℝ (w (x j))).comp
                ((ContinuousLinearMap.proj j).comp ofLpCLE.toContinuousLinearMap))) x := by
        refine toLpCLE.hasFDerivAt.comp x (hasFDerivAt_pi.mpr fun j ↦ ?_)
        have hj1 : HasFDerivAt e1d
            (ContinuousLinearMap.toSpanSingleton ℝ (w (x j))) (ofLpCLE x j) :=
          (hg_deriv (ofLpCLE x j)).hasFDerivAt
        exact hj1.comp x
          ((ContinuousLinearMap.proj j).comp ofLpCLE.toContinuousLinearMap).hasFDerivAt
      have hψ_eq : (Ψ : Vec d → Vec d) = fun z ↦ toLpCLE (fun j : Fin d ↦ e1d (ofLpCLE z j)) := rfl
      rw [hψ_eq, hcomp.fderiv]
      ext j
      simp [toLpCLE, ofLpCLE, mul_comm]
    have hconj : eCLE.conj A = Matrix.toLin' D_mat := by
      refine LinearMap.ext fun u ↦ funext fun j ↦ ?_
      change ofLpCLE (fderiv ℝ Ψ x (toLpCLE u)) j = (Matrix.toLin' D_mat u) j
      rw [hfd_apply, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
      simp [ofLpCLE, toLpCLE]
    have hdet_conj : LinearMap.det (eCLE.conj A) = ∏ j : Fin d, w (x j) := by
      rw [hconj, LinearMap.det_toLin', Matrix.det_diagonal]
    have hdet_eq : LinearMap.det A = ∏ j : Fin d, w (x j) := by
      rw [← LinearMap.det_conj A eCLE]
      exact hdet_conj
    change 0 < LinearMap.det A
    rw [hdet_eq]
    exact Finset.prod_pos fun j _ ↦ hw_pos (x j)
  · intro idx x hx j
    have hψj : Ψ x j = e1d (x j) := rfl
    rw [hψj]
    have h1 := hx j
    simp only [cubeCenter, WithLp.ofLp_toLp] at h1 ⊢
    exact hg_contract (idx j) (x j) h1
  · intro x
    have hcoord : supVecNorm (Ψ x) ≤ ‖x‖ + M := by
      refine (supVecNorm_le_iff _ (by positivity)).mpr fun j ↦ ?_
      have hψj : Ψ x j = e1d (x j) := rfl
      rw [hψj]
      by_cases hlo : x j ≤ -M
      · rw [hg_le_negM _ hlo]
        linarith [(abs_apply_le_supVecNorm x j).trans (supVecNorm_le_norm x), hM.le]
      · by_cases hhi : M ≤ x j
        · rw [hg_ge_M _ hhi]
          linarith [(abs_apply_le_supVecNorm x j).trans (supVecNorm_le_norm x), hM.le]
        · push Not at hlo hhi
          have h1 : e1d (-M) ≤ e1d (x j) := hg_mono.monotone hlo.le
          have h2 : e1d (x j) ≤ e1d M := hg_mono.monotone hhi.le
          rw [hg_le_negM (-M) le_rfl] at h1
          rw [hg_M] at h2
          rw [abs_le]
          constructor <;> linarith [norm_nonneg x]
    exact (norm_le_sqrt_mul_supVecNorm (Ψ x)).trans
      (mul_le_mul_of_nonneg_left hcoord (Real.sqrt_nonneg d))

/-- **Brenier–Gangbo $L^p$ density** (`root.tex:935`, citing `\cite{Brenier2003Approximation}`):
for $d \ge 2$ and $1 \le p < \infty$, the group $\mathrm{Diff}_0(\mathbb{R}^d)$ of smooth
orientation-preserving diffeomorphisms is dense in $C(\Omega, \mathbb{R}^d)$ with respect to the
$L^p(\Omega)$ norm on any compact domain $\Omega \subset \mathbb{R}^d$. -/
theorem exists_diffZero_lp_approx_of_continuousOn {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp : 1 ≤ p)
    {Ω : Set (Vec d)} (hΩ : IsCompact Ω) {F : Vec d → Vec d} (hF : ContinuousOn F Ω)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Φ ∈ DiffZero d ∞,
      (∫ x in Ω, (supVecNorm (F x - Φ x)) ^ p) ^ (1 / p) ≤ ε := by
  classical
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hinvp_pos : 0 < 1 / p := one_div_pos.mpr hp_pos
  rcases eq_or_ne (volume Ω) 0 with hvol0 | hvol_ne0
  · refine ⟨Diffeomorph.refl 𝓘(ℝ, Vec d) (Vec d) ∞, one_mem_diffZero d, ?_⟩
    rw [Measure.restrict_eq_zero.mpr hvol0, integral_zero_measure, Real.zero_rpow hinvp_pos.ne']
    exact hε.le
  have hvol_lt_top : volume Ω < ⊤ := hΩ.measure_lt_top
  let V_Ω : ℝ := (volume Ω).toReal
  have hV_pos : 0 < V_Ω := ENNReal.toReal_pos hvol_ne0 hvol_lt_top.ne
  obtain ⟨R₀, hR₀⟩ := hΩ.isBounded.subset_closedBall (0 : Vec d)
  let M : ℝ := max R₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hΩ_ball : ∀ x ∈ Ω, ‖x‖ ≤ M := fun x hx ↦ by
    have hxB := Metric.closedBall_subset_closedBall (le_max_left R₀ 1) (hR₀ hx)
    rwa [Metric.mem_closedBall, dist_zero_right] at hxB
  have hΩ_cube : ∀ x ∈ Ω, ∀ j : Fin d, |x j| ≤ M := fun x hx j ↦
    (abs_apply_le_supVecNorm x j).trans ((supVecNorm_le_norm x).trans (hΩ_ball x hx))
  let η : ℝ := ε / (4 * (V_Ω ^ (1 / p) + 1))
  have hη_pos : 0 < η := div_pos hε (by positivity)
  obtain ⟨δ_uc, hδ_uc_pos, huc_bound⟩ :=
    Metric.uniformContinuousOn_iff.mp (hΩ.uniformContinuousOn_of_continuous hF) η hη_pos
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * Real.sqrt d * M / δ_uc)
  let N : ℕ := max N₀ 1
  have hN_ge1 : 1 ≤ N := le_max_right N₀ 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_ge1
  let eIdx : Fin (N ^ d) ≃ (Fin d → Fin N) := (Fintype.equivFinOfCardEq (by simp)).symm
  let a : Fin (N ^ d) → Vec d := fun k ↦ cubeCenter M (eIdx k)
  let raw : Fin (N ^ d) → Vec d := fun k ↦
    if h : (Ω ∩ cubeBox M 0 (eIdx k)).Nonempty then F h.choose else 0
  obtain ⟨c, hc_inj, hc_avoid, hc_close⟩ :=
    exists_distinct_targets (by omega) (N ^ d) raw (Finset.univ.image a) hη_pos
  obtain ⟨r_ball, R_sup, hr_ball_pos, hR_sup_pos, Φ_trans, hΦ_trans_mem, hΦ_ball, hΦ_supp⟩ :=
    exists_diffZero_transport_balls hd (N ^ d) a c
      ((cubeCenter_injective hM_pos hN_ge1).comp eIdx.injective) hc_inj
      (fun i j heq ↦ hc_avoid j (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, heq⟩)) hη_pos
  obtain ⟨M_F₀, hM_F₀⟩ := hΩ.exists_bound_of_continuousOn hF.norm
  let B_err : ℝ := max M_F₀ 0 + R_sup + Real.sqrt d * (2 * M) + 1
  have hB_err_pos : 0 < B_err := by positivity
  let θ_target : ℝ := min (1 / 2) (ε ^ p / (4 * (d : ℝ) * (2 * M) ^ d * (B_err ^ p + 1)))
  have hθ_pos : 0 < θ_target := lt_min (by norm_num) (by positivity)
  have hθ_half : θ_target ≤ 1 / 2 := min_le_left _ _
  let r_target : ℝ := min (r_ball / (Real.sqrt d + 1)) (((1 - θ_target) * (M / (N : ℝ))) / 2)
  have hr_target_pos : 0 < r_target := by
    have h1 : 0 < (1 - θ_target) * (M / (N : ℝ)) := by
      have : 0 < 1 - θ_target := by linarith
      positivity
    exact lt_min (by positivity) (half_pos h1)
  have hr_target_lt : r_target < (1 - θ_target) * (M / (N : ℝ)) :=
    (min_le_right _ _).trans_lt (half_lt_self (mul_pos (by linarith) (div_pos hM_pos hN_pos)))
  obtain ⟨Ψ_grid, hΨ_grid_mem, hΨ_contract, hΨ_norm⟩ :=
    exists_diffZero_contract_cubeGrid hN_ge1 hM_pos hθ_pos hθ_half hr_target_pos hr_target_lt
  let Φ := Φ_trans * Ψ_grid
  have hΦ_mem : Φ ∈ DiffZero d ∞ := mul_mem_diffZero hΦ_trans_mem hΨ_grid_mem
  let U_inner : Set (Vec d) := ⋃ k : Fin (N ^ d), cubeBox M θ_target (eIdx k)
  have hbox_meas : ∀ k : Fin (N ^ d), MeasurableSet (cubeBox M θ_target (eIdx k)) := fun k ↦ by
    rw [cubeBox_eq_preimage_Icc]
    exact measurableSet_Icc.preimage (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable
  have hU_meas : MeasurableSet U_inner := MeasurableSet.iUnion hbox_meas
  have hΦ_cube : ∀ k : Fin (N ^ d), ∀ x ∈ cubeBox M θ_target (eIdx k),
      supVecNorm (Φ x - c k) ≤ η := by
    intro k x hx
    change supVecNorm (Φ_trans (Ψ_grid x) - c k) ≤ η
    refine hΦ_ball k (Ψ_grid x) ?_
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsup : supVecNorm (Ψ_grid x - a k) ≤ r_target :=
      (supVecNorm_le_iff _ hr_target_pos.le).mpr (hΨ_contract (eIdx k) x hx)
    have hr_le : r_target ≤ r_ball / (Real.sqrt d + 1) := min_le_left _ _
    have h1 := (le_div_iff₀ (by positivity : 0 < Real.sqrt d + 1)).mp hr_le
    calc ‖Ψ_grid x - a k‖ ≤ Real.sqrt d * supVecNorm (Ψ_grid x - a k) :=
          norm_le_sqrt_mul_supVecNorm _
      _ ≤ Real.sqrt d * r_target := mul_le_mul_of_nonneg_left hsup (Real.sqrt_nonneg d)
      _ ≤ (Real.sqrt d + 1) * r_target := by nlinarith [hr_target_pos]
      _ ≤ r_ball := by linarith
  have hΩ_cover : Ω ⊆ ⋃ k : Fin (N ^ d), cubeBox M 0 (eIdx k) := by
    intro x hx
    have hstep : 0 < 2 * M / (N : ℝ) := div_pos (by linarith) hN_pos
    have hex_j : ∀ j : Fin d, ∃ idx : Fin N,
        |x j - cubeCenter M (fun _ ↦ idx) j| ≤ (1 - 0) * (M / (N : ℝ)) := by
      intro j
      have hx_b := hΩ_cube x hx j
      let rawIdx := min (N - 1) ⌊(x j + M) / (2 * M / (N : ℝ))⌋₊
      have hraw_lt : rawIdx < N :=
        Nat.lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hN_ge1 zero_lt_one)
      refine ⟨⟨rawIdx, hraw_lt⟩, ?_⟩
      simp only [cubeCenter, WithLp.ofLp_toLp, sub_zero, one_mul, rawIdx]
      rw [abs_le]
      by_cases htop : ⌊(x j + M) / (2 * M / (N : ℝ))⌋₊ ≤ N - 1
      · rw [min_eq_right htop]
        have hnonneg : 0 ≤ (x j + M) / (2 * M / (N : ℝ)) :=
          div_nonneg (by linarith [(abs_le.mp hx_b).1, hM_pos]) hstep.le
        have h1 := (le_div_iff₀ hstep).mp (Nat.floor_le hnonneg)
        have h2 := (div_lt_iff₀ hstep).mp (Nat.lt_floor_add_one ((x j + M) / (2 * M / (N : ℝ))))
        have hhalf : (1 / 2 : ℝ) * (2 * M / (N : ℝ)) = M / (N : ℝ) := by ring
        constructor <;> linarith
      · push Not at htop
        rw [min_eq_left (le_of_lt htop), Nat.cast_sub hN_ge1]
        have hnonneg : 0 ≤ (x j + M) / (2 * M / (N : ℝ)) :=
          div_nonneg (by linarith [(abs_le.mp hx_b).1, hM_pos]) hstep.le
        have hge_N : (N : ℝ) ≤ (x j + M) / (2 * M / (N : ℝ)) := by
          have hsucc : N ≤ ⌊(x j + M) / (2 * M / (N : ℝ))⌋₊ := by omega
          exact (Nat.cast_le.mpr hsucc).trans (Nat.floor_le hnonneg)
        have h1 := (le_div_iff₀ hstep).mp hge_N
        have h2 : (N : ℝ) * (2 * M / (N : ℝ)) = 2 * M := mul_div_cancel₀ _ hN_pos.ne'
        have h3 : ((N : ℝ) - 1 + 1 / 2) * (2 * M / (N : ℝ)) = 2 * M - M / (N : ℝ) := by
          ring_nf at h2 ⊢; linarith
        constructor <;> linarith [(abs_le.mp hx_b).2]
    choose idx hidx using hex_j
    refine mem_iUnion.mpr ⟨eIdx.symm idx, fun j ↦ ?_⟩
    convert hidx j using 2
    simp [cubeCenter]
  have herr_inner : ∀ x ∈ Ω ∩ U_inner, supVecNorm (F x - Φ x) ≤ 3 * η := by
    rintro x ⟨hxΩ, hxU⟩
    obtain ⟨k, hxk⟩ := mem_iUnion.mp hxU
    have hxk0 : x ∈ cubeBox M 0 (eIdx k) := fun j ↦ by
      have h1 := hxk j; have hnn : 0 ≤ M / (N : ℝ) := div_nonneg hM_pos.le hN_pos.le; nlinarith
    have hne_k : (Ω ∩ cubeBox M 0 (eIdx k)).Nonempty := ⟨x, hxΩ, hxk0⟩
    have hdist_uc : dist x hne_k.choose < δ_uc := by
      rw [dist_eq_norm]
      have hsup_diff : supVecNorm (x - hne_k.choose) ≤ 2 * (M / (N : ℝ)) := by
        refine (supVecNorm_le_iff _ (by positivity)).mpr fun j ↦ ?_
        rw [WithLp.ofLp_sub]
        have h1 := hxk0 j; have h2 := hne_k.choose_spec.2 j
        simp only [sub_zero, one_mul, Pi.sub_apply] at h1 h2 ⊢
        have htri : |x j - hne_k.choose j| ≤
            |x j - cubeCenter M (eIdx k) j| + |hne_k.choose j - cubeCenter M (eIdx k) j| := by
          rw [abs_sub_comm (hne_k.choose j), ← sub_add_sub_cancel (x j) (cubeCenter M (eIdx k) j)]
          exact abs_add_le _ _
        linarith
      have hN_gt : 2 * Real.sqrt d * M / δ_uc < (N : ℝ) :=
        hN₀.trans_le (Nat.cast_le.mpr (le_max_left N₀ 1))
      calc ‖x - hne_k.choose‖ ≤ Real.sqrt d * supVecNorm (x - hne_k.choose) :=
            norm_le_sqrt_mul_supVecNorm _
        _ ≤ Real.sqrt d * (2 * (M / (N : ℝ))) :=
            mul_le_mul_of_nonneg_left hsup_diff (Real.sqrt_nonneg d)
        _ = (2 * Real.sqrt d * M) / (N : ℝ) := by ring
        _ < δ_uc := by
            rw [div_lt_iff₀ hN_pos]; have h1 := (div_lt_iff₀ hδ_uc_pos).mp hN_gt; linarith
    have hF_close : supVecNorm (F x - raw k) ≤ η := by
      have hraw_eq : raw k = F hne_k.choose := by simp [raw, hne_k]
      rw [hraw_eq]
      have h1 := huc_bound x hxΩ hne_k.choose hne_k.choose_spec.1 hdist_uc
      rw [dist_eq_norm] at h1
      exact (supVecNorm_le_norm _).trans h1.le
    calc supVecNorm (F x - Φ x)
        ≤ supVecNorm (F x - raw k) + supVecNorm (raw k - c k) + supVecNorm (c k - Φ x) := by
          have h1 : F x - Φ x = (F x - raw k) + (raw k - c k) + (c k - Φ x) := by abel
          rw [h1, supVecNorm_def, supVecNorm_def, supVecNorm_def, supVecNorm_def]
          simp only [WithLp.ofLp_add]
          exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ η + η + η := by
          rw [← neg_sub (c k) (raw k), supVecNorm_neg, ← neg_sub (Φ x) (c k), supVecNorm_neg]
          linarith [hc_close k, hΦ_cube k x hxk]
      _ = 3 * η := by ring
  have herr_outer : ∀ x ∈ Ω \ U_inner, supVecNorm (F x - Φ x) ≤ B_err := by
    rintro x ⟨hxΩ, _⟩
    have hFx : ‖F x‖ ≤ max M_F₀ 0 := by
      have h1 := hM_F₀ x hxΩ; rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
      exact h1.trans (le_max_left M_F₀ 0)
    have hΨx : ‖Ψ_grid x‖ ≤ Real.sqrt d * (2 * M) := by
      have h1 := hΨ_norm x
      have h2 := hΩ_ball x hxΩ
      nlinarith [Real.sqrt_nonneg d]
    have hΦx : ‖Φ x‖ ≤ R_sup + Real.sqrt d * (2 * M) := by
      change ‖Φ_trans (Ψ_grid x)‖ ≤ R_sup + Real.sqrt d * (2 * M)
      by_cases hyR : Ψ_grid x ∈ Metric.closedBall (0 : Vec d) R_sup
      · have hΦR : ‖Φ_trans (Ψ_grid x)‖ ≤ R_sup := by
          by_contra hgt; push Not at hgt
          have hnot : Φ_trans (Ψ_grid x) ∉ Metric.closedBall (0 : Vec d) R_sup := by
            rw [Metric.mem_closedBall, dist_zero_right, not_le]; exact hgt
          have hinv := Φ_trans.injective (hΦ_supp (Φ_trans (Ψ_grid x)) hnot)
          rw [hinv] at hnot
          exact hnot hyR
        nlinarith [Real.sqrt_nonneg d, hM_pos]
      · rw [hΦ_supp (Ψ_grid x) hyR]
        linarith [hR_sup_pos]
    calc supVecNorm (F x - Φ x) ≤ ‖F x - Φ x‖ := supVecNorm_le_norm _
      _ ≤ ‖F x‖ + ‖Φ x‖ := norm_sub_le _ _
      _ ≤ B_err := by dsimp only [B_err]; linarith
  have houter_vol : (volume (Ω \ U_inner)).toReal ≤ (2 * M) ^ d * ((d : ℝ) * θ_target) := by
    have hsub_union : Ω \ U_inner ⊆
        ⋃ k : Fin (N ^ d), cubeBox M 0 (eIdx k) \ cubeBox M θ_target (eIdx k) := by
      rintro x ⟨hxΩ, hxU⟩
      obtain ⟨k, hxk0⟩ := mem_iUnion.mp (hΩ_cover hxΩ)
      refine mem_iUnion.mpr ⟨k, hxk0, fun hxkθ ↦ hxU (mem_iUnion.mpr ⟨k, hxkθ⟩)⟩
    have hbox0_lt : ∀ k : Fin (N ^ d), volume (cubeBox M 0 (eIdx k)) < ⊤ := fun k ↦ by
      rw [cubeBox_eq_preimage_Icc]
      have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin d)
      rw [hmp.measure_preimage_emb (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding]
      exact isCompact_Icc.measure_lt_top
    have hvol_le : volume (Ω \ U_inner) ≤
        ∑ k : Fin (N ^ d), volume (cubeBox M 0 (eIdx k) \ cubeBox M θ_target (eIdx k)) :=
      (measure_mono hsub_union).trans (measure_iUnion_fintype_le (μ := volume) _)
    have hsum_lt_top :
        (∑ k : Fin (N ^ d), volume (cubeBox M 0 (eIdx k) \ cubeBox M θ_target (eIdx k))) < ⊤ :=
      ENNReal.sum_lt_top.mpr fun k _ ↦ (measure_mono Set.sdiff_subset).trans_lt (hbox0_lt k)
    have htoReal_le := ENNReal.toReal_mono hsum_lt_top.ne hvol_le
    rw [ENNReal.toReal_sum (fun k _ ↦ ((measure_mono Set.sdiff_subset).trans_lt (hbox0_lt k)).ne)]
      at htoReal_le
    have hdiff_k : ∀ k : Fin (N ^ d),
        (volume (cubeBox M 0 (eIdx k) \ cubeBox M θ_target (eIdx k))).toReal ≤
          (2 * (M / (N : ℝ))) ^ d * ((d : ℝ) * θ_target) := by
      intro k
      have hsub_k : cubeBox M θ_target (eIdx k) ⊆ cubeBox M 0 (eIdx k) := fun x hx j ↦ by
        have h1 := hx j; have hnn : 0 ≤ M / (N : ℝ) := div_nonneg hM_pos.le hN_pos.le; nlinarith
      have hbox_lt : volume (cubeBox M θ_target (eIdx k)) < ⊤ :=
        (measure_mono hsub_k).trans_lt (hbox0_lt k)
      rw [MeasureTheory.measure_sdiff hsub_k (hbox_meas k).nullMeasurableSet hbox_lt.ne,
        ENNReal.toReal_sub_of_le (measure_mono hsub_k) (hbox0_lt k).ne,
        volume_cubeBox hM_pos.le zero_le_one hN_ge1,
        volume_cubeBox hM_pos.le (by linarith) hN_ge1]
      simp only [sub_zero]
      have hpow_eq : (2 * (1 - θ_target) * (M / (N : ℝ))) ^ d =
          (2 * (M / (N : ℝ))) ^ d * (1 - θ_target) ^ d := by rw [← mul_pow]; congr 1; ring
      rw [hpow_eq]
      have hbern : 1 - (d : ℝ) * θ_target ≤ (1 - θ_target) ^ d := by
        simpa [sub_eq_add_neg] using one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -θ_target) d
      have hbase_nn : 0 ≤ (2 * (M / (N : ℝ))) ^ d := by positivity
      nlinarith
    have hsum_bound := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hdiff_k k
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_bound
    have hprod_eq : ((N ^ d : ℕ) : ℝ) * ((2 * (M / (N : ℝ))) ^ d * ((d : ℝ) * θ_target)) =
        (2 * M) ^ d * ((d : ℝ) * θ_target) := by
      rw [Nat.cast_pow, ← mul_assoc, ← mul_pow]; congr 2; field_simp [hN_pos.ne']
    linarith
  let g : Vec d → ℝ := fun x ↦ (supVecNorm (F x - Φ x)) ^ p
  have hg_int : IntegrableOn g Ω volume := by
    dsimp only [g]
    have hcongr : ContinuousOn (fun x ↦ supVecNorm (F x - Φ x) ^ p) Ω ↔
        ContinuousOn (fun x ↦ ‖WithLp.ofLp (F x - Φ x)‖ ^ p) Ω :=
      continuousOn_congr fun x _ ↦ by rw [supVecNorm_def]
    exact (hcongr.mpr ((((PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)).comp_continuousOn
      (hF.sub Φ.continuous.continuousOn)).norm).rpow_const
        (fun _ _ ↦ Or.inr hp_pos.le))).integrableOn_compact hΩ
  let μ : Measure (Vec d) := volume.restrict Ω
  have : IsFiniteMeasure μ := ⟨by simpa [μ] using hvol_lt_top⟩
  have hsplit : ∫ x in Ω, g x = (∫ x in U_inner, g x ∂μ) + (∫ x in U_innerᶜ, g x ∂μ) :=
    (MeasureTheory.integral_add_compl hU_meas hg_int).symm
  have hint_inner : ∫ x in U_inner, g x ∂μ ≤ V_Ω * (3 * η) ^ p := by
    have hae : ∀ᵐ x ∂μ.restrict U_inner, g x ≤ (3 * η) ^ p := by
      rw [ae_restrict_iff' hU_meas, ae_restrict_iff' hΩ.measurableSet]
      exact Filter.Eventually.of_forall fun x hxΩ hxU ↦
        Real.rpow_le_rpow (supVecNorm_nonneg _) (herr_inner x ⟨hxΩ, hxU⟩) hp_pos.le
    have hμ_le : (μ U_inner).toReal ≤ V_Ω := by
      simpa [μ, V_Ω] using
        ENNReal.toReal_mono (measure_ne_top μ Set.univ) (measure_mono (subset_univ U_inner))
    calc ∫ x in U_inner, g x ∂μ ≤ ∫ _ in U_inner, (3 * η) ^ p ∂μ :=
          MeasureTheory.integral_mono_ae hg_int.integrable.restrict (integrable_const _) hae
      _ = (μ U_inner).toReal * (3 * η) ^ p := by simp [Measure.real]
      _ ≤ V_Ω * (3 * η) ^ p := mul_le_mul_of_nonneg_right hμ_le (by positivity)
  have hint_outer : ∫ x in U_innerᶜ, g x ∂μ ≤ (volume (Ω \ U_inner)).toReal * B_err ^ p := by
    have hae : ∀ᵐ x ∂μ.restrict U_innerᶜ, g x ≤ B_err ^ p := by
      rw [ae_restrict_iff' hU_meas.compl, ae_restrict_iff' hΩ.measurableSet]
      exact Filter.Eventually.of_forall fun x hxΩ hxU ↦
        Real.rpow_le_rpow (supVecNorm_nonneg _) (herr_outer x ⟨hxΩ, hxU⟩) hp_pos.le
    calc ∫ x in U_innerᶜ, g x ∂μ ≤ ∫ _ in U_innerᶜ, B_err ^ p ∂μ :=
          MeasureTheory.integral_mono_ae hg_int.integrable.restrict (integrable_const _) hae
      _ = (μ U_innerᶜ).toReal * B_err ^ p := by simp [Measure.real]
      _ = (volume (Ω \ U_inner)).toReal * B_err ^ p := by
          simp only [μ, Measure.restrict_apply hU_meas.compl, ← Set.sdiff_eq, Set.inter_comm]
  have hterm1 : V_Ω * (3 * η) ^ p ≤ (3 / 4 : ℝ) * ε ^ p := by
    have hη_le : 3 * η ≤ (3 / 4 : ℝ) * (ε / V_Ω ^ (1 / p)) := by
      calc 3 * η = 3 * ε / (4 * (V_Ω ^ (1 / p) + 1)) := by dsimp only [η]; ring
        _ ≤ 3 * ε / (4 * V_Ω ^ (1 / p)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
        _ = (3 / 4 : ℝ) * (ε / V_Ω ^ (1 / p)) := by ring
    have hpow1 := Real.rpow_le_rpow (by positivity) hη_le hp_pos.le
    conv_rhs at hpow1 =>
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.div_rpow hε.le (Real.rpow_nonneg hV_pos.le _),
        ← Real.rpow_mul hV_pos.le, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    have h34 : (3 / 4 : ℝ) ^ p ≤ (3 / 4 : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num) hp
    calc V_Ω * (3 * η) ^ p ≤ V_Ω * ((3 / 4 : ℝ) ^ p * (ε ^ p / V_Ω)) :=
          mul_le_mul_of_nonneg_left hpow1 hV_pos.le
      _ = (3 / 4 : ℝ) ^ p * ε ^ p := by field_simp [hV_pos.ne']
      _ ≤ (3 / 4 : ℝ) * ε ^ p := mul_le_mul_of_nonneg_right h34 (by positivity)
  have hterm2 : (volume (Ω \ U_inner)).toReal * B_err ^ p ≤ (1 / 4 : ℝ) * ε ^ p := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmul : θ_target * (4 * (d : ℝ) * (2 * M) ^ d * (B_err ^ p + 1)) ≤ ε ^ p :=
      (le_div_iff₀ (by positivity : 0 < 4 * (d : ℝ) * (2 * M) ^ d * (B_err ^ p + 1))).mp
        (min_le_right _ _)
    calc (volume (Ω \ U_inner)).toReal * B_err ^ p
        ≤ ((2 * M) ^ d * ((d : ℝ) * θ_target)) * B_err ^ p :=
          mul_le_mul_of_nonneg_right houter_vol (by positivity)
      _ ≤ ((2 * M) ^ d * ((d : ℝ) * θ_target)) * (B_err ^ p + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (θ_target * (4 * (d : ℝ) * (2 * M) ^ d * (B_err ^ p + 1))) / 4 := by ring
      _ ≤ ε ^ p / 4 := div_le_div_of_nonneg_right hmul (by norm_num)
      _ = (1 / 4 : ℝ) * ε ^ p := by ring
  refine ⟨Φ, hΦ_mem, ?_⟩
  have htot : ∫ x in Ω, g x ≤ ε ^ p := by linarith
  calc (∫ x in Ω, g x) ^ (1 / p) ≤ (ε ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow
          (MeasureTheory.integral_nonneg fun _ ↦ Real.rpow_nonneg (supVecNorm_nonneg _) _)
          htot hinvp_pos.le
    _ = ε := by rw [← Real.rpow_mul hε.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one]


end Papers.arxiv_2312_12903
