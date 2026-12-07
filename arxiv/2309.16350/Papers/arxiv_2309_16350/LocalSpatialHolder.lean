module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Manfredini, Stefano Pagliarani,
   Sergio Polidoro, "Intrinsic H\"older spaces for fractional kinetic operators",
   arXiv:2309.16350 (v2), https://arxiv.org/abs/2309.16350, DOI:
   https://doi.org/10.1007/s00028-025-01062-0. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_16350.LocalFlowTaylorExt

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Topology.Compactness.Compact

/-!
# Local Spatial Hölder Regularity for $\alpha \in (0, 1 + \vartheta]$ via Connecting Maps

Exports geometric thickening/connecting trajectory step bounds (`exists_compact_thickening_loc`,
`connectMap_step_bounds_loc`), proves the local four-step commutator estimate
`local_four_step_diff_le`, and establishes local spatial Hölder bounds for $\alpha \in (0, 1 +
\vartheta]$ in the general inhomogeneous norm (`local_holder_x_of_le_one_add_theta`), the
homogeneous $B_{11}=B_{21}=B_{22}=0$ seminorm (`local_holder_x_homogeneous_of_le_one_add_theta`),
and the homogeneous Galilean seminorm (`local_holder_x_galilean_of_le_one_add_theta`) for
`arXiv:2309.16350v2` under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_16350

open Finset Filter KineticTransport Metric Set Topology
open scoped NNReal

variable {d : ℕ}

/-! ### 1. Shared Trajectory, Thickening, and Series Utilities -/

/-- Partial exponential tail bound $\sum_{j \in s} \frac{1}{j!} \le e$. -/
theorem sum_inv_factorial_le_exp_one (s : Finset ℕ) :
    ∑ j ∈ s, (1 / (j.factorial : ℝ)) ≤ Real.exp 1 := by
  have hsub : s ⊆ Finset.range (s.sup id + 1) := fun j hj ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))
  calc ∑ j ∈ s, (1 / (j.factorial : ℝ))
    _ ≤ ∑ j ∈ Finset.range (s.sup id + 1), (1 / (j.factorial : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ = ∑ j ∈ Finset.range (s.sup id + 1), (1 : ℝ) ^ j / (j.factorial : ℝ) := by simp
    _ ≤ Real.exp 1 := Real.sum_le_exp_of_nonneg zero_le_one _

/-- Rewrites $\sum_{j=1}^n f(j)$ as $\left(\sum_{j=0}^n f(j)\right) - f(0)$. -/
theorem sum_Icc1_eq_sub_zero_loc {n : ℕ} (f : ℕ → ℝ) :
    ∑ j ∈ (Finset.range (n + 1)).filter (fun j ↦ 1 ≤ j), f j =
      (∑ j ∈ Finset.range (n + 1), f j) - f 0 := by
  rw [Finset.sum_range_succ']
  have hfilt : (Finset.range (n + 1)).filter (fun j ↦ 1 ≤ j) =
      (Finset.range n).image Nat.succ := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨j - 1, by omega, by omega⟩, fun ⟨m, hm, h2⟩ ↦ ⟨by omega, by omega⟩⟩
  rw [hfilt, Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ.inj h), add_sub_cancel_right]

/-- Truncated coordinate expansion has Euclidean norm bounded by `‖v‖`. -/
theorem norm_partial_coord_le (v : VecSpace d) (k : ℕ) :
    ‖∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < k), (v.ofLp i) • coordBasis i‖ ≤ ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦ ?_)
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, coordBasis_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
  split_ifs <;> simp [sq_nonneg]

private theorem tsum_pow_div_factorial_le_exp_loc {x : ℝ} (hx : 0 ≤ x) :
    (∑' k : ℕ, x ^ k / (k.factorial : ℝ)) ≤ Real.exp x :=
  Real.tsum_le_of_sum_le (fun _ ↦ by positivity) fun s ↦
    (Finset.sum_le_sum_of_subset_of_nonneg
      (fun k hk ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)))
      (fun _ _ _ ↦ by positivity)).trans (Real.sum_le_exp_of_nonneg hx _)

/-- Uniform norm bound $\|w'(\tau, w)\| \le e^{\|B\|}$ for $\|w\| = 1$ and $0 \le \tau \le 1$. -/
theorem norm_wPrime_le {B : BlockDrift d} {θ τ : ℝ} (hθ : 0 < θ) (hτ0 : 0 ≤ τ)
    (hτ1 : τ ≤ 1) {w : VecSpace d} (hw : ‖w‖ = 1) : ‖wPrime B θ w τ‖ ≤ Real.exp ‖B.toCLM‖ := by
  have hsum : Summable (fun n : ℕ ↦ ‖B.toCLM‖ ^ (n + 2) / ((n + 2).factorial : ℝ)) :=
    (Real.summable_pow_div_factorial ‖B.toCLM‖).comp_injective fun _ _ h ↦ Nat.add_right_cancel h
  have hterm : ∀ n : ℕ, ‖(((-1 : ℝ) ^ n * τ ^ (θ * (n : ℝ))) / ((n + 2).factorial : ℝ)) •
      ((B.toCLM ^ (n + 2)) ((0 : VecSpace d), w))‖ ≤
      ‖B.toCLM‖ ^ (n + 2) / ((n + 2).factorial : ℝ) := fun n ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul, Nat.abs_cast, abs_of_nonneg (Real.rpow_nonneg hτ0 _)]
    have hBp : ‖(B.toCLM ^ (n + 2)) ((0 : VecSpace d), w)‖ ≤ ‖B.toCLM‖ ^ (n + 2) := by
      have hw1 : ‖((0 : VecSpace d), w)‖ ≤ 1 := by
        simp only [Prod.norm_mk, norm_zero, hw, max_eq_right zero_le_one, le_rfl]
      exact ((B.toCLM ^ (n + 2)).le_opNorm _).trans
        (((mul_le_mul_of_nonneg_left hw1 (norm_nonneg _)).trans_eq (mul_one _)).trans
          (norm_pow_le' B.toCLM (by omega)))
    exact (mul_le_mul (div_le_div_of_nonneg_right (Real.rpow_le_one hτ0 hτ1 (by positivity))
      (by positivity)) hBp (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hsum_norm := Summable.of_norm_bounded hsum hterm
  rw [wPrime_def, remainderSeries_def]
  have htail_le :
      (∑' n : ℕ, ‖(((-1 : ℝ) ^ n * τ ^ (θ * (n : ℝ))) / ((n + 2).factorial : ℝ)) •
        ((B.toCLM ^ (n + 2)) ((0 : VecSpace d), w))‖) ≤
      ∑' n : ℕ, ‖B.toCLM‖ ^ (n + 2) / ((n + 2).factorial : ℝ) :=
    hsum_norm.norm.tsum_le_tsum hterm hsum
  refine (norm_snd_le _).trans ((norm_tsum_le_tsum_norm hsum_norm.norm).trans (htail_le.trans ?_))
  have hs := (Real.summable_pow_div_factorial ‖B.toCLM‖).sum_add_tsum_nat_add 2
  have hnn : 0 ≤ ∑ k ∈ Finset.range 2, ‖B.toCLM‖ ^ k / (k.factorial : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  linarith [tsum_pow_div_factorial_le_exp_loc (norm_nonneg B.toCLM)]

/-- Operator exponential displacement bound $\|e^{sA}\xi - \xi\| \le |s| \|A\| e^{\|A\|} \|\xi\|$
for $|s| \le 1$. -/
theorem norm_exp_smul_sub_le {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] (A : W →L[ℝ] W) {s : ℝ} (hs : |s| ≤ 1) (ξ : W) :
    ‖(NormedSpace.exp (s • A)) ξ - ξ‖ ≤ |s| * ‖A‖ * Real.exp ‖A‖ * ‖ξ‖ := by
  have hsum_op : Summable (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ • ((s • A) ^ n)) := by
    refine Summable.of_norm_bounded_eventually_nat (Real.summable_pow_div_factorial ‖s • A‖)
      (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    rw [norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (norm_pow_le' _ hn) (by positivity)
  have hsum_v : Summable (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ • (((s • A) ^ n) ξ)) :=
    (ContinuousLinearMap.apply ℝ W ξ).summable hsum_op
  have hexp : (NormedSpace.exp (s • A)) ξ = ∑' n : ℕ, (n.factorial : ℝ)⁻¹ • (((s • A) ^ n) ξ) := by
    rw [congrFun (NormedSpace.exp_eq_tsum ℝ) (s • A)]
    exact (ContinuousLinearMap.apply ℝ W ξ).map_tsum hsum_op
  have hsplit := hsum_v.sum_add_tsum_nat_add 1
  rw [Finset.sum_range_one] at hsplit; rw [hexp, ← hsplit, show ((0 : ℕ).factorial : ℝ)⁻¹ •
    (((s • A) ^ 0) ξ) = ξ by simp, add_sub_cancel_left]
  have hg : Summable (fun n : ℕ ↦ (|s| * ‖A‖ * ‖ξ‖) * (‖A‖ ^ n / (n.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial ‖A‖).mul_left _
  have hterm : ∀ n : ℕ, ‖((n + 1).factorial : ℝ)⁻¹ • (((s • A) ^ (n + 1)) ξ)‖ ≤
      (|s| * ‖A‖ * ‖ξ‖) * (‖A‖ ^ n / (n.factorial : ℝ)) := fun n ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast, smul_pow,
      smul_apply, norm_smul, Real.norm_eq_abs, abs_pow]
    have hsp : |s| ^ (n + 1) ≤ |s| := by
      rw [pow_succ]; exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg s) hs)
    have hBp : ‖(A ^ (n + 1)) ξ‖ ≤ ‖A‖ * ‖A‖ ^ n * ‖ξ‖ :=
      ((A ^ (n + 1)).le_opNorm ξ).trans
        (mul_le_mul_of_nonneg_right ((norm_pow_le' A (by omega)).trans_eq (pow_succ' _ _))
          (norm_nonneg _))
    have hinv : (((n + 1).factorial : ℝ))⁻¹ ≤ ((n.factorial : ℝ))⁻¹ :=
      inv_anti₀ (by positivity) (Nat.cast_le.mpr (Nat.factorial_le (by omega)))
    exact (mul_le_mul hinv (mul_le_mul hsp hBp (norm_nonneg _) (by positivity))
      (by positivity) (by positivity)).trans_eq (by ring)
  refine (tsum_of_norm_bounded hg.hasSum hterm).trans ?_
  rw [tsum_mul_left]; exact (mul_le_mul_of_nonneg_left (tsum_pow_div_factorial_le_exp_loc
    (norm_nonneg A)) (by positivity)).trans_eq (by ring)

/-- Compact thickening `K₁` with `K ⊆ K₁ ⊆ Ω` capturing a uniform `ℝ × (VecSpace d × VecSpace d)`
neighborhood of radius `ρ > 0` around `K`. -/
theorem exists_compact_thickening_loc {B : BlockDrift d}
    {Ω K : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω) (hK : IsCompact K)
    (hKne : K.Nonempty) (hKΩ : K ⊆ Ω) :
    ∃ (K₁ : Set (KolmogorovGroup B.toCLM)) (ρ : ℝ), 0 < ρ ∧ IsCompact K₁ ∧ K₁.Nonempty ∧
      K ⊆ K₁ ∧ K₁ ⊆ Ω ∧
      ∀ z ∈ K, ∀ q : KolmogorovGroup B.toCLM, dist (z.t, z.ξ) (q.t, q.ξ) ≤ ρ → q ∈ K₁ := by
  let e := homeomorphProdKolmogorovGroup B.toCLM
  have hKc : IsCompact (e '' K) := hK.image e.continuous
  obtain ⟨ρ, hρ, hsub⟩ := hKc.exists_cthickening_subset_open (e.isOpenMap Ω hΩ) (Set.image_mono hKΩ)
  obtain ⟨R, hR⟩ := hKc.isBounded.subset_closedBall (0 : ℝ × (VecSpace d × VecSpace d))
  have hR0 : 0 ≤ R := (dist_nonneg (x := e hKne.some) (y := 0)).trans
    (Metric.mem_closedBall.mp (hR ⟨hKne.some, hKne.some_mem, rfl⟩))
  have hct_sub : Metric.cthickening ρ (e '' K) ⊆ Metric.closedBall 0 (R + ρ) := by
    intro p hp; rw [Metric.mem_cthickening_iff] at hp; rw [Metric.mem_closedBall]
    by_contra hlt; push Not at hlt
    let δ_ex : ℝ := dist p 0 - (R + ρ)
    have hδ_ex : 0 < δ_ex := sub_pos.mpr hlt
    have hlow1 : ENNReal.ofReal ρ < ENNReal.ofReal (ρ + δ_ex) :=
      (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    have hlow2 : ENNReal.ofReal (ρ + δ_ex) ≤ Metric.infEDist p (e '' K) :=
      Metric.le_infEDist.mpr fun y hy ↦ by
        have hyR := Metric.mem_closedBall.mp (hR hy); have htri := dist_triangle p y 0
        rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (by dsimp [δ_ex]; linarith)
    exact not_le.mpr (lt_of_lt_of_le hlow1 hlow2) hp
  refine ⟨e.symm '' Metric.cthickening ρ (e '' K), ρ, hρ,
    ((isCompact_closedBall 0 (R + ρ)).of_isClosed_subset Metric.isClosed_cthickening hct_sub).image
      e.symm.continuous,
    ⟨e.symm (e hKne.some), ⟨e hKne.some, Metric.self_subset_cthickening _ ⟨_, hKne.some_mem, rfl⟩,
      rfl⟩⟩,
    fun z hz ↦ ⟨e z, Metric.self_subset_cthickening _ ⟨z, hz, rfl⟩, e.symm_apply_apply z⟩,
    fun q ⟨p, hp, hpq⟩ ↦ by
      obtain ⟨z, hzΩ, hzp⟩ := hsub hp
      rw [← hpq, ← hzp, e.symm_apply_apply]; exact hzΩ,
    fun z hz q hd ↦ ⟨(q.t, q.ξ), ?_, by rw [homeomorphProdKolmogorovGroup_symm_apply]⟩⟩
  rw [Metric.mem_cthickening_iff]
  refine (iInf₂_le (z.t, z.ξ)
    (⟨z, hz, homeomorphProdKolmogorovGroup_apply B.toCLM z⟩ : (z.t, z.ξ) ∈ e '' K)).trans ?_
  rw [edist_dist, dist_comm]; exact ENNReal.ofReal_le_ofReal hd

private lemma trajZ₂_eq (B : BlockDrift d) (w : VecSpace d) (τ : ℝ)
    (z : KolmogorovGroup B.toCLM) : trajZ₂ B w τ z = expZB B w τ z := rfl

private lemma trajZ₃_eq (B : BlockDrift d) (θ : ℝ) (w : VecSpace d) (τ : ℝ)
    (z : KolmogorovGroup B.toCLM) : trajZ₃ B θ w τ z = expYB B (τ ^ θ) (trajZ₂ B w τ z) := rfl

private lemma trajZ₄_eq (B : BlockDrift d) (θ : ℝ) (w : VecSpace d) (τ : ℝ)
    (z : KolmogorovGroup B.toCLM) : trajZ₄ B θ w τ z = expZB B w (-τ) (trajZ₃ B θ w τ z) := rfl

private lemma trajZ₅_eq (B : BlockDrift d) (θ : ℝ) (w : VecSpace d) (τ : ℝ)
    (z : KolmogorovGroup B.toCLM) :
    trajZ₅ B θ w τ z = expYB B (-(τ ^ θ)) (trajZ₄ B θ w τ z) := rfl

private lemma trajZ₆_eq (B : BlockDrift d) (θ : ℝ) (w : VecSpace d) (τ : ℝ)
    (z : KolmogorovGroup B.toCLM) :
    trajZ₆ B θ w τ z = expZB B (B.B₂₂ w) (-(τ ^ (θ + 1))) (trajZ₅ B θ w τ z) := rfl

/-- Containment and step-size bounds for the entire six-step connecting trajectory inside a compact
thickening `K₁ ⊆ Ω`. -/
theorem connectMap_step_bounds_loc {B : BlockDrift d}
    {Ω K K₁ : Set (KolmogorovGroup B.toCLM)} {ρ δ₁ R_K : ℝ} (hρ : 0 < ρ) (hδ₁ : 0 < δ₁)
    (hK₁Ω : K₁ ⊆ Ω)
    (hthick : ∀ z ∈ K, ∀ q : KolmogorovGroup B.toCLM, dist (z.t, z.ξ) (q.t, q.ξ) ≤ ρ → q ∈ K₁)
    (hξ_bdd : ∀ z ∈ K, ‖z.ξ‖ ≤ R_K) (hR : 0 < R_K) {θ : ℝ} (hθ : 0 < θ)
    {w : VecSpace d} (hw : ‖w‖ = 1) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hτθ_r : τ ^ θ ≤ min (ρ / (2 * (‖B.toCLM‖ * Real.exp ‖B.toCLM‖ * (R_K + 1) + 1))) (δ₁ / 2))
    (hτW_r : τ * (2 + 2 * ‖B.B₂₂‖ + 2 * Real.exp ‖B.toCLM‖) ≤ min (ρ / 4) (δ₁ / 2))
    {h : VecSpace d} (hh_ρ4 : ‖h‖ ≤ ρ / 4) {z : KolmogorovGroup B.toCLM} (hz : z ∈ K)
    (hmap : connectMap B θ w τ z = ⟨z.t, (z.ξ.1 + h, z.ξ.2)⟩) :
    (⟨z.t, (z.ξ.1 + h, z.ξ.2)⟩ : KolmogorovGroup B.toCLM) ∈ Ω ∧
    trajZ₂ B w τ z ∈ K₁ ∧ trajZ₃ B θ w τ z ∈ K₁ ∧ trajZ₄ B θ w τ z ∈ K₁ ∧
    trajZ₅ B θ w τ z ∈ K₁ ∧ trajZ₆ B θ w τ z ∈ K₁ ∧
    trajZ₄ B θ w τ z = expYB B (τ ^ θ) (trajZ₅ B θ w τ z) ∧
    τ ^ θ < δ₁ ∧ τ * ‖w‖ < δ₁ ∧ τ ^ (θ + 1) * ‖B.B₂₂ w‖ < δ₁ ∧
    τ ^ (2 * θ + 1) * ‖wPrime B θ w τ‖ < δ₁ ∧
    (∀ s : ℝ, |s| ≤ τ → ∀ k ≤ d,
      (⟨z.t, (z.ξ.1, z.ξ.2 + s • ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < k),
        (w.ofLp i) • coordBasis i)⟩ : KolmogorovGroup B.toCLM) ∈ K₁) ∧
    (∀ s : ℝ, |s| ≤ τ → ∀ k ≤ d,
      (⟨(trajZ₂ B w τ z).t, ((trajZ₂ B w τ z).ξ.1, (trajZ₂ B w τ z).ξ.2 +
        s • ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < k),
          (w.ofLp i) • coordBasis i)⟩ : KolmogorovGroup B.toCLM) ∈ K₁) ∧
    (∀ s : ℝ, |s| ≤ τ → ∀ k ≤ d,
      (⟨(trajZ₃ B θ w τ z).t, ((trajZ₃ B θ w τ z).ξ.1, (trajZ₃ B θ w τ z).ξ.2 +
        s • ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < k),
          (w.ofLp i) • coordBasis i)⟩ : KolmogorovGroup B.toCLM) ∈ K₁) ∧
    (∀ s : ℝ, |s| ≤ τ ^ (θ + 1) → ∀ k ≤ d,
      (⟨(trajZ₅ B θ w τ z).t, ((trajZ₅ B θ w τ z).ξ.1, (trajZ₅ B θ w τ z).ξ.2 +
        s • ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < k),
          ((B.B₂₂ w).ofLp i) • coordBasis i)⟩ : KolmogorovGroup B.toCLM) ∈ K₁) ∧
    (∀ s : ℝ, |s| ≤ τ ^ (2 * θ + 1) → ∀ k ≤ d,
      (⟨(trajZ₆ B θ w τ z).t, ((trajZ₆ B θ w τ z).ξ.1, (trajZ₆ B θ w τ z).ξ.2 +
        s • ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < k),
          ((wPrime B θ w τ).ofLp i) • coordBasis i)⟩ : KolmogorovGroup B.toCLM) ∈ K₁) := by
  let M_exp : ℝ := ‖B.toCLM‖ * Real.exp ‖B.toCLM‖ * (R_K + 1) + 1
  let W_max : ℝ := 2 + 2 * ‖B.B₂₂‖ + 2 * Real.exp ‖B.toCLM‖
  have hτθ0 : 0 ≤ τ ^ θ := Real.rpow_nonneg hτ0 θ
  have haτθ : |τ ^ θ| = τ ^ θ := abs_of_nonneg hτθ0
  have hMexp1 : 1 ≤ M_exp := by
    dsimp [M_exp]
    linarith [mul_nonneg (mul_nonneg (norm_nonneg B.toCLM) (Real.exp_nonneg ‖B.toCLM‖))
      (by linarith : 0 ≤ R_K + 1)]
  have hMexp_pos : 0 < 2 * M_exp := by linarith
  have hτθ_ρ : τ ^ θ ≤ ρ := (hτθ_r.trans (min_le_left _ _)).trans
    ((div_le_iff₀ hMexp_pos).mpr (by nlinarith))
  have hτθ_δ₁ : τ ^ θ < δ₁ := lt_of_le_of_lt (hτθ_r.trans (min_le_right _ _)) (half_lt_self hδ₁)
  have hτ_ρ : τ * W_max ≤ ρ / 4 := hτW_r.trans (min_le_left _ _)
  have hτ_δ₁ : τ * W_max < δ₁ := lt_of_le_of_lt (hτW_r.trans (min_le_right _ _)) (half_lt_self hδ₁)
  have h1W : (1 : ℝ) ≤ W_max := by
    dsimp [W_max]; linarith [norm_nonneg B.B₂₂, Real.exp_pos ‖B.toCLM‖]
  have hsub_mem : ∀ (q : KolmogorovGroup B.toCLM) (v : VecSpace d) (s_max : ℝ),
      |q.t - z.t| ≤ τ ^ θ → ‖q.ξ - z.ξ‖ + s_max * ‖v‖ ≤ ρ →
      ∀ s : ℝ, |s| ≤ s_max → ∀ k ≤ d,
      (⟨q.t, (q.ξ.1, q.ξ.2 + s • ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < k),
        (v.ofLp i) • coordBasis i)⟩ : KolmogorovGroup B.toCLM) ∈ K₁ := by
    intro q v s_max hqt hqξ s hs k _; refine hthick z hz _ ?_
    rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm, max_le_iff]
    refine ⟨abs_sub_comm z.t q.t ▸ hqt.trans hτθ_ρ, ?_⟩
    let vk := ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < k), (v.ofLp i) • coordBasis i
    have hdiff : ((q.ξ.1, q.ξ.2 + s • vk) : VecSpace d × VecSpace d) - z.ξ =
        (q.ξ - z.ξ) + ((0 : VecSpace d), s • vk) := by ext <;> simp; ring
    rw [norm_sub_rev]
    change ‖((q.ξ.1, q.ξ.2 + s • vk) : VecSpace d × VecSpace d) - z.ξ‖ ≤ ρ
    rw [hdiff]; calc ‖(q.ξ - z.ξ) + ((0 : VecSpace d), s • vk)‖
      _ ≤ ‖q.ξ - z.ξ‖ + ‖((0 : VecSpace d), s • vk)‖ := norm_add_le _ _
      _ = ‖q.ξ - z.ξ‖ + |s| * ‖vk‖ := by
          congr 1
          rw [Prod.norm_mk, norm_zero, norm_smul, Real.norm_eq_abs, max_eq_right (by positivity)]
      _ ≤ ‖q.ξ - z.ξ‖ + s_max * ‖v‖ :=
          add_le_add_right (mul_le_mul hs (norm_partial_coord_le v k) (norm_nonneg _)
            (le_trans (abs_nonneg s) hs)) _
      _ ≤ ρ := hqξ
  have hw_b : τ * ‖w‖ ≤ τ * W_max := by rw [hw, mul_one]; nlinarith
  have hm1 := hsub_mem z w τ (by simp [hτθ0]) (by simp; linarith [hw_b, hτ_ρ])
  have hfilt_d : Finset.univ.filter (fun i : Fin d ↦ i.val < d) = Finset.univ :=
    Finset.filter_true_of_mem fun i _ ↦ i.isLt
  have hz₂_mem : trajZ₂ B w τ z ∈ K₁ := by
    have heq : (⟨z.t, (z.ξ.1, z.ξ.2 + τ • ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < d),
        (w.ofLp i) • coordBasis i)⟩ : KolmogorovGroup B.toCLM) = trajZ₂ B w τ z := by
      rw [hfilt_d, sum_coordBasis_repr]; ext <;> simp [trajZ₂_eq]
    rw [← heq]; exact hm1 τ (by simp [abs_of_nonneg hτ0]) d le_rfl
  have hz₂_ξ_dist : ‖(trajZ₂ B w τ z).ξ - z.ξ‖ ≤ τ := by
    have hsp : (trajZ₂ B w τ z).ξ - z.ξ = ((0 : VecSpace d), τ • w) := by
      ext <;> simp [trajZ₂_eq]
    rw [hsp, Prod.norm_mk, norm_zero, norm_smul, Real.norm_of_nonneg hτ0, hw, mul_one,
      max_eq_right hτ0]
  have hm1b := hsub_mem (trajZ₂ B w τ z) w τ (by simp [trajZ₂_eq, hτθ0])
    (by linarith [le_mul_of_one_le_right hτ0 h1W, hw_b, hτ_ρ])
  have hz₃_ξ_dist : ‖(trajZ₃ B θ w τ z).ξ - z.ξ‖ ≤ ρ / 2 + τ := by
    have h32 : (trajZ₃ B θ w τ z).ξ - z.ξ =
        ((NormedSpace.exp ((τ ^ θ) • B.toCLM)) (trajZ₂ B w τ z).ξ - (trajZ₂ B w τ z).ξ) +
          ((0 : VecSpace d), τ • w) := by
      ext <;> simp [trajZ₃_eq, trajZ₂_eq, sub_eq_add_neg, add_assoc]
    have hz₂_norm : ‖(trajZ₂ B w τ z).ξ‖ ≤ R_K + 1 := by
      have hsp : (trajZ₂ B w τ z).ξ = z.ξ + ((0 : VecSpace d), τ • w) := by
        ext <;> simp [trajZ₂_eq]
      have h1 : ‖(trajZ₂ B w τ z).ξ‖ ≤ ‖z.ξ‖ + τ := by
        rw [hsp]; exact (norm_add_le _ _).trans (by
          simp only [Prod.norm_mk, norm_zero, norm_smul, Real.norm_of_nonneg hτ0, hw, mul_one,
            max_eq_right hτ0]; exact le_rfl)
      linarith [hξ_bdd z hz]
    have hexp := norm_exp_smul_sub_le B.toCLM
      (by rw [haτθ]; exact Real.rpow_le_one hτ0 hτ1 hθ.le) (trajZ₂ B w τ z).ξ
    rw [haτθ] at hexp
    have hexp_ρ : τ ^ θ * ‖B.toCLM‖ * Real.exp ‖B.toCLM‖ * ‖(trajZ₂ B w τ z).ξ‖ ≤ ρ / 2 := by
      have h2 : τ ^ θ * (‖B.toCLM‖ * Real.exp ‖B.toCLM‖ * (R_K + 1)) ≤
          (ρ / (2 * M_exp)) * M_exp := by
        refine mul_le_mul (hτθ_r.trans (min_le_left _ _)) ?_ (by positivity) (by positivity)
        dsimp [M_exp]; linarith [mul_nonneg (mul_nonneg (norm_nonneg B.toCLM)
          (Real.exp_nonneg ‖B.toCLM‖)) (by linarith : 0 ≤ R_K + 1)]
      have h3 : (ρ / (2 * M_exp)) * M_exp = ρ / 2 := by
        field_simp [show M_exp ≠ 0 by dsimp [M_exp]; linarith]
      nlinarith [mul_nonneg hτθ0 (mul_nonneg (norm_nonneg B.toCLM) (Real.exp_nonneg ‖B.toCLM‖))]
    rw [h32]; exact (norm_add_le _ _).trans (by
      simp only [Prod.norm_mk, norm_zero, norm_smul, Real.norm_of_nonneg hτ0, hw, mul_one,
        max_eq_right hτ0]; linarith)
  have hm2 := hsub_mem (trajZ₃ B θ w τ z) w τ (by simp [trajZ₃_eq, trajZ₂_eq, haτθ])
    (calc ‖(trajZ₃ B θ w τ z).ξ - z.ξ‖ + τ * ‖w‖
      _ ≤ (ρ / 2 + τ) + τ * W_max := add_le_add hz₃_ξ_dist hw_b
      _ ≤ (ρ / 2 + ρ / 4) + ρ / 4 := add_le_add (add_le_add_right
          ((le_mul_of_one_le_right hτ0 h1W).trans hτ_ρ) (ρ / 2)) hτ_ρ
      _ = ρ := by ring)
  have hz₃_mem : trajZ₃ B θ w τ z ∈ K₁ := by
    have heq : (⟨(trajZ₃ B θ w τ z).t, ((trajZ₃ B θ w τ z).ξ.1, (trajZ₃ B θ w τ z).ξ.2 +
        (0 : ℝ) • ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < 0),
          (w.ofLp i) • coordBasis i)⟩ : KolmogorovGroup B.toCLM) = trajZ₃ B θ w τ z := by
      ext <;> simp
    rw [← heq]; exact hm2 0 (by simp [hτ0]) 0 (Nat.zero_le d)
  have hz₄_mem : trajZ₄ B θ w τ z ∈ K₁ := by
    have heq : (⟨(trajZ₃ B θ w τ z).t, ((trajZ₃ B θ w τ z).ξ.1, (trajZ₃ B θ w τ z).ξ.2 +
        (-τ) • ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < d),
          (w.ofLp i) • coordBasis i)⟩ : KolmogorovGroup B.toCLM) = trajZ₄ B θ w τ z := by
      rw [hfilt_d, sum_coordBasis_repr]; ext <;> simp [trajZ₄_eq]
    rw [← heq]; exact hm2 (-τ) (by simp [abs_of_nonneg hτ0]) d le_rfl
  have hz₆_coord : trajZ₆ B θ w τ z =
      ⟨z.t, (z.ξ.1 + h, z.ξ.2 - (τ ^ (2 * θ + 1)) • wPrime B θ w τ)⟩ := by
    have hc := hmap; rw [connectMap_def, expZB_def] at hc
    have hct := congrArg (fun q : KolmogorovGroup B.toCLM ↦ q.t) hc
    have hcx := congrArg (fun q : KolmogorovGroup B.toCLM ↦ q.ξ.1) hc
    have hcv := congrArg (fun q : KolmogorovGroup B.toCLM ↦ q.ξ.2) hc
    exact KolmogorovGroup.ext hct (Prod.ext hcx (eq_sub_of_add_eq hcv))
  have hz₅_coord : trajZ₅ B θ w τ z =
      ⟨z.t, (z.ξ.1 + h, z.ξ.2 - (τ ^ (2 * θ + 1)) • wPrime B θ w τ +
        (τ ^ (θ + 1)) • (B.B₂₂ w))⟩ := by
    have h6 := hz₆_coord; rw [trajZ₆_eq, expZB_def] at h6
    have h5t := congrArg (fun q : KolmogorovGroup B.toCLM ↦ q.t) h6
    have h5x := congrArg (fun q : KolmogorovGroup B.toCLM ↦ q.ξ.1) h6
    have h5v := congrArg (fun q : KolmogorovGroup B.toCLM ↦ q.ξ.2) h6
    have h5v' := eq_sub_of_add_eq h5v
    rw [neg_smul, sub_neg_eq_add] at h5v'
    exact KolmogorovGroup.ext h5t (Prod.ext h5x h5v')
  have hp_le_τ : ∀ {p : ℝ}, 1 ≤ p → τ ^ p ≤ τ := fun {p} hp ↦
    (Real.rpow_le_rpow_of_exponent_ge' hτ0 hτ1 zero_le_one hp).trans_eq (Real.rpow_one τ)
  have hw'_le : τ ^ (2 * θ + 1) * ‖wPrime B θ w τ‖ ≤ τ * Real.exp ‖B.toCLM‖ :=
    mul_le_mul (hp_le_τ (by linarith)) (norm_wPrime_le hθ hτ0 hτ1 hw) (norm_nonneg _) hτ0
  have hB22_le : τ ^ (θ + 1) * ‖B.B₂₂ w‖ ≤ τ * ‖B.B₂₂‖ :=
    mul_le_mul (hp_le_τ (by linarith)) ((B.B₂₂.le_opNorm w).trans_eq (by rw [hw, mul_one]))
      (norm_nonneg _) hτ0
  have hz₅_ξ_dist : ‖(trajZ₅ B θ w τ z).ξ - z.ξ‖ ≤ ρ / 4 + τ * (‖B.B₂₂‖ + Real.exp ‖B.toCLM‖) := by
    have hdiff : (trajZ₅ B θ w τ z).ξ - z.ξ =
        (h, -((τ ^ (2 * θ + 1)) • wPrime B θ w τ) + (τ ^ (θ + 1)) • (B.B₂₂ w)) := by
      rw [hz₅_coord]; ext <;> simp [sub_eq_add_neg]; ring
    rw [hdiff]
    have h2 : ‖-((τ ^ (2 * θ + 1)) • wPrime B θ w τ) + (τ ^ (θ + 1)) • (B.B₂₂ w)‖ ≤
        τ * (‖B.B₂₂‖ + Real.exp ‖B.toCLM‖) :=
      (norm_add_le _ _).trans (by
        rw [norm_neg, norm_smul, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hτ0 _),
          Real.norm_of_nonneg (Real.rpow_nonneg hτ0 _)]; linarith)
    exact (Prod.norm_mk _ _).le.trans (max_le
      (by linarith [show 0 ≤ τ * (‖B.B₂₂‖ + Real.exp ‖B.toCLM‖) by positivity])
      (by linarith [norm_nonneg h]))
  have hz₅_mem : trajZ₅ B θ w τ z ∈ K₁ := by
    refine hthick z hz _ ?_
    rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm, hz₅_coord, sub_self, abs_zero, max_le_iff]
    refine ⟨hρ.le, ?_⟩
    have hle : τ * (‖B.B₂₂‖ + Real.exp ‖B.toCLM‖) ≤ τ * W_max :=
      mul_le_mul_of_nonneg_left
        (by dsimp [W_max]; linarith [norm_nonneg B.B₂₂, Real.exp_pos ‖B.toCLM‖]) hτ0
    have h5d := hz₅_ξ_dist; rw [hz₅_coord] at h5d
    calc ‖z.ξ - (z.ξ.1 + h, z.ξ.2 - τ ^ (2 * θ + 1) • wPrime B θ w τ + τ ^ (θ + 1) • B.B₂₂ w)‖
      _ = ‖(z.ξ.1 + h, z.ξ.2 - τ ^ (2 * θ + 1) • wPrime B θ w τ + τ ^ (θ + 1) • B.B₂₂ w) - z.ξ‖ :=
          norm_sub_rev _ _
      _ ≤ ρ / 4 + τ * (‖B.B₂₂‖ + Real.exp ‖B.toCLM‖) := h5d
      _ ≤ ρ / 4 + ρ / 4 := add_le_add_right (hle.trans hτ_ρ) _
      _ ≤ ρ := by linarith
  have hm3 := hsub_mem (trajZ₅ B θ w τ z) (B.B₂₂ w) (τ ^ (θ + 1))
    (by rw [hz₅_coord, sub_self, abs_zero]; exact hτθ0)
    (by have : τ * (‖B.B₂₂‖ + Real.exp ‖B.toCLM‖) + τ * ‖B.B₂₂‖ ≤ τ * W_max := by
          rw [← mul_add]; exact mul_le_mul_of_nonneg_left
            (by dsimp [W_max]; linarith [norm_nonneg B.B₂₂, Real.exp_pos ‖B.toCLM‖]) hτ0
        linarith [hz₅_ξ_dist, hB22_le, hτ_ρ])
  have hz₆_mem : trajZ₆ B θ w τ z ∈ K₁ := by
    have heq : (⟨(trajZ₅ B θ w τ z).t, ((trajZ₅ B θ w τ z).ξ.1, (trajZ₅ B θ w τ z).ξ.2 +
        (-(τ ^ (θ + 1))) • ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < d),
          ((B.B₂₂ w).ofLp i) • coordBasis i)⟩ : KolmogorovGroup B.toCLM) =
        trajZ₆ B θ w τ z := by
      rw [hfilt_d, sum_coordBasis_repr]; ext <;> simp [trajZ₆_eq]
    rw [← heq]
    exact hm3 (-(τ ^ (θ + 1))) (by simp [abs_of_nonneg (Real.rpow_nonneg hτ0 _)]) d le_rfl
  have hm4 := hsub_mem (trajZ₆ B θ w τ z) (wPrime B θ w τ) (τ ^ (2 * θ + 1))
    (by rw [hz₆_coord, sub_self, abs_zero]; exact hτθ0)
    (by have h6d : ‖(trajZ₆ B θ w τ z).ξ - z.ξ‖ ≤ ρ / 4 + τ * Real.exp ‖B.toCLM‖ := by
          have hdiff : (trajZ₆ B θ w τ z).ξ - z.ξ =
              (h, -((τ ^ (2 * θ + 1)) • wPrime B θ w τ)) := by
            rw [hz₆_coord]; ext <;> simp [sub_eq_add_neg]
          rw [hdiff]; exact (Prod.norm_mk _ _).le.trans (max_le
            (by linarith [show 0 ≤ τ * Real.exp ‖B.toCLM‖ by positivity])
            (by rw [norm_neg, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hτ0 _)]
                linarith [norm_nonneg h]))
        have : τ * Real.exp ‖B.toCLM‖ + τ * Real.exp ‖B.toCLM‖ ≤ τ * W_max := by
          dsimp [W_max]; nlinarith [norm_nonneg B.B₂₂]
        linarith [hτ_ρ])
  refine ⟨hK₁Ω (hthick z hz _ ?_), hz₂_mem, hz₃_mem, hz₄_mem, hz₅_mem, hz₆_mem,
    by rw [trajZ₅_eq, ← expYB_add, neg_add_cancel, expYB_zero], hτθ_δ₁,
    lt_of_le_of_lt hw_b hτ_δ₁,
    lt_of_le_of_lt (hB22_le.trans (mul_le_mul_of_nonneg_left
      (by dsimp [W_max]; linarith [Real.exp_pos ‖B.toCLM‖]) hτ0)) hτ_δ₁,
    lt_of_le_of_lt (hw'_le.trans (mul_le_mul_of_nonneg_left
      (by dsimp [W_max]; linarith [norm_nonneg B.B₂₂]) hτ0)) hτ_δ₁,
    hm1, hm1b, hm2, hm3, hm4⟩
  rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm, sub_self, abs_zero, max_le_iff]
  have hξd : ((z.ξ.1 + h, z.ξ.2) : VecSpace d × VecSpace d) - z.ξ = (h, 0) := by ext <;> simp
  rw [norm_sub_rev, hξd, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
  exact ⟨hρ.le, by linarith⟩

/-! ### 2. Local Four-Step Commutator Estimate (`local_four_step_diff_le`) -/

/-- Local four-step commutator estimate on a compact `K₁ ⊆ Ω` for `0 < α ≤ 1 + θ`:
$|u(z_5) - u(z)| \le c_4 \|u\|_{C^\alpha(K_1)} \tau^\alpha$, using only the homogeneous
seminorm `localIntrinsicHolderSeminorm`. -/
theorem local_four_step_diff_le {B : BlockDrift d} (hB : B.NonDegenerate)
    {Ω K₁ : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω) (hK₁ : IsCompact K₁)
    (hK₁ne : K₁.Nonempty) (hK₁Ω : K₁ ⊆ Ω) {θ α : ℝ} (hθ : 0 < θ) (hα0 : 0 < α)
    (hα : α ≤ 1 + θ) {u : KolmogorovGroup B.toCLM → ℝ}
    (hu : InLocalIntrinsicHolder B Ω θ α u) {z : KolmogorovGroup B.toCLM}
    {w : VecSpace d} (hw : ‖w‖ = 1) {τ : ℝ} (hτ : 0 < τ)
    (hz₃_mem : trajZ₃ B θ w τ z ∈ K₁) (hz₂_mem : trajZ₂ B w τ z ∈ K₁)
    (hz₄_mem : trajZ₄ B θ w τ z ∈ K₁)
    (hτθ_δ₁ : τ ^ θ < domainExitRadius B Ω K₁)
    (hτw_δ₁ : τ * ‖w‖ < domainExitRadius B Ω K₁)
    (hm1b : ∀ s : ℝ, |s| ≤ τ → ∀ k ≤ d,
      (⟨(trajZ₂ B w τ z).t, ((trajZ₂ B w τ z).ξ.1, (trajZ₂ B w τ z).ξ.2 +
        s • ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < k),
          (w.ofLp i) • coordBasis i)⟩ : KolmogorovGroup B.toCLM) ∈ K₁)
    (hm2 : ∀ s : ℝ, |s| ≤ τ → ∀ k ≤ d,
      (⟨(trajZ₃ B θ w τ z).t, ((trajZ₃ B θ w τ z).ξ.1, (trajZ₃ B θ w τ z).ξ.2 +
        s • ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < k),
          (w.ofLp i) • coordBasis i)⟩ : KolmogorovGroup B.toCLM) ∈ K₁) :
    |u (trajZ₅ B θ w τ z) - u z| ≤
      (2 + 2 * (1 + Real.exp 1) * (Real.sqrt d + 1) ^ (1 + θ)) *
        localIntrinsicHolderSeminorm B Ω K₁ θ α u * τ ^ α := by
  let B_const : ℝ := (Real.sqrt d + 1) ^ (1 + θ)
  have hB1 : 1 ≤ B_const := Real.one_le_rpow (by linarith [Real.sqrt_nonneg d]) (by linarith)
  have hSw_lt : ∑ i : Fin d, |w.ofLp i| < Real.sqrt d + 1 := by
    have := (sum_abs_ofLp_le_sqrt_mul_norm w).trans_eq (by rw [hw, mul_one])
    linarith
  have hSw_rpow : ∀ {β : ℝ}, 0 ≤ β → β ≤ 1 + θ → (∑ i : Fin d, |w.ofLp i|) ^ β ≤ B_const :=
    fun hβ0 hβ1 ↦ (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      hSw_lt.le hβ0).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith [Real.sqrt_nonneg d]) hβ1)
  have hτθ_rpow : ∀ {p : ℝ}, (τ ^ θ) ^ p = τ ^ (θ * p) := fun {_} ↦ by
    rw [← Real.rpow_mul hτ.le]
  let z₂ := trajZ₂ B w τ z
  let z₃ := trajZ₃ B θ w τ z
  let z₄ := trajZ₄ B θ w τ z
  let z₅ := trajZ₅ B θ w τ z
  let J_Y : Finset ℕ := (Finset.range (Nat.ceil (α / θ))).filter (fun j ↦ 1 ≤ j)
  let K_Z : Finset ℕ := (Finset.range (Nat.ceil α)).filter (fun k ↦ 1 ≤ k)
  let I₁ := u z₅ - u z₄ - ∑ j ∈ J_Y, ((-(τ ^ θ)) ^ j / (j.factorial : ℝ)) * iterYBDeriv B j u z₄
  let I₂ := u z₄ - u z₃ - ∑ k ∈ K_Z, ((-τ) ^ k / (k.factorial : ℝ)) * iterZBDeriv B w k u z₃
  let I₃ := u z₃ - u z₂ + ∑ j ∈ J_Y, ((-(τ ^ θ)) ^ j / (j.factorial : ℝ)) * iterYBDeriv B j u z₃
  let I₄ := u z₂ - u z + ∑ k ∈ K_Z, ((-τ) ^ k / (k.factorial : ℝ)) * iterZBDeriv B w k u z₂
  let I₅ := ∑ j ∈ J_Y, ((-(τ ^ θ)) ^ j / (j.factorial : ℝ)) *
    (iterYBDeriv B j u z₄ - iterYBDeriv B j u z₃)
  let I₆ := ∑ k ∈ K_Z, ((-τ) ^ k / (k.factorial : ℝ)) *
    (iterZBDeriv B w k u z₂ - iterZBDeriv B w k u z₃)
  have hdecomp : u z₅ - u z = I₁ + I₂ + I₃ + I₄ + I₅ - I₆ := by
    dsimp only [I₁, I₂, I₃, I₄, I₅, I₆]
    have hY_comb :
        (∑ j ∈ J_Y, (-(τ ^ θ)) ^ j / (j.factorial : ℝ) *
            (iterYBDeriv B j u z₄ - iterYBDeriv B j u z₃)) -
          (∑ j ∈ J_Y, (-(τ ^ θ)) ^ j / (j.factorial : ℝ) * iterYBDeriv B j u z₄) +
          (∑ j ∈ J_Y, (-(τ ^ θ)) ^ j / (j.factorial : ℝ) * iterYBDeriv B j u z₃) = 0 := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun _ _ ↦ by ring
    have hZ_comb :
        (∑ k ∈ K_Z, (-τ) ^ k / (k.factorial : ℝ) * iterZBDeriv B w k u z₂) -
          (∑ k ∈ K_Z, (-τ) ^ k / (k.factorial : ℝ) * iterZBDeriv B w k u z₃) -
          (∑ k ∈ K_Z, (-τ) ^ k / (k.factorial : ℝ) *
            (iterZBDeriv B w k u z₂ - iterZBDeriv B w k u z₃)) = 0 := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_eq_zero fun _ _ ↦ by ring
    linarith
  let M := localIntrinsicHolderSeminorm B Ω K₁ θ α u
  have hM : 0 ≤ M := localIntrinsicHolderSeminorm_nonneg B Ω K₁ θ α u
  have hR : 0 ≤ τ ^ α := Real.rpow_nonneg hτ.le _
  have hz₂_eq : z₂ = expYB B (-(τ ^ θ)) z₃ := by
    simp only [z₃, z₂, trajZ₃_eq, ← expYB_add, add_neg_cancel, expYB_zero]
  have hz_eq : z = expZB B w (-τ) z₂ := by
    simp only [z₂, trajZ₂_eq, ← expZB_add, add_neg_cancel, expZB_zero]
  have hI135 : |I₁| ≤ 1 * M * τ ^ α ∧ |I₃| ≤ 1 * M * τ ^ α ∧
      |I₅| ≤ Real.exp 1 * B_const * M * τ ^ α := by
    by_cases hαθ : α ≤ θ
    · have hJY : J_Y = ∅ := by
        ext j; simp only [J_Y, Finset.mem_filter, Finset.mem_range, Finset.notMem_empty,
          iff_false, not_and, not_le]
        intro _; have : Nat.ceil (α / θ) ≤ 1 :=
          Nat.ceil_le.mpr (by rw [Nat.cast_one, div_le_one hθ]; exact hαθ)
        omega
      obtain ⟨hyY, hsemY, _⟩ := localHolder_base_of_le_theta hθ hα0 hαθ hu
      have hY_step : ∀ {p} (hp : p ∈ K₁), |u (expYB B (-(τ ^ θ)) p) - u p| ≤ 1 * M * τ ^ α :=
        fun {p} hp ↦ by
          have hb := abs_expYB_sub_le_localYHolderSeminorm hK₁ hK₁ne hK₁Ω hθ hα0 hyY hp
            (by rwa [abs_neg, abs_of_pos (Real.rpow_pos_of_pos hτ θ)])
          rw [abs_neg, abs_of_pos (Real.rpow_pos_of_pos hτ θ), hτθ_rpow,
            mul_div_cancel₀ α hθ.ne'] at hb
          exact hb.trans (by rw [one_mul]; exact mul_le_mul_of_nonneg_right (hsemY K₁) hR)
      exact ⟨by simpa [I₁, hJY, z₅, trajZ₅_eq] using hY_step hz₄_mem,
        by simpa [I₃, hJY, hz₂_eq, abs_sub_comm] using hY_step hz₃_mem,
        by simp only [I₅, hJY, Finset.sum_empty, abs_zero]; positivity⟩
    · have hθα : θ < α := lt_of_not_ge hαθ
      let n := Nat.ceil (α / θ) - 1
      have hceil_ge : 2 ≤ Nat.ceil (α / θ) :=
        Nat.succ_le_of_lt (Nat.lt_ceil.mpr (by rw [Nat.cast_one, one_lt_div hθ]; exact hθα))
      have hceil_eq : Nat.ceil (α / θ) = n + 1 := by dsimp [n]; omega
      let γY := α - θ * (n : ℝ)
      have hγY0 : 0 < γY := by
        have := (lt_div_iff₀ hθ).mp (Nat.lt_ceil.mp (by omega : n < Nat.ceil (α / θ)))
        dsimp [γY]; linarith
      have hγYθ : γY ≤ θ := by
        have := (div_le_iff₀ hθ).mp (hceil_eq ▸ Nat.le_ceil (α / θ) : α / θ ≤ ((n + 1 : ℕ) : ℝ))
        dsimp [γY]; push_cast at this; linarith
      have hαY : θ * (n : ℝ) + γY = α := by dsimp [γY]; ring
      have huY : InLocalIntrinsicHolder B Ω θ (θ * (n : ℝ) + γY) u := hαY.symm ▸ hu
      have hJY_eq : J_Y = (Finset.range (n + 1)).filter (fun j ↦ 1 ≤ j) := by
        simp [J_Y, hceil_eq]
      have hfac1 : (1 / (n.factorial : ℝ)) ≤ 1 :=
        div_le_one_of_le₀
          (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n))
          (by positivity)
      have hrp : |-(τ ^ θ)| ^ ((n : ℝ) + γY / θ) = τ ^ α := by
        rw [abs_neg, abs_of_pos (Real.rpow_pos_of_pos hτ θ), hτθ_rpow]
        have : θ * ((n : ℝ) + γY / θ) = α := by field_simp [hθ.ne']; linarith [hαY]
        rw [this]
      have hY_tay : ∀ {p} (hp : p ∈ K₁), |u (expYB B (-(τ ^ θ)) p) - u p -
          ∑ j ∈ J_Y, ((-(τ ^ θ)) ^ j / (j.factorial : ℝ)) * iterYBDeriv B j u p| ≤
          1 * M * τ ^ α := fun {p} hp ↦ by
        have hsum : ∑ j ∈ J_Y, ((-(τ ^ θ)) ^ j / (j.factorial : ℝ)) * iterYBDeriv B j u p =
            (∑ j ∈ Finset.range (n + 1),
              ((-(τ ^ θ)) ^ j / (j.factorial : ℝ)) * iterYBDeriv B j u p) - u p := by
          rw [hJY_eq, sum_Icc1_eq_sub_zero_loc]; simp only [pow_zero, Nat.factorial_zero,
            Nat.cast_one, div_one, one_mul, iterYBDeriv_zero]
        have heq : u (expYB B (-(τ ^ θ)) p) - u p -
            ∑ j ∈ J_Y, ((-(τ ^ θ)) ^ j / (j.factorial : ℝ)) * iterYBDeriv B j u p =
            u (expYB B (-(τ ^ θ)) p) - ∑ j ∈ Finset.range (n + 1),
              ((-(τ ^ θ)) ^ j / (j.factorial : ℝ)) * iterYBDeriv B j u p := by rw [hsum]; ring
        rw [heq]
        have htb := abs_sub_taylorYB_le hΩ hK₁ hK₁ne hK₁Ω hθ hγY0 hγYθ n huY hp
          (by rwa [abs_neg, abs_of_pos (Real.rpow_pos_of_pos hτ θ)])
        rw [hrp, hαY] at htb; exact htb.trans (by gcongr)
      have h3 : |I₃| ≤ 1 * M * τ ^ α := by
        have : I₃ = -(u (expYB B (-(τ ^ θ)) z₃) - u z₃ -
            ∑ j ∈ J_Y, ((-(τ ^ θ)) ^ j / (j.factorial : ℝ)) * iterYBDeriv B j u z₃) := by
          dsimp only [I₃]; rw [← hz₂_eq]; ring
        rw [this, abs_neg]; exact hY_tay hz₃_mem
      have h5 : |I₅| ≤ Real.exp 1 * B_const * M * τ ^ α := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ j ∈ J_Y, |((-(τ ^ θ)) ^ j / (j.factorial : ℝ)) *
              (iterYBDeriv B j u z₄ - iterYBDeriv B j u z₃)|
          _ ≤ ∑ j ∈ J_Y, (1 / (j.factorial : ℝ)) * (B_const * M * τ ^ α) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hj_lt : j < n + 1 := by
              have := (Finset.mem_filter.mp hj).1
              rw [hceil_eq, Finset.mem_range] at this; exact this
            have hj_ge1 : 1 ≤ j := (Finset.mem_filter.mp hj).2
            have hj_le : j ≤ n := Nat.lt_succ_iff.mp hj_lt
            have hreg_j := localIterYBDeriv_inLocalIntrinsicHolder hθ hγY0 huY hj_le
            have hsem_j := localIterYBDeriv_seminorm_le (K := K₁) hθ hγY0 huY hj_le
            let αj := θ * ((n - j : ℕ) : ℝ) + γY
            have hαj_eq : αj = α - θ * (j : ℝ) := by
              dsimp [αj]; rw [Nat.cast_sub hj_le]; linarith [hαY]
            have hαj0 : 0 < αj := by dsimp [αj]; positivity
            have hαj1 : αj ≤ 1 := by
              have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj_ge1
              nlinarith [hαj_eq, hα]
            obtain ⟨hzZ_j, hsemZ_j, _⟩ := localHolder_base_of_le_one hθ hαj0 hαj1 hreg_j
            have hdiff_j := abs_expZB_vec_sub_sum_le hK₁ hK₁ne hK₁Ω hαj0 hzZ_j
              (hm2 (-τ) (by simp [abs_of_nonneg hτ.le]))
              (by rwa [abs_neg, abs_of_pos hτ])
            rw [abs_neg, abs_of_pos hτ] at hdiff_j
            rw [abs_mul, abs_div, abs_pow, abs_neg, abs_of_pos (Real.rpow_pos_of_pos hτ θ),
              Nat.abs_cast]
            have hrpow_j : (τ ^ θ) ^ j * τ ^ αj = τ ^ α := by
              rw [← Real.rpow_natCast (τ ^ θ) j, hτθ_rpow, ← Real.rpow_add hτ,
                show θ * (j : ℝ) + αj = α by linarith [hαj_eq]]
            have hsem_j' : ∑ i : Fin d, localZHolderSeminorm B Ω K₁ i αj (iterYBDeriv B j u) ≤ M :=
              (hsemZ_j K₁).trans (hsem_j.trans_eq (by rw [hαY]))
            have hmul_j : (τ * ∑ i : Fin d, |w.ofLp i|) ^ αj =
                (∑ i : Fin d, |w.ofLp i|) ^ αj * τ ^ αj := by
              rw [mul_comm, Real.mul_rpow (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hτ.le]
            have hstep_j : (τ ^ θ) ^ j * |iterYBDeriv B j u z₄ - iterYBDeriv B j u z₃| ≤
                B_const * M * τ ^ α := by
              calc (τ ^ θ) ^ j * |iterYBDeriv B j u (expZB B w (-τ) z₃) - iterYBDeriv B j u z₃|
                _ ≤ (τ ^ θ) ^ j * ((∑ i : Fin d, localZHolderSeminorm B Ω K₁ i αj
                      (iterYBDeriv B j u)) * (∑ i : Fin d, |w.ofLp i|) ^ αj * τ ^ αj) :=
                  mul_le_mul_of_nonneg_left (by rw [hmul_j, ← mul_assoc] at hdiff_j; exact hdiff_j)
                    (by positivity)
                _ ≤ (τ ^ θ) ^ j * (M * B_const * τ ^ αj) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                    (mul_le_mul hsem_j' (hSw_rpow hαj0.le (by linarith))
                      (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) _) hM)
                    (Real.rpow_nonneg hτ.le _)) (by positivity)
                _ = B_const * M * τ ^ α := by rw [← hrpow_j]; ring
            calc ((τ ^ θ) ^ j / (j.factorial : ℝ)) * |iterYBDeriv B j u z₄ - iterYBDeriv B j u z₃|
              _ = (1 / (j.factorial : ℝ)) *
                    ((τ ^ θ) ^ j * |iterYBDeriv B j u z₄ - iterYBDeriv B j u z₃|) := by ring
              _ ≤ (1 / (j.factorial : ℝ)) * (B_const * M * τ ^ α) :=
                mul_le_mul_of_nonneg_left hstep_j (by positivity)
          _ ≤ Real.exp 1 * B_const * M * τ ^ α := by
            rw [← Finset.sum_mul]
            exact (mul_le_mul_of_nonneg_right (sum_inv_factorial_le_exp_one J_Y)
              (by positivity)).trans_eq (by ring)
      exact ⟨by simpa [I₁, z₅, trajZ₅_eq] using hY_tay hz₄_mem, h3, h5⟩
  have hI246 : |I₂| ≤ B_const * M * τ ^ α ∧ |I₄| ≤ B_const * M * τ ^ α ∧
      |I₆| ≤ Real.exp 1 * B_const * M * τ ^ α := by
    by_cases hα1 : α ≤ 1
    · have hKZ : K_Z = ∅ := by
        ext k; simp only [K_Z, Finset.mem_filter, Finset.mem_range, Finset.notMem_empty,
          iff_false, not_and, not_le]
        intro _; have : Nat.ceil α ≤ 1 := Nat.ceil_le.mpr (by simpa using hα1); omega
      obtain ⟨hzZ, hsemZ, _⟩ := localHolder_base_of_le_one hθ hα0 hα1 hu
      have hZ_step : ∀ {p} (hm : ∀ k ≤ d, (⟨p.t, (p.ξ.1, p.ξ.2 + (-τ) • ∑ i ∈ Finset.univ.filter
          (fun i : Fin d ↦ i.val < k), (w.ofLp i) • coordBasis i)⟩ : KolmogorovGroup B.toCLM) ∈ K₁),
          |u (expZB B w (-τ) p) - u p| ≤ B_const * M * τ ^ α := fun {p} hm ↦ by
        have hbd := abs_expZB_vec_sub_sum_le hK₁ hK₁ne hK₁Ω hα0 hzZ hm
          (by rwa [abs_neg, abs_of_pos hτ])
        rw [abs_neg, abs_of_pos hτ, mul_comm τ,
          Real.mul_rpow (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hτ.le] at hbd
        calc |u (expZB B w (-τ) p) - u p|
          _ ≤ (∑ i : Fin d, localZHolderSeminorm B Ω K₁ i α u) *
                ((∑ i : Fin d, |w.ofLp i|) ^ α * τ ^ α) := hbd
          _ ≤ M * (B_const * τ ^ α) :=
            mul_le_mul (hsemZ K₁)
              (mul_le_mul_of_nonneg_right (hSw_rpow hα0.le hα) hR) (by positivity) hM
          _ = B_const * M * τ ^ α := by ring
      have h4 := hZ_step (hm1b (-τ) (by simp [abs_of_nonneg hτ.le]))
      exact ⟨by simpa [I₂, hKZ, z₄, trajZ₄_eq] using
          hZ_step (hm2 (-τ) (by simp [abs_of_nonneg hτ.le])),
        by simpa [I₄, hKZ, abs_sub_comm] using hz_eq ▸ h4,
        by simp only [I₆, hKZ, Finset.sum_empty, abs_zero]; positivity⟩
    · have h1α : 1 < α := lt_of_not_ge hα1
      let m := Nat.ceil α - 1
      have hceil_ge : 2 ≤ Nat.ceil α :=
        Nat.succ_le_of_lt (Nat.lt_ceil.mpr (by exact_mod_cast h1α))
      have hceil_eq : Nat.ceil α = m + 1 := by dsimp [m]; omega
      let γZ := α - (m : ℝ)
      have hγZ0 : 0 < γZ := by
        have := Nat.lt_ceil.mp (by omega : m < Nat.ceil α); dsimp [γZ]; linarith
      have hγZ1 : γZ ≤ 1 := by
        have hle := hceil_eq ▸ Nat.le_ceil α; dsimp [γZ]; push_cast at hle; linarith
      have hαZ : (m : ℝ) + γZ = α := by dsimp [γZ]; ring
      have huZ : InLocalIntrinsicHolder B Ω θ ((m : ℝ) + γZ) u := hαZ.symm ▸ hu
      have hKZ_eq : K_Z = (Finset.range (m + 1)).filter (fun k ↦ 1 ≤ k) := by
        simp [K_Z, hceil_eq]
      have hfac_le : (∑ i : Fin d, |w.ofLp i|) ^ α / (m.factorial : ℝ) ≤ B_const :=
        (div_le_div₀ (by positivity) (hSw_rpow hα0.le hα) zero_lt_one
          (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero m))).trans_eq
          (div_one B_const)
      have hZ_tay : ∀ {p} (hm : ∀ s : ℝ, |s| ≤ |-τ| → ∀ k ≤ d,
          (⟨p.t, (p.ξ.1, p.ξ.2 + s • ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < k),
            (w.ofLp i) • coordBasis i)⟩ : KolmogorovGroup B.toCLM) ∈ K₁),
          |u (expZB B w (-τ) p) - u p -
            ∑ k ∈ K_Z, ((-τ) ^ k / (k.factorial : ℝ)) * iterZBDeriv B w k u p| ≤
          B_const * M * τ ^ α := fun {p} hm ↦ by
        have hsum : ∑ k ∈ K_Z, ((-τ) ^ k / (k.factorial : ℝ)) * iterZBDeriv B w k u p =
            (∑ k ∈ Finset.range (m + 1),
              ((-τ) ^ k / (k.factorial : ℝ)) * iterZBDeriv B w k u p) - u p := by
          rw [hKZ_eq, sum_Icc1_eq_sub_zero_loc]; simp only [pow_zero, Nat.factorial_zero,
            Nat.cast_one, div_one, one_mul, iterZBDeriv_zero]
        have heq : u (expZB B w (-τ) p) - u p -
            ∑ k ∈ K_Z, ((-τ) ^ k / (k.factorial : ℝ)) * iterZBDeriv B w k u p =
            u (expZB B w (-τ) p) - ∑ k ∈ Finset.range (m + 1),
              ((-τ) ^ k / (k.factorial : ℝ)) * iterZBDeriv B w k u p := by rw [hsum]; ring
        rw [heq]
        have htb := abs_sub_taylorZBDir_le hB hΩ hK₁ hK₁ne hK₁Ω hθ hγZ0 hγZ1 m huZ w hm
          (by rwa [abs_neg, abs_of_pos hτ])
        rw [abs_neg, abs_of_pos hτ, hαZ] at htb; exact htb.trans (by gcongr)
      have h4 : |I₄| ≤ B_const * M * τ ^ α := by
        have : I₄ = -(u (expZB B w (-τ) z₂) - u z₂ -
            ∑ k ∈ K_Z, ((-τ) ^ k / (k.factorial : ℝ)) * iterZBDeriv B w k u z₂) := by
          dsimp only [I₄]; rw [← hz_eq]; ring
        rw [this, abs_neg]; exact hZ_tay (fun s hs ↦ hm1b s (by rwa [abs_neg, abs_of_pos hτ] at hs))
      have h6 : |I₆| ≤ Real.exp 1 * B_const * M * τ ^ α := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ k ∈ K_Z, |((-τ) ^ k / (k.factorial : ℝ)) *
              (iterZBDeriv B w k u z₂ - iterZBDeriv B w k u z₃)|
          _ ≤ ∑ k ∈ K_Z, (1 / (k.factorial : ℝ)) * (B_const * M * τ ^ α) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk_lt : k < m + 1 := by
              have := (Finset.mem_filter.mp hk).1
              rw [hceil_eq, Finset.mem_range] at this; exact this
            have hk_ge1 : 1 ≤ k := (Finset.mem_filter.mp hk).2
            have hk_le : k ≤ m := Nat.lt_succ_iff.mp hk_lt
            have hreg_k := localIterZBDeriv_inLocalIntrinsicHolder hB hΩ hθ hγZ0 huZ w hk_le
            have hsem_k := localIterZBDeriv_seminorm_le hB hΩ hK₁ hK₁ne hK₁Ω hθ hγZ0 huZ w hk_le
            let αk := ((m - k : ℕ) : ℝ) + γZ
            have hαk_eq : αk = α - (k : ℝ) := by
              dsimp [αk]; rw [Nat.cast_sub hk_le]; linarith [hαZ]
            have hαk0 : 0 < αk := by dsimp [αk]; positivity
            have hαkθ : αk ≤ θ := by
              have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge1
              linarith [hαk_eq, hα]
            obtain ⟨hyY_k, hsemY_k, _⟩ := localHolder_base_of_le_theta hθ hαk0 hαkθ hreg_k
            have hdiff_k := abs_expYB_sub_le_localYHolderSeminorm hK₁ hK₁ne hK₁Ω hθ hαk0 hyY_k
              hz₂_mem (by rwa [abs_of_pos (Real.rpow_pos_of_pos hτ θ)])
            rw [abs_of_pos (Real.rpow_pos_of_pos hτ θ), hτθ_rpow,
              mul_div_cancel₀ αk hθ.ne'] at hdiff_k
            rw [abs_mul, abs_div, abs_pow, abs_neg, abs_of_pos hτ, Nat.abs_cast]
            have hrpow_k : τ ^ k * τ ^ αk = τ ^ α := by
              rw [← Real.rpow_natCast τ k, ← Real.rpow_add hτ,
                show (k : ℝ) + αk = α by linarith [hαk_eq]]
            have hSw_k : (∑ i : Fin d, |w.ofLp i|) ^ k ≤ B_const := by
              rw [← Real.rpow_natCast]
              exact hSw_rpow (Nat.cast_nonneg k) (by linarith [hαk0, hαk_eq])
            have hsem_k' :
                localYHolderSeminorm B Ω K₁ θ αk (iterZBDeriv B w k u) ≤ B_const * M := by
              calc localYHolderSeminorm B Ω K₁ θ αk (iterZBDeriv B w k u)
                _ ≤ localIntrinsicHolderSeminorm B Ω K₁ θ αk (iterZBDeriv B w k u) := hsemY_k K₁
                _ ≤ (∑ i : Fin d, |w.ofLp i|) ^ k *
                      localIntrinsicHolderSeminorm B Ω K₁ θ ((m : ℝ) + γZ) u := hsem_k
                _ ≤ B_const * M :=
                  mul_le_mul hSw_k (by rw [hαZ]) (by rw [hαZ]; exact hM) (by positivity)
            have hstep_k : τ ^ k * |iterZBDeriv B w k u z₂ - iterZBDeriv B w k u z₃| ≤
                B_const * M * τ ^ α := by
              calc τ ^ k * |iterZBDeriv B w k u z₂ - iterZBDeriv B w k u z₃|
                _ = τ ^ k *
                      |iterZBDeriv B w k u (expYB B (τ ^ θ) z₂) - iterZBDeriv B w k u z₂| := by
                  rw [abs_sub_comm]; rfl
                _ ≤ τ ^ k * (localYHolderSeminorm B Ω K₁ θ αk (iterZBDeriv B w k u) * τ ^ αk) :=
                  mul_le_mul_of_nonneg_left hdiff_k (by positivity)
                _ ≤ τ ^ k * ((B_const * M) * τ ^ αk) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right hsem_k' (Real.rpow_nonneg hτ.le _))
                    (by positivity)
                _ = B_const * M * τ ^ α := by rw [← hrpow_k]; ring
            calc (τ ^ k / (k.factorial : ℝ)) *
                  |iterZBDeriv B w k u z₂ - iterZBDeriv B w k u z₃|
              _ = (1 / (k.factorial : ℝ)) *
                    (τ ^ k * |iterZBDeriv B w k u z₂ - iterZBDeriv B w k u z₃|) := by ring
              _ ≤ (1 / (k.factorial : ℝ)) * (B_const * M * τ ^ α) :=
                mul_le_mul_of_nonneg_left hstep_k (by positivity)
          _ ≤ Real.exp 1 * B_const * M * τ ^ α := by
            rw [← Finset.sum_mul]
            exact (mul_le_mul_of_nonneg_right (sum_inv_factorial_le_exp_one K_Z)
              (by positivity)).trans_eq (by ring)
      exact ⟨by simpa [I₂, z₄, trajZ₄_eq] using
          hZ_tay (fun s hs ↦ hm2 s (by rwa [abs_neg, abs_of_pos hτ] at hs)), h4, h6⟩
  rw [hdecomp]
  calc |I₁ + I₂ + I₃ + I₄ + I₅ - I₆|
    _ ≤ |I₁ + I₂ + I₃ + I₄ + I₅| + |I₆| := abs_sub _ _
    _ ≤ |I₁ + I₂ + I₃ + I₄| + |I₅| + |I₆| := by linarith [abs_add_le (I₁ + I₂ + I₃ + I₄) I₅]
    _ ≤ |I₁ + I₂ + I₃| + |I₄| + |I₅| + |I₆| := by linarith [abs_add_le (I₁ + I₂ + I₃) I₄]
    _ ≤ |I₁ + I₂| + |I₃| + |I₄| + |I₅| + |I₆| := by linarith [abs_add_le (I₁ + I₂) I₃]
    _ ≤ |I₁| + |I₂| + |I₃| + |I₄| + |I₅| + |I₆| := by linarith [abs_add_le I₁ I₂]
    _ ≤ 1 * M * τ ^ α + B_const * M * τ ^ α + 1 * M * τ ^ α + B_const * M * τ ^ α +
          Real.exp 1 * B_const * M * τ ^ α + Real.exp 1 * B_const * M * τ ^ α := by
      linarith [hI135.1, hI135.2.1, hI135.2.2, hI246.1, hI246.2.1, hI246.2.2]
    _ = (2 + 2 * (1 + Real.exp 1) * B_const) * M * τ ^ α := by ring

/-! ### 3. Local Spatial Hölder Bounds for $\alpha \in (0, 1 + \vartheta]$ -/

private lemma local_holder_x_d_zero {B : BlockDrift 0}
    {Ω K K₁ : Set (KolmogorovGroup B.toCLM)} {ρ : ℝ}
    (hK₁Ω : K₁ ⊆ Ω) (hρ : 0 < ρ)
    (hthick : ∀ z ∈ K, ∀ q : KolmogorovGroup B.toCLM, dist (z.t, z.ξ) (q.t, q.ξ) ≤ ρ → q ∈ K₁)
    {θ α : ℝ} (hθ : 0 < θ) (hα0 : 0 < α)
    (N : (KolmogorovGroup B.toCLM → ℝ) → ℝ) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ {u : KolmogorovGroup B.toCLM → ℝ},
      InLocalIntrinsicHolder B Ω θ α u →
      ∀ z ∈ K, ∀ h : VecSpace 0, ‖h‖ ≤ δ →
        (⟨z.t, (z.ξ.1 + h, z.ξ.2)⟩ : KolmogorovGroup B.toCLM) ∈ Ω ∧
          |u ⟨z.t, (z.ξ.1 + h, z.ξ.2)⟩ - u z| ≤
            C * N u * ‖h‖ ^ (α / (θ + 1)) := by
  refine ⟨1, zero_lt_one, 0, le_rfl, fun {_} _ z hz h _ ↦ ?_⟩
  rw [Subsingleton.elim h 0]
  simp [hK₁Ω (hthick z hz z (by simp [hρ.le])),
    Real.zero_rpow (div_pos hα0 (by linarith : 0 < θ + 1)).ne']

private lemma compact_xi_radius_loc {B : BlockDrift d} {K : Set (KolmogorovGroup B.toCLM)}
    (hK : IsCompact K) : ∃ R_K > 0, ∀ z ∈ K, ‖z.ξ‖ ≤ R_K := by
  have hξ_bdd := hK.bddAbove_image (continuous_kolmogorovGroup_ξ B.toCLM).continuousOn.norm
  refine ⟨sSup ((fun z : KolmogorovGroup B.toCLM ↦ ‖z.ξ‖) '' K) + 1, ?_, fun z hz ↦ ?_⟩
  · have := Real.sSup_nonneg (s := (fun z : KolmogorovGroup B.toCLM ↦ ‖z.ξ‖) '' K)
      (by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _); linarith
  · exact (le_csSup hξ_bdd ⟨z, hz, rfl⟩).trans (le_add_of_nonneg_right zero_le_one)

private lemma local_holder_x_h_zero {B : BlockDrift d}
    {Ω K K₁ : Set (KolmogorovGroup B.toCLM)} {ρ : ℝ}
    (hK₁Ω : K₁ ⊆ Ω) (hρ : 0 < ρ)
    (hthick : ∀ z ∈ K, ∀ q : KolmogorovGroup B.toCLM, dist (z.t, z.ξ) (q.t, q.ξ) ≤ ρ → q ∈ K₁)
    {θ α : ℝ} (hθ : 0 < θ) (hα0 : 0 < α) (u : KolmogorovGroup B.toCLM → ℝ) (M : ℝ)
    {z : KolmogorovGroup B.toCLM} (hz : z ∈ K) :
    (⟨z.t, (z.ξ.1 + (0 : VecSpace d), z.ξ.2)⟩ : KolmogorovGroup B.toCLM) ∈ Ω ∧
      |u ⟨z.t, (z.ξ.1 + (0 : VecSpace d), z.ξ.2)⟩ - u z| ≤
        M * ‖(0 : VecSpace d)‖ ^ (α / (θ + 1)) := by
  have hzΩ : z ∈ Ω := hK₁Ω (hthick z hz z (by simp [hρ.le]))
  refine ⟨by simpa using hzΩ, ?_⟩
  simp [Real.zero_rpow (div_pos hα0 (by linarith : 0 < θ + 1)).ne']

private lemma trajZ5_eq_of_rem0_B22_zero {B : BlockDrift d} (h22 : B.B₂₂ = 0) (θ : ℝ)
    (w h : VecSpace d) (τ : ℝ) (z : KolmogorovGroup B.toCLM)
    (hrem0 : remainderSeries B θ w τ = 0)
    (hmap : connectMap B θ w τ z = ⟨z.t, (z.ξ.1 + h, z.ξ.2)⟩) :
    trajZ₅ B θ w τ z = ⟨z.t, (z.ξ.1 + h, z.ξ.2)⟩ := by
  have hexpZ_zero_dir : ∀ s q, expZB B 0 s q = q := fun s q ↦ by ext <;> simp [expZB_def]
  rw [connectMap_def, wPrime_def, hrem0, Prod.snd_zero, hexpZ_zero_dir, trajZ₆_eq,
    show B.B₂₂ w = 0 by simp [h22], hexpZ_zero_dir] at hmap
  exact hmap

private lemma connect_radii_pos (B : BlockDrift d) {ρ δ₁ R_K : ℝ}
    (hρ : 0 < ρ) (hδ₁ : 0 < δ₁) (hR : 0 < R_K) :
    let W_max := 2 + 2 * ‖B.B₂₂‖ + 2 * Real.exp ‖B.toCLM‖
    let τ_max := min 1 (min (ρ / (4 * (W_max + 1))) (δ₁ / (2 * W_max)))
    let r_max := min (ρ / (2 * (‖B.toCLM‖ * Real.exp ‖B.toCLM‖ * (R_K + 1) + 1))) (δ₁ / 2)
    0 < W_max ∧ 0 < τ_max ∧ 0 < r_max :=
  ⟨by positivity, lt_min zero_lt_one (lt_min (by positivity) (by positivity)),
    lt_min (by positivity) (by positivity)⟩

private lemma tau_mul_Wmax_le_min {ρ δ₁ τ W_max : ℝ} (hρ : 0 < ρ) (hW : 0 < W_max)
    (hτ : τ ≤ min 1 (min (ρ / (4 * (W_max + 1))) (δ₁ / (2 * W_max)))) :
    τ * W_max ≤ min (ρ / 4) (δ₁ / 2) := by
  refine le_min ?_ ?_
  · have h1 := hτ.trans ((min_le_right _ _).trans (min_le_left _ _))
    calc τ * W_max ≤ (ρ / (4 * (W_max + 1))) * W_max := mul_le_mul_of_nonneg_right h1 hW.le
      _ ≤ ρ / 4 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  · have h1 := hτ.trans ((min_le_right _ _).trans (min_le_right _ _))
    exact (mul_le_mul_of_nonneg_right h1 hW.le).trans_eq (by field_simp)

/-- Local spatial Hölder bound for $\alpha \in (0, 1 + \vartheta]$ on a compact thickening
`K ⊆ K₁ ⊆ Ω` in terms of the inhomogeneous norm $\|u\|_{\widetilde{C}^\alpha(K_1)}$, with radius
`δ > 0` and constant `C ≥ 0` independent of `u`. -/
theorem local_holder_x_of_le_one_add_theta_on_thickening {B : BlockDrift d} (hB : B.NonDegenerate)
    {Ω K K₁ : Set (KolmogorovGroup B.toCLM)} {ρ : ℝ} (hΩ : IsOpen Ω) (hK : IsCompact K)
    (hKne : K.Nonempty) (hK₁ : IsCompact K₁) (hK₁ne : K₁.Nonempty) (hK₁Ω : K₁ ⊆ Ω) (hρ : 0 < ρ)
    (hthick : ∀ z ∈ K, ∀ q : KolmogorovGroup B.toCLM, dist (z.t, z.ξ) (q.t, q.ξ) ≤ ρ → q ∈ K₁)
    {θ α : ℝ} (hθ : 0 < θ) (hα0 : 0 < α) (hα : α ≤ 1 + θ) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ {u : KolmogorovGroup B.toCLM → ℝ},
      InLocalIntrinsicHolder B Ω θ α u →
      ∀ z ∈ K, ∀ h : VecSpace d, ‖h‖ ≤ δ →
        (⟨z.t, (z.ξ.1 + h, z.ξ.2)⟩ : KolmogorovGroup B.toCLM) ∈ Ω ∧
          |u ⟨z.t, (z.ξ.1 + h, z.ξ.2)⟩ - u z| ≤
            C * localInhomogeneousNorm B Ω K₁ θ α u * ‖h‖ ^ (α / (θ + 1)) := by
  by_cases hd0 : d = 0
  · subst hd0; exact local_holder_x_d_zero hK₁Ω hρ hthick hθ hα0 _
  have : NeZero d := ⟨hd0⟩
  let δ₁ := domainExitRadius B Ω K₁
  have hδ₁ : 0 < δ₁ := domainExitRadius_pos hΩ hK₁ hK₁ne hK₁Ω
  obtain ⟨εc, hεc, hconn⟩ := exists_connectMap_eq B hB hθ
  obtain ⟨R_K, hR_pos, hR_bdd⟩ := compact_xi_radius_loc hK
  let M_exp : ℝ := ‖B.toCLM‖ * Real.exp ‖B.toCLM‖ * (R_K + 1) + 1
  let C_B : ℝ := 2 * ‖B.invB₁₂ hB‖ ^ (1 / (θ + 1))
  let W_max : ℝ := 2 + 2 * ‖B.B₂₂‖ + 2 * Real.exp ‖B.toCLM‖
  let τ_max : ℝ := min 1 (min (ρ / (4 * (W_max + 1))) (δ₁ / (2 * W_max)))
  let r_max : ℝ := min (ρ / (2 * M_exp)) (δ₁ / 2)
  obtain ⟨hW_pos, hτ_max, hr_max⟩ := connect_radii_pos B hρ hδ₁ hR_pos
  let δ : ℝ := min εc (min ((τ_max / (C_B + 1)) ^ (θ + 1))
    ((r_max / (C_B ^ θ + 1)) ^ ((θ + 1) / θ)))
  have hδ_pos : 0 < δ := lt_min hεc
    (lt_min (Real.rpow_pos_of_pos (div_pos hτ_max (by positivity)) _)
      (Real.rpow_pos_of_pos (div_pos hr_max (by positivity)) _))
  let a : ℝ := min α 1
  have ha0 : 0 < a := lt_min hα0 zero_lt_one
  have ha1 : a ≤ 1 := min_le_right _ _
  have haα : a ≤ α := min_le_left _ _
  have hmono_ex : ∃ C_mono ≥ (1 : ℝ), ∀ {f : KolmogorovGroup B.toCLM → ℝ},
      InLocalIntrinsicHolder B Ω θ α f →
      InLocalIntrinsicHolder B Ω θ a f ∧
      localInhomogeneousNorm B Ω K₁ θ a f ≤ C_mono * localInhomogeneousNorm B Ω K₁ θ α f := by
    obtain ⟨C_mono, hCm, hfn⟩ := localInhomogeneousNorm_mono hB hΩ hθ ha0 haα
    refine ⟨C_mono, hCm, fun {f} hf ↦
      ⟨inLocalIntrinsicHolder_mono hB hΩ hθ ha0 haα hf, hfn hf K₁ hK₁ hK₁ne hK₁Ω⟩⟩
  obtain ⟨C_mono, hC_mono, hmono⟩ := hmono_ex
  let c₄ : ℝ := 2 + 2 * (1 + Real.exp 1) * (Real.sqrt d + 1) ^ (1 + θ)
  let c₅ : ℝ := C_mono * ((Real.sqrt d * ‖B.B₂₂‖) ^ a + (Real.sqrt d * Real.exp ‖B.toCLM‖) ^ a)
  let C : ℝ := (c₄ + c₅) * C_B ^ α
  have hC_nn : 0 ≤ C := by dsimp only [C, c₄, c₅]; positivity
  refine ⟨δ, hδ_pos, C, hC_nn, fun {u} hu z hz h hh ↦ ?_⟩
  by_cases hh0 : h = 0
  · subst hh0; exact local_holder_x_h_zero hK₁Ω hρ hthick hθ hα0 u _ hz
  obtain ⟨w, τ, hw, hτ0, hτ_le, hmap⟩ := hconn h (hh.trans (min_le_left _ _))
  have hCB0 : 0 ≤ C_B := by dsimp [C_B]; positivity
  have hτ_le_τmax : τ ≤ τ_max := by
    have h2 := Real.rpow_le_rpow (norm_nonneg h)
      (hh.trans ((min_le_right _ _).trans (min_le_left _ _)))
      (by positivity : 0 ≤ (1 : ℝ) / (θ + 1))
    rw [← Real.rpow_mul (by positivity : 0 ≤ τ_max / (C_B + 1)),
      mul_one_div_cancel (by linarith : θ + 1 ≠ 0), Real.rpow_one] at h2
    exact hτ_le.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans
      ((mul_le_mul_of_nonneg_right (by linarith : C_B ≤ C_B + 1) (by positivity)).trans_eq
        (mul_div_cancel₀ _ (by positivity : C_B + 1 ≠ 0))))
  have hτ1 : τ ≤ 1 := hτ_le_τmax.trans (min_le_left _ _)
  have haτθ : |τ ^ θ| = τ ^ θ := abs_of_nonneg (Real.rpow_nonneg hτ0 θ)
  have hτθ_le : τ ^ θ ≤ r_max := by
    have h2 := Real.rpow_le_rpow (norm_nonneg h)
      (hh.trans ((min_le_right _ _).trans (min_le_right _ _)))
      (div_nonneg hθ.le (by linarith : 0 ≤ θ + 1))
    rw [← Real.rpow_mul (by positivity : 0 ≤ r_max / (C_B ^ θ + 1)),
      div_mul_div_cancel₀ hθ.ne', div_self (by linarith : θ + 1 ≠ 0), Real.rpow_one] at h2
    have h3 : τ ^ θ ≤ C_B ^ θ * ‖h‖ ^ (θ / (θ + 1)) := by
      calc τ ^ θ ≤ (C_B * ‖h‖ ^ (1 / (θ + 1))) ^ θ := Real.rpow_le_rpow hτ0 hτ_le hθ.le
        _ = C_B ^ θ * (‖h‖ ^ (1 / (θ + 1))) ^ θ :=
            Real.mul_rpow hCB0 (Real.rpow_nonneg (norm_nonneg h) _)
        _ = C_B ^ θ * ‖h‖ ^ (θ / (θ + 1)) := by
            rw [← Real.rpow_mul (norm_nonneg h), one_div_mul_eq_div]
    exact h3.trans ((mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hCB0 _)).trans
      ((mul_le_mul_of_nonneg_right (by linarith : C_B ^ θ ≤ C_B ^ θ + 1) (by positivity)).trans_eq
        (mul_div_cancel₀ _ (by positivity : C_B ^ θ + 1 ≠ 0))))
  have hτW_r : τ * W_max ≤ min (ρ / 4) (δ₁ / 2) := tau_mul_Wmax_le_min hρ hW_pos hτ_le_τmax
  have hh_ρ4 : ‖h‖ ≤ ρ / 4 := by
    have h1 := hh.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hτm1 : τ_max ≤ 1 := min_le_left _ _
    have h2 : (τ_max / (C_B + 1)) ^ (θ + 1) ≤ τ_max / (C_B + 1) :=
      (Real.rpow_le_rpow_of_exponent_ge (div_pos hτ_max (by positivity))
        ((div_le_one (by positivity : 0 < C_B + 1)).mpr (by linarith))
        (by linarith : (1 : ℝ) ≤ θ + 1)).trans_eq (Real.rpow_one _)
    have h3 : ‖h‖ ≤ τ_max := h1.trans (h2.trans
      ((div_le_iff₀ (by positivity : 0 < C_B + 1)).mpr (by nlinarith)))
    exact h3.trans ((min_le_right _ _).trans ((min_le_left _ _).trans
      (by rw [div_le_iff₀ (by positivity : 0 < 4 * (W_max + 1))]; nlinarith)))
  obtain ⟨hmemΩ, hz₂_mem, hz₃_mem, hz₄_mem, hz₅_mem, hz₆_mem, hz₄_eq, hτθ_δ₁, hτw_δ₁,
    hB22_δ₁, hw'_δ₁, hm1, hm1b, hm2, hm3, hm4⟩ := connectMap_step_bounds_loc hρ hδ₁ hK₁Ω hthick
      hR_bdd hR_pos hθ hw hτ0 hτ1 hτθ_le hτW_r hh_ρ4 hz (hmap z)
  have hτ_pos : 0 < τ := by
    by_contra hle; have hτz : τ = 0 := le_antisymm (not_lt.mp hle) hτ0
    have h0 := congrArg (fun q : KolmogorovGroup B.toCLM ↦ q.ξ.1) (hmap z)
    rw [connectMap_eq B hθ hτ0 w z, hτz, Real.zero_rpow (by linarith),
      Real.zero_rpow (by linarith), zero_smul, zero_smul, add_zero, sub_zero] at h0
    exact hh0 (add_eq_left.mp h0.symm)
  refine ⟨hmemΩ, ?_⟩
  rw [← hmap z]
  have h14 := local_four_step_diff_le hB hΩ hK₁ hK₁ne hK₁Ω hθ hα0 hα hu hw hτ_pos hz₃_mem hz₂_mem
    hz₄_mem hτθ_δ₁ hτw_δ₁ hm1b hm2
  have h14' : |u (trajZ₅ B θ w τ z) - u z| ≤
      c₄ * localInhomogeneousNorm B Ω K₁ θ α u * τ ^ α :=
    h14.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (localIntrinsicHolderSeminorm_le_localInhomogeneousNorm B Ω K₁ θ α u)
      (by positivity)) (Real.rpow_nonneg hτ0 _))
  obtain ⟨hu_a, hnorm_a⟩ := hmono hu
  obtain ⟨hzZ_a, _, hnormZ_a⟩ := localHolder_base_of_le_one hθ ha0 ha1 hu_a
  have hZsum_le : ∑ i : Fin d, localZHolderSeminorm B Ω K₁ i a u ≤
      C_mono * localInhomogeneousNorm B Ω K₁ θ α u := (hnormZ_a K₁).trans hnorm_a
  have hstep56 : ∀ {q : KolmogorovGroup B.toCLM} {v : VecSpace d} {s M_v p_pow : ℝ},
      (∀ k ≤ d, (⟨q.t, (q.ξ.1, q.ξ.2 + s • ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < k),
        (v.ofLp i) • coordBasis i)⟩ : KolmogorovGroup B.toCLM) ∈ K₁) →
      |s| * ‖v‖ < δ₁ → s = -p_pow ∨ s = p_pow → p_pow ≤ τ ^ (θ + 1) → 0 ≤ p_pow →
      ‖v‖ ≤ M_v → 0 ≤ M_v →
      |u (expZB B v s q) - u q| ≤
        C_mono * localInhomogeneousNorm B Ω K₁ θ α u * (Real.sqrt d * M_v) ^ a * τ ^ α := by
    intro q v s M_v p_pow hqm hsd hs_eq hp_le hp0 hvM hMv0
    have hbd := abs_expZB_vec_sub_sum_le hK₁ hK₁ne hK₁Ω ha0 hzZ_a hqm hsd
    have hsum_v : ∑ i : Fin d, |v.ofLp i| ≤ Real.sqrt d * M_v :=
      (sum_abs_ofLp_le_sqrt_mul_norm v).trans (mul_le_mul_of_nonneg_left hvM (Real.sqrt_nonneg d))
    have hs_abs : |s| ≤ τ ^ (θ + 1) := by
      rcases hs_eq with rfl | rfl <;> simp [abs_of_nonneg hp0, hp_le]
    have hpow_le : (|s| * ∑ i : Fin d, |v.ofLp i|) ^ a ≤ (Real.sqrt d * M_v) ^ a * τ ^ α := by
      rw [Real.mul_rpow (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _), mul_comm]
      have h1 : (|s| ^ a) ≤ (τ ^ (θ + 1)) ^ a :=
        Real.rpow_le_rpow (abs_nonneg _) hs_abs ha0.le
      have h2 : (τ ^ (θ + 1)) ^ a ≤ τ ^ α := by
        rw [← Real.rpow_mul hτ0]
        refine Real.rpow_le_rpow_of_exponent_ge hτ_pos hτ1 ?_
        by_cases hα1 : α ≤ 1
        · have ha_eq : a = α := min_eq_left hα1
          rw [ha_eq]; exact le_mul_of_one_le_left hα0.le (by linarith only [hθ])
        · have ha_eq : a = 1 := min_eq_right (le_of_not_ge hα1)
          rw [ha_eq, mul_one]; linarith only [hα]
      exact mul_le_mul (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hsum_v ha0.le)
        (h1.trans h2) (Real.rpow_nonneg (abs_nonneg _) _) (by positivity)
    exact (hbd.trans (mul_le_mul hZsum_le hpow_le (by positivity)
      (mul_nonneg (zero_le_one.trans hC_mono)
        (localInhomogeneousNorm_nonneg _ _ _ _ _ _)))).trans_eq (by ring)
  have h5 : |u (trajZ₆ B θ w τ z) - u (trajZ₅ B θ w τ z)| ≤
      C_mono * localInhomogeneousNorm B Ω K₁ θ α u * (Real.sqrt d * ‖B.B₂₂‖) ^ a * τ ^ α := by
    rw [trajZ₆_eq]
    exact hstep56 (hm3 (-(τ ^ (θ + 1))) (by simp [abs_of_nonneg (Real.rpow_nonneg hτ0 _)]))
      (by rwa [abs_neg, abs_of_pos (Real.rpow_pos_of_pos hτ_pos _)]) (Or.inl rfl) le_rfl
      (Real.rpow_nonneg hτ0 _) ((B.B₂₂.le_opNorm w).trans_eq (by rw [hw, mul_one])) (norm_nonneg _)
  have h6 : |u (connectMap B θ w τ z) - u (trajZ₆ B θ w τ z)| ≤
      C_mono * localInhomogeneousNorm B Ω K₁ θ α u * (Real.sqrt d * Real.exp ‖B.toCLM‖) ^ a *
        τ ^ α := by
    rw [connectMap_def]
    exact hstep56 (hm4 (τ ^ (2 * θ + 1)) (by simp [abs_of_nonneg (Real.rpow_nonneg hτ0 _)]))
      (by rwa [abs_of_pos (Real.rpow_pos_of_pos hτ_pos _)]) (Or.inr rfl)
      (Real.rpow_le_rpow_of_exponent_ge hτ_pos hτ1 (by linarith)) (Real.rpow_nonneg hτ0 _)
      (norm_wPrime_le hθ hτ0 hτ1 hw) (Real.exp_nonneg _)
  have htot_τ : |u (connectMap B θ w τ z) - u z| ≤
      (c₄ + c₅) * localInhomogeneousNorm B Ω K₁ θ α u * τ ^ α := by
    have htri : |u (connectMap B θ w τ z) - u z| ≤
        |u (connectMap B θ w τ z) - u (trajZ₆ B θ w τ z)| +
          (|u (trajZ₆ B θ w τ z) - u (trajZ₅ B θ w τ z)| + |u (trajZ₅ B θ w τ z) - u z|) := by
      have : u (connectMap B θ w τ z) - u z =
          (u (connectMap B θ w τ z) - u (trajZ₆ B θ w τ z)) +
            ((u (trajZ₆ B θ w τ z) - u (trajZ₅ B θ w τ z)) +
              (u (trajZ₅ B θ w τ z) - u z)) := by ring
      rw [this]; exact (abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)
    calc |u (connectMap B θ w τ z) - u z|
      _ ≤ C_mono * localInhomogeneousNorm B Ω K₁ θ α u * (Real.sqrt d * Real.exp ‖B.toCLM‖) ^ a *
            τ ^ α +
          (C_mono * localInhomogeneousNorm B Ω K₁ θ α u * (Real.sqrt d * ‖B.B₂₂‖) ^ a * τ ^ α +
            c₄ * localInhomogeneousNorm B Ω K₁ θ α u * τ ^ α) :=
        htri.trans (add_le_add h6 (add_le_add h5 h14'))
      _ = (c₄ + c₅) * localInhomogeneousNorm B Ω K₁ θ α u * τ ^ α := by dsimp [c₅]; ring
  have hτα : τ ^ α ≤ C_B ^ α * ‖h‖ ^ (α / (θ + 1)) := by
    calc τ ^ α ≤ (C_B * ‖h‖ ^ (1 / (θ + 1))) ^ α := Real.rpow_le_rpow hτ0 hτ_le hα0.le
      _ = C_B ^ α * ‖h‖ ^ (α / (θ + 1)) := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (norm_nonneg h),
            one_div_mul_eq_div]
  calc |u (connectMap B θ w τ z) - u z|
    _ ≤ (c₄ + c₅) * localInhomogeneousNorm B Ω K₁ θ α u * τ ^ α := htot_τ
    _ ≤ C * localInhomogeneousNorm B Ω K₁ θ α u * ‖h‖ ^ (α / (θ + 1)) := by
      dsimp only [C]; rw [mul_assoc _ (C_B ^ α), mul_comm (C_B ^ α), ← mul_assoc,
        mul_assoc ((c₄ + c₅) * localInhomogeneousNorm B Ω K₁ θ α u)]
      exact mul_le_mul_of_nonneg_left hτα
        (mul_nonneg (by dsimp [c₄, c₅]; positivity) (localInhomogeneousNorm_nonneg _ _ _ _ _ _))

/-- Local spatial Hölder bound for $\alpha \in (0, 1 + \vartheta]$ on compact $K \subseteq \Omega$
in terms of the inhomogeneous norm $\|u\|_{\widetilde{C}^\alpha(K_1)}$ on a compact thickening
$K \subseteq K_1 \subseteq \Omega$. -/
theorem local_holder_x_of_le_one_add_theta {B : BlockDrift d} (hB : B.NonDegenerate)
    {Ω K : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω) (hK : IsCompact K)
    (hKne : K.Nonempty) (hKΩ : K ⊆ Ω) {θ α : ℝ} (hθ : 0 < θ) (hα0 : 0 < α)
    (hα : α ≤ 1 + θ) :
    ∃ (K₁ : Set (KolmogorovGroup B.toCLM)) (δ : ℝ) (C : ℝ),
      IsCompact K₁ ∧ K₁.Nonempty ∧ K ⊆ K₁ ∧ K₁ ⊆ Ω ∧ 0 < δ ∧ 0 ≤ C ∧
      ∀ {u : KolmogorovGroup B.toCLM → ℝ}, InLocalIntrinsicHolder B Ω θ α u →
        ∀ z ∈ K, ∀ h : VecSpace d, ‖h‖ ≤ δ →
          (⟨z.t, (z.ξ.1 + h, z.ξ.2)⟩ : KolmogorovGroup B.toCLM) ∈ Ω ∧
            |u ⟨z.t, (z.ξ.1 + h, z.ξ.2)⟩ - u z| ≤
              C * localInhomogeneousNorm B Ω K₁ θ α u * ‖h‖ ^ (α / (θ + 1)) := by
  obtain ⟨K₁, ρ, hρ, hK₁, hK₁ne, hKK₁, hK₁Ω, hthick⟩ :=
    exists_compact_thickening_loc hΩ hK hKne hKΩ
  obtain ⟨δ, hδ, C, hC, hbd⟩ :=
    local_holder_x_of_le_one_add_theta_on_thickening hB hΩ hK hKne hK₁ hK₁ne hK₁Ω hρ hthick
      hθ hα0 hα
  exact ⟨K₁, δ, C, hK₁, hK₁ne, hKK₁, hK₁Ω, hδ, hC, hbd⟩

/-- Homogeneous Galilean local spatial Hölder bound on a compact thickening `K ⊆ K₁ ⊆ Ω` for
$\alpha \in (0, 1 + \vartheta]$ using only `localIntrinsicHolderSeminorm`. -/
theorem local_holder_x_galilean_of_le_one_add_theta_on_thickening
    {Ω K K₁ : Set (KolmogorovGroup (galileanBlockDrift d).toCLM)} {ρ : ℝ}
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKne : K.Nonempty) (hK₁ : IsCompact K₁)
    (hK₁ne : K₁.Nonempty) (hK₁Ω : K₁ ⊆ Ω) (hρ : 0 < ρ)
    (hthick : ∀ z ∈ K, ∀ q : KolmogorovGroup (galileanBlockDrift d).toCLM,
      dist (z.t, z.ξ) (q.t, q.ξ) ≤ ρ → q ∈ K₁)
    {θ α : ℝ} (hθ : 0 < θ) (hα0 : 0 < α) (hα : α ≤ 1 + θ) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ {u : KolmogorovGroup (galileanBlockDrift d).toCLM → ℝ},
      InLocalIntrinsicHolder (galileanBlockDrift d) Ω θ α u →
      ∀ z ∈ K, ∀ h : VecSpace d, ‖h‖ ≤ δ →
        (⟨z.t, (z.ξ.1 + h, z.ξ.2)⟩ : KolmogorovGroup (galileanBlockDrift d).toCLM) ∈ Ω ∧
          |u ⟨z.t, (z.ξ.1 + h, z.ξ.2)⟩ - u z| ≤
            C * localIntrinsicHolderSeminorm (galileanBlockDrift d) Ω K₁ θ α u *
              ‖h‖ ^ (α / (θ + 1)) := by
  let B := galileanBlockDrift d
  have hB : B.NonDegenerate := galileanBlockDrift_nonDegenerate d
  by_cases hd0 : d = 0
  · subst hd0; exact local_holder_x_d_zero hK₁Ω hρ hthick hθ hα0 _
  have : NeZero d := ⟨hd0⟩
  let δ₁ := domainExitRadius B Ω K₁
  have hδ₁ : 0 < δ₁ := domainExitRadius_pos hΩ hK₁ hK₁ne hK₁Ω
  have hB_sq : B.toCLM ^ 2 = 0 := by
    rw [galileanBlockDrift_toCLM]; exact galileanShearCLM_sq
  have hrem0 : ∀ w τ, remainderSeries B θ w τ = 0 := fun w τ ↦ by
    rw [remainderSeries_def]; simp [pow_add, hB_sq]
  obtain ⟨R_K, hR_pos, hR_bdd⟩ := compact_xi_radius_loc hK
  let M_exp : ℝ := ‖B.toCLM‖ * Real.exp ‖B.toCLM‖ * (R_K + 1) + 1
  let W_max : ℝ := 2 + 2 * ‖B.B₂₂‖ + 2 * Real.exp ‖B.toCLM‖
  let τ_max : ℝ := min 1 (min (ρ / (4 * (W_max + 1))) (δ₁ / (2 * W_max)))
  let r_max : ℝ := min (ρ / (2 * M_exp)) (δ₁ / 2)
  obtain ⟨hW_pos, hτ_max, hr_max⟩ := connect_radii_pos B hρ hδ₁ hR_pos
  let δ : ℝ := min (τ_max ^ (θ + 1)) (r_max ^ ((θ + 1) / θ))
  have hδ_pos : 0 < δ := lt_min (Real.rpow_pos_of_pos hτ_max _) (Real.rpow_pos_of_pos hr_max _)
  let C : ℝ := 2 + 2 * (1 + Real.exp 1) * (Real.sqrt d + 1) ^ (1 + θ)
  have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨δ, hδ_pos, C, hC_nn, fun {u} hu z hz h hh ↦ ?_⟩
  by_cases hh0 : h = 0
  · subst hh0; exact local_holder_x_h_zero hK₁Ω hρ hthick hθ hα0 u _ hz
  have hnorm_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh0
  let w : VecSpace d := (1 / ‖h‖) • h
  let τ : ℝ := ‖h‖ ^ (1 / (θ + 1))
  have hτ_pos : 0 < τ := Real.rpow_pos_of_pos hnorm_pos _
  have hw : ‖w‖ = 1 := by simp [w, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
  have hτ_le_τmax : τ ≤ τ_max := by
    have h2 := Real.rpow_le_rpow (norm_nonneg h) (hh.trans (min_le_left _ _))
      (by positivity : 0 ≤ (1 : ℝ) / (θ + 1))
    rwa [← Real.rpow_mul hτ_max.le, mul_one_div_cancel (by linarith : θ + 1 ≠ 0), Real.rpow_one]
      at h2
  have hτ1 : τ ≤ 1 := hτ_le_τmax.trans (min_le_left _ _)
  have hτθ_le : τ ^ θ ≤ r_max := by
    have h2 := Real.rpow_le_rpow (norm_nonneg h) (hh.trans (min_le_right _ _))
      (div_nonneg hθ.le (by linarith : 0 ≤ θ + 1))
    rw [← Real.rpow_mul hr_max.le, div_mul_div_cancel₀ hθ.ne', div_self (by linarith : θ + 1 ≠ 0),
      Real.rpow_one] at h2
    rwa [show τ ^ θ = ‖h‖ ^ (θ / (θ + 1)) by
      dsimp [τ]; rw [← Real.rpow_mul hnorm_pos.le, one_div_mul_eq_div]]
  have hτW_r : τ * W_max ≤ min (ρ / 4) (δ₁ / 2) := tau_mul_Wmax_le_min hρ hW_pos hτ_le_τmax
  have hh_ρ4 : ‖h‖ ≤ ρ / 4 := by
    have h1 := hh.trans (min_le_left _ _)
    have hτm1 : τ_max ≤ 1 := min_le_left _ _
    have h2 : τ_max ^ (θ + 1) ≤ τ_max :=
      (Real.rpow_le_rpow_of_exponent_ge hτ_max hτm1 (by linarith : (1 : ℝ) ≤ θ + 1)).trans_eq
        (Real.rpow_one _)
    exact (h1.trans h2).trans ((min_le_right _ _).trans ((min_le_left _ _).trans
      (by rw [div_le_iff₀ (by positivity : 0 < 4 * (W_max + 1))]; nlinarith)))
  have hmap : ∀ q : KolmogorovGroup B.toCLM, connectMap B θ w τ q = ⟨q.t, (q.ξ.1 + h, q.ξ.2)⟩ :=
    fun q ↦ by
      rw [connectMap_eq B hθ hτ_pos.le w q, hrem0 w τ]
      have hB12 : (τ ^ (θ + 1)) • (B.B₁₂ w) = h := by
        dsimp [B, τ, w]
        rw [galileanBlockDrift_B₁₂, ContinuousLinearMap.id_apply, smul_smul,
          ← Real.rpow_mul hnorm_pos.le, one_div_mul_cancel (by linarith : θ + 1 ≠ 0),
          Real.rpow_one, mul_one_div_cancel hnorm_pos.ne', one_smul]
      ext <;> simp [hB12]
  have hz₅_eq : trajZ₅ B θ w τ z = ⟨z.t, (z.ξ.1 + h, z.ξ.2)⟩ :=
    trajZ5_eq_of_rem0_B22_zero (by simp) θ w h τ z (hrem0 w τ) (hmap z)
  obtain ⟨hmemΩ, hz₂_mem, hz₃_mem, hz₄_mem, hz₅_mem, _, hz₄_eq, hτθ_δ₁, hτw_δ₁, _, _,
    hm1, hm1b, hm2, _, _⟩ := connectMap_step_bounds_loc hρ hδ₁ hK₁Ω hthick
      hR_bdd hR_pos hθ hw hτ_pos.le hτ1 hτθ_le hτW_r hh_ρ4 hz (hmap z)
  refine ⟨hmemΩ, ?_⟩
  have h14 := local_four_step_diff_le hB hΩ hK₁ hK₁ne hK₁Ω hθ hα0 hα hu hw hτ_pos hz₃_mem hz₂_mem
    hz₄_mem hτθ_δ₁ hτw_δ₁ hm1b hm2
  rw [hz₅_eq] at h14
  have hτα : τ ^ α = ‖h‖ ^ (α / (θ + 1)) := by
    dsimp [τ]; rw [← Real.rpow_mul hnorm_pos.le, one_div_mul_eq_div]
  rwa [hτα] at h14

/-- Homogeneous Galilean local spatial Hölder bound for $\alpha \in (0, 1 + \vartheta]$ using
only the homogeneous seminorm `localIntrinsicHolderSeminorm` on a compact thickening `K₁`. -/
theorem local_holder_x_galilean_of_le_one_add_theta
    {Ω K : Set (KolmogorovGroup (galileanBlockDrift d).toCLM)}
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKne : K.Nonempty) (hKΩ : K ⊆ Ω)
    {θ α : ℝ} (hθ : 0 < θ) (hα0 : 0 < α) (hα : α ≤ 1 + θ) :
    ∃ (K₁ : Set (KolmogorovGroup (galileanBlockDrift d).toCLM)) (δ : ℝ) (C : ℝ),
      IsCompact K₁ ∧ K₁.Nonempty ∧ K ⊆ K₁ ∧ K₁ ⊆ Ω ∧ 0 < δ ∧ 0 ≤ C ∧
      ∀ {u : KolmogorovGroup (galileanBlockDrift d).toCLM → ℝ},
        InLocalIntrinsicHolder (galileanBlockDrift d) Ω θ α u →
        ∀ z ∈ K, ∀ h : VecSpace d, ‖h‖ ≤ δ →
          (⟨z.t, (z.ξ.1 + h, z.ξ.2)⟩ : KolmogorovGroup (galileanBlockDrift d).toCLM) ∈ Ω ∧
            |u ⟨z.t, (z.ξ.1 + h, z.ξ.2)⟩ - u z| ≤
              C * localIntrinsicHolderSeminorm (galileanBlockDrift d) Ω K₁ θ α u *
                ‖h‖ ^ (α / (θ + 1)) := by
  obtain ⟨K₁, ρ, hρ, hK₁, hK₁ne, hKK₁, hK₁Ω, hthick⟩ :=
    exists_compact_thickening_loc hΩ hK hKne hKΩ
  obtain ⟨δ, hδ, C, hC, hbd⟩ :=
    local_holder_x_galilean_of_le_one_add_theta_on_thickening hΩ hK hKne hK₁ hK₁ne hK₁Ω hρ hthick
      hθ hα0 hα
  exact ⟨K₁, δ, C, hK₁, hK₁ne, hKK₁, hK₁Ω, hδ, hC, hbd⟩

private lemma blockDrift_toCLM_sq_eq_zero {B : BlockDrift d}
    (h11 : B.B₁₁ = 0) (h21 : B.B₂₁ = 0) (h22 : B.B₂₂ = 0) :
    B.toCLM ^ 2 = 0 :=
  ContinuousLinearMap.ext fun p ↦ by
    simp [pow_two, BlockDrift.toCLM_apply, h11, h21, h22]

/-- Homogeneous local spatial Hölder bound for arbitrary invertible $B_{12}$ with
$B_{11} = B_{21} = B_{22} = 0$ on a compact thickening `K ⊆ K₁ ⊆ Ω` for $\alpha \in (0, 1 +
\vartheta]$, using only `localIntrinsicHolderSeminorm`. -/
theorem local_holder_x_homogeneous_of_le_one_add_theta_on_thickening {B : BlockDrift d}
    (hB : B.NonDegenerate) (h11 : B.B₁₁ = 0) (h21 : B.B₂₁ = 0) (h22 : B.B₂₂ = 0)
    {Ω K K₁ : Set (KolmogorovGroup B.toCLM)} {ρ : ℝ}
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKne : K.Nonempty) (hK₁ : IsCompact K₁)
    (hK₁ne : K₁.Nonempty) (hK₁Ω : K₁ ⊆ Ω) (hρ : 0 < ρ)
    (hthick : ∀ z ∈ K, ∀ q : KolmogorovGroup B.toCLM, dist (z.t, z.ξ) (q.t, q.ξ) ≤ ρ → q ∈ K₁)
    {θ α : ℝ} (hθ : 0 < θ) (hα0 : 0 < α) (hα : α ≤ 1 + θ) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ {u : KolmogorovGroup B.toCLM → ℝ},
      InLocalIntrinsicHolder B Ω θ α u →
      ∀ z ∈ K, ∀ h : VecSpace d, ‖h‖ ≤ δ →
        (⟨z.t, (z.ξ.1 + h, z.ξ.2)⟩ : KolmogorovGroup B.toCLM) ∈ Ω ∧
          |u ⟨z.t, (z.ξ.1 + h, z.ξ.2)⟩ - u z| ≤
            C * localIntrinsicHolderSeminorm B Ω K₁ θ α u * ‖h‖ ^ (α / (θ + 1)) := by
  by_cases hd0 : d = 0
  · subst hd0; exact local_holder_x_d_zero hK₁Ω hρ hthick hθ hα0 _
  have : NeZero d := ⟨hd0⟩
  let δ₁ := domainExitRadius B Ω K₁
  have hδ₁ : 0 < δ₁ := domainExitRadius_pos hΩ hK₁ hK₁ne hK₁Ω
  have hB_sq : B.toCLM ^ 2 = 0 := blockDrift_toCLM_sq_eq_zero h11 h21 h22
  have hrem0 : ∀ w τ, remainderSeries B θ w τ = 0 := fun w τ ↦ by
    rw [remainderSeries_def]; simp [pow_add, hB_sq]
  obtain ⟨R_K, hR_pos, hR_bdd⟩ := compact_xi_radius_loc hK
  let M_exp : ℝ := ‖B.toCLM‖ * Real.exp ‖B.toCLM‖ * (R_K + 1) + 1
  let C_B : ℝ := ‖B.invB₁₂ hB‖ ^ (1 / (θ + 1))
  have hCB0 : 0 ≤ C_B := Real.rpow_nonneg (norm_nonneg _) _
  let W_max : ℝ := 2 + 2 * ‖B.B₂₂‖ + 2 * Real.exp ‖B.toCLM‖
  let τ_max : ℝ := min 1 (min (ρ / (4 * (W_max + 1))) (δ₁ / (2 * W_max)))
  let r_max : ℝ := min (ρ / (2 * M_exp)) (δ₁ / 2)
  obtain ⟨hW_pos, hτ_max, hr_max⟩ := connect_radii_pos B hρ hδ₁ hR_pos
  let δ : ℝ := min ((τ_max / (C_B + 1)) ^ (θ + 1)) ((r_max / (C_B ^ θ + 1)) ^ ((θ + 1) / θ))
  have hδ_pos : 0 < δ :=
    lt_min (Real.rpow_pos_of_pos (div_pos hτ_max (by positivity)) _)
      (Real.rpow_pos_of_pos (div_pos hr_max (by positivity)) _)
  let c₄ : ℝ := 2 + 2 * (1 + Real.exp 1) * (Real.sqrt d + 1) ^ (1 + θ)
  let C : ℝ := c₄ * C_B ^ α
  have hC_nn : 0 ≤ C := by dsimp only [C, c₄]; positivity
  refine ⟨δ, hδ_pos, C, hC_nn, fun {u} hu z hz h hh ↦ ?_⟩
  by_cases hh0 : h = 0
  · subst hh0; exact local_holder_x_h_zero hK₁Ω hρ hthick hθ hα0 u _ hz
  have hnorm_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh0
  let w₀ : VecSpace d := B.invB₁₂ hB h
  have hw₀_ne : w₀ ≠ 0 := by
    intro hw0
    have h0 : B.B₁₂ w₀ = 0 := by rw [hw0, map_zero]
    rw [B.B₁₂_invB₁₂ hB h] at h0
    exact hh0 h0
  have hw₀_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀_ne
  let w : VecSpace d := (1 / ‖w₀‖) • w₀
  let τ : ℝ := ‖w₀‖ ^ (1 / (θ + 1))
  have hτ_pos : 0 < τ := Real.rpow_pos_of_pos hw₀_pos _
  have hw : ‖w‖ = 1 := by simp [w, norm_smul, inv_mul_cancel₀ hw₀_pos.ne']
  have hw₀_le : ‖w₀‖ ≤ ‖B.invB₁₂ hB‖ * ‖h‖ := (B.invB₁₂ hB).le_opNorm h
  have hτ_le : τ ≤ C_B * ‖h‖ ^ (1 / (θ + 1)) := by
    calc τ = ‖w₀‖ ^ (1 / (θ + 1)) := rfl
      _ ≤ (‖B.invB₁₂ hB‖ * ‖h‖) ^ (1 / (θ + 1)) :=
        Real.rpow_le_rpow hw₀_pos.le hw₀_le (by positivity)
      _ = C_B * ‖h‖ ^ (1 / (θ + 1)) :=
        Real.mul_rpow (norm_nonneg _) (norm_nonneg _)
  have hτ_le_τmax : τ ≤ τ_max := by
    have h2 := Real.rpow_le_rpow (norm_nonneg h) (hh.trans (min_le_left _ _))
      (by positivity : 0 ≤ (1 : ℝ) / (θ + 1))
    rw [← Real.rpow_mul (by positivity : 0 ≤ τ_max / (C_B + 1)),
      mul_one_div_cancel (by linarith : θ + 1 ≠ 0), Real.rpow_one] at h2
    exact hτ_le.trans ((mul_le_mul_of_nonneg_left h2 hCB0).trans
      ((mul_le_mul_of_nonneg_right (by linarith : C_B ≤ C_B + 1) (by positivity)).trans_eq
        (mul_div_cancel₀ _ (by positivity : C_B + 1 ≠ 0))))
  have hτ1 : τ ≤ 1 := hτ_le_τmax.trans (min_le_left _ _)
  have hτθ_le : τ ^ θ ≤ r_max := by
    have h2 := Real.rpow_le_rpow (norm_nonneg h) (hh.trans (min_le_right _ _))
      (div_nonneg hθ.le (by linarith : 0 ≤ θ + 1))
    rw [← Real.rpow_mul (by positivity : 0 ≤ r_max / (C_B ^ θ + 1)),
      div_mul_div_cancel₀ hθ.ne', div_self (by linarith : θ + 1 ≠ 0), Real.rpow_one] at h2
    have h3 : τ ^ θ ≤ C_B ^ θ * ‖h‖ ^ (θ / (θ + 1)) := by
      calc τ ^ θ ≤ (C_B * ‖h‖ ^ (1 / (θ + 1))) ^ θ := Real.rpow_le_rpow hτ_pos.le hτ_le hθ.le
        _ = C_B ^ θ * (‖h‖ ^ (1 / (θ + 1))) ^ θ :=
          Real.mul_rpow hCB0 (Real.rpow_nonneg (norm_nonneg h) _)
        _ = C_B ^ θ * ‖h‖ ^ (θ / (θ + 1)) := by
          rw [← Real.rpow_mul (norm_nonneg h), one_div_mul_eq_div]
    exact h3.trans ((mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hCB0 _)).trans
      ((mul_le_mul_of_nonneg_right (by linarith : C_B ^ θ ≤ C_B ^ θ + 1) (by positivity)).trans_eq
        (mul_div_cancel₀ _ (by positivity : C_B ^ θ + 1 ≠ 0))))
  have hτW_r : τ * W_max ≤ min (ρ / 4) (δ₁ / 2) := tau_mul_Wmax_le_min hρ hW_pos hτ_le_τmax
  have hh_ρ4 : ‖h‖ ≤ ρ / 4 := by
    have h1 := hh.trans (min_le_left _ _)
    have hτm1 : τ_max ≤ 1 := min_le_left _ _
    have h2 : (τ_max / (C_B + 1)) ^ (θ + 1) ≤ τ_max / (C_B + 1) :=
      (Real.rpow_le_rpow_of_exponent_ge (div_pos hτ_max (by positivity))
        ((div_le_one (by positivity : 0 < C_B + 1)).mpr (by linarith))
        (by linarith : (1 : ℝ) ≤ θ + 1)).trans_eq (Real.rpow_one _)
    have h3 : ‖h‖ ≤ τ_max := h1.trans (h2.trans
      ((div_le_iff₀ (by positivity : 0 < C_B + 1)).mpr (by nlinarith)))
    exact h3.trans ((min_le_right _ _).trans ((min_le_left _ _).trans
      (by rw [div_le_iff₀ (by positivity : 0 < 4 * (W_max + 1))]; nlinarith)))
  have hmap : ∀ q : KolmogorovGroup B.toCLM, connectMap B θ w τ q = ⟨q.t, (q.ξ.1 + h, q.ξ.2)⟩ :=
    fun q ↦ by
      rw [connectMap_eq B hθ hτ_pos.le w q, hrem0 w τ]
      have hB12 : (τ ^ (θ + 1)) • (B.B₁₂ w) = h := by
        have hτ_pow : τ ^ (θ + 1) = ‖w₀‖ := by
          dsimp [τ]
          rw [← Real.rpow_mul hw₀_pos.le, one_div_mul_cancel (by linarith : θ + 1 ≠ 0),
            Real.rpow_one]
        have hBw : B.B₁₂ w = (1 / ‖w₀‖) • h := by
          dsimp [w]
          rw [B.B₁₂.map_smul, B.B₁₂_invB₁₂ hB h]
        rw [hτ_pow, hBw, smul_smul, mul_one_div_cancel hw₀_pos.ne', one_smul]
      ext <;> simp [hB12]
  have hz₅_eq : trajZ₅ B θ w τ z = ⟨z.t, (z.ξ.1 + h, z.ξ.2)⟩ :=
    trajZ5_eq_of_rem0_B22_zero h22 θ w h τ z (hrem0 w τ) (hmap z)
  obtain ⟨hmemΩ, hz₂_mem, hz₃_mem, hz₄_mem, _, _, _, hτθ_δ₁, hτw_δ₁, _, _,
    _, hm1b, hm2, _, _⟩ := connectMap_step_bounds_loc hρ hδ₁ hK₁Ω hthick
      hR_bdd hR_pos hθ hw hτ_pos.le hτ1 hτθ_le hτW_r hh_ρ4 hz (hmap z)
  refine ⟨hmemΩ, ?_⟩
  have h14 := local_four_step_diff_le hB hΩ hK₁ hK₁ne hK₁Ω hθ hα0 hα hu hw hτ_pos hz₃_mem hz₂_mem
    hz₄_mem hτθ_δ₁ hτw_δ₁ hm1b hm2
  rw [hz₅_eq] at h14
  have hτα : τ ^ α ≤ C_B ^ α * ‖h‖ ^ (α / (θ + 1)) := by
    calc τ ^ α ≤ (C_B * ‖h‖ ^ (1 / (θ + 1))) ^ α := Real.rpow_le_rpow hτ_pos.le hτ_le hα0.le
      _ = C_B ^ α * ‖h‖ ^ (α / (θ + 1)) := by
        rw [Real.mul_rpow hCB0 (Real.rpow_nonneg (norm_nonneg _) _),
          ← Real.rpow_mul (norm_nonneg h), one_div_mul_eq_div]
  calc |u ⟨z.t, (z.ξ.1 + h, z.ξ.2)⟩ - u z|
    _ ≤ c₄ * localIntrinsicHolderSeminorm B Ω K₁ θ α u * τ ^ α := h14
    _ ≤ C * localIntrinsicHolderSeminorm B Ω K₁ θ α u * ‖h‖ ^ (α / (θ + 1)) := by
      dsimp only [C]
      rw [mul_assoc _ (C_B ^ α), mul_comm (C_B ^ α), ← mul_assoc,
        mul_assoc (c₄ * localIntrinsicHolderSeminorm B Ω K₁ θ α u)]
      exact mul_le_mul_of_nonneg_left hτα
        (mul_nonneg (by dsimp [c₄]; positivity)
          (localIntrinsicHolderSeminorm_nonneg _ _ _ _ _ _))

/-- Homogeneous local spatial Hölder bound for arbitrary invertible $B_{12}$ with
$B_{11} = B_{21} = B_{22} = 0$ on a compact thickening `K₁` for $\alpha \in (0, 1 + \vartheta]$,
using only `localIntrinsicHolderSeminorm`. -/
theorem local_holder_x_homogeneous_of_le_one_add_theta {B : BlockDrift d}
    (hB : B.NonDegenerate) (h11 : B.B₁₁ = 0) (h21 : B.B₂₁ = 0) (h22 : B.B₂₂ = 0)
    {Ω K : Set (KolmogorovGroup B.toCLM)}
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKne : K.Nonempty) (hKΩ : K ⊆ Ω)
    {θ α : ℝ} (hθ : 0 < θ) (hα0 : 0 < α) (hα : α ≤ 1 + θ) :
    ∃ (K₁ : Set (KolmogorovGroup B.toCLM)) (δ : ℝ) (C : ℝ),
      IsCompact K₁ ∧ K₁.Nonempty ∧ K ⊆ K₁ ∧ K₁ ⊆ Ω ∧ 0 < δ ∧ 0 ≤ C ∧
      ∀ {u : KolmogorovGroup B.toCLM → ℝ},
        InLocalIntrinsicHolder B Ω θ α u →
        ∀ z ∈ K, ∀ h : VecSpace d, ‖h‖ ≤ δ →
          (⟨z.t, (z.ξ.1 + h, z.ξ.2)⟩ : KolmogorovGroup B.toCLM) ∈ Ω ∧
            |u ⟨z.t, (z.ξ.1 + h, z.ξ.2)⟩ - u z| ≤
              C * localIntrinsicHolderSeminorm B Ω K₁ θ α u * ‖h‖ ^ (α / (θ + 1)) := by
  obtain ⟨K₁, ρ, hρ, hK₁, hK₁ne, hKK₁, hK₁Ω, hthick⟩ :=
    exists_compact_thickening_loc hΩ hK hKne hKΩ
  obtain ⟨δ, hδ, C, hC, hbd⟩ :=
    local_holder_x_homogeneous_of_le_one_add_theta_on_thickening hB h11 h21 h22 hΩ hK hKne hK₁
      hK₁ne hK₁Ω hρ hthick hθ hα0 hα
  exact ⟨K₁, δ, C, hK₁, hK₁ne, hKK₁, hK₁Ω, hδ, hC, hbd⟩

end Papers.arxiv_2309_16350
