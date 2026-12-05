module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiyu Tan, "On Lagrange multipliers of
   constrained optimization in Hilbert spaces", arXiv:2306.03261,
   https://arxiv.org/abs/2306.03261. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2306_03261.PoissonOperator
import «Papers».arxiv_2306_03261.EllipticRegularity
import «Papers».arxiv_2306_03261.StrongConvexity
import PaperLib.Analysis.EllipticBoundaryContinuity.ContinuousRepresentative
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Schmidt
import TauCeti.Analysis.PDE.ClassicalSolution

/-!
# State-Constrained Elliptic Optimal Control Multiplier Non-Existence

Explicit state-constrained elliptic optimal control counterexamples on any nonempty bounded convex
planar domain `Ω ⊆ ℝ²` (and concretely on `unitSquare2D = (0, 1)²`): we construct `yd ∈ L²(Ω)`
and `a, b ∈ L^∞(Ω)` with `a(x) < b(x)` everywhere such that the unique global minimizer `uStar`
admits a W-AKKT sequence and a unique stacked essential Lagrange multiplier in `L²(Ω) × L²(Ω)` for
`Su = ((-Δ)⁻¹ u, u)`, yet admits neither an essential nor a proper Lagrange multiplier in `L²(Ω)`
for pure state constraints `(-Δ)⁻¹ u ∈ Y_{ad,2}` and no stacked proper Lagrange multiplier in
`L²(Ω) × L²(Ω)`.

## Main declarations

- `Papers.arxiv_2306_03261.unitSquare2D`, `nonempty_unitSquare2D`, `isBounded_unitSquare2D`,
  `convex_unitSquare2D`: open planar unit square `(0, 1) × (0, 1) ⊆ ℝ²`.
- `Papers.arxiv_2306_03261.exists_stateConstrained_poisson_wakkt_without_multiplier`: genuine PDE
  state-constrained `L²(Ω)` multiplier non-existence on any nonempty bounded convex `Ω ⊆ ℝ²`.
- `Papers.arxiv_2306_03261.exists_stateConstrained_poisson_wakkt_without_multiplier_unitSquare2D`:
  specialization to `unitSquare2D`.

## Source correspondence

- `KKT_Tan.tex` (`arXiv:2306.03261v2`), commented-out Section 5.1–5.2 (`sec:OCP`, formalized
  extension from commented-out manuscript material; see `README.md#formalization-notes` regarding
  stacked `Su = (Lu, u)`).
-/

namespace Papers.arxiv_2306_03261

open Filter Topology TopologicalSpace InnerProductSpace Set MeasureTheory
open scoped ENNReal NNReal

public section

noncomputable section

section StateConstrainedNonExistence

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

private lemma exists_disjoint_balls_subset {n : ℕ}
    (Omega : Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).Nonempty) :
    ∃ (x : ℕ → EuclideanSpace ℝ (Fin (n + 1))) (ρ : ℕ → ℝ), (∀ k, 0 < ρ k) ∧
      (∀ k, Metric.ball (x k) (ρ k) ⊆ (Omega : Set _)) ∧
      Pairwise (fun j k ↦ Disjoint (Metric.ball (x j) (ρ j)) (Metric.ball (x k) (ρ k))) := by
  obtain ⟨x₀, hx₀⟩ := hOmega_ne
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.mp Omega.isOpen x₀ hx₀
  let e₀ : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  let t : ℕ → ℝ := fun k ↦ r₀ / (2 : ℝ) ^ (k + 1)
  let ρ : ℕ → ℝ := fun k ↦ r₀ / (2 : ℝ) ^ (k + 3)
  let x : ℕ → EuclideanSpace ℝ (Fin (n + 1)) := fun k ↦ x₀ + t k • e₀
  refine ⟨x, ρ, fun k ↦ by dsimp [ρ]; positivity, fun k y hy ↦ hball₀ ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
    have hsub : y - x₀ = (y - x k) + t k • e₀ := by dsimp [x]; abel
    have hdiv : r₀ / (2 : ℝ) ^ k ≤ r₀ := div_le_self hr₀.le (one_le_pow₀ (by norm_num))
    have hsum : ρ k + t k < r₀ := by
      dsimp [ρ, t]
      have : r₀ / (2 : ℝ) ^ (k + 3) + r₀ / (2 : ℝ) ^ (k + 1) = (5 / 8 : ℝ) * (r₀ / 2 ^ k) := by
        ring
      linarith
    calc ‖y - x₀‖ ≤ ‖y - x k‖ + ‖t k • e₀‖ := hsub ▸ norm_add_le _ _
      _ = ‖y - x k‖ + t k := by
        rw [norm_smul, he₀, mul_one, Real.norm_of_nonneg (by dsimp [t]; positivity)]
      _ < r₀ := (add_lt_add_left hy _).trans hsum
  · have hlt : ∀ {j k : ℕ}, j < k → Disjoint (Metric.ball (x j) (ρ j)) (Metric.ball (x k) (ρ k)) :=
      fun {j k} hjk ↦ Metric.ball_disjoint_ball <| by
        have hdiff : x j - x k = (t j - t k) • e₀ := by dsimp [x]; rw [sub_smul]; abel
        have htk : t k ≤ r₀ / (2 : ℝ) ^ (j + 2) :=
          div_le_div_of_nonneg_left hr₀.le (by positivity)
            (pow_le_pow_right₀ (by norm_num) (by omega))
        have hρk : ρ k ≤ ρ j :=
          div_le_div_of_nonneg_left hr₀.le (by positivity)
            (pow_le_pow_right₀ (by norm_num) (by omega))
        have h1 :
            r₀ / (2 : ℝ) ^ (j + 1) - r₀ / (2 : ℝ) ^ (j + 2) = 2 * (r₀ / (2 : ℝ) ^ (j + 3)) := by
          ring
        have hgap : ρ j + ρ k ≤ t j - t k := by
          dsimp [ρ, t] at htk hρk ⊢; linarith
        have hpos_diff : 0 ≤ t j - t k := le_trans (by dsimp [ρ]; positivity) hgap
        rw [dist_eq_norm, hdiff, norm_smul, he₀, mul_one, Real.norm_of_nonneg hpos_diff]
        exact hgap
    exact fun j k hjk ↦ (lt_or_gt_of_ne hjk).elim hlt fun h ↦ (hlt h).symm

private lemma exists_orthonormal_nonneg_in_range_poisson {n : ℕ}
    (Omega : Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).Nonempty)
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))
    ∃ e : ℕ → Lp ℝ 2 μ, Orthonormal ℝ e ∧ (∀ k, ∀ᵐ x ∂μ, 0 ≤ e k x) ∧
      (∀ k, e k ∈ Set.range (poissonSolutionOp Omega hOmega_bdd)) := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hOmega_bdd.measure_lt_top.ne
  obtain ⟨xc, ρ, hρ, hball_sub, hdisj⟩ := exists_disjoint_balls_subset Omega hOmega_ne
  have hex : ∀ k : ℕ, ∃ e_k : Lp ℝ 2 μ, ‖e_k‖ = 1 ∧ (∀ᵐ x ∂μ, 0 ≤ e_k x) ∧
      (∀ᵐ x ∂μ, x ∉ Metric.ball (xc k) (ρ k) → e_k x = 0) ∧
      e_k ∈ Set.range (poissonSolutionOp Omega hOmega_bdd) := fun k ↦ by
    obtain ⟨g, hgs, -, hgcd, hgrange, hg1⟩ := exists_contDiff_tsupport_subset
      (E := EuclideanSpace ℝ (Fin (n + 1))) (n := (2 : ℕ∞))
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (hρ k)))
    have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ (hgrange ⟨x, rfl⟩).1
    have hg_mem : MemLp g 2 μ := MemLp.of_bound hgcd.continuous.aestronglyMeasurable 1
      (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn x)]; exact (hgrange ⟨x, rfl⟩).2)
    let gLp : Lp ℝ 2 μ := hg_mem.toLp g
    have hgLp_ne : gLp ≠ 0 := fun h0 ↦ by
      have hopen : IsOpen {x | (1 / 2 : ℝ) < g x} := isOpen_lt continuous_const hgcd.continuous
      have hpos : 0 < volume ({x | (1 / 2 : ℝ) < g x} ∩ (Omega : Set _)) :=
        (hopen.inter Omega.isOpen).measure_pos volume
          ⟨xc k, by change (1 / 2 : ℝ) < g (xc k); rw [hg1]; norm_num,
            hball_sub k (Metric.mem_ball_self (hρ k))⟩
      have hae0 : g =ᵐ[μ] 0 :=
        hg_mem.coeFn_toLp.symm.trans
          ((congrArg (fun x : Lp ℝ 2 μ ↦ (x : _ → ℝ)) h0).eventuallyEq.trans (Lp.coeFn_zero ℝ 2 μ))
      refine hpos.ne' ?_
      rw [← Measure.restrict_apply hopen.measurableSet]
      refine measure_mono_null (fun x (hx : (1 / 2 : ℝ) < g x) ↦ ?_) (ae_iff.mp hae0)
      change g x ≠ 0; linarith
    have hnorm_pos : 0 < ‖gLp‖ := norm_pos_iff.mpr hgLp_ne
    have hcont_Δ : Continuous (Laplacian.laplacian g) := hgcd.continuous_laplacian
    obtain ⟨MΔ, hMΔ⟩ :=
      hOmega_bdd.isCompact_closure.exists_bound_of_continuousOn hcont_Δ.continuousOn
    have hΔ_mem : MemLp (Laplacian.laplacian g) 2 μ := MemLp.of_bound hcont_Δ.aestronglyMeasurable
      MΔ (by filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet] with x hx
             exact hMΔ x (subset_closure hx))
    have hg_fr : ∀ x ∈ frontier (Omega : Set _), g x = 0 := fun x hx ↦
      image_eq_zero_of_notMem_tsupport fun hts ↦
        (Omega.isOpen.frontier_eq ▸ hx).2 (hball_sub k (hgs hts))
    obtain ⟨u_g, hu_g_ae, hu_g_sol⟩ :=
      TauCeti.PDE.exists_isWeakSolutionDirichlet_laplacian_of_contDiffOn hOmega_bdd
        hgcd.contDiffOn hgcd.continuous.continuousOn hg_fr hΔ_mem
    have hg_eq : poissonSolutionOp Omega hOmega_bdd (hΔ_mem.neg.toLp _) = gLp := by
      rw [poissonSolutionOp_apply, poissonWeakSolutionOp_eq_weakSolutionDirichlet,
        ← TauCeti.PDE.eq_weakSolutionDirichlet _ _ hu_g_sol]
      exact Lp.ext_iff.mpr (hu_g_ae.trans hg_mem.coeFn_toLp.symm)
    refine ⟨‖gLp‖⁻¹ • gLp, by rw [norm_smul, norm_inv, Real.norm_of_nonneg hnorm_pos.le,
      inv_mul_cancel₀ hnorm_pos.ne'], ?_, ?_,
      ⟨‖gLp‖⁻¹ • hΔ_mem.neg.toLp _, by rw [map_smul, hg_eq]⟩⟩
    · filter_upwards [Lp.coeFn_smul ‖gLp‖⁻¹ gLp, hg_mem.coeFn_toLp] with x hx1 hx2
      rw [hx1, Pi.smul_apply, hx2, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr hnorm_pos.le) (hg_nn x)
    · filter_upwards [Lp.coeFn_smul ‖gLp‖⁻¹ gLp, hg_mem.coeFn_toLp] with x hx1 hx2 hnotB
      rw [hx1, Pi.smul_apply, hx2, smul_eq_mul,
        image_eq_zero_of_notMem_tsupport (fun hts ↦ hnotB (hgs hts)), mul_zero]
  choose e he_norm he_nn he_supp he_range using hex
  refine ⟨e, orthonormal_iff_ite.mpr fun j k ↦ ?_, he_nn, he_range⟩
  by_cases hjk : j = k
  · subst hjk; simp [he_norm j]
  · simp only [hjk, ↓reduceIte]; rw [L2.inner_def]; refine integral_eq_zero_of_ae ?_
    filter_upwards [he_supp j, he_supp k] with x hxj hxk
    by_cases hB : x ∈ Metric.ball (xc j) (ρ j)
    · simp [hxk (Set.disjoint_left.mp (hdisj hjk) hB)]
    · simp [hxj hB]

private lemma exists_nonneg_cone_closure_notMem_range_poisson {n : ℕ}
    (Omega : Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).Nonempty)
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))
    let L := poissonSolutionOp Omega hOmega_bdd
    ∃ w : Lp ℝ 2 μ, w ∉ Set.range L ∧ ∀ φ : Lp ℝ 2 μ, (∀ᵐ x ∂μ, 0 ≤ L φ x) → 0 ≤ ⟪w, φ⟫_ℝ := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))
  let L := poissonSolutionOp Omega hOmega_bdd
  obtain ⟨e, he_orth, he_nn, he_range⟩ :=
    exists_orthonormal_nonneg_in_range_poisson Omega hOmega_ne hOmega_bdd
  have hlim : Tendsto (fun k ↦ ‖L (e k)‖) atTop (𝓝 0) :=
    (he_orth.tendsto_norm_apply_cofinite
      (isCompactOperator_poissonSolutionOp Omega hOmega_bdd)).comp
      Nat.cofinite_eq_atTop.symm.le
  have hexN : ∀ m : ℕ, ∃ N : ℕ, ∀ k ≥ N, ‖L (e k)‖ ≤ (1 / 2 : ℝ) ^ m := fun m ↦
    let ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ((1 / 2 : ℝ) ^ m) (by positivity)
    ⟨N, fun k hk ↦ by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using (hN k hk).le⟩
  choose N hN using hexN
  let σ : ℕ → ℕ := Nat.rec (N 0) (fun m prev ↦ max (prev + 1) (N (m + 1)))
  have hσ_mono : StrictMono σ :=
    strictMono_nat_of_lt_succ fun m ↦ lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hσ_norm : ∀ m : ℕ, ‖L (e (σ m))‖ ≤ (1 / 2 : ℝ) ^ m := fun m ↦ by
    cases m with
    | zero => exact hN 0 (N 0) le_rfl
    | succ m => exact hN (m + 1) _ (le_max_right _ _)
  let ψ : ℕ → Lp ℝ 2 μ := fun m ↦ e (σ m)
  have hψ_orth : Orthonormal ℝ ψ := he_orth.comp _ hσ_mono.injective
  have hsum : Summable (fun m ↦ L (ψ m)) :=
    (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hσ_norm
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))).of_norm
  let w : Lp ℝ 2 μ := ∑' m : ℕ, L (ψ m)
  refine ⟨w, ?_, fun φ hφ ↦ ?_⟩
  · rintro ⟨u, hu⟩
    have hcoeff1 : ∀ m : ℕ, ⟪ψ m, u⟫_ℝ = 1 := fun m ↦ by
      obtain ⟨q, hq⟩ := he_range (σ m)
      have h1 : ⟪w, q⟫_ℝ = ⟪ψ m, u⟫_ℝ := by
        rw [← hu, ← adjoint_poissonSolutionOp Omega hOmega_bdd,
          ContinuousLinearMap.adjoint_inner_left, hq, real_inner_comm]
      have h2 : HasSum (fun k ↦ ⟪L (ψ k), q⟫_ℝ) ⟪w, q⟫_ℝ := by
        simpa only [real_inner_comm q, innerSL_apply_apply] using (innerSL ℝ q).hasSum hsum.hasSum
      have hterm : ∀ k : ℕ, ⟪L (ψ k), q⟫_ℝ = if k = m then 1 else 0 := fun k ↦ by
        change ⟪poissonSolutionOp Omega hOmega_bdd (ψ k), q⟫_ℝ = _
        rw [← adjoint_poissonSolutionOp Omega hOmega_bdd,
          ContinuousLinearMap.adjoint_inner_left, hq]
        exact orthonormal_iff_ite.mp hψ_orth k m
      simp_rw [hterm] at h2
      linarith [h2.unique (hasSum_ite_eq m 1)]
    obtain ⟨M, hM⟩ := exists_nat_gt (‖u‖ ^ 2)
    have hle := hψ_orth.sum_inner_products_le (x := u) (s := Finset.range M)
    simp_rw [hcoeff1, norm_one, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one] at hle
    linarith
  · have hsum_inner : HasSum (fun k ↦ ⟪L (ψ k), φ⟫_ℝ) ⟪w, φ⟫_ℝ := by
      simpa only [real_inner_comm φ, innerSL_apply_apply] using (innerSL ℝ φ).hasSum hsum.hasSum
    refine hsum_inner.nonneg fun k ↦ ?_
    change 0 ≤ ⟪poissonSolutionOp Omega hOmega_bdd (ψ k), φ⟫_ℝ
    rw [← adjoint_poissonSolutionOp Omega hOmega_bdd, ContinuousLinearMap.adjoint_inner_left,
      L2.inner_def]
    refine integral_nonneg_of_ae ?_
    filter_upwards [he_nn (σ k), hφ] with x hx1 hx2 using mul_nonneg hx2 hx1

/-- Open planar unit square `(0, 1) × (0, 1) ⊆ ℝ²`. -/
def unitSquare2D : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨{x | x 0 ∈ Set.Ioo 0 1 ∧ x 1 ∈ Set.Ioo 0 1},
    (isOpen_Ioo.preimage (EuclideanSpace.proj 0).continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj 1).continuous)⟩

/-- Nonemptiness of `unitSquare2D`. -/
theorem nonempty_unitSquare2D : (unitSquare2D : Set (EuclideanSpace ℝ (Fin 2))).Nonempty :=
  ⟨!₂[(1 / 2 : ℝ), (1 / 2 : ℝ)], by simp [unitSquare2D]; norm_num⟩

/-- Boundedness of `unitSquare2D`. -/
theorem isBounded_unitSquare2D :
    Bornology.IsBounded (unitSquare2D : Set (EuclideanSpace ℝ (Fin 2))) := by
  refine Bornology.IsBounded.subset (Metric.isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin 2)))
    (r := 2)) fun x hx ↦ ?_
  obtain ⟨hx0, hx1⟩ := hx
  rw [Metric.mem_ball, dist_zero_right, ← sq_lt_sq₀ (norm_nonneg x) (by norm_num),
    PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  nlinarith [hx0.1, hx0.2, hx1.1, hx1.2]

/-- Convexity of `unitSquare2D`. -/
theorem convex_unitSquare2D : Convex ℝ (unitSquare2D : Set (EuclideanSpace ℝ (Fin 2))) :=
  ((convex_Ioo (0 : ℝ) 1).linear_preimage (EuclideanSpace.proj 0).toLinearMap).inter
    ((convex_Ioo (0 : ℝ) 1).linear_preimage (EuclideanSpace.proj 1).toLinearMap)

/-- Genuine PDE state-constrained `L²(Ω)` multiplier non-existence on any nonempty bounded convex
planar domain `Ω ⊆ ℝ²` (lines 1280, 1313): there exist `yd, uStar ∈ L²(Ω)` and `a, b ∈ L^∞(Ω)` with
`a(x) < b(x)` everywhere such that `uStar` is the global minimizer (`α = 1`) and admits a W-AKKT
sequence and a unique stacked essential multiplier in `L²(Ω) × L²(Ω)`, yet admits no essential or
proper multiplier in `L²(Ω)` and no stacked proper multiplier in `L²(Ω) × L²(Ω)`. -/
theorem exists_stateConstrained_poisson_wakkt_without_multiplier
    (Omega : Opens (EuclideanSpace ℝ (Fin 2)))
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    (hOmega_conv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin 2)))) :
    let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))
    let L := poissonSolutionOp Omega hOmega_bdd
    let idU : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := .id ℝ (Lp ℝ 2 μ)
    ∃ (yd uStar : Lp ℝ 2 μ) (a b : EuclideanSpace ℝ (Fin 2) → ℝ),
      let Yad := lpBoxSet μ a b; let θ := ocpReducedObj L idU yd 1
      MemLp a ∞ μ ∧ MemLp b ∞ μ ∧ (∀ x, a x < b x) ∧
      IsModelGlobalMinimizer θ L Yad uStar ∧
      (∃ lam : ℕ → Lp ℝ 2 μ, IsWeakAsymptoticKKT θ L Yad uStar lam) ∧
      (¬ ∃ lamStar : Lp ℝ 2 μ, IsEssentialLagrangeMultiplier θ L Yad uStar lamStar) ∧
      (¬ ∃ lamBar : Lp ℝ 2 μ, IsProperLagrangeMultiplier θ L Yad uStar lamBar) ∧
      (¬ ∃ pBar : WithLp 2 (Lp ℝ 2 μ × Lp ℝ 2 μ),
        IsProperLagrangeMultiplier θ (ocpConstraintOp L) (ocpConstraintSet Yad Set.univ)
          uStar pBar) ∧
      (∃! pStar : WithLp 2 (Lp ℝ 2 μ × Lp ℝ 2 μ),
        IsEssentialLagrangeMultiplier θ (ocpConstraintOp L) (ocpConstraintSet Yad Set.univ)
          uStar pStar) := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hOmega_bdd.measure_lt_top.ne
  let L := poissonSolutionOp (n := 1) Omega hOmega_bdd
  let idU : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := .id ℝ (Lp ℝ 2 μ)
  obtain ⟨uStar, huStar_notRange, huStar_cone⟩ :=
    exists_nonneg_cone_closure_notMem_range_poisson (n := 1) Omega hOmega_ne hOmega_bdd
  let yd : Lp ℝ 2 μ := L uStar
  obtain ⟨yc, hrep, -⟩ :=
    ((existsUnique_continuousRepresentative_poisson Omega hOmega_bdd hOmega_conv).choose_spec.2
      uStar).2
  let a : EuclideanSpace ℝ (Fin 2) → ℝ := yc
  let b : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ a x + 1
  have ha_ae : a =ᵐ[μ] L uStar := by
    rw [poissonSolutionOp_apply (n := 1)]
    exact (TauCeti.W1p0.isContinuousRepresentative_iff.mp hrep).2.2
  have ha_mem : MemLp a ∞ μ := (hrep.memLp_top hOmega_bdd).ae_eq
    ((poissonSolutionOp_apply (n := 1) Omega hOmega_bdd uStar ▸ ha_ae).symm)
  have hb_mem : MemLp b ∞ μ := ha_mem.add (memLp_const (1 : ℝ))
  let Yad := lpBoxSet μ a b; let θ := ocpReducedObj L idU yd 1
  have hfeas : L uStar ∈ Yad := mem_lpBoxSet_iff.mpr
    ⟨by filter_upwards [ha_ae] with x hx using by linarith,
     by filter_upwards [ha_ae] with x hx using by dsimp [b]; linarith⟩
  have hgrad_uStar : gradient θ uStar = uStar := by
    have hG := gradient_ocpReducedObj L idU yd 1 uStar
    have hz : idU (L uStar) - yd = 0 :=
      (congrArg (· - yd) (ContinuousLinearMap.id_apply (L uStar))).trans (sub_self yd)
    exact hG.trans ((congrArg (fun t ↦ (idU.comp L).adjoint t + (1 : ℝ) • uStar) hz).trans
      (by rw [map_zero, zero_add, one_smul]))
  have hMin : IsModelGlobalMinimizer θ L Yad uStar := by
    rw [isModelGlobalMinimizer_iff_gradient_nonneg zero_le_one (convex_lpBoxSet μ a b)
      (differentiable_ocpReducedObj L idU yd 1) (isStronglyConvexGrad_ocpReducedObj L idU yd 1)]
    refine ⟨hfeas, fun u hu ↦ ?_⟩
    rw [hgrad_uStar]; refine huStar_cone (u - uStar) ?_
    have hsub : L (u - uStar) = L u - L uStar := map_sub L u uStar
    filter_upwards [Lp.coeFn_sub (L u) (L uStar), ha_ae, (mem_lpBoxSet_iff.mp hu).1] with
      x hx_sub hx_a hx_lo
    rw [hsub, hx_sub, Pi.sub_apply]; linarith
  have hWAKKT : ∃ lam : ℕ → Lp ℝ 2 μ, IsWeakAsymptoticKKT θ L Yad uStar lam :=
    (isModelGlobalMinimizer_iff_exists_isWeakAsymptoticKKT_of_contDiff zero_lt_one
      (isClosed_lpBoxSet μ a b) (convex_lpBoxSet μ a b) (contDiff_ocpReducedObj L idU yd 1)
      (isStronglyConvexGrad_ocpReducedObj L idU yd 1) hfeas).mp hMin
  have hNoELM : ¬ ∃ lamStar : Lp ℝ 2 μ, IsEssentialLagrangeMultiplier θ L Yad uStar lamStar := by
    rintro ⟨lamStar, hELM⟩
    obtain ⟨w, hw⟩ := neg_gradient_mem_range_adjoint_of_isEssentialLagrangeMultiplier hELM
    rw [adjoint_poissonSolutionOp (n := 1), hgrad_uStar] at hw
    exact huStar_notRange ⟨-w, by rw [map_neg, hw, neg_neg]⟩
  have hNoPLM : ¬ ∃ lamBar : Lp ℝ 2 μ, IsProperLagrangeMultiplier θ L Yad uStar lamBar :=
    fun h ↦ hNoELM (exists_isEssentialLagrangeMultiplier_of_exists_isProperLagrangeMultiplier h)
  have hNoStackPLM : ¬ ∃ pBar : WithLp 2 (Lp ℝ 2 μ × Lp ℝ 2 μ),
      IsProperLagrangeMultiplier θ (ocpConstraintOp L) (ocpConstraintSet Yad Set.univ)
        uStar pBar := fun ⟨pBar, hp⟩ ↦
    hNoPLM ⟨_, ((isProperLagrangeMultiplier_ocpConstraintOp_stateOnly_iff L idU yd 1
      ⟨L uStar, hfeas⟩ uStar (WithLp.ofLp pBar).1 (WithLp.ofLp pBar).2).mp hp).2⟩
  obtain ⟨uStar', ⟨hMinStack', hStackELM⟩, -⟩ :=
    existsUnique_isEssentialLagrangeMultiplier_ocpConstraintOp (L := L) (ιW := idU) (yd := yd)
      (α := 1) (Yad := Yad) (Uad := Set.univ) zero_lt_one (isClosed_lpBoxSet μ a b)
      (convex_lpBoxSet μ a b) isClosed_univ convex_univ ⟨uStar, Set.mem_univ _, hfeas⟩
  have hu_eq : uStar' = uStar := by
    obtain ⟨_, -, hU0⟩ := existsUnique_ocp_optimal (L := L) (ιW := idU) (yd := yd) zero_lt_one
      (isClosed_lpBoxSet μ a b) (convex_lpBoxSet μ a b) isClosed_univ convex_univ
      ⟨uStar, Set.mem_univ _, hfeas⟩
    have hMinStack : IsModelGlobalMinimizer θ (ocpConstraintOp L) (ocpConstraintSet Yad Set.univ)
        uStar :=
      isModelGlobalMinimizer_iff.mpr ⟨by simp [(isModelGlobalMinimizer_iff.mp hMin).1],
        fun u hu ↦ (isModelGlobalMinimizer_iff.mp hMin).2 u
          (by simpa [mem_ocpConstraintSet_iff] using hu)⟩
    exact (hU0 uStar' hMinStack').trans (hU0 uStar hMinStack).symm
  subst hu_eq
  exact ⟨yd, uStar', a, b, ha_mem, hb_mem, fun x ↦ lt_add_one (a x), hMin, hWAKKT, hNoELM,
    hNoPLM, hNoStackPLM, hStackELM⟩

/-- Planar unit-square specialization of `exists_stateConstrained_poisson_wakkt_without_multiplier`.
-/
theorem exists_stateConstrained_poisson_wakkt_without_multiplier_unitSquare2D :
    let μ := volume.restrict (unitSquare2D : Set (EuclideanSpace ℝ (Fin 2)))
    let L := poissonSolutionOp unitSquare2D isBounded_unitSquare2D
    let idU : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := .id ℝ (Lp ℝ 2 μ)
    ∃ (yd uStar : Lp ℝ 2 μ) (a b : EuclideanSpace ℝ (Fin 2) → ℝ),
      let Yad := lpBoxSet μ a b; let θ := ocpReducedObj L idU yd 1
      MemLp a ∞ μ ∧ MemLp b ∞ μ ∧ (∀ x, a x < b x) ∧
      IsModelGlobalMinimizer θ L Yad uStar ∧
      (∃ lam : ℕ → Lp ℝ 2 μ, IsWeakAsymptoticKKT θ L Yad uStar lam) ∧
      (¬ ∃ lamStar : Lp ℝ 2 μ, IsEssentialLagrangeMultiplier θ L Yad uStar lamStar) ∧
      (¬ ∃ lamBar : Lp ℝ 2 μ, IsProperLagrangeMultiplier θ L Yad uStar lamBar) ∧
      (¬ ∃ pBar : WithLp 2 (Lp ℝ 2 μ × Lp ℝ 2 μ),
        IsProperLagrangeMultiplier θ (ocpConstraintOp L) (ocpConstraintSet Yad Set.univ)
          uStar pBar) ∧
      (∃! pStar : WithLp 2 (Lp ℝ 2 μ × Lp ℝ 2 μ),
        IsEssentialLagrangeMultiplier θ (ocpConstraintOp L) (ocpConstraintSet Yad Set.univ)
          uStar pStar) :=
  exists_stateConstrained_poisson_wakkt_without_multiplier unitSquare2D nonempty_unitSquare2D
    isBounded_unitSquare2D convex_unitSquare2D

end StateConstrainedNonExistence

end

end

end Papers.arxiv_2306_03261
