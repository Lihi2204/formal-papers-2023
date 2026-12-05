module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamas G. Molnar, Aaron D. Ames,
   "Safety-Critical Control with Bounded Inputs via Reduced Order Models", arXiv:2303.03247
   (v1), https://arxiv.org/abs/2303.03247v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_03247.Defs
public import Papers.arxiv_2303_03247.Nagumo

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# Control Barrier Functions and Backup Set Invariance

Formalization of Section II (Theorem 1 and Lemma 1) of Tamas G. Molnar and Aaron D. Ames,
"Safety-Critical Control with Bounded Inputs via Reduced Order Models", `arXiv:2303.03247v1`:

1. **Control barrier function forward invariance (Theorem 1, )**: closedness of
   regular $0$-superlevel sets, Bouligand tangent-cone membership via Riesz-dual inward
   perturbations, local Lipschitz continuity of control-affine closed-loop fields, and forward
   invariance of $\mathcal{S} = \{x \in \mathbb{R}^n : h(x) \ge 0\}$ via radial cutoff and
   `nagumo_viability`.
2. **Backup enlarged set invariance (Lemma 1, )**: horizon-$0$
   identity $\mathcal{S}_{\rm I}(0) = \mathcal{S}_{\rm b}$, safety inclusion
   $\mathcal{S}_{\rm I}(T) \subseteq \mathcal{S}$, semigroup composition of the backup flow
   $\phi_{\rm b}$, monotonicity of $\mathcal{S}_{\rm I}(T)$ with respect to $T$, and forward and
   control invariance of $\mathcal{S}_{\rm I}(T)$ under $k_{\rm b}$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2303_03247.isClosed_superlevelSet`,
  `Papers.arxiv_2303_03247.mem_tangentConeAt_superlevelSet_of_regular`,
  `Papers.arxiv_2303_03247.locallyLipschitz_closedLoopField`: geometric and regularity
  prerequisites for $0$-superlevel safe sets and closed-loop vector fields.
- `Papers.arxiv_2303_03247.cbf_forward_invariant`,
  `Papers.arxiv_2303_03247.cbf_forward_invariant_of_isCBF`,
  `Papers.arxiv_2303_03247.isControlBarrierFunctionWith_iff_sSup_of_bddAbove`,
  `Papers.arxiv_2303_03247.not_isControlBarrierFunction_empty`,
  `Papers.arxiv_2303_03247.isControlBarrierFunction_univ_example`,
  `Papers.arxiv_2303_03247.cbf_forward_invariant_nontrivial_witness`: forward invariance of
  $\mathcal{S} = \{x : h(x) \ge 0\}$ under the CBF safety condition (Theorem 1), supremum
  characterization, empty-input impossibility, unconstrained 1D example, and non-degenerate 2D
  bounded-input joint-hypothesis witness.
- `Papers.arxiv_2303_03247.backupEnlargedSet_zero`,
  `Papers.arxiv_2303_03247.backupEnlargedSet_subset_safe`,
  `Papers.arxiv_2303_03247.backupFlow_add`,
  `Papers.arxiv_2303_03247.backupEnlargedSet_mono`: structural properties of the enlarged
  backup set $\mathcal{S}_{\rm I}(T)$ and semigroup property of $\phi_{\rm b}$.
- `Papers.arxiv_2303_03247.backup_flow_mem`,
  `Papers.arxiv_2303_03247.backup_forward_invariant`,
  `Papers.arxiv_2303_03247.backup_invariance`: forward and control invariance of
  $\mathcal{S}_{\rm I}(T)$ under the backup controller $k_{\rm b}$ (Lemma 1).

## Source correspondence

- `2022_acc.tex` (`arXiv:2303.03247v1`), Section II and Appendix:
  - Section II-A, Definition 3 and Theorem 1:
    `cbf_forward_invariant`, `cbf_forward_invariant_of_isCBF`,
    `isControlBarrierFunctionWith_iff_sSup_of_bddAbove`,
    `not_isControlBarrierFunction_empty`, `isControlBarrierFunction_univ_example`,
    `cbf_forward_invariant_nontrivial_witness`.
  - Section II-B, eq. `(eq:invariantset)`: `backupEnlargedSet_zero`,
    `backupEnlargedSet_subset_safe`, `backupEnlargedSet_mono`.
  - Section II-B, Lemma 1 and Appendix proof
    (eqs. `(eq:SI_invariance)`–`(eq:SI_invariance_proof_4)`): `backupFlow_add`,
    `backup_flow_mem`, `backup_forward_invariant`, `backup_invariance`.

## Formalization notes

None for Theorem 1 and Lemma 1; see `Papers/arxiv_2303_03247/README.md`
(`## Formalization Notes`).
-/

public section

open Filter Metric Set
open scoped InnerProductSpace Matrix.Norms.Elementwise NNReal Topology

namespace Papers.arxiv_2303_03247

/-! ### 1. Control Barrier Function Forward Invariance (Theorem 1) -/

section ControlBarrierFunctions

variable {n m : ℕ}

/-- The $0$-superlevel set $\{x \in \mathbb{R}^n : h(x) \ge 0\}$ of a continuous function $h$ is
closed. -/
theorem isClosed_superlevelSet {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : Continuous h) :
    IsClosed (superlevelSet h) :=
  isClosed_Ici.preimage hh

/-- If $0$ is a regular value of $h \in C^1(\mathbb{R}^n, \mathbb{R})$ and $v \in \mathbb{R}^n$
satisfies $\mathrm{D}h(x) v \ge 0$ whenever $h(x) = 0$, then $v$ belongs to the Bouligand
tangent cone `tangentConeAt ℝ≥0 (superlevelSet h) x` at every $x \in \mathcal{S}$. -/
theorem mem_tangentConeAt_superlevelSet_of_regular {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hreg : IsRegularZeroLevel h) {x v : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ superlevelSet h) (hv : h x = 0 → 0 ≤ fderiv ℝ h x v) :
    v ∈ tangentConeAt ℝ≥0 (superlevelSet h) x := by
  rcases lt_or_eq_of_le (mem_superlevelSet_iff.mp hx) with hpos | hx0
  · have hint : x ∈ interior (superlevelSet h) :=
      mem_interior.mpr ⟨h ⁻¹' Ioi 0, fun _ hy ↦ (Set.mem_Ioi.mp hy).le,
        isOpen_Ioi.preimage hreg.1.continuous, hpos⟩
    rw [tangentConeAt_eq_univ_of_mem_interior hint]
    trivial
  · have hx0' : h x = 0 := hx0.symm
    have hfd_ne : fderiv ℝ h x ≠ 0 := hreg.2 x hx0'
    let w : EuclideanSpace ℝ (Fin n) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ h x)
    have hw_ne : w ≠ 0 := by
      intro hw0
      apply hfd_ne
      simpa only [w, LinearIsometryEquiv.symm_apply_eq, map_zero] using hw0
    have hw_pos : 0 < fderiv ℝ h x w := by
      have hinner : fderiv ℝ h x w = inner ℝ w w :=
        (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := w) (y := fderiv ℝ h x)).symm
      rw [hinner, real_inner_self_eq_norm_sq]
      exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hw_ne)
    have hpert : ∀ ε : ℝ, 0 < ε → v + ε • w ∈ tangentConeAt ℝ≥0 (superlevelSet h) x := by
      intro ε hε
      set d : EuclideanSpace ℝ (Fin n) := v + ε • w
      have hd_pos : 0 < fderiv ℝ h x d := by
        have hlin : fderiv ℝ h x d = fderiv ℝ h x v + ε * fderiv ℝ h x w := by
          simp only [d, map_add, map_smul, smul_eq_mul]
        linarith [hv hx0', mul_pos hε hw_pos]
      have hfd_at : HasFDerivAt h (fderiv ℝ h x) x :=
        (hreg.1.differentiable one_ne_zero x).hasFDerivAt
      have hline : HasDerivAt (fun t : ℝ ↦ x + t • d) d 0 := by
        rw [hasDerivAt_iff_tendsto_slope_zero]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        simp only [zero_add, zero_smul, add_zero, add_sub_cancel_left]
        rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
      have hcomp : HasDerivAt (fun t : ℝ ↦ h (x + t • d)) (fderiv ℝ h x d) 0 := by
        have hfd0 : HasFDerivAt h (fderiv ℝ h x) (x + (0 : ℝ) • d) := by
          simpa only [zero_smul, add_zero] using hfd_at
        simpa only [Function.comp_def] using hfd0.comp_hasDerivAt (0 : ℝ) hline
      have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ • (h (x + t • d) - h x))
          (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ h x d)) := by
        have h0 := (hasDerivAt_iff_tendsto_slope_zero.mp hcomp).mono_left
          (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt (Set.mem_Ioi.mp ht))
        simpa only [zero_add, zero_smul, add_zero] using h0
      have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t⁻¹ • (h (x + t • d) - h x) :=
        hslope (Ioi_mem_nhds hd_pos)
      obtain ⟨δ₁, hδ₁, hpos_ball⟩ := Metric.mem_nhdsWithin_iff.mp hev
      rw [mem_tangentConeAt_nnreal_iff_seq]
      let step : ℕ → ℝ := fun k ↦ (δ₁ / 2) / (k + 1 : ℝ)
      have hstep_pos : ∀ k, 0 < step k := fun _ ↦ by positivity
      have hstep_lim : Tendsto step atTop (𝓝 0) := by
        simpa only [step, zero_div] using
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      refine ⟨step, fun k ↦ x + step k • d, hstep_pos, hstep_lim, fun k ↦ ?_, ?_⟩
      · have hstep_lt : step k < δ₁ := by
          have hk1 : (1 : ℝ) ≤ k + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
          have hdiv_le : step k ≤ δ₁ / 2 :=
            div_le_self (by positivity) hk1
          linarith
        have hmem_ball : step k ∈ Metric.ball (0 : ℝ) δ₁ ∩ Ioi 0 := by
          refine ⟨?_, Set.mem_Ioi.mpr (hstep_pos k)⟩
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (hstep_pos k)]
          exact hstep_lt
        have hquot_pos : 0 < (step k)⁻¹ * (h (x + step k • d) - 0) := by
          simpa only [Set.mem_ofPred_eq, smul_eq_mul, hx0'] using hpos_ball hmem_ball
        rw [mem_superlevelSet_iff]
        have hmul_pos := mul_pos (hstep_pos k) hquot_pos
        have hcancel : step k * ((step k)⁻¹ * (h (x + step k • d) - 0)) = h (x + step k • d) := by
          rw [← mul_assoc, mul_inv_cancel₀ (hstep_pos k).ne', one_mul, sub_zero]
        linarith
      · have hseq_eq : (fun k ↦ (step k)⁻¹ • ((x + step k • d) - x)) = fun _ ↦ d := by
          ext k
          rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (hstep_pos k).ne', one_smul]
        rw [hseq_eq]
        exact tendsto_const_nhds
    have hlim : Tendsto (fun k : ℕ ↦ v + ((1 : ℝ) / (k + 1 : ℝ)) • w) atTop (𝓝 v) := by
      have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k + 1 : ℝ)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [zero_smul, add_zero] using tendsto_const_nhds.add (h0.smul_const w)
    exact (isClosed_tangentConeAt (superlevelSet h) x).mem_of_tendsto hlim
      (Eventually.of_forall fun k ↦ hpert ((1 : ℝ) / (k + 1 : ℝ)) (by positivity))

private lemma norm_toLp_mulVec_le (M : Matrix (Fin n) (Fin m) ℝ)
    (u : EuclideanSpace ℝ (Fin m)) :
    ‖WithLp.toLp 2 (Matrix.mulVec M u.ofLp)‖ ≤ (n : ℝ) * (m : ℝ) * ‖M‖ * ‖u‖ := by
  have hcomp : ∀ i : Fin n, |(Matrix.mulVec M u.ofLp) i| ≤ (m : ℝ) * ‖M‖ * ‖u‖ := by
    intro i
    rw [Matrix.mulVec, dotProduct]
    calc |∑ j : Fin m, M i j * u.ofLp j|
        ≤ ∑ j : Fin m, |M i j * u.ofLp j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin m, ‖M‖ * ‖u‖ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul]
          have hMij : |M i j| ≤ ‖M‖ := by
            rw [← Real.norm_eq_abs]
            exact (norm_le_pi_norm (M i) j).trans (norm_le_pi_norm M i)
          exact mul_le_mul hMij (PiLp.norm_apply_le u j) (abs_nonneg _) (norm_nonneg M)
      _ = (m : ℝ) * (‖M‖ * ‖u‖) := by simp
      _ = (m : ℝ) * ‖M‖ * ‖u‖ := by ring
  rw [EuclideanSpace.norm_eq]
  calc √(∑ i : Fin n, ‖(WithLp.toLp 2 (Matrix.mulVec M u.ofLp)).ofLp i‖ ^ 2)
      ≤ √(∑ _i : Fin n, ((m : ℝ) * ‖M‖ * ‖u‖) ^ 2) := by
          gcongr with i _
          rw [WithLp.ofLp_toLp, Real.norm_eq_abs]
          exact hcomp i
    _ = √((n : ℝ) * ((m : ℝ) * ‖M‖ * ‖u‖) ^ 2) := by simp
    _ ≤ √(((n : ℝ) * ((m : ℝ) * ‖M‖ * ‖u‖)) ^ 2) := by
          gcongr
          have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
            rcases Nat.eq_zero_or_pos n with rfl | hn
            · simp
            · have h1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
              nlinarith
          nlinarith [sq_nonneg ((m : ℝ) * ‖M‖ * ‖u‖)]
    _ = (n : ℝ) * (m : ℝ) * ‖M‖ * ‖u‖ := by
          rw [Real.sqrt_sq (by positivity), ← mul_assoc, ← mul_assoc]

private lemma locallyLipschitz_add {E F : Type*} [PseudoMetricSpace E] [NormedAddCommGroup F]
    {f₁ f₂ : E → F} (hf₁ : LocallyLipschitz f₁) (hf₂ : LocallyLipschitz f₂) :
    LocallyLipschitz (fun x ↦ f₁ x + f₂ x) := by
  intro x₀
  obtain ⟨L₁, s₁, hs₁, hlip₁⟩ := hf₁ x₀
  obtain ⟨L₂, s₂, hs₂, hlip₂⟩ := hf₂ x₀
  refine ⟨L₁ + L₂, s₁ ∩ s₂, inter_mem hs₁ hs₂, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  have h1 := hlip₁.dist_le_mul x hx.1 y hy.1
  have h2 := hlip₂.dist_le_mul x hx.2 y hy.2
  calc dist (f₁ x + f₂ x) (f₁ y + f₂ y)
      ≤ dist (f₁ x) (f₁ y) + dist (f₂ x) (f₂ y) := dist_add_add_le _ _ _ _
    _ ≤ (L₁ : ℝ) * dist x y + (L₂ : ℝ) * dist x y := add_le_add h1 h2
    _ = ((L₁ + L₂ : ℝ≥0) : ℝ) * dist x y := by push_cast; ring

private lemma locallyLipschitz_mulVec_apply {E : Type*} [PseudoMetricSpace E]
    {g : E → Matrix (Fin n) (Fin m) ℝ} {k : E → EuclideanSpace ℝ (Fin m)}
    (hg : LocallyLipschitz g) (hk : LocallyLipschitz k) :
    LocallyLipschitz (fun x ↦ WithLp.toLp 2 (Matrix.mulVec (g x) (k x).ofLp)) := by
  intro x₀
  obtain ⟨Lg, sg, hsg, hlipg⟩ := hg x₀
  obtain ⟨Lk, sk, hsk, hlipk⟩ := hk x₀
  have hg_cont : ContinuousAt g x₀ := (hlipg.continuousOn.continuousAt hsg)
  have hk_cont : ContinuousAt k x₀ := (hlipk.continuousOn.continuousAt hsk)
  have hg_ball : {x | dist (g x) (g x₀) < 1} ∈ 𝓝 x₀ :=
    hg_cont.tendsto (Metric.ball_mem_nhds (g x₀) zero_lt_one)
  have hk_ball : {x | dist (k x) (k x₀) < 1} ∈ 𝓝 x₀ :=
    hk_cont.tendsto (Metric.ball_mem_nhds (k x₀) zero_lt_one)
  let C : ℝ := (n : ℝ) * (m : ℝ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let L : ℝ≥0 := ⟨C * (‖k x₀‖ + 1) * Lg + C * (‖g x₀‖ + 1) * Lk, by positivity⟩
  have hL : (L : ℝ) = C * (‖k x₀‖ + 1) * Lg + C * (‖g x₀‖ + 1) * Lk := rfl
  refine ⟨L, (sg ∩ sk) ∩ ({x | dist (g x) (g x₀) < 1} ∩ {x | dist (k x) (k x₀) < 1}),
    inter_mem (inter_mem hsg hsk) (inter_mem hg_ball hk_ball),
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  have hkx_norm : ‖k x‖ ≤ ‖k x₀‖ + 1 := by
    have h1 : dist (k x) (k x₀) < 1 := hx.2.2
    rw [dist_eq_norm] at h1
    linarith [norm_sub_norm_le (k x) (k x₀)]
  have hgy_norm : ‖g y‖ ≤ ‖g x₀‖ + 1 := by
    have h1 : dist (g y) (g x₀) < 1 := hy.2.1
    rw [dist_eq_norm] at h1
    linarith [norm_sub_norm_le (g y) (g x₀)]
  have hdecomp :
      WithLp.toLp 2 (Matrix.mulVec (g x) (k x).ofLp) -
        WithLp.toLp 2 (Matrix.mulVec (g y) (k y).ofLp) =
      WithLp.toLp 2 (Matrix.mulVec (g x - g y) (k x).ofLp) +
        WithLp.toLp 2 (Matrix.mulVec (g y) (k x - k y).ofLp) := by
    ext i
    simp [Matrix.sub_mulVec, Matrix.mulVec_sub]
  rw [dist_eq_norm, hdecomp]
  have ht1 : ‖WithLp.toLp 2 (Matrix.mulVec (g x - g y) (k x).ofLp)‖ ≤
      C * (‖k x₀‖ + 1) * (Lg : ℝ) * dist x y := by
    have h1 := norm_toLp_mulVec_le (g x - g y) (k x)
    have h2 : ‖g x - g y‖ ≤ (Lg : ℝ) * dist x y := by
      simpa only [dist_eq_norm] using hlipg.dist_le_mul x hx.1.1 y hy.1.1
    calc ‖WithLp.toLp 2 (Matrix.mulVec (g x - g y) (k x).ofLp)‖
        ≤ C * ‖g x - g y‖ * ‖k x‖ := h1
      _ ≤ C * ((Lg : ℝ) * dist x y) * (‖k x₀‖ + 1) := by
          gcongr
      _ = C * (‖k x₀‖ + 1) * (Lg : ℝ) * dist x y := by ring
  have ht2 : ‖WithLp.toLp 2 (Matrix.mulVec (g y) (k x - k y).ofLp)‖ ≤
      C * (‖g x₀‖ + 1) * (Lk : ℝ) * dist x y := by
    have h1 := norm_toLp_mulVec_le (g y) (k x - k y)
    have h2 : ‖k x - k y‖ ≤ (Lk : ℝ) * dist x y := by
      simpa only [dist_eq_norm] using hlipk.dist_le_mul x hx.1.2 y hy.1.2
    calc ‖WithLp.toLp 2 (Matrix.mulVec (g y) (k x - k y).ofLp)‖
        ≤ C * ‖g y‖ * ‖k x - k y‖ := h1
      _ ≤ C * (‖g x₀‖ + 1) * ((Lk : ℝ) * dist x y) := by
          gcongr
      _ = C * (‖g x₀‖ + 1) * (Lk : ℝ) * dist x y := by ring
  calc ‖WithLp.toLp 2 (Matrix.mulVec (g x - g y) (k x).ofLp) +
          WithLp.toLp 2 (Matrix.mulVec (g y) (k x - k y).ofLp)‖
      ≤ ‖WithLp.toLp 2 (Matrix.mulVec (g x - g y) (k x).ofLp)‖ +
          ‖WithLp.toLp 2 (Matrix.mulVec (g y) (k x - k y).ofLp)‖ := norm_add_le _ _
    _ ≤ C * (‖k x₀‖ + 1) * (Lg : ℝ) * dist x y +
          C * (‖g x₀‖ + 1) * (Lk : ℝ) * dist x y := add_le_add ht1 ht2
    _ = (L : ℝ) * dist x y := by rw [hL]; ring

/-- If $f$, $g$, and $k$ are locally Lipschitz continuous, then the closed-loop vector field
$x \mapsto f(x) + g(x) k(x)$ is locally Lipschitz continuous. -/
theorem locallyLipschitz_closedLoopField
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) (hk : LocallyLipschitz k) :
    LocallyLipschitz (closedLoopField f g k) :=
  locallyLipschitz_add hf (locallyLipschitz_mulVec_apply hg hk)

private lemma exists_lipschitzWith_radialCutoff
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hv : LocallyLipschitz v) {R : ℝ} (hR : 0 ≤ R) :
    ∃ (L : ℝ≥0) (φ : EuclideanSpace ℝ (Fin n) → ℝ),
      (∀ y, 0 ≤ φ y) ∧
      (∀ y, ‖y‖ ≤ R → φ y = 1) ∧
      LipschitzWith L (fun y ↦ φ y • v y) := by
  let B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (R + 1)
  obtain ⟨Lv, hLv⟩ := (hv.locallyLipschitzOn (s := B)).exists_lipschitzOnWith_of_compact
    (isCompact_closedBall 0 (R + 1))
  have hB_ne : (v '' B).Nonempty := ⟨v 0, 0, mem_closedBall_self (by linarith), rfl⟩
  have hB_bdd : Bornology.IsBounded (v '' B) :=
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (R + 1)).image_of_continuousOn
      hLv.continuousOn).isBounded
  obtain ⟨M₀, hM₀⟩ := hB_bdd.subset_closedBall 0
  let M : ℝ := max M₀ 0
  have hM : 0 ≤ M := le_max_right M₀ 0
  have hv_bound : ∀ y ∈ B, ‖v y‖ ≤ M := fun y hy ↦ by
    have hmem : v y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) M₀ :=
      hM₀ (mem_image_of_mem v hy)
    rw [mem_closedBall_zero_iff] at hmem
    exact hmem.trans (le_max_left M₀ 0)
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ max 0 (min 1 (R + 1 - ‖y‖))
  have hφ_nonneg : ∀ y, 0 ≤ φ y := fun _ ↦ le_max_left 0 _
  have hφ_le_one : ∀ y, φ y ≤ 1 := fun _ ↦ max_le zero_le_one (min_le_left 1 _)
  have hφ_one : ∀ y, ‖y‖ ≤ R → φ y = 1 := fun y hy ↦ by
    have h1 : 1 ≤ R + 1 - ‖y‖ := by linarith
    simp [φ, min_eq_left h1]
  have hφ_zero : ∀ y, R + 1 ≤ ‖y‖ → φ y = 0 := fun y hy ↦ by
    have h1 : R + 1 - ‖y‖ ≤ 0 := by linarith
    have h2 : min 1 (R + 1 - ‖y‖) ≤ 0 := (min_le_right 1 _).trans h1
    simp [φ, max_eq_left h2]
  have hφ_lip : ∀ y z, |φ y - φ z| ≤ ‖y - z‖ := fun y z ↦ by
    have h1 : |max 0 (min 1 (R + 1 - ‖y‖)) - max 0 (min 1 (R + 1 - ‖z‖))| ≤
        |min 1 (R + 1 - ‖y‖) - min 1 (R + 1 - ‖z‖)| := by
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul, id_eq] using
        (LipschitzWith.id.const_max 0).dist_le_mul (min 1 (R + 1 - ‖y‖)) (min 1 (R + 1 - ‖z‖))
    have h2 : |min 1 (R + 1 - ‖y‖) - min 1 (R + 1 - ‖z‖)| ≤
        |(R + 1 - ‖y‖) - (R + 1 - ‖z‖)| := by
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul, id_eq] using
        (LipschitzWith.id.const_min 1).dist_le_mul (R + 1 - ‖y‖) (R + 1 - ‖z‖)
    have h3 : |(R + 1 - ‖y‖) - (R + 1 - ‖z‖)| = |‖y‖ - ‖z‖| := by
      rw [show (R + 1 - ‖y‖) - (R + 1 - ‖z‖) = -(‖y‖ - ‖z‖) by ring, abs_neg]
    exact h1.trans (h2.trans (h3.trans_le (abs_norm_sub_norm_le y z)))
  let L : ℝ≥0 := Lv + ⟨M, hM⟩
  have hL : (L : ℝ) = (Lv : ℝ) + M := rfl
  refine ⟨L, φ, hφ_nonneg, hφ_one, LipschitzWith.of_dist_le_mul fun y z ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  by_cases hy : y ∈ B <;> by_cases hz : z ∈ B
  · have hsplit : φ y • v y - φ z • v z = φ y • (v y - v z) + (φ y - φ z) • v z := by
      rw [smul_sub, sub_smul]; abel
    rw [hsplit]
    have ht1 : ‖φ y • (v y - v z)‖ ≤ (Lv : ℝ) * ‖y - z‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hφ_nonneg y)]
      have hlip_yz : ‖v y - v z‖ ≤ (Lv : ℝ) * ‖y - z‖ := by
        simpa only [dist_eq_norm] using hLv.dist_le_mul y hy z hz
      calc φ y * ‖v y - v z‖ ≤ 1 * ((Lv : ℝ) * ‖y - z‖) :=
            mul_le_mul (hφ_le_one y) hlip_yz (norm_nonneg _) zero_le_one
        _ = (Lv : ℝ) * ‖y - z‖ := one_mul _
    have ht2 : ‖(φ y - φ z) • v z‖ ≤ M * ‖y - z‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |φ y - φ z| * ‖v z‖ ≤ ‖y - z‖ * M :=
            mul_le_mul (hφ_lip y z) (hv_bound z hz) (norm_nonneg _) (norm_nonneg _)
        _ = M * ‖y - z‖ := mul_comm _ _
    calc ‖φ y • (v y - v z) + (φ y - φ z) • v z‖
        ≤ ‖φ y • (v y - v z)‖ + ‖(φ y - φ z) • v z‖ := norm_add_le _ _
      _ ≤ (Lv : ℝ) * ‖y - z‖ + M * ‖y - z‖ := add_le_add ht1 ht2
      _ = (L : ℝ) * ‖y - z‖ := by rw [hL]; ring
  · have hz_out : R + 1 ≤ ‖z‖ := by
      rw [mem_closedBall_zero_iff, not_le] at hz; exact hz.le
    have hφz0 : φ z = 0 := hφ_zero z hz_out
    rw [hφz0, zero_smul, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hφ_nonneg y)]
    have hφy_le : φ y ≤ ‖y - z‖ := by
      simpa only [hφz0, sub_zero, abs_of_nonneg (hφ_nonneg y)] using hφ_lip y z
    calc φ y * ‖v y‖ ≤ ‖y - z‖ * M :=
          mul_le_mul hφy_le (hv_bound y hy) (norm_nonneg _) (norm_nonneg _)
      _ ≤ ‖y - z‖ * ((Lv : ℝ) + M) := by
          gcongr; linarith [Lv.coe_nonneg]
      _ = (L : ℝ) * ‖y - z‖ := by rw [hL]; ring
  · have hy_out : R + 1 ≤ ‖y‖ := by
      rw [mem_closedBall_zero_iff, not_le] at hy; exact hy.le
    have hφy0 : φ y = 0 := hφ_zero y hy_out
    rw [hφy0, zero_smul, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (hφ_nonneg z)]
    have hφz_le : φ z ≤ ‖y - z‖ := by
      have h1 := hφ_lip y z
      rw [hφy0, zero_sub, abs_neg, abs_of_nonneg (hφ_nonneg z)] at h1
      exact h1
    calc φ z * ‖v z‖ ≤ ‖y - z‖ * M :=
          mul_le_mul hφz_le (hv_bound z hz) (norm_nonneg _) (norm_nonneg _)
      _ ≤ ‖y - z‖ * ((Lv : ℝ) + M) := by
          gcongr; linarith [Lv.coe_nonneg]
      _ = (L : ℝ) * ‖y - z‖ := by rw [hL]; ring
  · have hy_out : R + 1 ≤ ‖y‖ := by
      rw [mem_closedBall_zero_iff, not_le] at hy; exact hy.le
    have hz_out : R + 1 ≤ ‖z‖ := by
      rw [mem_closedBall_zero_iff, not_le] at hz; exact hz.le
    rw [hφ_zero y hy_out, hφ_zero z hz_out, zero_smul, zero_smul, sub_self, norm_zero]
    exact mul_nonneg L.coe_nonneg (norm_nonneg _)

/-- **Control barrier function forward invariance**: if $0$ is a regular value of
$h \in C^1(\mathbb{R}^n, \mathbb{R})$, $f$ and $g$ are locally Lipschitz continuous,
$\alpha \in \mathcal{K}_\infty$, and $k : \mathbb{R}^n \to \mathbb{R}^m$ is a locally Lipschitz
controller satisfying $\dot{h}(x, k(x)) \ge -\alpha(h(x))$ for all $x \in \mathcal{S} =
\{x : h(x) \ge 0\}$, then $\mathcal{S}$ is forward invariant along the closed-loop system
$\dot{x} = f(x) + g(x) k(x)$. -/
theorem cbf_forward_invariant {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {α : ℝ → ℝ}
    (hreg : IsRegularZeroLevel h) (hf : LocallyLipschitz f) (hg : LocallyLipschitz g)
    (hk : LocallyLipschitz k) (hα : ODE.IsClassKInf α)
    (hcbf : ∀ x ∈ superlevelSet h, -α (h x) ≤ hDot h f g x (k x)) :
    IsForwardInvariantClosedLoop f g k (superlevelSet h) := by
  intro x₀ hx₀ γ hγ T hT
  set v := closedLoopField f g k
  have hv : LocallyLipschitz v := locallyLipschitz_closedLoopField hf hg hk
  have hK_bdd : Bornology.IsBounded (γ '' Icc 0 T) :=
    (isCompact_Icc.image_of_continuousOn (hγ.continuousOn.mono Icc_subset_Ici_self)).isBounded
  obtain ⟨R₀, hR₀⟩ := hK_bdd.subset_closedBall 0
  let R : ℝ := max R₀ 0
  have hR : 0 ≤ R := le_max_right R₀ 0
  have hγ_norm : ∀ t ∈ Icc 0 T, ‖γ t‖ ≤ R := fun t ht ↦ by
    have hmem : γ t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R₀ :=
      hR₀ (mem_image_of_mem γ ht)
    rw [mem_closedBall_zero_iff] at hmem
    exact hmem.trans (le_max_left R₀ 0)
  obtain ⟨L, φ, hφ_nonneg, hφ_one, hcut_lip⟩ := exists_lipschitzWith_radialCutoff hv hR
  let v_cut : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦ φ y • v y
  have htan_v : ∀ x ∈ superlevelSet h, v x ∈ tangentConeAt ℝ≥0 (superlevelSet h) x := by
    intro x hx
    refine mem_tangentConeAt_superlevelSet_of_regular hreg hx fun hx0 ↦ ?_
    have h1 := hcbf x hx
    rw [hx0, hα.isClassK.map_zero, neg_zero] at h1
    exact h1
  have htan_cut : ∀ x ∈ superlevelSet h, v_cut x ∈ tangentConeAt ℝ≥0 (superlevelSet h) x := by
    intro x hx
    exact smul_mem_tangentConeAt (htan_v x hx) ⟨φ x, hφ_nonneg x⟩
  let γ_ext : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun t ↦ if 0 ≤ t then γ t else γ 0 + t • v_cut (γ 0)
  have hγ_ext_nonneg : ∀ {t : ℝ}, 0 ≤ t → γ_ext t = γ t := fun ht ↦
    ite_eq_left_iff.mpr fun h ↦ absurd ht h
  have hγ0_eq : v_cut (γ 0) = v (γ 0) := by
    dsimp [v_cut]
    rw [hφ_one (γ 0) (hγ_norm 0 ⟨le_rfl, hT⟩), one_smul]
  have hγ_ext_deriv : ∀ t ∈ Icc 0 T, HasDerivAt γ_ext (v_cut (γ_ext t)) t := by
    intro t ht
    rw [hγ_ext_nonneg ht.1]
    have hv_eq : v_cut (γ t) = v (γ t) := by
      dsimp [v_cut]
      rw [hφ_one (γ t) (hγ_norm t ht), one_smul]
    rw [hv_eq]
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · have hright : HasDerivWithinAt γ_ext (v (γ 0)) (Ici 0) 0 :=
        (hγ.hasDerivWithinAt le_rfl).congr (fun s hs ↦ hγ_ext_nonneg hs) (hγ_ext_nonneg le_rfl)
      have hleft_line : HasDerivAt (fun s : ℝ ↦ γ 0 + s • v_cut (γ 0)) (v (γ 0)) 0 := by
        rw [← hγ0_eq, hasDerivAt_iff_tendsto_slope_zero]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        simp only [zero_add, zero_smul, add_zero, add_sub_cancel_left]
        rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
      have hleft : HasDerivWithinAt γ_ext (v (γ 0)) (Iic 0) 0 := by
        refine hleft_line.hasDerivWithinAt.congr (fun s hs ↦ ?_) (by simp [hγ_ext_nonneg le_rfl])
        rcases eq_or_lt_of_le (Set.mem_Iic.mp hs) with rfl | hs_neg
        · simp [hγ_ext_nonneg le_rfl]
        · exact ite_eq_right_iff.mpr fun h ↦ absurd hs_neg (not_lt.mpr h)
      rw [← hasDerivWithinAt_univ, ← Iic_union_Ici]
      exact hleft.union hright
    · have hd : HasDerivAt γ (v (γ t)) t :=
        (hγ.hasDerivWithinAt ht.1).hasDerivAt (Ici_mem_nhds ht_pos)
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds ht_pos] with s hs
      exact hγ_ext_nonneg (Set.mem_Ioi.mp hs).le
  have hγ_ext_0 : γ_ext 0 ∈ superlevelSet h := by
    rw [hγ_ext_nonneg le_rfl, hγ.apply_zero]
    exact hx₀
  have hmem := nagumo_viability (isClosed_superlevelSet hreg.1.continuous) hcut_lip htan_cut
    hγ_ext_0 hγ_ext_deriv T ⟨hT, le_rfl⟩
  rwa [hγ_ext_nonneg hT] at hmem

/-- **Control barrier function forward invariance (`IsControlBarrierFunctionWith` form)**: if $h$
is a control barrier function on $\mathcal{S} = \{x : h(x) \ge 0\}$ with witness
$\alpha \in \mathcal{K}_\infty$ and regular $0$-level set, and $f, g, k$ are locally Lipschitz
continuous with $\dot{h}(x, k(x)) \ge -\alpha(h(x))$ on $\mathcal{S}$, then $\mathcal{S}$ is
forward invariant along the closed-loop system. -/
theorem cbf_forward_invariant_of_isCBF {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {α : ℝ → ℝ}
    (hreg : IsRegularZeroLevel h) (hf : LocallyLipschitz f) (hg : LocallyLipschitz g)
    (hk : LocallyLipschitz k) (hcbf : IsControlBarrierFunctionWith f g U h α)
    (hsafe : ∀ x ∈ superlevelSet h, -α (h x) ≤ hDot h f g x (k x)) :
    IsForwardInvariantClosedLoop f g k (superlevelSet h) :=
  cbf_forward_invariant hreg hf hg hk hcbf.1 hsafe

/-- Supremum characterization of `IsControlBarrierFunctionWith` when $\mathcal{U}$ is nonempty
and $\{\dot{h}(x, u) : u \in \mathcal{U}\}$ is bounded above for each $x \in \mathcal{S}$. -/
theorem isControlBarrierFunctionWith_iff_sSup_of_bddAbove
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {α : ℝ → ℝ}
    (hU : U.Nonempty)
    (hbdd : ∀ x ∈ superlevelSet h, BddAbove ((fun u ↦ hDot h f g x u) '' U)) :
    IsControlBarrierFunctionWith f g U h α ↔
      ODE.IsClassKInf α ∧
        ∀ x ∈ superlevelSet h, -α (h x) < sSup ((fun u ↦ hDot h f g x u) '' U) := by
  rw [isControlBarrierFunctionWith_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun x hx ↦ ?_
  rw [lt_csSup_iff (hbdd x hx) (hU.image _), exists_mem_image]

/-- When the safe set $\mathcal{S} = \{x : h(x) \ge 0\}$ is nonempty and the admissible input
set $\mathcal{U}$ is empty, $h$ cannot be a control barrier function. -/
theorem not_isControlBarrierFunction_empty
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hne : (superlevelSet h).Nonempty) :
    ¬ IsControlBarrierFunction f g ∅ h := by
  rintro ⟨α, _, hsupp⟩
  obtain ⟨x, hx⟩ := hne
  obtain ⟨u, hu, _⟩ := hsupp x hx
  exact hu

/-- Non-vacuity witness for `IsControlBarrierFunction`: on $\mathbb{R}^1$ with $f \equiv 0$,
$g \equiv 1$, $\mathcal{U} = \mathbb{R}^1$, and $h(x) = x_0$, $h$ is a control barrier function
with comparison function $\alpha = \mathrm{id}$. -/
theorem isControlBarrierFunction_univ_example :
    IsControlBarrierFunction
      (fun _ : EuclideanSpace ℝ (Fin 1) ↦ 0)
      (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
      Set.univ
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) := by
  refine ⟨id, ODE.isClassKInf_id, fun x hx ↦ ⟨WithLp.toLp 2 ![1], trivial, ?_⟩⟩
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hfun : (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) = L := rfl
  have hdot : hDot (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0)
      (fun _ : EuclideanSpace ℝ (Fin 1) ↦ 0)
      (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) x (WithLp.toLp 2 ![1]) = 1 := by
    rw [hDot_apply, hfun, L.hasFDerivAt.fderiv]
    simp [L, controlAffineRhs_apply]
  rw [hdot, id_eq]
  have hx0 : 0 ≤ x 0 := mem_superlevelSet_iff.mp hx
  linarith

/-- Non-degenerate bounded-input planar joint-hypothesis witness for Theorem 1
(`cbf_forward_invariant_of_isCBF`): on $\mathbb{R}^2$ ($n = m = 2$) with $f \equiv 0$,
$g \equiv I_2$, bounded convex input box $\mathcal{U} = [-2, 2]^2$, barrier
$h(x) = 1 - \|x\|^2$ (with nonempty proper safe set $\mathcal{S} = \{x : \|x\| \le 1\}$),
comparison function $\alpha = \mathrm{id}$, and saturated feedback controller
$k(x)_i = \max(-1, \min(1, -x_i))$, all joint hypotheses of
`cbf_forward_invariant_of_isCBF` hold simultaneously and $\mathcal{S}$ is forward invariant along
the closed-loop system. -/
theorem cbf_forward_invariant_nontrivial_witness :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (g : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
      (U : Set (EuclideanSpace ℝ (Fin 2)))
      (h : EuclideanSpace ℝ (Fin 2) → ℝ)
      (k : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (α : ℝ → ℝ),
      (superlevelSet h).Nonempty ∧
      superlevelSet h ≠ Set.univ ∧
      U.Nonempty ∧
      U ≠ Set.univ ∧
      Bornology.IsBounded U ∧
      Convex ℝ U ∧
      IsRegularZeroLevel h ∧
      LocallyLipschitz f ∧
      LocallyLipschitz g ∧
      IsControlBarrierFunctionWith f g U h α ∧
      LocallyLipschitz k ∧
      (∀ x, k x ∈ U) ∧
      (∀ x ∈ superlevelSet h, -α (h x) ≤ hDot h f g x (k x)) ∧
      IsForwardInvariantClosedLoop f g k (superlevelSet h) := by
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let g : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let U : Set (EuclideanSpace ℝ (Fin 2)) := {u | ∀ i, u i ∈ Set.Icc (-2 : ℝ) 2}
  let h : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 1 - ‖x‖ ^ 2
  let k : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ WithLp.toLp 2 ![max (-1 : ℝ) (min 1 (-x 0)), max (-1 : ℝ) (min 1 (-x 1))]
  have hnorm_sq : ∀ x : EuclideanSpace ℝ (Fin 2), ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := fun x ↦ by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
  have hS_ne : (superlevelSet h).Nonempty := by
    refine ⟨0, ?_⟩
    simp [h]
  have hS_ne_univ : superlevelSet h ≠ Set.univ := by
    intro huniv
    have hmem : WithLp.toLp 2 ![2, 0] ∈ superlevelSet h := huniv ▸ Set.mem_univ _
    rw [mem_superlevelSet_iff] at hmem
    have hval : h (WithLp.toLp 2 ![2, 0]) = -3 := by
      dsimp [h]
      rw [hnorm_sq]
      norm_num
    linarith
  have hU_ne : U.Nonempty := ⟨0, fun _ ↦ ⟨by norm_num, by norm_num⟩⟩
  have hU_ne_univ : U ≠ Set.univ := by
    intro huniv
    have hmem : WithLp.toLp 2 ![3, 0] ∈ U := huniv ▸ Set.mem_univ _
    have h0 := hmem 0
    simp only [Matrix.cons_val_zero, Set.mem_Icc] at h0
    linarith
  have hU_bdd : Bornology.IsBounded U := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨3, fun u hu ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq0 : u 0 ^ 2 ≤ 4 := by nlinarith [(hu 0).1, (hu 0).2]
    have hsq1 : u 1 ^ 2 ≤ 4 := by nlinarith [(hu 1).1, (hu 1).2]
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [hnorm_sq]
    linarith
  have hU_conv : Convex ℝ U := by
    have heq : U = ⋂ i : Fin 2,
        ((EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap ⁻¹' Set.Icc (-2 : ℝ) 2) := by
      ext u
      simp [U]
    rw [heq]
    exact convex_iInter fun i ↦
      (convex_Icc (-2 : ℝ) 2).linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hh_eq : h = fun x ↦ 1 - (p₀ x * p₀ x + p₁ x * p₁ x) := by
    ext x
    dsimp [h, p₀, p₁]
    rw [hnorm_sq, sq, sq]
  have hh_c1 : ContDiff ℝ 1 h := by
    rw [hh_eq]
    exact (contDiff_const.sub
      ((p₀.contDiff.mul p₀.contDiff).add (p₁.contDiff.mul p₁.contDiff))).of_le le_top
  have hh_fderiv : ∀ x v, fderiv ℝ h x v = -2 * (x 0 * v 0 + x 1 * v 1) := by
    intro x v
    let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      0 - (p₀ x • p₀ + p₀ x • p₀ + (p₁ x • p₁ + p₁ x • p₁))
    have hfd : HasFDerivAt h D x := by
      rw [hh_eq]
      exact (hasFDerivAt_const (1 : ℝ) x).sub
        ((p₀.hasFDerivAt.mul p₀.hasFDerivAt).add (p₁.hasFDerivAt.mul p₁.hasFDerivAt))
    rw [hfd.fderiv]
    simp only [D, sub_apply, zero_apply, add_apply, smul_apply, smul_eq_mul,
      p₀, p₁, PiLp.proj_apply]
    ring
  have hreg : IsRegularZeroLevel h := by
    refine ⟨hh_c1, fun x hx hfd0 ↦ ?_⟩
    have hxx : fderiv ℝ h x x = 0 := by rw [hfd0]; simp
    rw [hh_fderiv x x] at hxx
    have hx1 : x 0 ^ 2 + x 1 ^ 2 = 1 := by
      have h0 : h x = 0 := hx
      dsimp [h] at h0
      rw [hnorm_sq] at h0
      linarith
    linarith [show x 0 * x 0 + x 1 * x 1 = x 0 ^ 2 + x 1 ^ 2 by ring]
  have hf : LocallyLipschitz f := (LipschitzWith.const 0).locallyLipschitz
  have hg : LocallyLipschitz g := (LipschitzWith.const 1).locallyLipschitz
  have hk_lip : LipschitzWith 1 k := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [hnorm_sq (k x - k y), hnorm_sq (x - y)]
    have hsat : ∀ a b : ℝ,
        |max (-1 : ℝ) (min 1 (-a)) - max (-1 : ℝ) (min 1 (-b))| ≤ |a - b| := fun a b ↦ by
      have h1 : |max (-1 : ℝ) (min 1 (-a)) - max (-1 : ℝ) (min 1 (-b))| ≤
          |min (1 : ℝ) (-a) - min 1 (-b)| := by
        simpa only [Real.dist_eq, NNReal.coe_one, one_mul, id_eq] using
          (LipschitzWith.id.const_max (-1 : ℝ)).dist_le_mul (min 1 (-a)) (min 1 (-b))
      have h2 : |min (1 : ℝ) (-a) - min 1 (-b)| ≤ |(-a) - (-b)| := by
        simpa only [Real.dist_eq, NNReal.coe_one, one_mul, id_eq] using
          (LipschitzWith.id.const_min (1 : ℝ)).dist_le_mul (-a) (-b)
      have h3 : |(-a) - (-b)| = |a - b| := by
        rw [show (-a) - (-b) = -(a - b) by ring, abs_neg]
      exact h1.trans (h2.trans_eq h3)
    have h0 : ((k x - k y) 0) ^ 2 ≤ ((x - y) 0) ^ 2 := by
      rw [← sq_abs ((k x - k y) 0), ← sq_abs ((x - y) 0), PiLp.sub_apply, PiLp.sub_apply]
      exact pow_le_pow_left₀ (abs_nonneg _) (hsat (x 0) (y 0)) 2
    have h1 : ((k x - k y) 1) ^ 2 ≤ ((x - y) 1) ^ 2 := by
      rw [← sq_abs ((k x - k y) 1), ← sq_abs ((x - y) 1), PiLp.sub_apply, PiLp.sub_apply]
      exact pow_le_pow_left₀ (abs_nonneg _) (hsat (x 1) (y 1)) 2
    linarith
  have hk : LocallyLipschitz k := hk_lip.locallyLipschitz
  have hk_U : ∀ x, k x ∈ U := fun x i ↦ by
    fin_cases i
    · exact ⟨le_trans (by norm_num) (le_max_left _ _),
        max_le (by norm_num) ((min_le_left _ _).trans (by norm_num))⟩
    · exact ⟨le_trans (by norm_num) (le_max_left _ _),
        max_le (by norm_num) ((min_le_left _ _).trans (by norm_num))⟩
  have hhDot_eq : ∀ x u, hDot h f g x u = -2 * (x 0 * u 0 + x 1 * u 1) := fun x u ↦ by
    rw [hDot_apply, controlAffineRhs_apply]
    have hrhs : f x + WithLp.toLp 2 (Matrix.mulVec (g x) u.ofLp) = u := by
      ext i
      simp [f, g]
    rw [hrhs, hh_fderiv]
  have hsafe_strict : ∀ x ∈ superlevelSet h, -id (h x) < hDot h f g x (k x) := by
    intro x hx
    rw [mem_superlevelSet_iff] at hx
    have hx_sq : x 0 ^ 2 + x 1 ^ 2 ≤ 1 := by
      dsimp [h] at hx
      rw [hnorm_sq] at hx
      linarith
    have hx0_abs : |x 0| ≤ 1 := by
      rw [← sq_le_one_iff_abs_le_one]
      linarith [sq_nonneg (x 1)]
    have hx1_abs : |x 1| ≤ 1 := by
      rw [← sq_le_one_iff_abs_le_one]
      linarith [sq_nonneg (x 0)]
    have hk0 : k x 0 = -x 0 := by
      have hle1 : -x 0 ≤ 1 := by linarith [(abs_le.mp hx0_abs).1]
      have hge1 : -1 ≤ -x 0 := by linarith [(abs_le.mp hx0_abs).2]
      simp [k, min_eq_right hle1, max_eq_right hge1]
    have hk1 : k x 1 = -x 1 := by
      have hle1 : -x 1 ≤ 1 := by linarith [(abs_le.mp hx1_abs).1]
      have hge1 : -1 ≤ -x 1 := by linarith [(abs_le.mp hx1_abs).2]
      simp [k, min_eq_right hle1, max_eq_right hge1]
    rw [hhDot_eq, hk0, hk1]
    dsimp [h]
    rw [hnorm_sq]
    linarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have hcbf : IsControlBarrierFunctionWith f g U h id :=
    ⟨ODE.isClassKInf_id, fun x hx ↦ ⟨k x, hk_U x, hsafe_strict x hx⟩⟩
  have hsafe : ∀ x ∈ superlevelSet h, -id (h x) ≤ hDot h f g x (k x) :=
    fun x hx ↦ (hsafe_strict x hx).le
  exact ⟨f, g, U, h, k, id, hS_ne, hS_ne_univ, hU_ne, hU_ne_univ, hU_bdd, hU_conv,
    hreg, hf, hg, hcbf, hk, hk_U, hsafe,
    cbf_forward_invariant_of_isCBF hreg hf hg hk hcbf hsafe⟩

end ControlBarrierFunctions

/-! ### 2. Backup Enlarged Set Invariance -/

section BackupInvariance

variable {n m : ℕ}

/-- At horizon $T = 0$, the enlarged backup set $\mathcal{S}_{\rm I}(0)$ coincides with the
backup set $\mathcal{S}_{\rm b}$ whenever $\mathcal{S}_{\rm b} \subseteq \mathcal{S}$ and
$\phi_{\rm b}(0, x) = x$. -/
theorem backupEnlargedSet_zero {h h_b : EuclideanSpace ℝ (Fin n) → ℝ}
    {φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hsub : superlevelSet h_b ⊆ superlevelSet h)
    (hφ0 : ∀ x, φ_b 0 x = x) :
    backupEnlargedSet h h_b φ_b 0 = superlevelSet h_b := by
  ext x
  simp only [mem_backupEnlargedSet_iff, Icc_self, mem_singleton_iff, forall_eq, hφ0]
  exact ⟨fun hx ↦ hx.2, fun hx ↦ ⟨hsub hx, hx⟩⟩

/-- For any horizon $T \ge 0$, the enlarged backup set $\mathcal{S}_{\rm I}(T)$ is contained in
the safe set $\mathcal{S}$ whenever $\phi_{\rm b}(0, x) = x$. -/
theorem backupEnlargedSet_subset_safe {h h_b : EuclideanSpace ℝ (Fin n) → ℝ}
    {φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {T : ℝ} (hT : 0 ≤ T) (hφ0 : ∀ x, φ_b 0 x = x) :
    backupEnlargedSet h h_b φ_b T ⊆ superlevelSet h := by
  intro x hx
  have h0 : φ_b 0 x ∈ superlevelSet h := (mem_backupEnlargedSet_iff.mp hx).1 0 ⟨le_rfl, hT⟩
  rwa [hφ0] at h0

/-- Semigroup property $\phi_{\rm b}(a + b, x_0) = \phi_{\rm b}(a, \phi_{\rm b}(b, x_0))$ for
$a, b \ge 0$ of the unique global forward backup flow $\phi_{\rm b}$ (Appendix eq.
`(eq:flow_property)`). -/
theorem backupFlow_add
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {h h_b : EuclideanSpace ℝ (Fin n) → ℝ}
    {k_b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hback : IsBackupData f g U h h_b k_b φ_b)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x₀ : EuclideanSpace ℝ (Fin n)) :
    φ_b (a + b) x₀ = φ_b a (φ_b b x₀) := by
  have hv_b : LocallyLipschitz (closedLoopField f g k_b) :=
    locallyLipschitz_closedLoopField hback.lip_f hback.lip_g hback.lip_kb
  exact ODE.eqOn_Ici_of_locallyLipschitzOn hv_b.locallyLipschitzOn
    ((hback.flow_sol x₀).shift hb) (hback.flow_sol (φ_b b x₀)) ha

/-- Monotonicity of the enlarged backup set $\mathcal{S}_{\rm I}(T)$ with respect to the horizon
$T \ge 0$: if $0 \le T_1 \le T_2$, then $\mathcal{S}_{\rm I}(T_1) \subseteq
\mathcal{S}_{\rm I}(T_2)$ (Section II-B). -/
theorem backupEnlargedSet_mono
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {h h_b : EuclideanSpace ℝ (Fin n) → ℝ}
    {k_b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hback : IsBackupData f g U h h_b k_b φ_b)
    {T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁) (hle : T₁ ≤ T₂) :
    backupEnlargedSet h h_b φ_b T₁ ⊆ backupEnlargedSet h h_b φ_b T₂ := by
  intro x hx
  rcases mem_backupEnlargedSet_iff.mp hx with ⟨hsafe₁, hb₁⟩
  refine mem_backupEnlargedSet_iff.mpr ⟨fun θ hθ ↦ ?_, ?_⟩
  · by_cases hθT₁ : θ ≤ T₁
    · exact hsafe₁ θ ⟨hθ.1, hθT₁⟩
    · have hgt : T₁ < θ := not_le.mp hθT₁
      have hdiff : 0 ≤ θ - T₁ := sub_nonneg.mpr hgt.le
      have heq : φ_b θ x = φ_b (θ - T₁) (φ_b T₁ x) := by
        simpa only [sub_add_cancel] using backupFlow_add hback hdiff hT₁ x
      rw [heq]
      exact hback.subset_safe (hback.backup_inv (φ_b T₁ x) hb₁ (θ - T₁) hdiff)
  · have hdiff : 0 ≤ T₂ - T₁ := sub_nonneg.mpr hle
    have heq : φ_b T₂ x = φ_b (T₂ - T₁) (φ_b T₁ x) := by
      simpa only [sub_add_cancel] using backupFlow_add hback hdiff hT₁ x
    rw [heq]
    exact hback.backup_inv (φ_b T₁ x) hb₁ (T₂ - T₁) hdiff

/-- Forward invariance of $\mathcal{S}_{\rm I}(T)$ along the backup flow $\phi_{\rm b}$
(eq. `(eq:SI_invariance)`): $x \in \mathcal{S}_{\rm I}(T) \implies
\phi_{\rm b}(\vartheta, x) \in \mathcal{S}_{\rm I}(T)$ for all $\vartheta \ge 0$. -/
theorem backup_flow_mem
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {h h_b : EuclideanSpace ℝ (Fin n) → ℝ}
    {k_b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hback : IsBackupData f g U h h_b k_b φ_b)
    {T : ℝ} (hT : 0 ≤ T)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ backupEnlargedSet h h_b φ_b T)
    {ϑ : ℝ} (hϑ : 0 ≤ ϑ) :
    φ_b ϑ x ∈ backupEnlargedSet h h_b φ_b T := by
  rcases mem_backupEnlargedSet_iff.mp hx with ⟨hsafe, hbT⟩
  have hgeT : ∀ θ : ℝ, T ≤ θ → φ_b θ x ∈ superlevelSet h_b := by
    intro θ hθ
    have hdiff : 0 ≤ θ - T := sub_nonneg.mpr hθ
    have heq : φ_b θ x = φ_b (θ - T) (φ_b T x) := by
      simpa only [sub_add_cancel] using backupFlow_add hback hdiff hT x
    rw [heq]
    exact hback.backup_inv (φ_b T x) hbT (θ - T) hdiff
  have hall : ∀ θ : ℝ, 0 ≤ θ → φ_b θ x ∈ superlevelSet h := by
    intro θ hθ
    by_cases hθT : θ ≤ T
    · exact hsafe θ ⟨hθ, hθT⟩
    · exact hback.subset_safe (hgeT θ (not_le.mp hθT).le)
  refine mem_backupEnlargedSet_iff.mpr ⟨fun θ hθ ↦ ?_, ?_⟩
  · rw [← backupFlow_add hback hθ.1 hϑ x]
    exact hall (θ + ϑ) (add_nonneg hθ.1 hϑ)
  · rw [← backupFlow_add hback hT hϑ x]
    exact hgeT (T + ϑ) (le_add_of_nonneg_right hϑ)

/-- The backup controller $k_{\rm b}$ renders $\mathcal{S}_{\rm I}(T)$ forward invariant along
the closed-loop backup dynamics $\dot{x} = f(x) + g(x) k_{\rm b}(x)$. -/
theorem backup_forward_invariant
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {h h_b : EuclideanSpace ℝ (Fin n) → ℝ}
    {k_b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hback : IsBackupData f g U h h_b k_b φ_b)
    {T : ℝ} (hT : 0 ≤ T) :
    IsForwardInvariantClosedLoop f g k_b (backupEnlargedSet h h_b φ_b T) := by
  intro x₀ hx₀ γ hγ ϑ hϑ
  have hv_b : LocallyLipschitz (closedLoopField f g k_b) :=
    locallyLipschitz_closedLoopField hback.lip_f hback.lip_g hback.lip_kb
  have heq : γ ϑ = φ_b ϑ x₀ :=
    ODE.eqOn_Ici_of_locallyLipschitzOn hv_b.locallyLipschitzOn hγ (hback.flow_sol x₀) hϑ
  rw [heq]
  exact backup_flow_mem hback hT hx₀ hϑ

/-- **Control and forward invariance of the enlarged backup set**: under backup assumptions
(`IsBackupData`), for any horizon $T \ge 0$, if $k_{\rm b}(x) \in \mathcal{U}$ for all
$x \in \mathbb{R}^n$, then the enlarged backup set $\mathcal{S}_{\rm I}(T)$ is control invariant,
and $k_{\rm b}$ renders $\mathcal{S}_{\rm I}(T)$ forward invariant both along the closed-loop
dynamics and along the backup flow $\phi_{\rm b}$. -/
theorem backup_invariance
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {h h_b : EuclideanSpace ℝ (Fin n) → ℝ}
    {k_b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hback : IsBackupData f g U h h_b k_b φ_b)
    {T : ℝ} (hT : 0 ≤ T) (hkb_U : ∀ x, k_b x ∈ U) :
    IsControlInvariant f g U (backupEnlargedSet h h_b φ_b T) ∧
      IsForwardInvariantClosedLoop f g k_b (backupEnlargedSet h h_b φ_b T) ∧
      ∀ x ∈ backupEnlargedSet h h_b φ_b T, ∀ ϑ ≥ (0 : ℝ),
        φ_b ϑ x ∈ backupEnlargedSet h h_b φ_b T :=
  ⟨⟨k_b, hback.lip_kb, hkb_U, backup_forward_invariant hback hT⟩,
    backup_forward_invariant hback hT,
    fun _ hx _ hϑ ↦ backup_flow_mem hback hT hx hϑ⟩

end BackupInvariance

end Papers.arxiv_2303_03247
