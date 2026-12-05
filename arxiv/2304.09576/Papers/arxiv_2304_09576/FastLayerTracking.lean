module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Marion, Raphaël Berthier,
   "Leveraging the two timescale regime to demonstrate convergence of neural networks",
   arXiv:2304.09576 (v1), https://arxiv.org/abs/2304.09576. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2304_09576.Defs
public import Papers.arxiv_2304_09576.TargetAndActivation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Papers.arxiv_2304_09576.FastMinSensitivity
import Papers.arxiv_2304_09576.GradientBounds
import Papers.arxiv_2304_09576.HeavisideProjection
import Papers.arxiv_2304_09576.HessianSpectrum

/-!
# Fast-Layer Tracking along the Two-Timescale Gradient Flow (`arXiv:2304.09576`)

Formalization of Proposition 4 (`\label{prop:final-control-gf-fast}`, `main.tex:445-455,
1279-1356`) for Pierre Marion and Raphaël Berthier, *"Leveraging the two-timescale regime to
demonstrate convergence of neural networks"* (`arXiv:2304.09576v1`), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Cube invariance and fast-minimizer bound** (`mem_validPosSet_of_isLocalForwardODESol`,
   `norm_aStar_le_three_mul`): if $u_0 \in [0, 1]^m$ and $\Delta_\eta(u(s)) \ge D / 2$ on
   $[0, t]$ with $D \ge 32\eta > 0$, then $u(s) \in \mathcal{U}_\eta$ for all $s \in [0, t]$ and
   $\|a_\eta^*(u(s))\| \le 3 M \sqrt{m + 1}$.
2. **Fast-layer tracking (Proposition 4)** (`fastLayerTracking_bounds_of_isLocalForwardODESol`,
   `norm_sub_aStar_le_of_isLocalForwardODESol`, `norm_sub_aStar_le_of_isLocalForwardODESol_rpow`,
   and maximal-solution corollaries `*_gfMaxSol`): along any two-timescale gradient flow solution
   starting from $(0, u_0)$ with $0 \le \varepsilon \le 2^{-16} D^2 M^{-2} (m + 1)^{-5/2}$,
   $$\|a(s) - a_\eta^*(u(s))\| \le 3 M \sqrt{m+1} e^{-Ds/16} +
     \frac{2^{17} M^3 (m+1)^3}{D^2} \varepsilon (1 - e^{-Ds/16}),$$
   yielding $\|a(s) - a_\eta^*(u(s))\| \le 3 M \sqrt{m+1}$, $\|a(s)\| \le 6 M \sqrt{m+1}$, and
   $\|\nabla_u L_\eta(a(s), u(s))\| \le 2^6 M^2 (m+1)^{3/2}$ for all $s \in [0, t]$. Because
   `norm_aStar_zero_le` holds unconditionally on $\mathcal{U}_0$, the result generalizes the
   paper's statement by not requiring at least two neurons per target piece.

## Main declarations

* `Papers.arxiv_2304_09576.mem_validPosSet_of_isLocalForwardODESol`
* `Papers.arxiv_2304_09576.norm_aStar_le_three_mul`
* `Papers.arxiv_2304_09576.fastLayerTracking_bounds_of_isLocalForwardODESol`
* `Papers.arxiv_2304_09576.norm_sub_aStar_le_of_isLocalForwardODESol`
* `Papers.arxiv_2304_09576.norm_sub_aStar_le_of_isLocalForwardODESol_rpow`
* `Papers.arxiv_2304_09576.fastLayerTracking_bounds_gfMaxSol`
* `Papers.arxiv_2304_09576.norm_sub_aStar_le_gfMaxSol`
* `Papers.arxiv_2304_09576.norm_sub_aStar_le_gfMaxSol_rpow`

## Source correspondence

- `main.tex` (`arXiv:2304.09576v1`): Proposition 4
  (`\label{prop:final-control-gf-fast}`, `main.tex:445-455`) and Appendix B.5
  (`main.tex:1279-1356`, and `\label{eq:tech-upper-bound-a}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_09576

open Filter Function MeasureTheory Metric Set
open scoped BigOperators Matrix RealInnerProductSpace Topology

/-! ## 1. Domain Invariance and Pointwise Bounds -/

private lemma nonneg_M_of_mem_pcc {n : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) : 0 ≤ M :=
  (abs_nonneg _).trans (abs_targetPieceVal_le hf ⟨0, Nat.pos_of_ne_zero fun h ↦ by
    subst h; have h01 : (0 : ℝ) = 1 := (targetBreakpoints_zero hf).symm.trans
      (targetBreakpoints_last hf); norm_num at h01⟩)

/-- Along any continuous trajectory starting in `[0, 1]^m` whose separation satisfies
$\Delta_\eta(u(s)) \ge D / 2$ with $D \ge 32\eta > 0$, every $u(s)$ remains in $\mathcal{U}_\eta$.
-/
theorem mem_validPosSet_of_isLocalForwardODESol {m : ℕ} {σ : ℝ → ℝ} {η ε D t : ℝ}
    {fStar : ℝ → ℝ} {a₀ : WeightVec m} {u₀ : PosVec m}
    {sol : ℝ → WeightVec m × PosVec m} (hη : 0 < η) (hD : 32 * η ≤ D)
    (hsol : ODE.IsLocalForwardODESol (gfVectorField σ η ε fStar) univ (a₀, u₀) t sol)
    (hu₀ : u₀ ∈ unitCubePos m) (hgap : ∀ s ∈ Icc 0 t, D / 2 ≤ neuronGap η (sol s).2) :
    ∀ s ∈ Icc 0 t, (sol s).2 ∈ validPosSet η := by
  have hu_cont : ContinuousOn (fun s ↦ (sol s).2) (Icc 0 t) :=
    continuous_snd.comp_continuousOn hsol.continuousOn
  have hu0_eq : (sol 0).2 = u₀ := congrArg Prod.snd hsol.apply_zero
  intro s hs
  have hgap_s : 2 * η < neuronGap η (sol s).2 := by linarith [hgap s hs]
  refine mem_validPosSet_iff.mpr ⟨mem_unitCubePos_iff.mpr fun j ↦ ?_, hgap_s⟩
  have hpos_left : 0 < (sol s).2 j + η / 2 := by
    let φ : ℝ → ℝ := fun r ↦ (sol r).2 j + η / 2
    have hφ_cont : ContinuousOn φ (Icc 0 s) :=
      (((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) j).comp_continuousOn
        (hu_cont.mono (Icc_subset_Icc_right hs.2))).add continuousOn_const)
    have hφ0 : 0 < φ 0 := by
      dsimp only [φ]; rw [hu0_eq]; linarith [(mem_unitCubePos_iff.mp hu₀ j).1]
    have hφ_ne : ∀ r ∈ Icc 0 s, φ r ≠ 0 := fun r hr heq ↦ by
      have hg := neuronGap_le_abs_sub η (sol r).2 (j := j.succ.castSucc) (k := 0)
        (by simp [Fin.ext_iff])
      simp only [extPos_succ_castSucc, extPos_zero] at hg
      rw [show (sol r).2.ofLp j - -η / 2 = φ r by dsimp only [φ]; ring] at hg
      have hg_r : D / 2 ≤ |φ r| := (hgap r ⟨hr.1, hr.2.trans hs.2⟩).trans hg
      rw [heq, abs_zero] at hg_r; linarith
    by_contra hle; push Not at hle
    obtain ⟨r, hr_mem, hr0⟩ := intermediate_value_Icc' hs.1 hφ_cont ⟨hle, hφ0.le⟩
    exact hφ_ne r hr_mem hr0
  have hpos_right : 0 < 1 + η / 2 - (sol s).2 j := by
    let φ : ℝ → ℝ := fun r ↦ 1 + η / 2 - (sol r).2 j
    have hφ_cont : ContinuousOn φ (Icc 0 s) :=
      (continuousOn_const.sub ((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) j).comp_continuousOn
        (hu_cont.mono (Icc_subset_Icc_right hs.2))))
    have hφ0 : 0 < φ 0 := by
      dsimp only [φ]; rw [hu0_eq]; linarith [(mem_unitCubePos_iff.mp hu₀ j).2]
    have hφ_ne : ∀ r ∈ Icc 0 s, φ r ≠ 0 := fun r hr heq ↦ by
      have hg := neuronGap_le_abs_sub η (sol r).2 (j := Fin.last (m + 1))
        (k := j.succ.castSucc) (by simp [Fin.ext_iff, Fin.last]; omega)
      simp only [extPos_last, extPos_succ_castSucc] at hg
      have hg_r : D / 2 ≤ |φ r| := (hgap r ⟨hr.1, hr.2.trans hs.2⟩).trans hg
      rw [heq, abs_zero] at hg_r; linarith
    by_contra hle; push Not at hle
    obtain ⟨r, hr_mem, hr0⟩ := intermediate_value_Icc' hs.1 hφ_cont ⟨hle, hφ0.le⟩
    exact hφ_ne r hr_mem hr0
  have hgL := (hgap s hs).trans (neuronGap_le_abs_sub η (sol s).2 (j := j.succ.castSucc) (k := 0)
    (by simp [Fin.ext_iff]))
  have hgR := (hgap s hs).trans (neuronGap_le_abs_sub η (sol s).2 (j := Fin.last (m + 1))
    (k := j.succ.castSucc) (by simp [Fin.ext_iff, Fin.last]; omega))
  simp only [extPos_succ_castSucc, extPos_zero, extPos_last] at hgL hgR
  rw [show (sol s).2.ofLp j - -η / 2 = (sol s).2.ofLp j + η / 2 by ring] at hgL
  rw [abs_of_pos hpos_left] at hgL; rw [abs_of_pos hpos_right] at hgR
  exact ⟨by linarith, by linarith⟩

/-- Uniform bound $\|a_\eta^*(u)\| \le 3 M \sqrt{m + 1}$ whenever $u \in \mathcal{U}_\eta$,
$\Delta_\eta(u) \ge 16 \eta$, and $\eta > 0$ (`main.tex:1326-1330`). -/
theorem norm_aStar_le_three_mul {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ} {σ : ℝ → ℝ}
    (hσ : IsAdmissibleActivation σ) {η : ℝ} (hη : 0 < η)
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) {u : PosVec m} (hu : u ∈ validPosSet η)
    (hgap : 16 * η ≤ neuronGap η u) :
    ‖aStar σ η fStar u‖ ≤ 3 * M * Real.sqrt (m + 1) := by
  have hM := nonneg_M_of_mem_pcc hf
  have h0 := norm_aStar_zero_le hσ hf (validPosSet_subset_zero hη.le hu)
  have hdiff := norm_aStar_sub_zero_le hσ hη.le hf hu
  have hgap_pos : 0 < neuronGap η u := by linarith
  have hfrac : 16 * M * Real.sqrt (m + 1) * η / neuronGap η u ≤ M * Real.sqrt (m + 1) := by
    rw [div_le_iff₀ hgap_pos]
    nlinarith [mul_nonneg hM (Real.sqrt_nonneg (m + 1 : ℝ))]
  have htri : ‖aStar σ η fStar u‖ ≤
      ‖aStar σ 0 fStar u‖ + ‖aStar σ η fStar u - aStar σ 0 fStar u‖ := by
    simpa [norm_sub_rev] using norm_add_le (aStar σ 0 fStar u)
      (aStar σ η fStar u - aStar σ 0 fStar u)
  linarith

private lemma norm_gradient_u_loss_le_of_bound {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ) {η : ℝ} (hη : 0 < η)
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) {a : WeightVec m} (u : PosVec m)
    (ha : ‖a‖ ≤ (13 / 2 : ℝ) * M * Real.sqrt (m + 1)) :
    ‖gradient (fun u' ↦ loss σ η fStar a u') u‖ ≤
      2 ^ 6 * M ^ 2 * (m + 1 : ℝ) * Real.sqrt (m + 1) := by
  have hM := nonneg_M_of_mem_pcc hf
  have hm1 : (1 : ℝ) ≤ m + 1 := by exact_mod_cast Nat.succ_pos m
  have hsq : Real.sqrt (m + 1) ^ 2 = m + 1 := Real.sq_sqrt (by positivity)
  have h1 : Real.sqrt (m + 1) * ‖a‖ ^ 2 ≤
      (169 / 4 : ℝ) * M ^ 2 * (m + 1 : ℝ) * Real.sqrt (m + 1) := by
    have hp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ha 2)
      (Real.sqrt_nonneg (m + 1 : ℝ))
    refine hp.trans_eq ?_
    calc Real.sqrt (m + 1) * ((13 / 2 : ℝ) * M * Real.sqrt (m + 1)) ^ 2
        = (169 / 4 : ℝ) * M ^ 2 * (Real.sqrt (m + 1) ^ 2) * Real.sqrt (m + 1) := by ring
      _ = (169 / 4 : ℝ) * M ^ 2 * (m + 1 : ℝ) * Real.sqrt (m + 1) := by rw [hsq]
  have h2 : M * ‖a‖ ≤ (13 / 2 : ℝ) * M ^ 2 * (m + 1 : ℝ) * Real.sqrt (m + 1) := by
    calc M * ‖a‖ ≤ M * ((13 / 2 : ℝ) * M * Real.sqrt (m + 1)) :=
          mul_le_mul_of_nonneg_left ha hM
      _ = (13 / 2 : ℝ) * M ^ 2 * 1 * Real.sqrt (m + 1) := by ring
      _ ≤ (13 / 2 : ℝ) * M ^ 2 * (m + 1 : ℝ) * Real.sqrt (m + 1) := by
          gcongr
  have h3 : (169 / 4 + 13 / 2 : ℝ) * M ^ 2 * (m + 1 : ℝ) * Real.sqrt (m + 1) ≤
      2 ^ 6 * M ^ 2 * (m + 1 : ℝ) * Real.sqrt (m + 1) := by
    gcongr; norm_num
  exact (norm_gradient_u_loss_le hσ hη hf a u).trans ((add_le_add h1 h2).trans (by
    linarith [h3]))

/-! ## 2. Smoothed-Norm Gronwall Decay and Bootstrap -/

private lemma norm_le_exp_add_of_inner_deriv_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {d d' : ℝ → E} {s₁ α β : ℝ} (hs₁ : 0 ≤ s₁) (hα : 0 < α)
    (hβ : 0 ≤ β) (hd : ∀ r ∈ Icc 0 s₁, HasDerivWithinAt d (d' r) (Icc 0 s₁) r)
    (hdec : ∀ r ∈ Icc 0 s₁, ⟪d r, d' r⟫ ≤ -α * ‖d r‖ ^ 2 + β * ‖d r‖) :
    ∀ r ∈ Icc 0 s₁,
      ‖d r‖ ≤ Real.exp (-α * r) * ‖d 0‖ + (β / α) * (1 - Real.exp (-α * r)) := by
  intro r hr
  have hδ_bound : ∀ δ > 0,
      ‖d r‖ ≤ Real.exp (-α * r) * Real.sqrt (‖d 0‖ ^ 2 + δ ^ 2) +
        ((β + α * δ) / α) * (1 - Real.exp (-α * r)) := fun δ hδ ↦ by
    let w : ℝ → ℝ := fun x ↦ Real.sqrt (‖d x‖ ^ 2 + δ ^ 2)
    let Cδ : ℝ := (β + α * δ) / α
    let g : ℝ → ℝ := fun x ↦ Real.exp (α * x) * w x - Cδ * Real.exp (α * x)
    have hw_pos : ∀ x : ℝ, 0 < w x := fun x ↦ Real.sqrt_pos.mpr (by positivity)
    have hnorm_le_w : ∀ x : ℝ, ‖d x‖ ≤ w x := fun x ↦ by
      rw [← Real.sqrt_sq (norm_nonneg (d x))]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg δ))
    have hδ_le_w : ∀ x : ℝ, δ ≤ w x := fun x ↦ by
      rw [← Real.sqrt_sq hδ.le]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg ‖d x‖))
    have hw_deriv : ∀ x ∈ Icc 0 s₁, HasDerivWithinAt w (⟪d x, d' x⟫ / w x) (Icc 0 s₁) x :=
      fun x hx ↦ by
        have hnsq : HasDerivWithinAt (fun y ↦ ‖d y‖ ^ 2 + δ ^ 2) (2 * ⟪d x, d' x⟫)
            (Icc 0 s₁) x :=
          (hd x hx).norm_sq.add_const (δ ^ 2)
        have hsqrt := (Real.hasDerivAt_sqrt
          (by positivity : ‖d x‖ ^ 2 + δ ^ 2 ≠ 0)).comp_hasDerivWithinAt x hnsq
        refine hsqrt.congr_deriv ?_
        change (1 / (2 * w x)) * (2 * ⟪d x, d' x⟫) = ⟪d x, d' x⟫ / w x
        have hwne : w x ≠ 0 := (hw_pos x).ne'
        field_simp [hwne]
    have hg_deriv : ∀ x ∈ Icc 0 s₁,
        HasDerivWithinAt g (Real.exp (α * x) * (α * w x + ⟪d x, d' x⟫ / w x - Cδ * α))
          (Icc 0 s₁) x := fun x hx ↦ by
      have hexp : HasDerivAt (fun y ↦ Real.exp (α * y)) (α * Real.exp (α * x)) x := by
        simpa [mul_comm] using ((hasDerivAt_id x).const_mul α).exp
      have h1 := hexp.hasDerivWithinAt.mul (hw_deriv x hx)
      have h2 := (hexp.const_mul Cδ).hasDerivWithinAt (s := Icc 0 s₁)
      exact ((h1.sub h2).congr (fun _ _ ↦ rfl) rfl).congr_deriv (by ring)
    have hg_nonpos : ∀ x ∈ Icc 0 s₁,
        Real.exp (α * x) * (α * w x + ⟪d x, d' x⟫ / w x - Cδ * α) ≤ 0 := fun x hx ↦ by
      refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
      have hCδ : Cδ * α = β + α * δ := by dsimp only [Cδ]; field_simp [hα.ne']
      rw [hCδ]
      have hmul : ⟪d x, d' x⟫ ≤ (-α * w x + (β + α * δ)) * w x := by
        have h1 := hdec x hx
        have hwsq : ‖d x‖ ^ 2 = w x ^ 2 - δ ^ 2 := by
          dsimp only [w]; rw [Real.sq_sqrt (by positivity)]; ring
        rw [hwsq] at h1
        nlinarith [mul_le_mul_of_nonneg_left (hnorm_le_w x) hβ,
          mul_le_mul_of_nonneg_left (hδ_le_w x) (mul_nonneg hα.le hδ.le)]
      have hdiv : ⟪d x, d' x⟫ / w x ≤ -α * w x + (β + α * δ) :=
        (div_le_iff₀ (hw_pos x)).mpr hmul
      linarith
    have hg_anti : AntitoneOn g (Icc 0 s₁) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 s₁)
        (fun x hx ↦ (hg_deriv x hx).continuousWithinAt)
        (fun x hx ↦ (hg_deriv x (interior_subset hx)).mono interior_subset)
        (fun x hx ↦ hg_nonpos x (interior_subset hx))
    have hgr : g r ≤ g 0 := hg_anti ⟨le_rfl, hs₁⟩ hr hr.1
    dsimp only [g] at hgr
    simp only [mul_zero, Real.exp_zero, mul_one] at hgr
    have hexp_pos : 0 < Real.exp (-α * r) := Real.exp_pos _
    have hmul_exp := mul_le_mul_of_nonneg_left hgr hexp_pos.le
    have hcancel : Real.exp (-α * r) * Real.exp (α * r) = 1 := by
      rw [← Real.exp_add]; simp
    have hwr : w r ≤ Real.exp (-α * r) * w 0 + Cδ * (1 - Real.exp (-α * r)) := by
      calc w r = Real.exp (-α * r) * (Real.exp (α * r) * w r - Cδ * Real.exp (α * r)) + Cδ := by
            rw [mul_sub, ← mul_assoc, hcancel, one_mul,
              mul_left_comm (Real.exp (-α * r)) Cδ (Real.exp (α * r)), hcancel]; ring
        _ ≤ Real.exp (-α * r) * (w 0 - Cδ) + Cδ := by linarith [hmul_exp]
        _ = Real.exp (-α * r) * w 0 + Cδ * (1 - Real.exp (-α * r)) := by ring
    exact (hnorm_le_w r).trans hwr
  have htend : Tendsto (fun δ : ℝ ↦ Real.exp (-α * r) * Real.sqrt (‖d 0‖ ^ 2 + δ ^ 2) +
      ((β + α * δ) / α) * (1 - Real.exp (-α * r))) (𝓝[>] (0 : ℝ))
      (𝓝 (Real.exp (-α * r) * ‖d 0‖ + (β / α) * (1 - Real.exp (-α * r)))) := by
    have hsqrt_t : Tendsto (fun δ : ℝ ↦ Real.sqrt (‖d 0‖ ^ 2 + δ ^ 2)) (𝓝[>] (0 : ℝ))
        (𝓝 ‖d 0‖) := by
      have hc := (((continuous_const (y := ‖d 0‖ ^ 2)).add (continuous_pow 2)).sqrt.tendsto
        (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa [Real.sqrt_sq (norm_nonneg (d 0))] using hc
    have hdiv_t : Tendsto (fun δ : ℝ ↦ (β + α * δ) / α) (𝓝[>] (0 : ℝ)) (𝓝 (β / α)) := by
      simpa using (((continuous_const.add
        (continuous_const.mul continuous_id)).div_const α).tendsto (0 : ℝ)).mono_left
        nhdsWithin_le_nhds
    exact (tendsto_const_nhds.mul hsqrt_t).add (hdiv_t.mul tendsto_const_nhds)
  exact ge_of_tendsto htend (mem_of_superset self_mem_nhdsWithin fun δ hδ ↦ hδ_bound δ hδ)

private lemma hasDerivWithinAt_sub_aStar {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ} {σ : ℝ → ℝ}
    (hσ : IsAdmissibleActivation σ) {η ε t : ℝ} (hη : 0 < η)
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) {a₀ : WeightVec m} {u₀ : PosVec m}
    {sol : ℝ → WeightVec m × PosVec m}
    (hsol : ODE.IsLocalForwardODESol (gfVectorField σ η ε fStar) univ (a₀, u₀) t sol)
    (hu_valid : ∀ s ∈ Icc 0 t, (sol s).2 ∈ validPosSet η) {s : ℝ} (hs : s ∈ Icc 0 t) :
    HasDerivWithinAt (fun r ↦ (sol r).1 - aStar σ η fStar (sol r).2)
      (-gradient (fun a' ↦ loss σ η fStar a' (sol s).2) (sol s).1 -
        fderiv ℝ (aStar σ η fStar) (sol s).2
          (-ε • gradient (fun u' ↦ loss σ η fStar (sol s).1 u') (sol s).2))
      (Icc 0 t) s := by
  have hder := hsol.hasDerivWithinAt hs
  rw [gfVectorField_apply] at hder
  have hda : HasDerivWithinAt (fun r ↦ (sol r).1)
      (-gradient (fun a' ↦ loss σ η fStar a' (sol s).2) (sol s).1) (Icc 0 t) s :=
    (ContinuousLinearMap.fst ℝ (WeightVec m) (PosVec m)).hasFDerivAt.comp_hasDerivWithinAt s hder
  have hdu : HasDerivWithinAt (fun r ↦ (sol r).2)
      (-ε • gradient (fun u' ↦ loss σ η fStar (sol s).1 u') (sol s).2) (Icc 0 t) s :=
    (ContinuousLinearMap.snd ℝ (WeightVec m) (PosVec m)).hasFDerivAt.comp_hasDerivWithinAt s hder
  have has : HasFDerivAt (aStar σ η fStar) (fderiv ℝ (aStar σ η fStar) (sol s).2) (sol s).2 :=
    have h := hasFDerivAt_aStar_of_pos hσ hη hf (hu_valid s hs); h.fderiv ▸ h
  exact hda.sub (has.comp_hasDerivWithinAt s hdu)

private lemma inner_sub_aStar_deriv_le {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ} {σ : ℝ → ℝ}
    (hσ : IsAdmissibleActivation σ) {η ε D : ℝ} (hη : 0 < η) (hD : 32 * η ≤ D) (hε0 : 0 ≤ ε)
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) {a : WeightVec m} {u : PosVec m}
    (hu : u ∈ validPosSet η) (hgap : D / 2 ≤ neuronGap η u)
    (hdiff : ‖a - aStar σ η fStar u‖ ≤ (7 / 2 : ℝ) * M * Real.sqrt (m + 1)) :
    ⟪a - aStar σ η fStar u,
      -gradient (fun a' ↦ loss σ η fStar a' u) a -
        fderiv ℝ (aStar σ η fStar) u (-ε • gradient (fun u' ↦ loss σ η fStar a u') u)⟫ ≤
      -(D / 16) * ‖a - aStar σ η fStar u‖ ^ 2 +
        (2 ^ 13 * M ^ 3 * (m + 1 : ℝ) ^ 3 / D * ε) * ‖a - aStar σ η fStar u‖ := by
  have hM := nonneg_M_of_mem_pcc hf
  have hD_pos : 0 < D := by linarith
  let d := a - aStar σ η fStar u
  have hgrad_a : gradient (fun a' ↦ loss σ η fStar a' u) a =
      WithLp.toLp 2 (hessianMat σ η u *ᵥ d.ofLp) := by
    rw [gradient_loss_a hσ hη.le hf a u, ← hessianMat_mulVec_aStar hσ hη.le hu fStar,
      ← Matrix.mulVec_sub]; rfl
  have hinner_a : ⟪d, -gradient (fun a' ↦ loss σ η fStar a' u) a⟫ ≤ -(D / 16) * ‖d‖ ^ 2 := by
    rw [inner_neg_right, hgrad_a]
    have hdot_eq : ⟪d, WithLp.toLp 2 (hessianMat σ η u *ᵥ d.ofLp)⟫ =
        d.ofLp ⬝ᵥ (hessianMat σ η u *ᵥ d.ofLp) := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial, dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have hsq_eq : ∑ i : Fin (m + 1), d.ofLp i ^ 2 = ‖d‖ ^ 2 := by
      simpa [Real.norm_eq_abs, sq_abs] using (EuclideanSpace.norm_sq_eq d).symm
    have hcoerc := dotProduct_hessianMat_mulVec_ge hσ hη.le hu d.ofLp
    rw [hsq_eq] at hcoerc
    have hD16 : (D / 16) * ‖d‖ ^ 2 ≤ (neuronGap η u / 8) * ‖d‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    linarith [hdot_eq, hcoerc, hD16]
  have haStar_bd := norm_aStar_le_three_mul hσ hη hf hu (by linarith)
  have ha_bd : ‖a‖ ≤ (13 / 2 : ℝ) * M * Real.sqrt (m + 1) := by
    have htri : ‖a‖ ≤ ‖d‖ + ‖aStar σ η fStar u‖ := by
      simpa [d, sub_add_cancel] using norm_add_le (a - aStar σ η fStar u) (aStar σ η fStar u)
    linarith
  have hgrad_u := norm_gradient_u_loss_le_of_bound hσ hη hf u ha_bd
  have hfder_bd : ‖fderiv ℝ (aStar σ η fStar) u‖ ≤
      (128 / D) * M * (m + 1 : ℝ) * Real.sqrt (m + 1) := by
    have hm1 : (1 : ℝ) ≤ m + 1 := by exact_mod_cast Nat.succ_pos m
    have hsq1 : (1 : ℝ) ≤ Real.sqrt (m + 1) := Real.one_le_sqrt.mpr hm1
    have hlin : 2 * (m + 1 : ℝ) * ‖aStar σ η fStar u‖ + M ≤
        8 * M * (m + 1 : ℝ) * Real.sqrt (m + 1) := by
      have h1 : 2 * (m + 1 : ℝ) * ‖aStar σ η fStar u‖ ≤
          6 * M * (m + 1 : ℝ) * Real.sqrt (m + 1) := by
        calc 2 * (m + 1 : ℝ) * ‖aStar σ η fStar u‖
            ≤ 2 * (m + 1 : ℝ) * (3 * M * Real.sqrt (m + 1)) :=
              mul_le_mul_of_nonneg_left haStar_bd (by positivity)
          _ = 6 * M * (m + 1 : ℝ) * Real.sqrt (m + 1) := by ring
      have h2 : M ≤ 2 * M * (m + 1 : ℝ) * Real.sqrt (m + 1) := by
        have hnn : 0 ≤ M * (m + 1 : ℝ) * Real.sqrt (m + 1) := by positivity
        calc M = M * 1 * 1 := by ring
          _ ≤ M * (m + 1 : ℝ) * Real.sqrt (m + 1) := by gcongr
          _ ≤ 2 * (M * (m + 1 : ℝ) * Real.sqrt (m + 1)) := by linarith
          _ = 2 * M * (m + 1 : ℝ) * Real.sqrt (m + 1) := by ring
      linarith
    have hgap_inv : 8 / neuronGap η u ≤ 16 / D := by
      have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 8) (by positivity : 0 < D / 2) hgap
      linarith [show 8 / (D / 2) = 16 / D by ring]
    exact (norm_fderiv_aStar_le hσ hη hf hu).trans
      ((mul_le_mul hgap_inv hlin (by positivity) (by positivity)).trans_eq (by ring))
  have hcomp_bd : ‖fderiv ℝ (aStar σ η fStar) u
      (-ε • gradient (fun u' ↦ loss σ η fStar a u') u)‖ ≤
      2 ^ 13 * M ^ 3 * (m + 1 : ℝ) ^ 3 / D * ε := by
    have hstep1 := (fderiv ℝ (aStar σ η fStar) u).le_opNorm
      (-ε • gradient (fun u' ↦ loss σ η fStar a u') u)
    have hnorm_u' : ‖-ε • gradient (fun u' ↦ loss σ η fStar a u') u‖ ≤
        ε * (2 ^ 6 * M ^ 2 * (m + 1 : ℝ) * Real.sqrt (m + 1)) := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hε0]
      exact mul_le_mul_of_nonneg_left hgrad_u hε0
    refine hstep1.trans ((mul_le_mul hfder_bd hnorm_u' (norm_nonneg _) (by positivity)).trans_eq ?_)
    have hsq : Real.sqrt (m + 1) * Real.sqrt (m + 1) = m + 1 := Real.mul_self_sqrt (by positivity)
    calc (128 / D * M * (m + 1 : ℝ) * Real.sqrt (m + 1)) *
          (ε * (2 ^ 6 * M ^ 2 * (m + 1 : ℝ) * Real.sqrt (m + 1)))
        = 2 ^ 13 * M ^ 3 * (m + 1 : ℝ) ^ 2 * (Real.sqrt (m + 1) * Real.sqrt (m + 1)) / D * ε := by
          ring
      _ = 2 ^ 13 * M ^ 3 * (m + 1 : ℝ) ^ 3 / D * ε := by rw [hsq]; ring
  have hinner_u : -⟪d, fderiv ℝ (aStar σ η fStar) u
      (-ε • gradient (fun u' ↦ loss σ η fStar a u') u)⟫ ≤
      (2 ^ 13 * M ^ 3 * (m + 1 : ℝ) ^ 3 / D * ε) * ‖d‖ := by
    have hcs := neg_le_abs (⟪d, fderiv ℝ (aStar σ η fStar) u
      (-ε • gradient (fun u' ↦ loss σ η fStar a u') u)⟫)
    have hcs2 := abs_real_inner_le_norm d (fderiv ℝ (aStar σ η fStar) u
      (-ε • gradient (fun u' ↦ loss σ η fStar a u') u))
    have hmul := mul_le_mul_of_nonneg_left hcomp_bd (norm_nonneg d)
    linarith [hcs, hcs2, hmul]
  rw [inner_sub_right]
  linarith [hinner_a, hinner_u]

private lemma eps_ratio_le_two_mul_sqrt {M D ε : ℝ} {m : ℕ} (hM : 0 ≤ M) (hD_pos : 0 < D)
    (hε_ub : ε ≤ D ^ 2 / (2 ^ 16 * M ^ 2 * (m + 1 : ℝ) ^ 2 * Real.sqrt (m + 1))) :
    (2 ^ 13 * M ^ 3 * (m + 1 : ℝ) ^ 3 / D * ε) / (D / 16) ≤ 2 * M * Real.sqrt (m + 1) := by
  rcases eq_or_lt_of_le hM with hM0 | hM_pos
  · simp [← hM0]
  · have hsqrt_pos : 0 < Real.sqrt (m + 1) := Real.sqrt_pos.mpr (by positivity)
    have hsq : Real.sqrt (m + 1) ^ 2 = m + 1 := Real.sq_sqrt (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hε_ub (by positivity :
      0 ≤ 2 ^ 17 * M ^ 3 * (m + 1 : ℝ) ^ 3 / D ^ 2)
    refine (show (2 ^ 13 * M ^ 3 * (m + 1 : ℝ) ^ 3 / D * ε) / (D / 16) =
        2 ^ 17 * M ^ 3 * (m + 1 : ℝ) ^ 3 / D ^ 2 * ε by ring).le.trans (hmul.trans_eq ?_)
    have hden_ne : (2 ^ 16 * M ^ 2 * (m + 1 : ℝ) ^ 2 * Real.sqrt (m + 1)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by positivity) (pow_ne_zero 2 hM_pos.ne'))
        (pow_ne_zero 2 (by positivity))) hsqrt_pos.ne'
    have hD2_ne : D ^ 2 ≠ 0 := pow_ne_zero 2 hD_pos.ne'
    calc 2 ^ 17 * M ^ 3 * (m + 1 : ℝ) ^ 3 / D ^ 2 *
          (D ^ 2 / (2 ^ 16 * M ^ 2 * (m + 1 : ℝ) ^ 2 * Real.sqrt (m + 1)))
        = 2 * M * (m + 1 : ℝ) / Real.sqrt (m + 1) := by field_simp [hden_ne, hD2_ne]
      _ = 2 * M * (Real.sqrt (m + 1) ^ 2) / Real.sqrt (m + 1) := by rw [hsq]
      _ = 2 * M * Real.sqrt (m + 1) := by field_simp [hsqrt_pos.ne']

private lemma norm_sub_aStar_le_seven_halves_of_isLocalForwardODESol {n m : ℕ} {Δv Δf M : ℝ}
    {fStar : ℝ → ℝ} {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ) {η ε D t : ℝ} (hη : 0 < η)
    (hD : 32 * η ≤ D) (hε0 : 0 ≤ ε)
    (hε_ub : ε ≤ D ^ 2 / (2 ^ 16 * M ^ 2 * (m + 1 : ℝ) ^ 2 * Real.sqrt (m + 1)))
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) {u₀ : PosVec m} (hu₀ : u₀ ∈ unitCubePos m)
    {sol : ℝ → WeightVec m × PosVec m}
    (hsol : ODE.IsLocalForwardODESol (gfVectorField σ η ε fStar) univ (0, u₀) t sol)
    (hgap : ∀ s ∈ Icc 0 t, D / 2 ≤ neuronGap η (sol s).2) :
    ∀ s ∈ Icc 0 t,
      ‖(sol s).1 - aStar σ η fStar (sol s).2‖ ≤ (7 / 2 : ℝ) * M * Real.sqrt (m + 1) := by
  have hu_valid := mem_validPosSet_of_isLocalForwardODESol hη hD hsol hu₀ hgap
  have hM := nonneg_M_of_mem_pcc hf
  have hD_pos : 0 < D := by linarith
  let d : ℝ → WeightVec m := fun s ↦ (sol s).1 - aStar σ η fStar (sol s).2
  let d' : ℝ → WeightVec m := fun s ↦
    -gradient (fun a' ↦ loss σ η fStar a' (sol s).2) (sol s).1 -
      fderiv ℝ (aStar σ η fStar) (sol s).2
        (-ε • gradient (fun u' ↦ loss σ η fStar (sol s).1 u') (sol s).2)
  have hd_diff : ∀ s ∈ Icc 0 t, HasDerivWithinAt d (d' s) (Icc 0 t) s := fun s hs ↦
    hasDerivWithinAt_sub_aStar hσ hη hf hsol hu_valid hs
  rcases eq_or_lt_of_le hM with hM0 | hM_pos
  · have ha0 : ∀ s ∈ Icc 0 t, aStar σ η fStar (sol s).2 = 0 := fun s hs ↦ by
      have hb := norm_aStar_le_three_mul hσ hη hf (hu_valid s hs) (by linarith [hgap s hs])
      rw [← hM0, mul_zero, zero_mul] at hb
      exact norm_le_zero_iff.mp hb
    have hd_eq : ∀ s ∈ Icc 0 t, d s = (sol s).1 := fun s hs ↦ by simp [d, ha0 s hs]
    have hd_der_a : ∀ s ∈ Icc 0 t,
        HasDerivWithinAt d (-gradient (fun a' ↦ loss σ η fStar a' (sol s).2) (sol s).1)
          (Icc 0 t) s := fun s hs ↦ by
      have hda : HasDerivWithinAt (fun r ↦ (sol r).1)
          (-gradient (fun a' ↦ loss σ η fStar a' (sol s).2) (sol s).1) (Icc 0 t) s := by
        have hder := hsol.hasDerivWithinAt hs
        rw [gfVectorField_apply] at hder
        exact (ContinuousLinearMap.fst ℝ (WeightVec m)
          (PosVec m)).hasFDerivAt.comp_hasDerivWithinAt s hder
      exact hda.congr (fun r hr ↦ hd_eq r hr) (hd_eq s hs)
    have hdec0 : ∀ s ∈ Icc 0 t,
        ⟪d s, -gradient (fun a' ↦ loss σ η fStar a' (sol s).2) (sol s).1⟫ ≤
          -(D / 16) * ‖d s‖ ^ 2 + 0 * ‖d s‖ := fun s hs ↦ by
      have hgrad_a : gradient (fun a' ↦ loss σ η fStar a' (sol s).2) (sol s).1 =
          WithLp.toLp 2 (hessianMat σ η (sol s).2 *ᵥ (d s).ofLp) := by
        rw [gradient_loss_a hσ hη.le hf (sol s).1 (sol s).2,
          ← hessianMat_mulVec_aStar hσ hη.le (hu_valid s hs) fStar, ← Matrix.mulVec_sub]; rfl
      rw [inner_neg_right, hgrad_a]
      have hdot_eq : ⟪d s, WithLp.toLp 2 (hessianMat σ η (sol s).2 *ᵥ (d s).ofLp)⟫ =
          (d s).ofLp ⬝ᵥ (hessianMat σ η (sol s).2 *ᵥ (d s).ofLp) := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
          dotProduct]
        exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      have hsq_eq : ∑ i : Fin (m + 1), (d s).ofLp i ^ 2 = ‖d s‖ ^ 2 := by
        simpa [Real.norm_eq_abs, sq_abs] using (EuclideanSpace.norm_sq_eq (d s)).symm
      have hcoerc := dotProduct_hessianMat_mulVec_ge hσ hη.le (hu_valid s hs) (d s).ofLp
      rw [hsq_eq] at hcoerc
      have hD16 : (D / 16) * ‖d s‖ ^ 2 ≤ (neuronGap η (sol s).2 / 8) * ‖d s‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith [hgap s hs]) (sq_nonneg _)
      linarith [hdot_eq, hcoerc, hD16]
    have hgr := norm_le_exp_add_of_inner_deriv_le hsol.nonneg (by positivity : 0 < D / 16)
      le_rfl hd_der_a hdec0
    intro s hs
    have hd0 : ‖d 0‖ = 0 := by
      dsimp only [d]
      rw [ha0 0 ⟨le_rfl, hsol.nonneg⟩, congrArg Prod.fst hsol.apply_zero, sub_zero, norm_zero]
    have hs_le := hgr s hs
    rw [hd0, mul_zero, zero_div, zero_mul, add_zero] at hs_le
    rw [← hM0]; linarith
  · let B : ℝ := (7 / 2 : ℝ) * M * Real.sqrt (m + 1)
    have hsqrt_pos : 0 < Real.sqrt (m + 1) := Real.sqrt_pos.mpr (by positivity)
    have hB_gt : 3 * M * Real.sqrt (m + 1) < B := by
      dsimp only [B]; nlinarith [mul_pos hM_pos hsqrt_pos]
    have hd0 : ‖d 0‖ ≤ 3 * M * Real.sqrt (m + 1) := by
      dsimp only [d]
      rw [show (sol 0).1 = 0 from congrArg Prod.fst hsol.apply_zero, zero_sub, norm_neg]
      exact norm_aStar_le_three_mul hσ hη hf (hu_valid 0 ⟨le_rfl, hsol.nonneg⟩)
        (by linarith [hgap 0 ⟨le_rfl, hsol.nonneg⟩])
    by_contra hnot; push Not at hnot
    obtain ⟨s_bad, hs_bad, hbad_lt⟩ := hnot
    let S : Set ℝ := {s ∈ Icc 0 t | B ≤ ‖d s‖}
    have hd_cont : ContinuousOn d (Icc 0 t) := fun s hs ↦ (hd_diff s hs).continuousWithinAt
    have hS_closed : IsClosed S :=
      (hd_cont.norm).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hS_ne : S.Nonempty := ⟨s_bad, hs_bad, hbad_lt.le⟩
    have hS_bdd : BddBelow S := ⟨0, fun _ h ↦ h.1.1⟩
    let s₀ := sInf S
    have hs₀_mem : s₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have hs₀_pos : 0 < s₀ := lt_of_le_of_ne hs₀_mem.1.1 fun h0 ↦ by
      have := hs₀_mem.2; rw [← h0] at this; linarith
    have hlt_before : ∀ r ∈ Ico 0 s₀, ‖d r‖ < B := fun r hr ↦ by
      by_contra hge; push Not at hge
      exact absurd (csInf_le hS_bdd ⟨⟨hr.1, hr.2.le.trans hs₀_mem.1.2⟩, hge⟩) (not_le_of_gt hr.2)
    have hle_Icc : ∀ r ∈ Icc 0 s₀, ‖d r‖ ≤ B := fun r hr ↦ by
      rcases lt_or_eq_of_le hr.2 with hr_lt | rfl
      · exact (hlt_before r ⟨hr.1, hr_lt⟩).le
      · by_contra hgt; push Not at hgt
        have hcont0 : ContinuousWithinAt (fun x ↦ ‖d x‖) (Icc 0 s₀) s₀ :=
          (hd_cont.norm.mono (Icc_subset_Icc_right hs₀_mem.1.2)) s₀ ⟨hs₀_pos.le, le_rfl⟩
        obtain ⟨δ', hδ', hball⟩ := Metric.continuousWithinAt_iff.mp hcont0 (‖d s₀‖ - B)
          (sub_pos.mpr hgt)
        let x := max 0 (s₀ - δ' / 2)
        have hx_mem : x ∈ Ico 0 s₀ :=
          ⟨le_max_left _ _, max_lt hs₀_pos (by linarith)⟩
        have hx_dist : dist x s₀ < δ' := by
          rw [Real.dist_eq, abs_lt]
          constructor <;> [linarith [le_max_right 0 (s₀ - δ' / 2)];
            linarith [max_le hs₀_pos.le (by linarith : s₀ - δ' / 2 ≤ s₀)]]
        have hclose := hball (Ico_subset_Icc_self hx_mem) hx_dist
        rw [Real.dist_eq, abs_lt] at hclose
        linarith [hlt_before x hx_mem]
    let β : ℝ := 2 ^ 13 * M ^ 3 * (m + 1 : ℝ) ^ 3 / D * ε
    have hβ : 0 ≤ β := by positivity
    have hsub_t : Icc 0 s₀ ⊆ Icc 0 t := Icc_subset_Icc_right hs₀_mem.1.2
    have hgr := norm_le_exp_add_of_inner_deriv_le hs₀_pos.le (by positivity : 0 < D / 16) hβ
      (fun r hr ↦ (hd_diff r (hsub_t hr)).mono hsub_t)
      (fun r hr ↦ inner_sub_aStar_deriv_le hσ hη hD hε0 hf (hu_valid r (hsub_t hr))
        (hgap r (hsub_t hr)) (hle_Icc r hr)) s₀ ⟨hs₀_pos.le, le_rfl⟩
    have hbeta_ub : β / (D / 16) ≤ 2 * M * Real.sqrt (m + 1) :=
      eps_ratio_le_two_mul_sqrt hM hD_pos hε_ub
    have hexp_le1 : Real.exp (-(D / 16) * s₀) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    have hexp_nn : 0 ≤ Real.exp (-(D / 16) * s₀) := (Real.exp_pos _).le
    have hfinal : ‖d s₀‖ ≤ 3 * M * Real.sqrt (m + 1) := by
      have h1 := mul_le_mul_of_nonneg_left hd0 hexp_nn
      have h2_le : β / (D / 16) ≤ 3 * M * Real.sqrt (m + 1) :=
        hbeta_ub.trans (by nlinarith [mul_pos hM_pos hsqrt_pos])
      have h2 := mul_le_mul_of_nonneg_right h2_le (by linarith : 0 ≤ 1 - Real.exp (-(D / 16) * s₀))
      linarith [hgr, h1, h2]
    linarith [hs₀_mem.2, hB_gt, hfinal]

/-! ## 3. Proposition 4 -/

/-- Exact equivalence between the negative fractional power expression in `main.tex:450` and its
denominator-with-`Real.sqrt` form (`main.tex:1379`). -/
theorem rpow_eps_bound_eq_div {M D : ℝ} (hM : 0 ≤ M) (m : ℕ) :
    (2 : ℝ) ^ (-16 : ℝ) * D ^ 2 * M ^ (-2 : ℝ) * (m + 1 : ℝ) ^ (-(5 / 2 : ℝ)) =
      D ^ 2 / (2 ^ 16 * M ^ 2 * (m + 1 : ℝ) ^ 2 * Real.sqrt (m + 1)) := by
  have hm_nn : (0 : ℝ) ≤ m + 1 := by positivity
  rw [Real.rpow_neg (by norm_num), Real.rpow_neg hM, Real.rpow_neg hm_nn]
  have h2 : (2 : ℝ) ^ (16 : ℝ) = 2 ^ 16 := by norm_cast
  have hM2 : M ^ (2 : ℝ) = M ^ 2 := by norm_cast
  have hm52 : (m + 1 : ℝ) ^ (5 / 2 : ℝ) = (m + 1 : ℝ) ^ 2 * Real.sqrt (m + 1) := by
    rw [show (5 / 2 : ℝ) = (2 : ℝ) + 1 / 2 by norm_num, Real.rpow_add (by positivity),
      show (m + 1 : ℝ) ^ (2 : ℝ) = (m + 1 : ℝ) ^ 2 by norm_cast, Real.sqrt_eq_rpow]
  rw [h2, hM2, hm52]; simp only [div_eq_mul_inv, mul_inv]; ring

/-- Trajectory-wide fast-layer tracking bounds along any local forward gradient-flow solution on
$[0, t]$ starting at $(0, u_0)$ with $u_0 \in [0, 1]^m$ (`main.tex:445-455, 1330-1356, 1388`). -/
theorem fastLayerTracking_bounds_of_isLocalForwardODESol {n m : ℕ} {Δv Δf M : ℝ}
    {fStar : ℝ → ℝ} {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ) {η ε D t : ℝ} (hη : 0 < η)
    (hD : 32 * η ≤ D) (hε0 : 0 ≤ ε)
    (hε_ub : ε ≤ D ^ 2 / (2 ^ 16 * M ^ 2 * (m + 1 : ℝ) ^ 2 * Real.sqrt (m + 1)))
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) {u₀ : PosVec m} (hu₀ : u₀ ∈ unitCubePos m)
    {sol : ℝ → WeightVec m × PosVec m}
    (hsol : ODE.IsLocalForwardODESol (gfVectorField σ η ε fStar) univ (0, u₀) t sol)
    (hgap : ∀ s ∈ Icc 0 t, D / 2 ≤ neuronGap η (sol s).2) :
    ∀ s ∈ Icc 0 t,
      (sol s).2 ∈ validPosSet η ∧
      ‖aStar σ η fStar (sol s).2‖ ≤ 3 * M * Real.sqrt (m + 1) ∧
      ‖(sol s).1 - aStar σ η fStar (sol s).2‖ ≤
        3 * M * Real.sqrt (m + 1) * Real.exp (-(D / 16) * s) +
          (2 ^ 17 * M ^ 3 * (m + 1 : ℝ) ^ 3 / D ^ 2) * ε * (1 - Real.exp (-(D / 16) * s)) ∧
      ‖(sol s).1 - aStar σ η fStar (sol s).2‖ ≤ 3 * M * Real.sqrt (m + 1) ∧
      ‖(sol s).1‖ ≤ 6 * M * Real.sqrt (m + 1) ∧
      ‖gradient (fun u' ↦ loss σ η fStar (sol s).1 u') (sol s).2‖ ≤
        2 ^ 6 * M ^ 2 * (m + 1 : ℝ) * Real.sqrt (m + 1) := by
  have hM := nonneg_M_of_mem_pcc hf
  have hD_pos : 0 < D := by linarith
  have hu_valid := mem_validPosSet_of_isLocalForwardODESol hη hD hsol hu₀ hgap
  have hseven := norm_sub_aStar_le_seven_halves_of_isLocalForwardODESol hσ hη hD hε0 hε_ub hf hu₀
    hsol hgap
  let d : ℝ → WeightVec m := fun s ↦ (sol s).1 - aStar σ η fStar (sol s).2
  let β : ℝ := 2 ^ 13 * M ^ 3 * (m + 1 : ℝ) ^ 3 / D * ε
  have hβ : 0 ≤ β := by positivity
  have hgr := norm_le_exp_add_of_inner_deriv_le hsol.nonneg (by positivity : 0 < D / 16) hβ
    (fun s hs ↦ hasDerivWithinAt_sub_aStar hσ hη hf hsol hu_valid hs)
    (fun s hs ↦ inner_sub_aStar_deriv_le hσ hη hD hε0 hf (hu_valid s hs) (hgap s hs)
      (hseven s hs))
  have hd0 : ‖d 0‖ ≤ 3 * M * Real.sqrt (m + 1) := by
    dsimp only [d]
    rw [show (sol 0).1 = 0 from congrArg Prod.fst hsol.apply_zero, zero_sub, norm_neg]
    exact norm_aStar_le_three_mul hσ hη hf (hu_valid 0 ⟨le_rfl, hsol.nonneg⟩)
      (by linarith [hgap 0 ⟨le_rfl, hsol.nonneg⟩])
  have hbeta_ub : β / (D / 16) ≤ 2 * M * Real.sqrt (m + 1) :=
    eps_ratio_le_two_mul_sqrt hM hD_pos hε_ub
  intro s hs
  have hus := hu_valid s hs
  have haStar_bd := norm_aStar_le_three_mul hσ hη hf hus (by linarith [hgap s hs])
  have hgr_s := hgr s hs
  have hexp_nn : 0 ≤ Real.exp (-(D / 16) * s) := (Real.exp_pos _).le
  have hexp_le1 : Real.exp (-(D / 16) * s) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
  have htrack : ‖d s‖ ≤ 3 * M * Real.sqrt (m + 1) * Real.exp (-(D / 16) * s) +
      (2 ^ 17 * M ^ 3 * (m + 1 : ℝ) ^ 3 / D ^ 2) * ε * (1 - Real.exp (-(D / 16) * s)) := by
    have h1 : Real.exp (-(D / 16) * s) * ‖d 0‖ ≤
        3 * M * Real.sqrt (m + 1) * Real.exp (-(D / 16) * s) :=
      (mul_le_mul_of_nonneg_left hd0 hexp_nn).trans_eq (by ring)
    have h2 : β / (D / 16) = (2 ^ 17 * M ^ 3 * (m + 1 : ℝ) ^ 3 / D ^ 2) * ε := by
      dsimp only [β]; ring
    rw [h2] at hgr_s
    linarith [hgr_s, h1]
  have hdiff_bd : ‖d s‖ ≤ 3 * M * Real.sqrt (m + 1) := by
    have h1 : Real.exp (-(D / 16) * s) * ‖d 0‖ ≤
        3 * M * Real.sqrt (m + 1) * Real.exp (-(D / 16) * s) :=
      (mul_le_mul_of_nonneg_left hd0 hexp_nn).trans_eq (by ring)
    have h2_le : β / (D / 16) ≤ 3 * M * Real.sqrt (m + 1) :=
      hbeta_ub.trans (by nlinarith [mul_nonneg hM (Real.sqrt_nonneg (m + 1 : ℝ))])
    have h2 := mul_le_mul_of_nonneg_right h2_le (by linarith : 0 ≤ 1 - Real.exp (-(D / 16) * s))
    linarith [hgr_s, h1, h2]
  have ha_bd : ‖(sol s).1‖ ≤ 6 * M * Real.sqrt (m + 1) := by
    have htri : ‖(sol s).1‖ ≤ ‖d s‖ + ‖aStar σ η fStar (sol s).2‖ := by
      simpa [d, sub_add_cancel] using norm_add_le ((sol s).1 - aStar σ η fStar (sol s).2)
        (aStar σ η fStar (sol s).2)
    linarith
  have ha_bd13 : ‖(sol s).1‖ ≤ (13 / 2 : ℝ) * M * Real.sqrt (m + 1) :=
    ha_bd.trans (by nlinarith [mul_nonneg hM (Real.sqrt_nonneg (m + 1 : ℝ))])
  have hgrad_bd := norm_gradient_u_loss_le_of_bound hσ hη hf (sol s).2 ha_bd13
  exact ⟨hus, haStar_bd, htrack, hdiff_bd, ha_bd, hgrad_bd⟩

/-- Proposition 4 (`\label{prop:final-control-gf-fast}`, `main.tex:445-455`) along any local
forward gradient-flow solution starting at $(0, u_0)$ with $u_0 \in [0, 1]^m$. -/
theorem norm_sub_aStar_le_of_isLocalForwardODESol {n m : ℕ} {Δv Δf M : ℝ}
    {fStar : ℝ → ℝ} {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ) {η ε D t : ℝ} (hη : 0 < η)
    (hD : 32 * η ≤ D) (hε0 : 0 ≤ ε)
    (hε_ub : ε ≤ D ^ 2 / (2 ^ 16 * M ^ 2 * (m + 1 : ℝ) ^ 2 * Real.sqrt (m + 1)))
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) {u₀ : PosVec m} (hu₀ : u₀ ∈ unitCubePos m)
    {sol : ℝ → WeightVec m × PosVec m}
    (hsol : ODE.IsLocalForwardODESol (gfVectorField σ η ε fStar) univ (0, u₀) t sol)
    (hgap : ∀ s ∈ Icc 0 t, D / 2 ≤ neuronGap η (sol s).2) :
    ‖(sol t).1 - aStar σ η fStar (sol t).2‖ ≤
      3 * M * Real.sqrt (m + 1) * Real.exp (-(D / 16) * t) +
        2 ^ 17 * M ^ 3 * (m + 1 : ℝ) ^ 3 / D ^ 2 * ε := by
  have hM := nonneg_M_of_mem_pcc hf
  have ht := (fastLayerTracking_bounds_of_isLocalForwardODESol hσ hη hD hε0 hε_ub hf hu₀ hsol hgap)
    t ⟨hsol.nonneg, le_rfl⟩
  have hexp_nn : 0 ≤ Real.exp (-(D / 16) * t) := (Real.exp_pos _).le
  have hcoeff_nn : 0 ≤ 2 ^ 17 * M ^ 3 * (m + 1 : ℝ) ^ 3 / D ^ 2 * ε := by positivity
  have hle : (2 ^ 17 * M ^ 3 * (m + 1 : ℝ) ^ 3 / D ^ 2) * ε * (1 - Real.exp (-(D / 16) * t)) ≤
      2 ^ 17 * M ^ 3 * (m + 1 : ℝ) ^ 3 / D ^ 2 * ε :=
    mul_le_of_le_one_right hcoeff_nn (by linarith)
  linarith [ht.2.2.1, hle]

/-- Proposition 4 (`\label{prop:final-control-gf-fast}`, `main.tex:450`) with the exact negative
fractional power upper bound $\varepsilon \le 2^{-16} D^2 M^{-2} (m + 1)^{-5/2}$. -/
theorem norm_sub_aStar_le_of_isLocalForwardODESol_rpow {n m : ℕ} {Δv Δf M : ℝ}
    {fStar : ℝ → ℝ} {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ) {η ε D t : ℝ} (hη : 0 < η)
    (hD : 32 * η ≤ D) (hε0 : 0 ≤ ε)
    (hε_ub : ε ≤ (2 : ℝ) ^ (-16 : ℝ) * D ^ 2 * M ^ (-2 : ℝ) * (m + 1 : ℝ) ^ (-(5 / 2 : ℝ)))
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) {u₀ : PosVec m} (hu₀ : u₀ ∈ unitCubePos m)
    {sol : ℝ → WeightVec m × PosVec m}
    (hsol : ODE.IsLocalForwardODESol (gfVectorField σ η ε fStar) univ (0, u₀) t sol)
    (hgap : ∀ s ∈ Icc 0 t, D / 2 ≤ neuronGap η (sol s).2) :
    ‖(sol t).1 - aStar σ η fStar (sol t).2‖ ≤
      3 * M * Real.sqrt (m + 1) * Real.exp (-(D / 16) * t) +
        2 ^ 17 * M ^ 3 * (m + 1 : ℝ) ^ 3 / D ^ 2 * ε :=
  norm_sub_aStar_le_of_isLocalForwardODESol hσ hη hD hε0
    ((rpow_eps_bound_eq_div (nonneg_M_of_mem_pcc hf) m) ▸ hε_ub) hf hu₀ hsol hgap

/-- Trajectory-wide fast-layer tracking bounds specialized to the maximal gradient-flow solution
`gfMaxSol σ η ε fStar 0 u₀`. -/
theorem fastLayerTracking_bounds_gfMaxSol {n m : ℕ} {Δv Δf M : ℝ}
    {fStar : ℝ → ℝ} {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ) {η ε D t : ℝ} (hη : 0 < η)
    (hD : 32 * η ≤ D) (hε0 : 0 ≤ ε)
    (hε_ub : ε ≤ D ^ 2 / (2 ^ 16 * M ^ 2 * (m + 1 : ℝ) ^ 2 * Real.sqrt (m + 1)))
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) {u₀ : PosVec m} (hu₀ : u₀ ∈ unitCubePos m)
    (ht : t ∈ gfMaxInterval σ η ε fStar 0 u₀)
    (hgap : ∀ s ∈ Icc 0 t, D / 2 ≤ neuronGap η (gfMaxSol σ η ε fStar 0 u₀ s).2) :
    ∀ s ∈ Icc 0 t,
      (gfMaxSol σ η ε fStar 0 u₀ s).2 ∈ validPosSet η ∧
      ‖aStar σ η fStar (gfMaxSol σ η ε fStar 0 u₀ s).2‖ ≤ 3 * M * Real.sqrt (m + 1) ∧
      ‖(gfMaxSol σ η ε fStar 0 u₀ s).1 - aStar σ η fStar (gfMaxSol σ η ε fStar 0 u₀ s).2‖ ≤
        3 * M * Real.sqrt (m + 1) * Real.exp (-(D / 16) * s) +
          (2 ^ 17 * M ^ 3 * (m + 1 : ℝ) ^ 3 / D ^ 2) * ε * (1 - Real.exp (-(D / 16) * s)) ∧
      ‖(gfMaxSol σ η ε fStar 0 u₀ s).1 - aStar σ η fStar (gfMaxSol σ η ε fStar 0 u₀ s).2‖ ≤
        3 * M * Real.sqrt (m + 1) ∧
      ‖(gfMaxSol σ η ε fStar 0 u₀ s).1‖ ≤ 6 * M * Real.sqrt (m + 1) ∧
      ‖gradient (fun u' ↦ loss σ η fStar (gfMaxSol σ η ε fStar 0 u₀ s).1 u')
          (gfMaxSol σ η ε fStar 0 u₀ s).2‖ ≤
        2 ^ 6 * M ^ 2 * (m + 1 : ℝ) * Real.sqrt (m + 1) :=
  fastLayerTracking_bounds_of_isLocalForwardODESol hσ hη hD hε0 hε_ub hf hu₀
    ((isLocalForwardODESol_maximalForwardSol (locallyLipschitzOn_gfVectorField hσ hη hf ε)
      (gfMaxInterval_def σ η ε fStar 0 u₀ ▸ ht)).congr
      fun s _ ↦ gfMaxSol_apply σ η ε fStar 0 u₀ s)
    hgap

/-- Proposition 4 (`\label{prop:final-control-gf-fast}`, `main.tex:445-455`) specialized to the
maximal gradient-flow solution `gfMaxSol σ η ε fStar 0 u₀`. -/
theorem norm_sub_aStar_le_gfMaxSol {n m : ℕ} {Δv Δf M : ℝ}
    {fStar : ℝ → ℝ} {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ) {η ε D t : ℝ} (hη : 0 < η)
    (hD : 32 * η ≤ D) (hε0 : 0 ≤ ε)
    (hε_ub : ε ≤ D ^ 2 / (2 ^ 16 * M ^ 2 * (m + 1 : ℝ) ^ 2 * Real.sqrt (m + 1)))
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) {u₀ : PosVec m} (hu₀ : u₀ ∈ unitCubePos m)
    (ht : t ∈ gfMaxInterval σ η ε fStar 0 u₀)
    (hgap : ∀ s ∈ Icc 0 t, D / 2 ≤ neuronGap η (gfMaxSol σ η ε fStar 0 u₀ s).2) :
    ‖(gfMaxSol σ η ε fStar 0 u₀ t).1 - aStar σ η fStar (gfMaxSol σ η ε fStar 0 u₀ t).2‖ ≤
      3 * M * Real.sqrt (m + 1) * Real.exp (-(D / 16) * t) +
        2 ^ 17 * M ^ 3 * (m + 1 : ℝ) ^ 3 / D ^ 2 * ε :=
  norm_sub_aStar_le_of_isLocalForwardODESol hσ hη hD hε0 hε_ub hf hu₀
    ((isLocalForwardODESol_maximalForwardSol (locallyLipschitzOn_gfVectorField hσ hη hf ε)
      (gfMaxInterval_def σ η ε fStar 0 u₀ ▸ ht)).congr
      fun s _ ↦ gfMaxSol_apply σ η ε fStar 0 u₀ s)
    hgap

/-- Proposition 4 (`\label{prop:final-control-gf-fast}`, `main.tex:450`) specialized to
`gfMaxSol σ η ε fStar 0 u₀` with $\varepsilon \le 2^{-16} D^2 M^{-2} (m + 1)^{-5/2}$. -/
theorem norm_sub_aStar_le_gfMaxSol_rpow {n m : ℕ} {Δv Δf M : ℝ}
    {fStar : ℝ → ℝ} {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ) {η ε D t : ℝ} (hη : 0 < η)
    (hD : 32 * η ≤ D) (hε0 : 0 ≤ ε)
    (hε_ub : ε ≤ (2 : ℝ) ^ (-16 : ℝ) * D ^ 2 * M ^ (-2 : ℝ) * (m + 1 : ℝ) ^ (-(5 / 2 : ℝ)))
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) {u₀ : PosVec m} (hu₀ : u₀ ∈ unitCubePos m)
    (ht : t ∈ gfMaxInterval σ η ε fStar 0 u₀)
    (hgap : ∀ s ∈ Icc 0 t, D / 2 ≤ neuronGap η (gfMaxSol σ η ε fStar 0 u₀ s).2) :
    ‖(gfMaxSol σ η ε fStar 0 u₀ t).1 - aStar σ η fStar (gfMaxSol σ η ε fStar 0 u₀ t).2‖ ≤
      3 * M * Real.sqrt (m + 1) * Real.exp (-(D / 16) * t) +
        2 ^ 17 * M ^ 3 * (m + 1 : ℝ) ^ 3 / D ^ 2 * ε :=
  norm_sub_aStar_le_gfMaxSol hσ hη hD hε0
    ((rpow_eps_bound_eq_div (nonneg_M_of_mem_pcc hf) m) ▸ hε_ub) hf hu₀ ht hgap

end Papers.arxiv_2304_09576
