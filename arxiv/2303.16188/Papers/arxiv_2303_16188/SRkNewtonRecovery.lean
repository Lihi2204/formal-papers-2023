module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengchang Liu, Cheng Chen, Luo Luo,
   "Symmetric Rank-$k$ Methods", arXiv:2303.16188 (v7), https://arxiv.org/abs/2303.16188v7.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_16188.SRkLinear

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.InfinitePi

/-!
# Exact Newton Recovery at Full Rank `k = d` (Corollary 4.6)

This module formalizes the global exact-Newton quadratic contraction and full-rank `k = d` exact
Hessian recovery and quadratic convergence results (Corollary 4.6) of
Chengchang Liu, Cheng Chen, and Luo Luo, *Symmetric Rank-$k$ Methods*, `arXiv:2303.16188v7`,
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2303_16188.newtonDecrement_qnNextPoint_hessian_le_sq`: global exact-Newton
  quadratic contraction $\lambda(x_+) \le M \lambda(x)^2$ for all $x \in \mathbb{R}^d$, without
  requiring $M \lambda(x) \le 2$.
- `Papers.arxiv_2303_16188.greedySRkEst_self_eq_hessianMatrix`,
  `Papers.arxiv_2303_16188.newtonDecrement_greedySRkIter_self_le_sq`,
  `Papers.arxiv_2303_16188.greedySRkIter_self_newtonDecrement_le_sq`,
  `Papers.arxiv_2303_16188.greedySRkIter_self_newtonDecrement_le_sq_of_init`: greedy `SR-k`
  exact Hessian recovery and quadratic convergence for $t \ge 1$.
- `Papers.arxiv_2303_16188.ae_randSRkEst_self_eq_hessianMatrix`,
  `Papers.arxiv_2303_16188.ae_newtonDecrement_randSRkIter_self_le_sq`,
  `Papers.arxiv_2303_16188.ae_randSRkIter_self_newtonDecrement_le_sq`,
  `Papers.arxiv_2303_16188.ae_randSRkIter_self_newtonDecrement_le_sq_of_init`: almost-sure
  randomized `SR-k` exact Hessian recovery and quadratic convergence for $t \ge 1$.

## Source correspondence

- Section 4 (`symmetric-rank-k-preprint.tex`, Corollary 4.6, lines 890–916):
  - `newtonDecrement_qnNextPoint_hessian_le_sq`,
    `greedySRkEst_self_eq_hessianMatrix`, `newtonDecrement_greedySRkIter_self_le_sq`,
    `greedySRkIter_self_newtonDecrement_le_sq`, `greedySRkIter_self_newtonDecrement_le_sq_of_init`,
    `ae_randSRkEst_self_eq_hessianMatrix`, `ae_newtonDecrement_randSRkIter_self_le_sq`,
    `ae_randSRkIter_self_newtonDecrement_le_sq`,
    `ae_randSRkIter_self_newtonDecrement_le_sq_of_init`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix InnerProductSpace Filter Topology TauCeti.Probability
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator ENNReal

namespace Papers.arxiv_2303_16188

/-! ### Exact Newton Recovery at Full Rank `k = d` (Corollary 4.6) -/

private lemma ae_forall_stdGaussianSeqMeasure {d k : ℕ} {p : Matrix (Fin d) (Fin k) ℝ → Prop}
    (hp : ∀ᵐ u ∂stdGaussianMatrix d k, p u) :
    ∀ᵐ U ∂stdGaussianSeqMeasure d k, ∀ t : ℕ, p (U t) := by
  rw [stdGaussianSeqMeasure_def, ae_all_iff]
  exact fun t ↦ (measurePreserving_eval_infinitePi
    (μ := fun _ : ℕ ↦ stdGaussianMatrix d k) t).quasiMeasurePreserving.ae hp

private lemma quadratic_step_of_est_eq {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {μ M : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {G : Matrix (Fin d) (Fin d) ℝ}
    (hf : Differentiable ℝ f) (h2f : Differentiable ℝ (fderiv ℝ f))
    (hμ : IsMuStronglyConvex f μ) (hSC : IsStronglySelfConcordant f M)
    (hG_eq : G = hessianMatrix f x) (hM2 : M * newtonDecrement f x ≤ 2) :
    newtonDecrement f (qnNextPoint f x G) ≤ M * (newtonDecrement f x) ^ 2 := by
  have hHx_pd := posDef_hessianMatrix hf hμ (h2f x)
  have hG_pd : G.PosDef := hG_eq ▸ hHx_pd
  have hhi : G ≤ (1 + (0 : ℝ)) • hessianMatrix f x := by simp [hG_eq]
  have hstep := quasiNewton_step_newtonDecrement_le_of_one_add hf h2f hSC hG_pd le_rfl
    hG_eq.symm.le hhi hM2
  rw [qnNextPoint_def]
  have hfac : 1 + M * newtonDecrement f x / 2 ≤ 2 := by linarith
  have hhalf_nn : 0 ≤ M * newtonDecrement f x ^ 2 / 2 :=
    div_nonneg (mul_nonneg hSC.nonneg (sq_nonneg _)) zero_le_two
  calc newtonDecrement f (x - toEuclideanCLM (𝕜 := ℝ) G⁻¹ (gradient f x))
      ≤ (1 + M * newtonDecrement f x / 2) * ((0 + M * newtonDecrement f x / 2) / (1 + 0)) *
          newtonDecrement f x := hstep
    _ = (1 + M * newtonDecrement f x / 2) * (M * newtonDecrement f x ^ 2 / 2) := by ring
    _ ≤ 2 * (M * newtonDecrement f x ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right hfac hhalf_nn
    _ = M * (newtonDecrement f x) ^ 2 := by ring

private lemma abs_dotProduct_mulVec_le_of_symm_smul {d : ℕ}
    {B D : Matrix (Fin d) (Fin d) ℝ} {c : ℝ} (hc : 0 ≤ c) (hB : B.PosSemidef)
    (hD : D.IsSymm) (hlo : -c • B ≤ D) (hhi : D ≤ c • B) (u v : Fin d → ℝ) :
    |u ⬝ᵥ (D *ᵥ v)| ≤ c * √(u ⬝ᵥ (B *ᵥ u)) * √(v ⬝ᵥ (B *ᵥ v)) := by
  let p : ℝ := c * (u ⬝ᵥ (B *ᵥ u))
  let q : ℝ := |u ⬝ᵥ (D *ᵥ v)|
  let r : ℝ := c * (v ⬝ᵥ (B *ᵥ v))
  have hu_nn : 0 ≤ u ⬝ᵥ (B *ᵥ u) := by simpa using hB.dotProduct_mulVec_nonneg u
  have hv_nn : 0 ≤ v ⬝ᵥ (B *ᵥ v) := by simpa using hB.dotProduct_mulVec_nonneg v
  have hp_nn : 0 ≤ p := mul_nonneg hc hu_nn
  have hr_nn : 0 ≤ r := mul_nonneg hc hv_nn
  have hquad : ∀ t : ℝ, 0 ≤ p * t ^ 2 - 2 * q * t + r := fun t ↦ by
    have hb := abs_two_dotProduct_mulVec_le_symm_smul hB.isHermitian.isSymm hD hlo hhi (t • u) v
    simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, abs_mul] at hb
    rcases le_or_gt 0 t with ht | ht
    · rw [abs_of_nonneg ht] at hb; dsimp only [p, q, r]; linarith
    · have hpt : 0 ≤ p * t ^ 2 := mul_nonneg hp_nn (sq_nonneg t)
      have hqt : 0 ≤ -2 * q * t := by nlinarith [abs_nonneg (u ⬝ᵥ (D *ᵥ v))]
      linarith
  have hq2 : q ^ 2 ≤ p * r := by
    rcases hp_nn.eq_or_lt with hp0 | hp_pos
    · rcases (abs_nonneg (u ⬝ᵥ (D *ᵥ v))).eq_or_lt with hq0 | hq_pos
      · rw [show q = 0 from hq0.symm, sq, mul_zero]; exact mul_nonneg hp_nn hr_nn
      · have hbad := hquad ((r + 1) / (2 * q))
        rw [← hp0, zero_mul, zero_sub] at hbad
        have hq_pos' : 0 < q := hq_pos
        have h2q : 2 * q * ((r + 1) / (2 * q)) = r + 1 := mul_div_cancel₀ _ (by positivity)
        linarith
    · have hopt := hquad (q / p)
      have hid : (p * (q / p) ^ 2 - 2 * q * (q / p) + r) * p = p * r - q ^ 2 := by
        field_simp [hp_pos.ne']; ring
      have hmul : 0 ≤ (p * (q / p) ^ 2 - 2 * q * (q / p) + r) * p :=
        mul_nonneg hopt hp_pos.le
      rw [hid] at hmul; linarith
  have hrhs_sq : (c * √(u ⬝ᵥ (B *ᵥ u)) * √(v ⬝ᵥ (B *ᵥ v))) ^ 2 = p * r := by
    dsimp only [p, r]; rw [mul_pow, mul_pow, Real.sq_sqrt hu_nn, Real.sq_sqrt hv_nn]; ring
  exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (hq2.trans_eq hrhs_sq.symm)

private lemma abs_dotProduct_mulVec_le_of_posSemidef {d : ℕ}
    {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.PosSemidef) (u v : Fin d → ℝ) :
    |u ⬝ᵥ (P *ᵥ v)| ≤ √(u ⬝ᵥ (P *ᵥ u)) * √(v ⬝ᵥ (P *ᵥ v)) := by
  have hlo : -(1 : ℝ) • P ≤ P := by
    rw [Matrix.le_iff]
    have heq : P - -(1 : ℝ) • P = (2 : ℝ) • P := by
      rw [neg_smul, one_smul, sub_neg_eq_add, two_smul]
    rw [heq]; exact hP.smul zero_le_two
  simpa only [one_mul] using abs_dotProduct_mulVec_le_of_symm_smul zero_le_one hP
    hP.isHermitian.isSymm hlo (by simpa only [one_smul] using le_rfl) u v

private lemma newton_global_integral_scalar_le {τ : ℝ} (hτ : 2 < τ) :
    let q := √(1 + τ)
    let t₀ := min 1 ((q + 1) ^ 2 / (2 * τ * q))
    0 ≤ t₀ ∧ t₀ ≤ 1 ∧ τ * q * t₀ ^ 2 / 2 + (1 - t₀) * (q + 1) ^ 2 / 2 ≤ τ := by
  intro q t₀
  have hq_sq : q ^ 2 = 1 + τ := Real.sq_sqrt (by linarith)
  have hq_nn : 0 ≤ q := Real.sqrt_nonneg _
  have hq_gt : 3 / 2 < q := by nlinarith
  have hq_pos : 0 < q := by linarith
  have hτ_eq : τ = q ^ 2 - 1 := by linarith
  have hden_pos : 0 < 2 * τ * q := by positivity
  refine ⟨le_min zero_le_one (div_nonneg (sq_nonneg _) hden_pos.le), min_le_left _ _, ?_⟩
  rcases le_or_gt (2 * τ * q) ((q + 1) ^ 2) with hge | hlt
  · dsimp only [t₀]
    rw [min_eq_left ((one_le_div hden_pos).mpr hge), one_pow, mul_one, sub_self, zero_mul,
      zero_div, add_zero]
    have hq_le2 : q ≤ 2 := by
      by_contra hgt2
      have hgt : 2 < q := not_le.mp hgt2
      have hfac : (q + 1) ^ 2 - 2 * τ * q = -(q + 1) * (2 * q ^ 2 - 3 * q - 1) := by
        rw [hτ_eq]; ring
      nlinarith [show 0 < 2 * q ^ 2 - 3 * q - 1 by nlinarith]
    linarith [mul_le_mul_of_nonneg_left hq_le2 (by linarith : 0 ≤ τ)]
  · dsimp only [t₀]
    rw [min_eq_right ((div_lt_one hden_pos).mpr hlt).le]
    have hden2_pos : 0 < 8 * q * (q - 1) := by nlinarith
    have hid : 8 * q * (q - 1) * (τ - (τ * q * ((q + 1) ^ 2 / (2 * τ * q)) ^ 2 / 2 +
        (1 - (q + 1) ^ 2 / (2 * τ * q)) * (q + 1) ^ 2 / 2)) =
        (q + 1) * ((4 * q + 1) * (q - 2) ^ 2 + (2 * q - 3)) := by
      rw [hτ_eq]; field_simp [hq_pos.ne', (by nlinarith : q ^ 2 - 1 ≠ 0)]; ring
    have hrhs_pos : 0 < (q + 1) * ((4 * q + 1) * (q - 2) ^ 2 + (2 * q - 3)) := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ 4 * q + 1) (sq_nonneg (q - 2))]
    rw [← hid] at hrhs_pos
    linarith [pos_of_mul_pos_right hrhs_pos hden2_pos.le]

/-- **Global exact-Newton quadratic contraction (`symmetric-rank-k-preprint.tex`, Corollary 4.6).**
For twice-differentiable `μ`-strongly convex and `M`-strongly self-concordant `f`,
`newtonDecrement f (qnNextPoint f x (hessianMatrix f x)) ≤ M * newtonDecrement f x ^ 2` holds
globally for all `x` without requiring `M * λ(x) ≤ 2`. -/
theorem newtonDecrement_qnNextPoint_hessian_le_sq {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {μ M : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : Differentiable ℝ f) (h2f : Differentiable ℝ (fderiv ℝ f))
    (hμ : IsMuStronglyConvex f μ) (hSC : IsStronglySelfConcordant f M) :
    newtonDecrement f (qnNextPoint f x (hessianMatrix f x)) ≤
      M * newtonDecrement f x ^ 2 := by
  by_cases hM2 : M * newtonDecrement f x ≤ 2
  · exact quadratic_step_of_est_eq hf h2f hμ hSC rfl hM2
  have hτ_gt : 2 < M * newtonDecrement f x := lt_of_not_ge hM2
  let r := newtonDecrement f x
  let τ := M * r
  let q := √(1 + τ)
  let x_plus := qnNextPoint f x (hessianMatrix f x)
  let α := newtonDecrement f x_plus
  rcases (newtonDecrement_nonneg f x_plus).eq_or_lt with hα0 | hα_pos
  · change α ≤ M * r ^ 2
    rw [show α = 0 from hα0.symm]
    exact mul_nonneg hSC.nonneg (sq_nonneg r)
  have hr_pos : 0 < r := pos_of_mul_pos_right (by linarith) hSC.nonneg
  have hq_nn : 0 ≤ q := Real.sqrt_nonneg _
  have hq_sq : q ^ 2 = 1 + τ := Real.sq_sqrt (by linarith)
  let H := hessianMatrix f x
  let H_plus := hessianMatrix f x_plus
  let s := x_plus - x
  have hH_pd : H.PosDef := posDef_hessianMatrix hf hμ (h2f x)
  have hHp_pd : H_plus.PosDef := posDef_hessianMatrix hf hμ (h2f x_plus)
  let g := (gradient f x).ofLp
  let g_plus := (gradient f x_plus).ofLp
  let u := H_plus⁻¹ *ᵥ g_plus
  have hs_eq : s.ofLp = -(H⁻¹ *ᵥ g) := by
    have hs_lp : s = -toEuclideanCLM (𝕜 := ℝ) H⁻¹ (gradient f x) := by
      dsimp [s, x_plus]; rw [qnNextPoint_def]; abel
    simp [hs_lp, g]
  have hHs : H *ᵥ s.ofLp = -g := by
    rw [hs_eq, mulVec_neg, mulVec_mulVec,
      Matrix.mul_nonsing_inv H (isUnit_iff_ne_zero.mpr hH_pd.det_pos.ne'), one_mulVec]
  have hsHs : s.ofLp ⬝ᵥ (H *ᵥ s.ofLp) = r ^ 2 := by
    have hr_sq : r ^ 2 = g ⬝ᵥ (H⁻¹ *ᵥ g) := by
      dsimp only [r]; rw [newtonDecrement_def]
      exact sq_weightedNorm_of_posSemidef hH_pd.inv.posSemidef (gradient f x)
    rw [hr_sq, hHs, hs_eq, neg_dotProduct, dotProduct_neg, neg_neg, dotProduct_comm]
  have hr_loc : localNorm f x s = r :=
    (sq_eq_sq₀ (localNorm_nonneg f x s) hr_pos.le).mp
      (by rw [localNorm_def, sq_weightedNorm_of_posSemidef hH_pd.posSemidef, hsHs])
  have hnt (c : ℝ) : localNorm f x (c • s) = |c| * r := by
    rw [localNorm_def, weightedNorm_smul, ← localNorm_def, hr_loc]
  have hHpu : H_plus *ᵥ u = g_plus := by
    dsimp [u]; rw [mulVec_mulVec,
      Matrix.mul_nonsing_inv H_plus (isUnit_iff_ne_zero.mpr hHp_pd.det_pos.ne'), one_mulVec]
  have hα_dot : α ^ 2 = g_plus ⬝ᵥ (H_plus⁻¹ *ᵥ g_plus) := by
    dsimp only [α]; rw [newtonDecrement_def]
    exact sq_weightedNorm_of_posSemidef hHp_pd.inv.posSemidef (gradient f x_plus)
  have hα_ug : α ^ 2 = u ⬝ᵥ g_plus := by rw [hα_dot, dotProduct_comm]
  have huHp : u ⬝ᵥ (H_plus *ᵥ u) = α ^ 2 := by rw [hHpu, ← hα_ug]
  let H_int := Matrix.of fun i j ↦ ∫ t in (0 : ℝ)..1, hessianMatrix f (x + t • s) i j
  have hgp_eq : g_plus = (H_int - H) *ᵥ s.ofLp := by
    have hftc := gradient_sub_eq_intervalIntegral_mulVec hf h2f hSC x x_plus
    change g_plus - g = H_int *ᵥ s.ofLp at hftc
    rw [sub_mulVec, ← hftc, hHs]; abel
  let φ : ℝ → ℝ := fun t ↦ u ⬝ᵥ ((hessianMatrix f (x + t • s) - H) *ᵥ s.ofLp)
  have hcont_entry := continuous_hessianMatrix_line hf h2f hSC x s
  have hcont_φ : Continuous φ := by
    simp only [φ, dotProduct, mulVec]; fun_prop
  have hα_int : α ^ 2 = ∫ t in (0 : ℝ)..1, φ t := by
    rw [hα_ug, hgp_eq, sub_mulVec, dotProduct_sub,
      dotProduct_intervalIntegral_mulVec hf h2f hSC x s u s.ofLp]
    have hsub := intervalIntegral.integral_sub (μ := MeasureTheory.volume)
      ((by simp only [dotProduct, mulVec]; fun_prop :
        Continuous fun t ↦ u ⬝ᵥ (hessianMatrix f (x + t • s) *ᵥ s.ofLp)).intervalIntegrable 0 1)
      ((continuous_const :
        Continuous fun _ : ℝ ↦ u ⬝ᵥ (H *ᵥ s.ofLp)).intervalIntegrable 0 1)
    rw [show u ⬝ᵥ (H *ᵥ s.ofLp) = ∫ _t in (0 : ℝ)..1, u ⬝ᵥ (H *ᵥ s.ofLp) by simp, ← hsub]
    exact intervalIntegral.integral_congr fun t _ ↦ by simp only [φ, sub_mulVec, dotProduct_sub]
  have hsHp : s.ofLp ⬝ᵥ (H_plus *ᵥ s.ofLp) ≤ (q * r) ^ 2 := by
    have hqd := hessian_dotProduct_sub_le hSC x x_plus x x s.ofLp; rw [hr_loc, hsHs] at hqd
    exact (by dsimp [τ]; linarith : s.ofLp ⬝ᵥ (H_plus *ᵥ s.ofLp) ≤ (1 + τ) * r ^ 2).trans_eq
      (by rw [mul_pow, hq_sq])
  have hbd1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, |φ t| ≤ (τ * q * t) * r * α := fun t ⟨ht0, _⟩ ↦ by
    let D := hessianMatrix f (x + t • s) - H
    let c := τ * t
    have hc_nn : 0 ≤ c := mul_nonneg (by linarith) ht0
    have hMt : M * (t * r) = c := by dsimp [c, τ]; ring
    have hhi : D ≤ c • H_plus := by
      have hsub := hSC.hessian_sub_le x (x + t • s) x_plus x
      rwa [add_sub_cancel_left, hnt, abs_of_nonneg ht0, hMt] at hsub
    have hlo : -c • H_plus ≤ D := by
      have hsub := hSC.hessian_sub_le (x + t • s) x x_plus x
      rw [show x - (x + t • s) = (-t) • s by ext i; simp, hnt, abs_neg,
        abs_of_nonneg ht0, hMt] at hsub
      rw [Matrix.le_iff] at hsub ⊢
      rwa [show D - -c • H_plus = c • H_plus - (H - hessianMatrix f (x + t • s)) by
        dsimp [D]; rw [neg_smul]; abel]
    have hcs := abs_dotProduct_mulVec_le_of_symm_smul hc_nn hHp_pd.posSemidef
      ((isSymm_hessianMatrix hf (h2f _)).sub (isSymm_hessianMatrix hf (h2f x))) hlo hhi u s.ofLp
    have hsu : √(u ⬝ᵥ (H_plus *ᵥ u)) = α := by rw [huHp, Real.sqrt_sq hα_pos.le]
    have hss : √(s.ofLp ⬝ᵥ (H_plus *ᵥ s.ofLp)) ≤ q * r :=
      (Real.sqrt_le_sqrt hsHp).trans_eq (Real.sqrt_sq (mul_nonneg hq_nn hr_pos.le))
    calc |φ t| ≤ c * √(u ⬝ᵥ (H_plus *ᵥ u)) * √(s.ofLp ⬝ᵥ (H_plus *ᵥ s.ofLp)) := hcs
      _ ≤ c * α * (q * r) := by
          rw [hsu]; exact mul_le_mul_of_nonneg_left hss (mul_nonneg hc_nn hα_pos.le)
      _ = (τ * q * t) * r * α := by dsimp [c]; ring
  have hbd2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, |φ t| ≤ ((q + 1) ^ 2 / 2) * r * α := fun t ⟨ht0, ht1⟩ ↦ by
    let H_t := hessianMatrix f (x + t • s)
    have hHt_pd : H_t.PosDef := posDef_hessianMatrix hf hμ (h2f (x + t • s))
    have htri : |φ t| ≤ |u ⬝ᵥ (H_t *ᵥ s.ofLp)| + |u ⬝ᵥ (H *ᵥ s.ofLp)| := by
      rw [show φ t = u ⬝ᵥ (H_t *ᵥ s.ofLp) - u ⬝ᵥ (H *ᵥ s.ofLp) by
        simp only [φ, H_t, sub_mulVec, dotProduct_sub]]; exact abs_sub _ _
    have hu_Ht : u ⬝ᵥ (H_t *ᵥ u) ≤ (1 + τ * (1 - t)) * α ^ 2 := by
      have hqd := hessian_dotProduct_sub_le hSC x_plus (x + t • s) x_plus x u
      rw [show x + t • s - x_plus = (-(1 - t)) • s by dsimp [s]; ext i; simp; ring,
        hnt, abs_neg, abs_of_nonneg (by linarith), huHp] at hqd
      have hM : M * ((1 - t) * r) = τ * (1 - t) := by dsimp [τ]; ring
      dsimp only [H_t] at hqd ⊢; linarith
    have hs_Ht : s.ofLp ⬝ᵥ (H_t *ᵥ s.ofLp) ≤ (1 + τ * t) * r ^ 2 := by
      have hqd := hessian_dotProduct_sub_le hSC x (x + t • s) x x s.ofLp
      rw [add_sub_cancel_left, hnt, abs_of_nonneg ht0, hsHs] at hqd
      have hM : M * (t * r) = τ * t := by dsimp [τ]; ring
      dsimp only [H_t] at hqd ⊢; linarith
    have ht1_le : |u ⬝ᵥ (H_t *ᵥ s.ofLp)| ≤ (1 + τ / 2) * r * α := by
      let a := 1 + τ * (1 - t)
      let b := 1 + τ * t
      have ha_nn : 0 ≤ a := by dsimp [a]; nlinarith
      have hb_nn : 0 ≤ b := by dsimp [b]; nlinarith
      have hsu : √(u ⬝ᵥ (H_t *ᵥ u)) ≤ √a * α :=
        (Real.sqrt_le_sqrt hu_Ht).trans_eq (by rw [Real.sqrt_mul ha_nn, Real.sqrt_sq hα_pos.le])
      have hss : √(s.ofLp ⬝ᵥ (H_t *ᵥ s.ofLp)) ≤ √b * r :=
        (Real.sqrt_le_sqrt hs_Ht).trans_eq (by rw [Real.sqrt_mul hb_nn, Real.sqrt_sq hr_pos.le])
      have hamgm : √a * √b ≤ 1 + τ / 2 := by
        have hsq : 0 ≤ (√a - √b) ^ 2 := sq_nonneg _
        have hab : a + b = 2 + τ := by dsimp [a, b]; ring
        nlinarith [Real.sq_sqrt ha_nn, Real.sq_sqrt hb_nn]
      calc |u ⬝ᵥ (H_t *ᵥ s.ofLp)|
          ≤ √(u ⬝ᵥ (H_t *ᵥ u)) * √(s.ofLp ⬝ᵥ (H_t *ᵥ s.ofLp)) :=
            abs_dotProduct_mulVec_le_of_posSemidef hHt_pd.posSemidef u s.ofLp
        _ ≤ (√a * α) * (√b * r) :=
            mul_le_mul hsu hss (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hα_pos.le)
        _ ≤ (1 + τ / 2) * r * α := by
            rw [show (√a * α) * (√b * r) = (√a * √b) * (r * α) by ring]
            simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hamgm
              (mul_nonneg hr_pos.le hα_pos.le)
    have ht2_le : |u ⬝ᵥ (H *ᵥ s.ofLp)| ≤ q * r * α := by
      have hu_H : u ⬝ᵥ (H *ᵥ u) ≤ (q * α) ^ 2 := by
        have hqd := hessian_dotProduct_sub_le hSC x_plus x x_plus x u
        rw [localNorm_sub_comm f x x x_plus, hr_loc, huHp] at hqd
        exact (by dsimp [τ]; linarith : u ⬝ᵥ (H *ᵥ u) ≤ (1 + τ) * α ^ 2).trans_eq
          (by rw [mul_pow, hq_sq])
      have hsu : √(u ⬝ᵥ (H *ᵥ u)) ≤ q * α :=
        (Real.sqrt_le_sqrt hu_H).trans_eq (Real.sqrt_sq (mul_nonneg hq_nn hα_pos.le))
      calc |u ⬝ᵥ (H *ᵥ s.ofLp)|
          ≤ √(u ⬝ᵥ (H *ᵥ u)) * √(s.ofLp ⬝ᵥ (H *ᵥ s.ofLp)) :=
            abs_dotProduct_mulVec_le_of_posSemidef hH_pd.posSemidef u s.ofLp
        _ ≤ q * r * α := by
            rw [hsHs, Real.sqrt_sq hr_pos.le]
            exact (mul_le_mul_of_nonneg_right hsu hr_pos.le).trans_eq (by ring)
    rw [show ((q + 1) ^ 2 / 2) * r * α = (1 + τ / 2 + q) * r * α by
      rw [show τ = q ^ 2 - 1 by linarith]; ring]
    linarith
  obtain ⟨ht₀_nn, ht₀_le, hscalar⟩ := newton_global_integral_scalar_le hτ_gt
  let t₀ := min 1 ((q + 1) ^ 2 / (2 * τ * q))
  have hsplit : ∫ t in (0 : ℝ)..1, φ t = (∫ t in (0 : ℝ)..t₀, φ t) + ∫ t in t₀..1, φ t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont_φ.intervalIntegrable 0 t₀) (hcont_φ.intervalIntegrable t₀ 1)).symm
  have hpart1 : ∫ t in (0 : ℝ)..t₀, φ t ≤ (τ * q * t₀ ^ 2 / 2) * r * α := by
    have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) ht₀_nn
      (hcont_φ.intervalIntegrable 0 t₀)
      ((by fun_prop : Continuous fun t : ℝ ↦ (τ * q * t) * r * α).intervalIntegrable 0 t₀)
      fun t ht ↦ (le_abs_self _).trans (hbd1 t ⟨ht.1, ht.2.trans ht₀_le⟩)
    let F : ℝ → ℝ := fun t ↦ (τ * q * (t ^ 2 / 2)) * r * α
    have hF : ∀ t ∈ Set.uIcc (0 : ℝ) t₀, HasDerivAt F ((τ * q * t) * r * α) t := fun t _ ↦ by
      have hp : HasDerivAt (fun τ' : ℝ ↦ τ' ^ 2 / 2) t t := by
        convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
      exact ((hp.const_mul (τ * q)).mul_const r).mul_const α
    exact hmono.trans_eq ((intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((by fun_prop : Continuous fun t : ℝ ↦ (τ * q * t) * r * α).intervalIntegrable 0 t₀)).trans
      (by dsimp [F]; ring))
  have hpart2 : ∫ t in t₀..1, φ t ≤ ((1 - t₀) * ((q + 1) ^ 2 / 2)) * r * α :=
    (intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) ht₀_le
      (hcont_φ.intervalIntegrable t₀ 1)
      ((continuous_const :
        Continuous fun _ : ℝ ↦ ((q + 1) ^ 2 / 2) * r * α).intervalIntegrable t₀ 1)
      fun t ht ↦ (le_abs_self _).trans
        (hbd2 t ⟨ht₀_nn.trans ht.1, ht.2⟩)).trans_eq
      (by rw [intervalIntegral.integral_const, smul_eq_mul]; ring)
  have hα_le : α ^ 2 ≤ (M * r ^ 2) * α := by
    calc α ^ 2 = (∫ t in (0 : ℝ)..t₀, φ t) + ∫ t in t₀..1, φ t := hα_int.trans hsplit
      _ ≤ (τ * q * t₀ ^ 2 / 2 + (1 - t₀) * (q + 1) ^ 2 / 2) * r * α := by linarith
      _ ≤ τ * (r * α) := by
          rw [mul_assoc _ r α]
          exact mul_le_mul_of_nonneg_right hscalar (mul_nonneg hr_pos.le hα_pos.le)
      _ = (M * r ^ 2) * α := by dsimp [τ]; ring
  exact le_of_mul_le_mul_right (by simpa only [sq] using hα_le) hα_pos

/-- **Exact Hessian recovery at `k = d` for greedy `SR-k` (Corollary 4.6,
`symmetric-rank-k-preprint.tex`, lines 890–916).** -/
theorem greedySRkEst_self_eq_hessianMatrix {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (M : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ)
    {t : ℕ} (ht : 1 ≤ t) :
    greedySRkEst f M d x₀ G₀ t = hessianMatrix f (greedySRkIter f M d x₀ G₀ t) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  rw [greedySRkEst_succ, greedySRkIter_succ]
  exact srkUpdate_eq_of_isUnit _ _ (isUnit_greedyCoordMatrix_self _)

/-- **Local quadratic convergence at `k = d` for greedy `SR-k` (Corollary 4.6,
`symmetric-rank-k-preprint.tex`, lines 890–916).** -/
theorem newtonDecrement_greedySRkIter_self_le_sq {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {μ M : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)} {G₀ : Matrix (Fin d) (Fin d) ℝ}
    (hf : Differentiable ℝ f) (h2f : Differentiable ℝ (fderiv ℝ f))
    (hμ : IsMuStronglyConvex f μ) (hSC : IsStronglySelfConcordant f M)
    {t : ℕ} (ht : 1 ≤ t) (hM2 : M * newtonDecrement f (greedySRkIter f M d x₀ G₀ t) ≤ 2) :
    newtonDecrement f (greedySRkIter f M d x₀ G₀ (t + 1)) ≤
      M * (newtonDecrement f (greedySRkIter f M d x₀ G₀ t)) ^ 2 := by
  rw [greedySRkIter_succ]
  exact quadratic_step_of_est_eq hf h2f hμ hSC
    (greedySRkEst_self_eq_hessianMatrix f M x₀ G₀ ht) hM2

/-- **Global quadratic convergence at `k = d` for greedy `SR-k` (Corollary 4.6,
`symmetric-rank-k-preprint.tex`, lines 890–916).** -/
theorem greedySRkIter_self_newtonDecrement_le_sq {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {μ M : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {G₀ : Matrix (Fin d) (Fin d) ℝ}
    (hf : Differentiable ℝ f) (h2f : Differentiable ℝ (fderiv ℝ f))
    (hμ : IsMuStronglyConvex f μ) (hSC : IsStronglySelfConcordant f M) {t : ℕ} (ht : 1 ≤ t) :
    newtonDecrement f (greedySRkIter f M d x₀ G₀ (t + 1)) ≤
      M * (newtonDecrement f (greedySRkIter f M d x₀ G₀ t)) ^ 2 := by
  rw [greedySRkIter_succ, greedySRkEst_self_eq_hessianMatrix f M x₀ G₀ ht]
  exact newtonDecrement_qnNextPoint_hessian_le_sq hf h2f hμ hSC

/-- **Quadratic convergence at `k = d` for greedy `SR-k` (`symmetric-rank-k-preprint.tex`,
Corollary 4.6, lines 890–916).** Verbatim hypotheses including
`M * newtonDecrement f x₀ ≤ 2`, which is redundant once exact Hessian recovery holds globally. -/
theorem greedySRkIter_self_newtonDecrement_le_sq_of_init {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L μ M : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {G₀ : Matrix (Fin d) (Fin d) ℝ}
    (h2f : Differentiable ℝ (fderiv ℝ f)) (hL : IsLSmooth f L)
    (hμ : IsMuStronglyConvex f μ) (hSC : IsStronglySelfConcordant f M)
    (_hinit : M * newtonDecrement f x₀ ≤ 2) {t : ℕ} (ht : 1 ≤ t) :
    newtonDecrement f (greedySRkIter f M d x₀ G₀ (t + 1)) ≤
      M * (newtonDecrement f (greedySRkIter f M d x₀ G₀ t)) ^ 2 :=
  greedySRkIter_self_newtonDecrement_le_sq hL.differentiable h2f hμ hSC ht

/-- **Almost-sure exact Hessian recovery at `k = d` for randomized `SR-k` (Corollary 4.6,
`symmetric-rank-k-preprint.tex`, lines 890–916).** -/
theorem ae_randSRkEst_self_eq_hessianMatrix {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (M : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ) :
    ∀ᵐ U ∂stdGaussianSeqMeasure d d, ∀ t : ℕ, 1 ≤ t →
      randSRkEst f M x₀ G₀ U t = hessianMatrix f (randSRkIter f M x₀ G₀ U t) := by
  filter_upwards [ae_forall_stdGaussianSeqMeasure (ae_isUnit_stdGaussianMatrix d)] with U hU t ht
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  rw [randSRkEst_succ, randSRkIter_succ]
  exact srkUpdate_eq_of_isUnit _ _ (hU s)

/-- **Almost-sure local quadratic convergence at `k = d` for randomized `SR-k` (Corollary 4.6,
`symmetric-rank-k-preprint.tex`, lines 890–916).** -/
theorem ae_newtonDecrement_randSRkIter_self_le_sq {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {μ M : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {G₀ : Matrix (Fin d) (Fin d) ℝ}
    (hf : Differentiable ℝ f) (h2f : Differentiable ℝ (fderiv ℝ f))
    (hμ : IsMuStronglyConvex f μ) (hSC : IsStronglySelfConcordant f M) :
    ∀ᵐ U ∂stdGaussianSeqMeasure d d, ∀ t : ℕ, 1 ≤ t →
      M * newtonDecrement f (randSRkIter f M x₀ G₀ U t) ≤ 2 →
      newtonDecrement f (randSRkIter f M x₀ G₀ U (t + 1)) ≤
        M * (newtonDecrement f (randSRkIter f M x₀ G₀ U t)) ^ 2 := by
  filter_upwards [ae_randSRkEst_self_eq_hessianMatrix f M x₀ G₀] with U hG t ht hM2
  rw [randSRkIter_succ]
  exact quadratic_step_of_est_eq hf h2f hμ hSC (hG t ht) hM2

/-- **Almost-sure global quadratic convergence at `k = d` for randomized `SR-k` (Corollary 4.6,
`symmetric-rank-k-preprint.tex`, lines 890–916).** -/
theorem ae_randSRkIter_self_newtonDecrement_le_sq {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {μ M : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {G₀ : Matrix (Fin d) (Fin d) ℝ}
    (hf : Differentiable ℝ f) (h2f : Differentiable ℝ (fderiv ℝ f))
    (hμ : IsMuStronglyConvex f μ) (hSC : IsStronglySelfConcordant f M) :
    ∀ᵐ U ∂stdGaussianSeqMeasure d d, ∀ t : ℕ, 1 ≤ t →
      newtonDecrement f (randSRkIter f M x₀ G₀ U (t + 1)) ≤
        M * (newtonDecrement f (randSRkIter f M x₀ G₀ U t)) ^ 2 := by
  filter_upwards [ae_randSRkEst_self_eq_hessianMatrix f M x₀ G₀] with U hG t ht
  rw [randSRkIter_succ, hG t ht]
  exact newtonDecrement_qnNextPoint_hessian_le_sq hf h2f hμ hSC

/-- **Almost-sure quadratic convergence at `k = d` for randomized `SR-k`
(`symmetric-rank-k-preprint.tex`, Corollary 4.6, lines 890–916).**
Verbatim hypotheses including `M * newtonDecrement f x₀ ≤ 2`, which is redundant once exact
Hessian recovery holds globally. -/
theorem ae_randSRkIter_self_newtonDecrement_le_sq_of_init {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L μ M : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {G₀ : Matrix (Fin d) (Fin d) ℝ}
    (h2f : Differentiable ℝ (fderiv ℝ f)) (hL : IsLSmooth f L)
    (hμ : IsMuStronglyConvex f μ) (hSC : IsStronglySelfConcordant f M)
    (_hinit : M * newtonDecrement f x₀ ≤ 2) :
    ∀ᵐ U ∂stdGaussianSeqMeasure d d, ∀ t : ℕ, 1 ≤ t →
      newtonDecrement f (randSRkIter f M x₀ G₀ U (t + 1)) ≤
        M * (newtonDecrement f (randSRkIter f M x₀ G₀ U t)) ^ 2 :=
  ae_randSRkIter_self_newtonDecrement_le_sq hL.differentiable h2f hμ hSC

end Papers.arxiv_2303_16188
