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

public import «Papers».arxiv_2306_03261.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Strongly Convex Functionals and Unique Attainment in Hilbert Spaces

Fundamental first-order lower bounds, variational optimality characterizations, quadratic surrogate
calculus, and unique global minimizer attainment for differentiable strongly convex functionals on
closed convex sets in real Hilbert spaces.

## Main declarations

- `Papers.arxiv_2306_03261.quadratic_lower_bound_of_isStronglyConvexGrad`: first-order quadratic
  lower bound `(c₀ / 2) ‖u - v‖² ≤ θ(u) - θ(v) - ⟪∇θ(v), u - v⟫`.
- `Papers.arxiv_2306_03261.isMinOn_iff_gradient_nonneg_of_isStronglyConvexGrad`: variational
  inequality characterization of global minimizers on convex sets.
- `Papers.arxiv_2306_03261.existsUnique_isMinOn_of_isStronglyConvexGrad`: unique attainment of
  global minimizers on nonempty closed convex sets in Hilbert spaces.
- `Papers.arxiv_2306_03261.existsUnique_isModelGlobalMinimizer`: unique global minimizer of the
  model problem `min θ(u)` subject to `S u ∈ K`.
- `Papers.arxiv_2306_03261.gradient_surrogateObjective` and
  `Papers.arxiv_2306_03261.isStronglyConvexGrad_surrogateObjective`: gradient formula and strong
  convexity of the quadratic surrogate objective.

## Source correspondence

- `KKT_Tan.tex` (`arXiv:2306.03261v2`), Section 1 (`eq:sm_g`, `eq:theta_sc`, unique global
  minimizer), Section 2.3, Section 3.1 (`thm:optimality`), and Appendix A.2 (`eq:Breg_Elliptic`).
-/

namespace Papers.arxiv_2306_03261

open Filter Topology InnerProductSpace Set

public section

section HilbertStrongConvexity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma fderiv_apply_eq_inner_gradient {θ : H → ℝ} {x : H} (hθ : DifferentiableAt ℝ θ x)
    (w : H) : fderiv ℝ θ x w = ⟪gradient θ x, w⟫_ℝ := by
  have heq := DFunLike.congr_fun (hθ.hasFDerivAt.unique hθ.hasGradientAt.hasFDerivAt) w
  rwa [toDual_apply_apply] at heq

/-- First-order quadratic lower bound `(c₀ / 2) ‖u - v‖² ≤ θ(u) - θ(v) - ⟪∇θ(v), u - v⟫` for a
differentiable function whose Fréchet gradient is strongly monotone with modulus `c₀`. -/
theorem quadratic_lower_bound_of_isStronglyConvexGrad {c₀ : ℝ} {θ : H → ℝ}
    (hθ : Differentiable ℝ θ) (hsc : IsStronglyConvexGrad c₀ θ) (u v : H) :
    (c₀ / 2) * ‖u - v‖ ^ 2 ≤ θ u - θ v - ⟪gradient θ v, u - v⟫_ℝ := by
  rw [isStronglyConvexGrad_iff] at hsc
  let d : H := u - v
  let φ : ℝ → ℝ := fun t ↦
    θ (v + t • d) - θ v - t * ⟪gradient θ v, d⟫_ℝ - (c₀ / 2) * (t * t) * ‖d‖ ^ 2
  have hφ_deriv : ∀ t : ℝ,
      HasDerivAt φ (⟪gradient θ (v + t • d), d⟫_ℝ - ⟪gradient θ v, d⟫_ℝ - c₀ * t * ‖d‖ ^ 2) t := by
    intro t
    have hline : HasDerivAt (fun s : ℝ ↦ v + s • d) d t := by
      simpa using ((hasDerivAt_id t).smul_const d).const_add v
    have hcomp : HasDerivAt (fun s : ℝ ↦ θ (v + s • d)) ⟪gradient θ (v + t • d), d⟫_ℝ t := by
      have hf := (hθ (v + t • d)).hasFDerivAt.comp_hasDerivAt t hline
      rw [fderiv_apply_eq_inner_gradient (hθ (v + t • d)) d] at hf
      exact hf
    have hlin : HasDerivAt (fun s : ℝ ↦ s * ⟪gradient θ v, d⟫_ℝ) ⟪gradient θ v, d⟫_ℝ t := by
      simpa using (hasDerivAt_id t).mul_const ⟪gradient θ v, d⟫_ℝ
    have hquad : HasDerivAt (fun s : ℝ ↦ (c₀ / 2) * (s * s) * ‖d‖ ^ 2) (c₀ * t * ‖d‖ ^ 2) t := by
      have hsq : HasDerivAt (fun s : ℝ ↦ s * s) (1 * t + t * 1) t :=
        (hasDerivAt_id t).mul (hasDerivAt_id t)
      have h1 := (hsq.const_mul (c₀ / 2)).mul_const (‖d‖ ^ 2)
      convert h1 using 1
      ring
    exact ((hcomp.sub_const (θ v)).sub hlin).sub hquad
  have hφ_mono : MonotoneOn φ (Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · exact fun t _ ↦ (hφ_deriv t).continuousAt.continuousWithinAt
    · intro t _
      exact (hφ_deriv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht_pos : 0 < t := ht.1
      rw [(hφ_deriv t).deriv]
      have hmon := hsc (v + t • d) v
      have hsub : v + t • d - v = t • d := add_sub_cancel_left v (t • d)
      rw [hsub, norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow, inner_smul_left] at hmon
      simp only [RCLike.conj_to_real] at hmon
      have hinner : ⟪d, gradient θ (v + t • d) - gradient θ v⟫_ℝ =
          ⟪gradient θ (v + t • d), d⟫_ℝ - ⟪gradient θ v, d⟫_ℝ := by
        rw [inner_sub_right, real_inner_comm d, real_inner_comm d]
      rw [hinner] at hmon
      have hprod : 0 ≤ t * (⟪gradient θ (v + t • d), d⟫_ℝ - ⟪gradient θ v, d⟫_ℝ -
          c₀ * t * ‖d‖ ^ 2) := by
        have hrew : t * (⟪gradient θ (v + t • d), d⟫_ℝ - ⟪gradient θ v, d⟫_ℝ -
            c₀ * t * ‖d‖ ^ 2) =
            t * (⟪gradient θ (v + t • d), d⟫_ℝ - ⟪gradient θ v, d⟫_ℝ) -
            c₀ * (t ^ 2 * ‖d‖ ^ 2) := by ring
        linarith
      exact nonneg_of_mul_nonneg_right hprod ht_pos
  have h01 : φ 0 ≤ φ 1 :=
    hφ_mono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφ1 : φ 1 = θ u - θ v - ⟪gradient θ v, u - v⟫_ℝ - (c₀ / 2) * ‖u - v‖ ^ 2 := by
    simp [φ, d]
  linarith

/-- Midpoint strong convexity inequality `θ((u + v)/2) ≤ (θ(u) + θ(v))/2 - (c₀ / 8) ‖u - v‖²`. -/
theorem midpoint_le_of_isStronglyConvexGrad {c₀ : ℝ} {θ : H → ℝ}
    (hθ : Differentiable ℝ θ) (hsc : IsStronglyConvexGrad c₀ θ) (u v : H) :
    θ ((2⁻¹ : ℝ) • (u + v)) + (c₀ / 8) * ‖u - v‖ ^ 2 ≤ (θ u + θ v) / 2 := by
  let m : H := (2⁻¹ : ℝ) • (u + v)
  have hu : u - m = (2⁻¹ : ℝ) • (u - v) := by
    have h2 : u = (2⁻¹ : ℝ) • u + (2⁻¹ : ℝ) • u := by rw [← add_smul]; norm_num
    calc
      u - m = ((2⁻¹ : ℝ) • u + (2⁻¹ : ℝ) • u) - ((2⁻¹ : ℝ) • u + (2⁻¹ : ℝ) • v) := by
        rw [← h2]; simp [m, smul_add]
      _ = (2⁻¹ : ℝ) • u - (2⁻¹ : ℝ) • v := by abel
      _ = (2⁻¹ : ℝ) • (u - v) := (smul_sub (2⁻¹ : ℝ) u v).symm
  have hv : v - m = -((2⁻¹ : ℝ) • (u - v)) := by
    have h2 : v = (2⁻¹ : ℝ) • v + (2⁻¹ : ℝ) • v := by rw [← add_smul]; norm_num
    calc
      v - m = ((2⁻¹ : ℝ) • v + (2⁻¹ : ℝ) • v) - ((2⁻¹ : ℝ) • u + (2⁻¹ : ℝ) • v) := by
        rw [← h2]; simp [m, smul_add]
      _ = -((2⁻¹ : ℝ) • u - (2⁻¹ : ℝ) • v) := by abel
      _ = -((2⁻¹ : ℝ) • (u - v)) := by rw [smul_sub]
  have h1 := quadratic_lower_bound_of_isStronglyConvexGrad hθ hsc u m
  have h2 := quadratic_lower_bound_of_isStronglyConvexGrad hθ hsc v m
  rw [hu, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)] at h1
  rw [hv, norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹),
    inner_neg_right] at h2
  dsimp only [m] at h1 h2
  have hpow : (c₀ / 2) * (2⁻¹ * ‖u - v‖) ^ 2 = (c₀ / 8) * ‖u - v‖ ^ 2 := by ring
  rw [hpow] at h1 h2
  linarith

/-- First-order variational characterization of global minimizers on a convex set `M` for a
differentiable strongly convex functional (`c₀ ≥ 0`). -/
theorem isMinOn_iff_gradient_nonneg_of_isStronglyConvexGrad {c₀ : ℝ} {θ : H → ℝ} {M : Set H}
    {uStar : H} (hc₀ : 0 ≤ c₀) (hM : Convex ℝ M) (huStar : uStar ∈ M)
    (hθ : Differentiable ℝ θ) (hsc : IsStronglyConvexGrad c₀ θ) :
    (∀ v ∈ M, θ uStar ≤ θ v) ↔ ∀ v ∈ M, 0 ≤ ⟪gradient θ uStar, v - uStar⟫_ℝ := by
  constructor
  · intro hmin v hv
    by_contra hlt
    push Not at hlt
    let φ : ℝ → ℝ := fun t ↦ θ (uStar + t • (v - uStar))
    have hderiv : HasDerivAt φ ⟪gradient θ uStar, v - uStar⟫_ℝ 0 := by
      have hline : HasDerivAt (fun s : ℝ ↦ uStar + s • (v - uStar)) (v - uStar) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (v - uStar)).const_add uStar
      have hu0 : uStar + (0 : ℝ) • (v - uStar) = uStar := by simp
      have hf : HasFDerivAt θ (fderiv ℝ θ uStar) (uStar + (0 : ℝ) • (v - uStar)) := by
        rw [hu0]
        exact (hθ uStar).hasFDerivAt
      have hcomp := hf.comp_hasDerivAt 0 hline
      rw [fderiv_apply_eq_inner_gradient (hθ uStar) (v - uStar)] at hcomp
      exact hcomp
    have hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2) * (φ (((n : ℝ) + 2)⁻¹) - φ 0)) atTop
        (𝓝 ⟪gradient θ uStar, v - uStar⟫_ℝ) := by
      have hinv : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 2)⁻¹)) atTop (𝓝[≠] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall fun n ↦ inv_ne_zero (by positivity)⟩
        have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        exact tendsto_inv_atTop_zero.comp hnat
      have hslope := hderiv.tendsto_slope_zero.comp hinv
      simpa [Function.comp_def, smul_eq_mul, inv_inv] using hslope
    have hev := (tendsto_order.mp hlim).2 0 hlt
    obtain ⟨n, hn⟩ := hev.exists
    let s : ℝ := ((n : ℝ) + 2)⁻¹
    have hs0 : 0 ≤ s := by positivity
    have hs1 : s ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hmem : uStar + s • (v - uStar) ∈ M := by
      have hconv := hM huStar hv (sub_nonneg.mpr hs1) hs0 (sub_add_cancel 1 s)
      have heq : (1 - s) • uStar + s • v = uStar + s • (v - uStar) := by
        rw [sub_smul, one_smul, smul_sub]
        abel
      rwa [← heq]
    have hge : φ 0 ≤ φ s := by
      simpa [φ] using hmin _ hmem
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hmul : 0 ≤ ((n : ℝ) + 2) * (φ s - φ 0) :=
      mul_nonneg hpos.le (sub_nonneg.mpr hge)
    linarith
  · intro hgrad v hv
    have hq := quadratic_lower_bound_of_isStronglyConvexGrad hθ hsc v uStar
    have hnn : 0 ≤ (c₀ / 2) * ‖v - uStar‖ ^ 2 := by positivity
    linarith [hgrad v hv]

/-- Unique global minimizer attainment on any nonempty closed convex set `M` in a real Hilbert
space for a differentiable functional `θ` whose gradient is strongly monotone with `c₀ > 0`. -/
theorem existsUnique_isMinOn_of_isStronglyConvexGrad {c₀ : ℝ} {θ : H → ℝ}
    {M : Set H} (hc₀ : 0 < c₀) (hM_ne : M.Nonempty) (hM_cl : IsClosed M) (hM_conv : Convex ℝ M)
    (hθ : Differentiable ℝ θ) (hsc : IsStronglyConvexGrad c₀ θ) :
    ∃! uStar : H, uStar ∈ M ∧ ∀ u ∈ M, θ uStar ≤ θ u := by
  have hdd : BddBelow (θ '' M) := by
    let g0 : H := gradient θ 0
    refine ⟨θ 0 - ‖g0‖ ^ 2 / (2 * c₀), ?_⟩
    rintro _ ⟨u, _, rfl⟩
    have hq : (c₀ / 2) * ‖u‖ ^ 2 ≤ θ u - θ 0 - ⟪g0, u⟫_ℝ := by
      simpa [g0, sub_zero] using quadratic_lower_bound_of_isStronglyConvexGrad hθ hsc u 0
    have hcs : -‖g0‖ * ‖u‖ ≤ ⟪g0, u⟫_ℝ := by
      have := abs_real_inner_le_norm g0 u
      linarith [abs_le.mp this]
    have hsq : 0 ≤ (c₀ * ‖u‖ - ‖g0‖) ^ 2 := sq_nonneg _
    have hbound : -(‖g0‖ ^ 2 / (2 * c₀)) ≤ -‖g0‖ * ‖u‖ + (c₀ / 2) * ‖u‖ ^ 2 := by
      have hc0_ne : c₀ ≠ 0 := hc₀.ne'
      have hdiv : 0 ≤ (c₀ * ‖u‖ - ‖g0‖) ^ 2 / (2 * c₀) := div_nonneg hsq (by positivity)
      have hrew : (c₀ * ‖u‖ - ‖g0‖) ^ 2 / (2 * c₀) =
          -‖g0‖ * ‖u‖ + (c₀ / 2) * ‖u‖ ^ 2 + ‖g0‖ ^ 2 / (2 * c₀) := by
        field_simp
        ring
      linarith
    linarith
  let μ : ℝ := sInf (θ '' M)
  have hseq : ∀ n : ℕ, ∃ u ∈ M, θ u < μ + 1 / ((n : ℝ) + 1) := by
    intro n
    have hlt : μ < μ + 1 / ((n : ℝ) + 1) := lt_add_of_pos_right μ (by positivity)
    obtain ⟨y, ⟨u, huM, rfl⟩, hy⟩ := exists_lt_of_csInf_lt (hM_ne.image θ) hlt
    exact ⟨u, huM, hy⟩
  choose u huM hu_lt using hseq
  have hcauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let δ : ℝ := c₀ * ε ^ 2 / 8
    have hδ : 0 < δ := by positivity
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hmid_mem : (2⁻¹ : ℝ) • (u m + u n) ∈ M := by
      have := hM_conv (huM m) (huM n) (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹)
        (by norm_num)
      simpa [smul_add] using this
    have hμ_le : μ ≤ θ ((2⁻¹ : ℝ) • (u m + u n)) := csInf_le hdd ⟨_, hmid_mem, rfl⟩
    have hmid := midpoint_le_of_isStronglyConvexGrad hθ hsc (u m) (u n)
    have hN' : 1 < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN
    have hm_bound : 1 / ((m : ℝ) + 1) < δ := by
      rw [div_lt_iff₀ (by positivity)]
      have hmN : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hle : (N : ℝ) * δ < ((m : ℝ) + 1) * δ :=
        mul_lt_mul_of_pos_right (by linarith) hδ
      linarith
    have hn_bound : 1 / ((n : ℝ) + 1) < δ := by
      rw [div_lt_iff₀ (by positivity)]
      have hnN : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hle : (N : ℝ) * δ < ((n : ℝ) + 1) * δ :=
        mul_lt_mul_of_pos_right (by linarith) hδ
      linarith
    have hsq_lt : ‖u m - u n‖ ^ 2 < ε ^ 2 := by
      have h1 : (c₀ / 8) * ‖u m - u n‖ ^ 2 < δ := by
        linarith [hu_lt m, hu_lt n]
      have h2 : δ = (c₀ / 8) * ε ^ 2 := by simp [δ]; ring
      rw [h2] at h1
      exact lt_of_mul_lt_mul_left h1 (by positivity)
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq_lt
  obtain ⟨uStar, hu_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have huStar_mem : uStar ∈ M := hM_cl.mem_of_tendsto hu_lim (Eventually.of_forall huM)
  have hθ_lim : Tendsto (fun n ↦ θ (u n)) atTop (𝓝 (θ uStar)) :=
    (hθ.continuous.tendsto uStar).comp hu_lim
  have hupper : Tendsto (fun n : ℕ ↦ μ + 1 / ((n : ℝ) + 1)) atTop (𝓝 μ) := by
    have := tendsto_const_nhds (x := μ).add tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using this
  have hμ_lim : Tendsto (fun n ↦ θ (u n)) atTop (𝓝 μ) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun n ↦ csInf_le hdd ⟨u n, huM n, rfl⟩)
      (Eventually.of_forall fun n ↦ (hu_lt n).le)
  have hθ_eq : θ uStar = μ := tendsto_nhds_unique hθ_lim hμ_lim
  refine ⟨uStar, ⟨huStar_mem, fun v hv ↦ ?_⟩, ?_⟩
  · rw [hθ_eq]
    exact csInf_le hdd ⟨v, hv, rfl⟩
  · rintro v ⟨hvM, hv_min⟩
    have hmid_mem : (2⁻¹ : ℝ) • (v + uStar) ∈ M := by
      have := hM_conv hvM huStar_mem (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹)
        (by norm_num)
      simpa [smul_add] using this
    have h1 : θ uStar ≤ θ v := by
      rw [hθ_eq]
      exact csInf_le hdd ⟨v, hvM, rfl⟩
    have h2 : θ v ≤ θ uStar := hv_min uStar huStar_mem
    have h3 : θ uStar ≤ θ ((2⁻¹ : ℝ) • (v + uStar)) := by
      rw [hθ_eq]
      exact csInf_le hdd ⟨_, hmid_mem, rfl⟩
    have hmid := midpoint_le_of_isStronglyConvexGrad hθ hsc v uStar
    have hsq_le : (c₀ / 8) * ‖v - uStar‖ ^ 2 ≤ 0 := by linarith
    have hsq_zero : ‖v - uStar‖ ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hsq_le (by positivity)) (sq_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero))

/-- Differentiability of the quadratic surrogate objective `surrogateObjective f uStar c`. -/
theorem differentiable_surrogateObjective (f : H → ℝ) (uStar : H) (c : ℝ) :
    Differentiable ℝ (surrogateObjective f uStar c) := by
  intro u
  rw [surrogateObjective_def]
  have h1 : DifferentiableAt ℝ (fun x : H ↦ f uStar + ⟪gradient f uStar, x - uStar⟫_ℝ) u :=
    (differentiableAt_const (f uStar)).add
      ((toDual ℝ H (gradient f uStar)).differentiableAt.comp u
        (differentiableAt_id.sub (differentiableAt_const uStar)))
  have h2 : DifferentiableAt ℝ (fun x : H ↦ (c / 2) * ‖x - uStar‖ ^ 2) u :=
    (differentiableAt_id.sub (differentiableAt_const uStar)).norm_sq ℝ |>.const_mul (c / 2)
  exact h1.add h2

/-- Gradient formula `∇(surrogateObjective f uStar c)(u) = ∇f(uStar) + c • (u - uStar)`. -/
theorem gradient_surrogateObjective (f : H → ℝ) (uStar : H) (c : ℝ) (u : H) :
    gradient (surrogateObjective f uStar c) u = gradient f uStar + c • (u - uStar) := by
  have hsub : HasFDerivAt (fun x : H ↦ x - uStar) (ContinuousLinearMap.id ℝ H) u :=
    (hasFDerivAt_id u).sub_const uStar
  have h1 : HasFDerivAt (fun x : H ↦ f uStar + ⟪gradient f uStar, x - uStar⟫_ℝ)
      (innerSL ℝ (gradient f uStar)) u := by
    have hcomp : HasFDerivAt (fun x : H ↦ ⟪gradient f uStar, x - uStar⟫_ℝ)
        (innerSL ℝ (gradient f uStar)) u := by
      simpa [Function.comp_def] using (innerSL ℝ (gradient f uStar)).hasFDerivAt.comp u hsub
    exact hcomp.const_add (f uStar)
  have h2 : HasFDerivAt (fun x : H ↦ (c / 2) * ‖x - uStar‖ ^ 2)
      ((c / 2) • (2 • innerSL ℝ (u - uStar))) u :=
    hsub.norm_sq.const_mul (c / 2)
  have hsum : HasFDerivAt (surrogateObjective f uStar c)
      (innerSL ℝ (gradient f uStar) + (c / 2) • (2 • innerSL ℝ (u - uStar))) u := by
    rw [surrogateObjective_def]
    exact h1.add h2
  have hgrad := (differentiable_surrogateObjective f uStar c u).hasGradientAt.hasFDerivAt
  apply ext_inner_right ℝ
  intro w
  have hw := DFunLike.congr_fun (hgrad.unique hsum) w
  simp only [toDual_apply_apply, add_apply, smul_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul,
    innerSL_apply_apply, inner_add_left, real_inner_smul_left] at hw ⊢
  linarith

/-- Strong gradient monotonicity of `surrogateObjective f uStar c` with modulus `c`. -/
theorem isStronglyConvexGrad_surrogateObjective (f : H → ℝ) (uStar : H) (c : ℝ) :
    IsStronglyConvexGrad c (surrogateObjective f uStar c) := by
  rw [isStronglyConvexGrad_iff]
  intro u v
  rw [gradient_surrogateObjective, gradient_surrogateObjective]
  have hsub : gradient f uStar + c • (u - uStar) - (gradient f uStar + c • (v - uStar)) =
      c • (u - v) := by
    rw [add_sub_add_left_eq_sub, ← smul_sub, sub_sub_sub_cancel_right]
  rw [hsub, inner_smul_right, real_inner_self_eq_norm_sq]

end HilbertStrongConvexity

section ModelMinimizerAPI

variable {U X : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Variational characterization of `IsModelGlobalMinimizer` for convex `K` and strongly convex
`θ` (`c₀ ≥ 0`). -/
theorem isModelGlobalMinimizer_iff_gradient_nonneg {c₀ : ℝ} {θ : U → ℝ} {S : U →L[ℝ] X}
    {K : Set X} {uStar : U} (hc₀ : 0 ≤ c₀) (hK_conv : Convex ℝ K)
    (hθ : Differentiable ℝ θ) (hsc : IsStronglyConvexGrad c₀ θ) :
    IsModelGlobalMinimizer θ S K uStar ↔
      S uStar ∈ K ∧ ∀ v : U, S v ∈ K → 0 ≤ ⟪gradient θ uStar, v - uStar⟫_ℝ := by
  rw [isModelGlobalMinimizer_iff]
  constructor
  · rintro ⟨hu, hmin⟩
    refine ⟨hu, ?_⟩
    exact (isMinOn_iff_gradient_nonneg_of_isStronglyConvexGrad hc₀
      (hK_conv.linear_preimage S.toLinearMap) hu hθ hsc).mp hmin
  · rintro ⟨hu, hgrad⟩
    refine ⟨hu, ?_⟩
    exact (isMinOn_iff_gradient_nonneg_of_isStronglyConvexGrad hc₀
      (hK_conv.linear_preimage S.toLinearMap) hu hθ hsc).mpr hgrad

/-- Unique global minimizer attainment for the model problem `min θ(u)` subject to `S u ∈ K`. -/
theorem existsUnique_isModelGlobalMinimizer {c₀ : ℝ} {θ : U → ℝ} {S : U →L[ℝ] X} {K : Set X}
    (hc₀ : 0 < c₀) (hK_cl : IsClosed K) (hK_conv : Convex ℝ K) (hfeas : (S ⁻¹' K).Nonempty)
    (hθ : Differentiable ℝ θ) (hsc : IsStronglyConvexGrad c₀ θ) :
    ∃! uStar : U, IsModelGlobalMinimizer θ S K uStar := by
  simp_rw [isModelGlobalMinimizer_iff, ← Set.mem_preimage]
  exact existsUnique_isMinOn_of_isStronglyConvexGrad hc₀ hfeas (hK_cl.preimage S.continuous)
    (hK_conv.linear_preimage S.toLinearMap) hθ hsc

end ModelMinimizerAPI

end

end Papers.arxiv_2306_03261
