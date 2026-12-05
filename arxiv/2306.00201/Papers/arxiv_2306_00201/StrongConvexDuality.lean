module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Keyi Chen, Francesco Orabona,
"Generalized Implicit Follow-The-Regularized-Leader", arXiv:2306.00201 (v1),
https://arxiv.org/abs/2306.00201. Original paper copyright (c) 2023 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2306.00201/README.md.
-/

public import Papers.arxiv_2306_00201.ConvexDuality

import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Strong Convexity and Conjugate Smoothness Fenchel Duality

Strong-convexity / conjugate-smoothness Fenchel duality on real Hilbert spaces
(`\label{thm:duality}` in `def.tex`, `arXiv:2306.00201v1`),
subdifferential surjectivity and uniqueness
(`exists_mem_subdifferential_of_isSubgradStronglyConvexOn`,
`existsUnique_mem_subdifferential_of_isSubgradStronglyConvexOn`), and concrete non-vacuity and
separation witnesses.

## Main declarations

* Real-valued duality: `isSmoothWrt_fenchelConjugate_of_isStronglyConvexWrt_paper`,
  `isStronglyConvexWrt_of_isSmoothWrt_fenchelConjugate_paper`,
  `isStronglyConvexWrt_iff_isSmoothWrt_fenchelConjugate`.
* Extended-real duality (`\label{thm:duality}`): `isSmoothWrt_of_isSubgradStronglyConvexOn_univ`,
  `isSubgradStronglyConvexOn_of_isSmoothWrt_fenchelConjugate`,
  `isSubgradStronglyConvexOn_iff_isSmoothWrt_fenchelConjugate`,
  `isSubgradStronglyConvexOn_fenchelConjugate_of_isSmoothWrt`,
  `fenchelConjugate_ne_bot_and_ne_top_of_isSubgradStronglyConvexOn`,
  `exists_mem_subdifferential_of_isSubgradStronglyConvexOn`,
  `existsUnique_mem_subdifferential_of_isSubgradStronglyConvexOn`,
  `differentiable_toReal_fenchelConjugate_of_isSubgradStronglyConvexOn`,
  `isSmoothWrt_toReal_fenchelConjugate_of_isSubgradStronglyConvexOn`,
  `isSubgradStronglyConvexOn_iff_isSmoothWrt_toReal_fenchelConjugate`.
* Non-vacuity and separation witnesses: `exists_isSubgradStronglyConvexOn_and_not`,
  `exists_not_isClosedEReal_indicatorEReal`,
  `exists_isSubgradStronglyConvexOn_and_isSmoothWrt_fenchelConjugate`.
-/

public section
noncomputable section

open Filter Set Topology
open scoped BigOperators InnerProductSpace Gradient

namespace Papers.arxiv_2306_00201

/-! ### Strong-convexity / conjugate-smoothness Fenchel duality -/

section DualityHelpers
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma mul_sq_le_of_forall_unit {p q : E → ℝ} (hd : TauCeti.IsDualNormPair p q)
    {x : E} {c B : ℝ} (hc : 0 ≤ c)
    (hstep : ∀ w : E, q w ≤ 1 → 0 ≤ ⟪x, w⟫_ℝ → c * ⟪x, w⟫_ℝ ^ 2 ≤ B) :
    c * (p x) ^ 2 ≤ B := by
  by_cases hp0 : p x = 0
  · simpa [hp0] using hstep 0 (by rw [hd.map_zero_right]; norm_num) (by simp)
  · have hlim : Tendsto (fun ε : ℝ ↦ c * (p x - ε) ^ 2) (𝓝[>] 0) (𝓝 (c * (p x) ^ 2)) :=
      ((by fun_prop : Continuous fun ε : ℝ ↦ c * (p x - ε) ^ 2).tendsto' 0 _
        (by simp)).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hlim
      (mem_of_superset (Ioo_mem_nhdsGT (lt_of_le_of_ne (hd.nonneg_left x) (Ne.symm hp0)))
        fun ε hε ↦ ?_)
    obtain ⟨w, hw, hwin⟩ := hd.exists_dual_left x hε.1
    exact (mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [hε.2]) hwin) hc).trans
      (hstep w hw (by linarith [hε.2]))

private lemma norm_le_const_mul_of_isDualNormPair [CompleteSpace E] {p q : E → ℝ}
    (hd : TauCeti.IsDualNormPair p q) :
    ∃ M : ℝ, 0 < M ∧ ∀ v : E, ‖v‖ ≤ M * q v := by
  have hpt : ∀ x : E, ∃ C : ℝ, ∀ v : {w : E // q w ≤ 1}, ‖innerSL ℝ v.1 x‖ ≤ C := fun x ↦ by
    refine ⟨p x, fun v ↦ ?_⟩
    rw [innerSL_apply_apply, Real.norm_eq_abs, abs_le]
    have hneg := hd.inner_le x (-v.1)
    rw [hd.neg_right, inner_neg_right, real_inner_comm] at hneg
    have hpos := hd.inner_le x v.1
    rw [real_inner_comm] at hpos
    have hmul : p x * q v.1 ≤ p x := mul_le_of_le_one_right (hd.nonneg_left x) v.2
    exact ⟨by linarith, by linarith⟩
  obtain ⟨C', hC'⟩ := banach_steinhaus (E := E) (F := ℝ)
    (g := fun v : {w : E // q w ≤ 1} ↦ innerSL ℝ v.1) hpt
  set M := max C' 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C' 1)
  refine ⟨M, hM, fun v ↦ ?_⟩
  have hball : ∀ w : E, q w ≤ 1 → ‖w‖ ≤ M := fun w hw ↦ by
    simpa only [innerSL_apply_norm] using (hC' ⟨w, hw⟩).trans (le_max_left C' 1)
  by_cases hqv : q v = 0
  · have hzero : ‖v‖ = 0 := le_antisymm (by
      by_contra! hpos
      obtain ⟨n, hn⟩ := exists_nat_gt (M / ‖v‖)
      have hbn := hball ((n : ℝ) • v) (by rw [hd.smul_right, hqv, mul_zero]; exact zero_le_one)
      rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg n)] at hbn
      linarith [(div_lt_iff₀ hpos).1 hn]) (norm_nonneg v)
    rw [hzero, hqv, mul_zero]
  · have hq_pos : 0 < q v := lt_of_le_of_ne (hd.nonneg_right v) (Ne.symm hqv)
    have hb := hball ((q v)⁻¹ • v) (by
      rw [hd.smul_right, abs_of_nonneg (inv_nonneg.2 hq_pos.le), inv_mul_cancel₀ hq_pos.ne'])
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hq_pos.le), inv_mul_le_iff₀ hq_pos] at hb
    linarith

private lemma young_norm_pair_bound {p q : E → ℝ} (hd : TauCeti.IsDualNormPair p q)
    {lam : ℝ} (hlam : 0 < lam) (u v : E) :
    ⟪u, v⟫_ℝ - lam / 2 * (p u) ^ 2 ≤ 1 / lam / 2 * (q v) ^ 2 := by
  have hholder := hd.inner_le u v
  have hsq : 0 ≤ (lam * p u - q v) ^ 2 / (2 * lam) := by positivity
  have hyoung : 1 / lam / 2 * (q v) ^ 2 - (p u * q v - lam / 2 * (p u) ^ 2) =
      (lam * p u - q v) ^ 2 / (2 * lam) := by field_simp [hlam.ne']; ring
  linarith

private lemma dual_norm_le_const_mul_norm [CompleteSpace E] {p q : E → ℝ}
    (hd : TauCeti.IsDualNormPair p q) :
    ∃ M : ℝ, 0 < M ∧ ∀ x : E, p x ≤ M * ‖x‖ := by
  obtain ⟨M, hM, hnorm⟩ := norm_le_const_mul_of_isDualNormPair hd
  refine ⟨M, hM, fun x ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
  obtain ⟨v, hvq, hvp⟩ := hd.exists_dual_left x hε
  have hvn : ‖v‖ ≤ M := (hnorm v).trans (mul_le_of_le_one_right hM.le hvq)
  have hcs := (real_inner_le_norm x v).trans (mul_le_mul_of_nonneg_left hvn (norm_nonneg x))
  linarith

end DualityHelpers

section DualityTheorems
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Strong convexity to conjugate smoothness** (real-valued regularizer): if `ψ : E → ℝ` is
closed (`LowerSemicontinuous`) and `lam`-strongly convex with respect to `p` (`0 < lam`), `(p, q)`
is a dual-norm pair, and `ψstar` represents `ψ⋆` everywhere and is differentiable on `E`, then
`ψstar` is `(1 / lam)`-smooth with respect to `q` on `E`. -/
theorem isSmoothWrt_fenchelConjugate_of_isStronglyConvexWrt_paper
    {p q : E → ℝ} {lam : ℝ} {ψ ψstar : E → ℝ}
    (hd : TauCeti.IsDualNormPair p q) (hlam : 0 < lam)
    (hψ_lsc : LowerSemicontinuous ψ)
    (hψ_sc : TauCeti.IsStronglyConvexWrt Set.univ p lam ψ)
    (hstar : ∀ θ, (ψstar θ : EReal) =
      TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (ψ z : EReal)) θ)
    (hdiff : ∀ θ, DifferentiableAt ℝ ψstar θ) :
    TauCeti.IsSmoothWrt Set.univ q (1 / lam) ψstar :=
  TauCeti.isSmoothWrt_fenchelConjugate_of_isStronglyConvexWrt
    hd hlam hψ_sc hψ_lsc hstar hdiff

/-- **Conjugate smoothness to strong convexity** (real-valued regularizer): if `ψ : E → ℝ` is
closed (`LowerSemicontinuous`) and convex on `E`, `(p, q)` is a dual-norm pair, and its conjugate
`ψstar` is `(1 / lam)`-smooth with respect to `q` on `E` (`0 < lam`), then `ψ` is `lam`-strongly
convex with respect to `p` on `E`. -/
theorem isStronglyConvexWrt_of_isSmoothWrt_fenchelConjugate_paper
    {p q : E → ℝ} {lam : ℝ} {ψ ψstar : E → ℝ}
    (hd : TauCeti.IsDualNormPair p q) (hlam : 0 < lam)
    (hψ_lsc : LowerSemicontinuous ψ) (hψ_conv : ConvexOn ℝ Set.univ ψ)
    (hstar : ∀ θ, (ψstar θ : EReal) =
      TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (ψ z : EReal)) θ)
    (hsm : TauCeti.IsSmoothWrt Set.univ q (1 / lam) ψstar) :
    TauCeti.IsStronglyConvexWrt Set.univ p lam ψ := by
  have hbiconj := TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ (G := E)
    (isConvexEReal_iff.1 (isConvexEReal_coe_iff.2 hψ_conv))
    (isClosedEReal_iff_lowerSemicontinuous.1 (isClosedEReal_coe_iff.2 hψ_lsc))
    (fun z ↦ EReal.coe_ne_bot (ψ z))
  have hfun_star : (fun θ ↦ (ψstar θ : EReal)) =
      TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (ψ z : EReal)) := funext hstar
  have hrep : ∀ x ∈ (Set.univ : Set E), (ψ x : EReal) =
      TauCeti.fenchelConjugate (innerₗ E) (fun θ ↦ (ψstar θ : EReal)) x := fun x _ ↦ by
    rw [hfun_star]
    exact (congrFun hbiconj x).symm
  have hsc := TauCeti.isStronglyConvexWrt_fenchelConjugate_of_isSmoothWrt
    convex_univ hd (one_div_pos.2 hlam) hsm hrep
  rwa [one_div_one_div] at hsc

/-- **Strong convexity / conjugate smoothness equivalence** for a real-valued closed convex
function `ψ : E → ℝ` whose Fenchel conjugate is represented by a differentiable function `ψstar`
and a dual-norm pair `(p, q)` with `0 < lam`. -/
theorem isStronglyConvexWrt_iff_isSmoothWrt_fenchelConjugate
    {p q : E → ℝ} {lam : ℝ} {ψ ψstar : E → ℝ}
    (hd : TauCeti.IsDualNormPair p q) (hlam : 0 < lam)
    (hψ_lsc : LowerSemicontinuous ψ) (hψ_conv : ConvexOn ℝ Set.univ ψ)
    (hstar : ∀ θ, (ψstar θ : EReal) =
      TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (ψ z : EReal)) θ)
    (hdiff : ∀ θ, DifferentiableAt ℝ ψstar θ) :
    TauCeti.IsStronglyConvexWrt Set.univ p lam ψ ↔
      TauCeti.IsSmoothWrt Set.univ q (1 / lam) ψstar :=
  ⟨fun hsc ↦ isSmoothWrt_fenchelConjugate_of_isStronglyConvexWrt_paper
      hd hlam hψ_lsc hsc hstar hdiff,
    fun hsm ↦ isStronglyConvexWrt_of_isSmoothWrt_fenchelConjugate_paper
      hd hlam hψ_lsc hψ_conv hstar hsm⟩

/-- **Subgradient strong convexity to conjugate smoothness** for extended-real `ψ : E → EReal`: if
`ψ` is proper, closed, convex, and `lam`-subgradient-strongly-convex on `Set.univ` with respect to
`p` (`0 < lam`), `(p, q)` is a dual-norm pair, and `ψstar` represents `ψ⋆` everywhere and is
differentiable on `E`, then `ψstar` is `(1 / lam)`-smooth with respect to `q` on `E`. -/
theorem isSmoothWrt_of_isSubgradStronglyConvexOn_univ
    {p q : E → ℝ} {lam : ℝ} {ψ : E → EReal} {ψstar : E → ℝ}
    (hd : TauCeti.IsDualNormPair p q) (hlam : 0 < lam)
    (hψ_prop : IsProperEReal ψ) (hψ_cl : IsClosedEReal ψ) (hψ_conv : IsConvexEReal ψ)
    (hψ_sc : IsSubgradStronglyConvexOn Set.univ p lam ψ)
    (hstar : ∀ θ, (ψstar θ : EReal) = TauCeti.fenchelConjugate (innerₗ E) ψ θ)
    (hdiff : ∀ θ, DifferentiableAt ℝ ψstar θ) :
    TauCeti.IsSmoothWrt Set.univ q (1 / lam) ψstar := by
  refine ⟨fun θ _ ↦ hdiff θ, fun y₁ _ y₂ _ ↦ ?_⟩
  set x₁ := ∇ ψstar y₁
  have hmem := (mem_subdifferential_iff_gradient_fenchelConjugate_eq
    hψ_prop hψ_cl hψ_conv hstar (hdiff y₁)).2 rfl
  have hx1_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ E) hmem
  have hx1_bot := TauCeti.ne_bot_of_mem_subdifferential (innerₗ E) hmem
  set r₁ := (ψ x₁).toReal
  have hr1_eq : ψ x₁ = (r₁ : EReal) := (EReal.coe_toReal hx1_top hx1_bot).symm
  have hfy1 : r₁ + ψstar y₁ = ⟪x₁, y₁⟫_ℝ := by
    have heq := mem_subdifferential_iff_add_fenchelConjugate_eq_inner.1 hmem
    rw [hr1_eq, ← hstar y₁, ← EReal.coe_add, EReal.coe_eq_coe_iff] at heq
    linarith [real_inner_comm x₁ y₁]
  have hle_ereal : (ψstar y₂ : EReal) ≤
      ((ψstar y₁ + ⟪x₁, y₂ - y₁⟫_ℝ + 1 / lam / 2 * (q (y₂ - y₁)) ^ 2 : ℝ) : EReal) := by
    rw [hstar y₂]
    refine TauCeti.fenchelConjugate_le (innerₗ E) fun x ↦ ?_
    induction hψx : ψ x with
    | bot => exact absurd hψx (hψ_prop.ne_bot x)
    | top =>
      rw [EReal.sub_top]
      exact bot_le
    | coe rx =>
      rw [innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      have hsc := hψ_sc.2 (mem_univ x₁) (mem_univ x) hmem
      rw [hr1_eq, hψx, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff,
        ← neg_sub x x₁, hd.neg_left] at hsc
      have hyb := young_norm_pair_bound hd hlam (x - x₁) (y₂ - y₁)
      have hinner : ⟪x, y₂⟫_ℝ - ⟪y₁, x - x₁⟫_ℝ =
          ⟪x₁, y₁⟫_ℝ + ⟪x₁, y₂ - y₁⟫_ℝ + ⟪x - x₁, y₂ - y₁⟫_ℝ := by
        simp only [inner_sub_left, inner_sub_right]
        rw [real_inner_comm y₁ x, real_inner_comm y₁ x₁]; ring
      linarith
  rw [EReal.coe_le_coe_iff] at hle_ereal
  rw [(hdiff y₁).hasGradientAt.hasFDerivAt.bregmanDivergence_eq,
    InnerProductSpace.toDual_apply_apply]
  linarith

/-- **Conjugate smoothness to subgradient strong convexity** for extended-real `ψ : E → EReal`: if
`ψ` is proper, closed, and convex on a Hilbert space, `(p, q)` is a dual-norm pair, and `ψstar`
represents `ψ⋆` everywhere and is `(1 / lam)`-smooth with respect to `q` on `E` (`0 < lam`), then
`ψ` is `lam`-subgradient-strongly-convex on `Set.univ` with respect to `p`. -/
theorem isSubgradStronglyConvexOn_of_isSmoothWrt_fenchelConjugate
    {p q : E → ℝ} {lam : ℝ} {ψ : E → EReal} {ψstar : E → ℝ}
    (hd : TauCeti.IsDualNormPair p q) (hlam : 0 < lam)
    (hψ_prop : IsProperEReal ψ) (hψ_cl : IsClosedEReal ψ) (hψ_conv : IsConvexEReal ψ)
    (hstar : ∀ θ, (ψstar θ : EReal) = TauCeti.fenchelConjugate (innerₗ E) ψ θ)
    (hsm : TauCeti.IsSmoothWrt Set.univ q (1 / lam) ψstar) :
    IsSubgradStronglyConvexOn Set.univ p lam ψ := by
  refine ⟨convex_univ, fun x _ y _ g hg ↦ ?_⟩
  rcases eq_or_ne (ψ y) ⊤ with hy_top | hy_top
  · rw [hy_top]; exact le_top
  have hx_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ E) hg
  have hx_bot := TauCeti.ne_bot_of_mem_subdifferential (innerₗ E) hg
  have hy_bot := hψ_prop.ne_bot y
  set rx := (ψ x).toReal
  set ry := (ψ y).toReal
  have hrx : ψ x = (rx : EReal) := (EReal.coe_toReal hx_top hx_bot).symm
  have hry : ψ y = (ry : EReal) := (EReal.coe_toReal hy_top hy_bot).symm
  rw [hrx, hry, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff,
    ← neg_sub y x, hd.neg_left]
  suffices hgoal : lam / 2 * (p (y - x)) ^ 2 ≤ ry - rx - ⟪g, y - x⟫_ℝ by linarith
  refine mul_sq_le_of_forall_unit hd (by positivity) fun w hw hpos ↦ ?_
  set t := ⟪y - x, w⟫_ℝ
  set θ := g + (lam * t) • w
  have hbiconj := TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ (G := E)
    hψ_conv (isClosedEReal_iff_lowerSemicontinuous.1 hψ_cl) hψ_prop.ne_bot
  have hby := TauCeti.sub_le_fenchelConjugate (innerₗ E)
    (TauCeti.fenchelConjugate (innerₗ E) ψ) θ y
  rw [congrFun hbiconj y, hry, ← hstar θ, innerₗ_apply_apply, ← EReal.coe_sub,
    EReal.coe_le_coe_iff] at hby
  have hdiff_g : DifferentiableAt ℝ ψstar g := hsm.differentiableAt (mem_univ g)
  have hgrad_g : ∇ ψstar g = x :=
    (mem_subdifferential_iff_gradient_fenchelConjugate_eq
      hψ_prop hψ_cl hψ_conv hstar hdiff_g).1 hg
  have hfy_g : rx + ψstar g = ⟪g, x⟫_ℝ := by
    have heq := mem_subdifferential_iff_add_fenchelConjugate_eq_inner.1 hg
    rw [hrx, ← hstar g, ← EReal.coe_add, EReal.coe_eq_coe_iff] at heq
    exact heq
  have hdesc := hsm.apply_le_of_hasFDerivAt (mem_univ g) (mem_univ θ)
    hdiff_g.hasGradientAt.hasFDerivAt
  rw [InnerProductSpace.toDual_apply_apply, hgrad_g] at hdesc
  have hθg : θ - g = (lam * t) • w := by simp [θ]
  have hq_sq : (q (θ - g)) ^ 2 ≤ (lam * t) ^ 2 := by
    have hnn : 0 ≤ lam * t * q w := mul_nonneg (mul_nonneg hlam.le hpos) (hd.nonneg_right w)
    rw [hθg, hd.smul_right (lam * t) w, abs_of_nonneg (mul_nonneg hlam.le hpos)]
    exact sq_le_sq' (by linarith [mul_nonneg hlam.le hpos])
      (mul_le_of_le_one_right (mul_nonneg hlam.le hpos) hw)
  have hquad : lam / 2 * t ^ 2 ≤ ⟪θ - g, y - x⟫_ℝ - 1 / lam / 2 * (q (θ - g)) ^ 2 := by
    have h1 : ⟪θ - g, y - x⟫_ℝ = lam * t ^ 2 := by
      rw [hθg, real_inner_smul_left]; simp only [t, real_inner_comm w (y - x)]; ring
    have h2 : 1 / lam / 2 * (lam * t) ^ 2 = lam / 2 * t ^ 2 := by
      field_simp [hlam.ne']
    nlinarith [show (0 : ℝ) ≤ 1 / lam / 2 by positivity]
  have hinner : ⟪θ, y⟫_ℝ - ⟪g, x⟫_ℝ - ⟪x, θ - g⟫_ℝ =
      ⟪g, y - x⟫_ℝ + ⟪θ - g, y - x⟫_ℝ := by
    simp only [θ, inner_add_left, inner_sub_right, add_sub_cancel_left]
    rw [real_inner_comm x ((lam * t) • w)]
    ring
  linarith

/-- Equivalence between subgradient strong convexity of `ψ : E → EReal` and `(1 / lam)`-smoothness
of its differentiable conjugate `ψstar : E → ℝ` for a dual-norm pair `(p, q)` (`0 < lam`). -/
theorem isSubgradStronglyConvexOn_iff_isSmoothWrt_fenchelConjugate
    {p q : E → ℝ} {lam : ℝ} {ψ : E → EReal} {ψstar : E → ℝ}
    (hd : TauCeti.IsDualNormPair p q) (hlam : 0 < lam)
    (hψ_prop : IsProperEReal ψ) (hψ_cl : IsClosedEReal ψ) (hψ_conv : IsConvexEReal ψ)
    (hstar : ∀ θ, (ψstar θ : EReal) = TauCeti.fenchelConjugate (innerₗ E) ψ θ)
    (hdiff : ∀ θ, DifferentiableAt ℝ ψstar θ) :
    IsSubgradStronglyConvexOn Set.univ p lam ψ ↔
      TauCeti.IsSmoothWrt Set.univ q (1 / lam) ψstar :=
  ⟨fun hsc ↦ isSmoothWrt_of_isSubgradStronglyConvexOn_univ
      hd hlam hψ_prop hψ_cl hψ_conv hsc hstar hdiff,
    fun hsm ↦ isSubgradStronglyConvexOn_of_isSmoothWrt_fenchelConjugate
      hd hlam hψ_prop hψ_cl hψ_conv hstar hsm⟩

/-- **Smoothness-to-subgradient-strong-convexity duality** for `f : E → ℝ`: if `f` is convex on
`E` and `L`-smooth with respect to `q` (`0 < L`) for a dual-norm pair `(p, q)`, then `f⋆` is
`(1 / L)`-subgradient-strongly-convex on `Set.univ` with respect to `p`. -/
theorem isSubgradStronglyConvexOn_fenchelConjugate_of_isSmoothWrt
    {p q : E → ℝ} {L : ℝ} {f : E → ℝ}
    (hd : TauCeti.IsDualNormPair p q) (hL : 0 < L)
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_sm : TauCeti.IsSmoothWrt Set.univ q L f) :
    IsSubgradStronglyConvexOn Set.univ p (1 / L)
      (TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (f z : EReal))) := by
  have hf_diff : ∀ z, DifferentiableAt ℝ f z := fun z ↦ hf_sm.differentiableAt (mem_univ z)
  have hf_lsc : LowerSemicontinuous f :=
    (continuous_iff_continuousAt.2 fun z ↦ (hf_diff z).continuousAt).lowerSemicontinuous
  have hbiconj := TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ (G := E)
    (isConvexEReal_iff.1 (isConvexEReal_coe_iff.2 hf_conv))
    (isClosedEReal_iff_lowerSemicontinuous.1 (isClosedEReal_coe_iff.2 hf_lsc))
    (fun z ↦ EReal.coe_ne_bot (f z))
  have hf_prop : IsProperEReal (TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (f z : EReal))) :=
    TauCeti.isProper_fenchelConjugate_innerₗ (isProperEReal_coe f)
      (isConvexEReal_coe_iff.2 hf_conv)
      (isClosedEReal_iff_lowerSemicontinuous.1 (isClosedEReal_coe_iff.2 hf_lsc))
  have hsm' : TauCeti.IsSmoothWrt Set.univ q (1 / (1 / L)) f := by rwa [one_div_one_div]
  exact isSubgradStronglyConvexOn_of_isSmoothWrt_fenchelConjugate
    hd (one_div_pos.2 hL) hf_prop
    (isClosedEReal_fenchelConjugate _) (isConvexEReal_fenchelConjugate _)
    (fun x ↦ (congrFun hbiconj x).symm) hsm'

/-- Finiteness of the Fenchel conjugate of a proper, closed, convex,
`lam`-subgradient-strongly-convex function `ψ : E → EReal` (`0 < lam`) with respect to a
dual-norm pair `(p, q)` on a Hilbert space. -/
theorem fenchelConjugate_ne_bot_and_ne_top_of_isSubgradStronglyConvexOn
    {p q : E → ℝ} {lam : ℝ} {ψ : E → EReal}
    (hd : TauCeti.IsDualNormPair p q) (hlam : 0 < lam)
    (hψ_prop : IsProperEReal ψ) (hψ_cl : IsClosedEReal ψ) (hψ_conv : IsConvexEReal ψ)
    (hψ_sc : IsSubgradStronglyConvexOn Set.univ p lam ψ) (θ : E) :
    TauCeti.fenchelConjugate (innerₗ E) ψ θ ≠ ⊥ ∧
      TauCeti.fenchelConjugate (innerₗ E) ψ θ ≠ ⊤ := by
  have hcl := isClosedEReal_iff_lowerSemicontinuous.1 hψ_cl
  have hconj_prop := TauCeti.isProper_fenchelConjugate_innerₗ hψ_prop hψ_conv hcl
  refine ⟨hconj_prop.ne_bot θ, ?_⟩
  set x₀ := TauCeti.proximalMap ψ 1 0
  have hg₀ : (0 - x₀) ∈ TauCeti.subdifferential (innerₗ E) ψ x₀ := by
    simpa only [NNReal.coe_one, inv_one, one_smul] using
      TauCeti.smul_sub_proximalMap_mem_subdifferential hψ_prop hψ_conv hcl zero_lt_one 0
  have hx0_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ E) hg₀
  have hx0_bot := TauCeti.ne_bot_of_mem_subdifferential (innerₗ E) hg₀
  set r₀ := (ψ x₀).toReal
  have hr0 : ψ x₀ = (r₀ : EReal) := (EReal.coe_toReal hx0_top hx0_bot).symm
  set B : ℝ := ⟪θ, x₀⟫_ℝ - r₀ + 1 / lam / 2 * (q (θ - (0 - x₀))) ^ 2
  refine ne_top_of_le_ne_top (EReal.coe_ne_top B)
    (TauCeti.fenchelConjugate_le (innerₗ E) fun x ↦ ?_)
  induction hψx : ψ x with
  | bot => exact absurd hψx (hψ_prop.ne_bot x)
  | top =>
    rw [EReal.sub_top]
    exact bot_le
  | coe rx =>
    rw [innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hsc := hψ_sc.2 (mem_univ x₀) (mem_univ x) hg₀
    rw [hr0, hψx, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff,
      ← neg_sub x x₀, hd.neg_left] at hsc
    have hyb := young_norm_pair_bound hd hlam (x - x₀) (θ - (0 - x₀))
    have hinner : ⟪x, θ⟫_ℝ - ⟪0 - x₀, x - x₀⟫_ℝ = ⟪θ, x₀⟫_ℝ + ⟪x - x₀, θ - (0 - x₀)⟫_ℝ := by
      simp only [inner_sub_left, inner_sub_right, inner_zero_left, inner_zero_right]
      rw [real_inner_comm θ x₀, real_inner_comm x x₀]; ring
    dsimp only [B]
    linarith

/-- Surjectivity of the subdifferential `∂ψ` on a Hilbert space when `ψ : E → EReal` is proper,
closed, convex, and `lam`-subgradient-strongly-convex on `Set.univ` with respect to `p`
(`0 < lam`) for a dual-norm pair `(p, q)`. -/
theorem exists_mem_subdifferential_of_isSubgradStronglyConvexOn
    {p q : E → ℝ} {lam : ℝ} {ψ : E → EReal}
    (hd : TauCeti.IsDualNormPair p q) (hlam : 0 < lam)
    (hψ_prop : IsProperEReal ψ) (hψ_cl : IsClosedEReal ψ) (hψ_conv : IsConvexEReal ψ)
    (hψ_sc : IsSubgradStronglyConvexOn Set.univ p lam ψ) (θ : E) :
    ∃ x : E, θ ∈ TauCeti.subdifferential (innerₗ E) ψ x := by
  have hcl := isClosedEReal_iff_lowerSemicontinuous.1 hψ_cl
  obtain ⟨M, hM, hnorm_le⟩ := norm_le_const_mul_of_isDualNormPair hd.symm
  have hnorm_p : ∀ v : E, (1 / M) * ‖v‖ ≤ p v := fun v ↦ by
    rw [one_div_mul_eq_div, div_le_iff₀ hM, mul_comm]
    exact hnorm_le v
  set x₀ := TauCeti.proximalMap ψ 1 0
  have hg₀ : (0 - x₀) ∈ TauCeti.subdifferential (innerₗ E) ψ x₀ := by
    simpa only [NNReal.coe_one, inv_one, one_smul] using
      TauCeti.smul_sub_proximalMap_mem_subdifferential hψ_prop hψ_conv hcl zero_lt_one 0
  set g₀ := 0 - x₀
  let φ : E → EReal := fun z ↦ ψ z + ((innerₗ E z (-θ) + (0 : ℝ) : ℝ) : EReal)
  have hφ_prop : TauCeti.IsProper φ := TauCeti.isProper_iff.2 (by
    refine ⟨fun z ↦ ?_, x₀, ?_⟩
    · exact EReal.add_ne_bot_iff.2 ⟨hψ_prop.ne_bot z, EReal.coe_ne_bot _⟩
    · exact EReal.add_ne_top (TauCeti.ne_top_of_mem_subdifferential (innerₗ E) hg₀)
        (EReal.coe_ne_top _))
  have hφ_conv : Convex ℝ {p : E × ℝ | φ p.1 ≤ (p.2 : EReal)} :=
    (TauCeti.convex_epigraph_add_affine_iff (innerₗ E) (-θ) 0).2 hψ_conv
  have hφ_lsc : LowerSemicontinuous φ := by
    have hlin : Continuous fun z : E ↦ ((innerₗ E z (-θ) + (0 : ℝ) : ℝ) : EReal) :=
      continuous_coe_real_ereal.comp
        (((continuous_id.inner continuous_const).congr fun z ↦
          (innerₗ_apply_apply z (-θ)).symm).add continuous_const)
    exact hcl.add' hlin.lowerSemicontinuous fun z ↦
      EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inl (hψ_prop.ne_bot z))
  let τ : ℕ → NNReal := fun n ↦ ⟨(n : ℝ) + 1, by positivity⟩
  have hτ_pos : ∀ n : ℕ, 0 < τ n := fun n ↦ by change (0 : ℝ) < (n : ℝ) + 1; positivity
  let pSeq : ℕ → E := fun n ↦ TauCeti.proximalMap φ (τ n) 0
  let gSeq : ℕ → E := fun n ↦ θ - ((τ n : ℝ)⁻¹ • pSeq n)
  have hg_mem : ∀ n : ℕ, gSeq n ∈ TauCeti.subdifferential (innerₗ E) ψ (pSeq n) := fun n ↦ by
    have hmem := TauCeti.smul_sub_proximalMap_mem_subdifferential hφ_prop hφ_conv hφ_lsc
      (hτ_pos n) 0
    have hmem' : ((τ n : ℝ)⁻¹ • (0 - pSeq n)) - (-θ) ∈ TauCeti.subdifferential (innerₗ E) ψ
        (pSeq n) :=
      (TauCeti.mem_subdifferential_add_affine_iff (innerₗ E) (-θ) 0).1 hmem
    have heq : ((τ n : ℝ)⁻¹ • (0 - pSeq n)) - (-θ) = gSeq n := by
      simp only [gSeq, zero_sub, smul_neg, sub_neg_eq_add]; abel
    rwa [heq] at hmem'
  have hκ_pos : 0 < lam * (1 / M) ^ 2 := by positivity
  have hlb_fn : ∀ v : E, lam * (1 / M) ^ 2 * ‖v‖ ^ 2 ≤ lam * (p v) ^ 2 := fun v ↦ by
    rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ hlam.le
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (hnorm_p v) 2
  have hbound : ∀ n : ℕ, ‖pSeq n - x₀‖ ≤ (‖θ - g₀‖ + ‖x₀‖) / (lam * (1 / M) ^ 2) := fun n ↦ by
    have hmono := inner_sub_subgrad_ge_of_isSubgradStronglyConvexOn hψ_sc hd.neg_left
      (mem_univ (pSeq n)) (mem_univ x₀) (hg_mem n) hg₀
    have hτ_inv_le : (τ n : ℝ)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by change (1 : ℝ) ≤ (n : ℝ) + 1; linarith)
    have hτ_inv_nn : 0 ≤ (τ n : ℝ)⁻¹ := inv_nonneg.2 (NNReal.coe_nonneg (τ n))
    have hlb := hlb_fn (pSeq n - x₀)
    have hid : ⟪gSeq n - g₀, pSeq n - x₀⟫_ℝ =
        ⟪θ - g₀ - (τ n : ℝ)⁻¹ • x₀, pSeq n - x₀⟫_ℝ - (τ n : ℝ)⁻¹ * ‖pSeq n - x₀‖ ^ 2 := by
      have hsplit : gSeq n - g₀ = (θ - g₀ - (τ n : ℝ)⁻¹ • x₀) - (τ n : ℝ)⁻¹ • (pSeq n - x₀) := by
        simp only [gSeq, smul_sub]; abel
      rw [hsplit, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hcs : ⟪θ - g₀ - (τ n : ℝ)⁻¹ • x₀, pSeq n - x₀⟫_ℝ ≤
        (‖θ - g₀‖ + (τ n : ℝ)⁻¹ * ‖x₀‖) * ‖pSeq n - x₀‖ :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
        ((norm_sub_le _ _).trans_eq (by rw [norm_smul, Real.norm_of_nonneg hτ_inv_nn]))
        (norm_nonneg _))
    have hnn_term : 0 ≤ (τ n : ℝ)⁻¹ * ‖pSeq n - x₀‖ ^ 2 := by positivity
    have hmul_x0 : (τ n : ℝ)⁻¹ * ‖x₀‖ * ‖pSeq n - x₀‖ ≤ ‖x₀‖ * ‖pSeq n - x₀‖ :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg x₀) hτ_inv_le)
        (norm_nonneg _)
    have hcomb : lam * (1 / M) ^ 2 * ‖pSeq n - x₀‖ ^ 2 ≤
        (‖θ - g₀‖ + ‖x₀‖) * ‖pSeq n - x₀‖ := by linarith
    by_cases hpz : ‖pSeq n - x₀‖ = 0
    · rw [hpz]; positivity
    · exact (le_div_iff₀ hκ_pos).2 (by
        have hp_pos : 0 < ‖pSeq n - x₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hpz)
        have hmul := le_of_mul_le_mul_right (by nlinarith) hp_pos
        nlinarith)
  set R := (‖θ - g₀‖ + ‖x₀‖) / (lam * (1 / M) ^ 2) + ‖x₀‖
  have hp_norm_le : ∀ n : ℕ, ‖pSeq n‖ ≤ R := fun n ↦ by
    linarith [hbound n, show ‖pSeq n‖ ≤ ‖pSeq n - x₀‖ + ‖x₀‖ from by
      simpa only [sub_add_cancel] using norm_add_le (pSeq n - x₀) x₀]
  have hg_lim : Tendsto gSeq atTop (𝓝 θ) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun n ↦ (τ n : ℝ)⁻¹ * R) (fun n ↦ norm_nonneg _) (fun n ↦ ?_) ?_
    · rw [show gSeq n - θ = -((τ n : ℝ)⁻¹ • pSeq n) by simp [gSeq], norm_neg, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 (NNReal.coe_nonneg (τ n)))]
      exact mul_le_mul_of_nonneg_left (hp_norm_le n) (inv_nonneg.2 (NNReal.coe_nonneg (τ n)))
    · simp_rw [show ∀ n : ℕ, (τ n : ℝ) = (n : ℝ) + 1 from fun _ ↦ rfl]
      simpa only [one_div, zero_mul] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const R
  have hp_cauchy : CauchySeq pSeq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ :=
      (Metric.cauchySeq_iff.1 hg_lim.cauchySeq) (lam * (1 / M) ^ 2 * ε) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hgm := hN m hm n hn
    rw [dist_eq_norm] at hgm ⊢
    by_cases hmn : ‖pSeq m - pSeq n‖ = 0
    · rwa [hmn]
    · have hpos : 0 < ‖pSeq m - pSeq n‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hmn)
      have hmono := inner_sub_subgrad_ge_of_isSubgradStronglyConvexOn hψ_sc hd.neg_left
        (mem_univ (pSeq m)) (mem_univ (pSeq n)) (hg_mem m) (hg_mem n)
      have hlb := hlb_fn (pSeq m - pSeq n)
      have hcs := real_inner_le_norm (gSeq m - gSeq n) (pSeq m - pSeq n)
      have hmul : lam * (1 / M) ^ 2 * ‖pSeq m - pSeq n‖ ≤ ‖gSeq m - gSeq n‖ :=
        le_of_mul_le_mul_right (by nlinarith) hpos
      calc ‖pSeq m - pSeq n‖ ≤ ‖gSeq m - gSeq n‖ / (lam * (1 / M) ^ 2) :=
            (le_div_iff₀ hκ_pos).2 (by linarith)
        _ < (lam * (1 / M) ^ 2 * ε) / (lam * (1 / M) ^ 2) := div_lt_div_of_pos_right hgm hκ_pos
        _ = ε := by field_simp [hκ_pos.ne']
  obtain ⟨xStar, hxStar_lim⟩ := cauchySeq_tendsto_of_complete hp_cauchy
  refine ⟨xStar, ?_⟩
  have hpoint_le : ∀ y : E, ∀ r : ℝ, ψ y = (r : EReal) →
      ψ xStar ≤ ((r - ⟪θ, y - xStar⟫_ℝ : ℝ) : EReal) := by
    intro y r hy
    by_contra! hgt
    obtain ⟨t, hlt1, hlt2⟩ := EReal.lt_iff_exists_real_btwn.1 hgt
    rw [EReal.coe_lt_coe_iff] at hlt1
    have hev_ψ : ∀ᶠ n in atTop, (t : EReal) < ψ (pSeq n) :=
      hxStar_lim.eventually ((hcl.isOpen_preimage (t : EReal)).mem_nhds hlt2)
    have hlim_rhs : Tendsto (fun n : ℕ ↦ r - ⟪gSeq n, y - pSeq n⟫_ℝ) atTop
        (𝓝 (r - ⟪θ, y - xStar⟫_ℝ)) :=
      tendsto_const_nhds.sub (hg_lim.inner (tendsto_const_nhds.sub hxStar_lim))
    have hev_real : ∀ᶠ n in atTop, t ≤ r - ⟪gSeq n, y - pSeq n⟫_ℝ :=
      hev_ψ.mono fun n hn ↦ by
        have hsub := TauCeti.add_le_of_mem_subdifferential (innerₗ E) (hg_mem n) y
        have hpn_fin : ψ (pSeq n) = ((ψ (pSeq n)).toReal : EReal) :=
          (EReal.coe_toReal (TauCeti.ne_top_of_mem_subdifferential (innerₗ E) (hg_mem n))
            (TauCeti.ne_bot_of_mem_subdifferential (innerₗ E) (hg_mem n))).symm
        rw [hpn_fin, EReal.coe_lt_coe_iff] at hn
        rw [hpn_fin, hy, innerₗ_apply_apply, real_inner_comm, ← EReal.coe_add,
          EReal.coe_le_coe_iff] at hsub
        linarith
    exact not_le_of_gt hlt1 (ge_of_tendsto hlim_rhs hev_real)
  have hx0_fin : ψ x₀ = ((ψ x₀).toReal : EReal) :=
    (EReal.coe_toReal (TauCeti.ne_top_of_mem_subdifferential (innerₗ E) hg₀)
      (TauCeti.ne_bot_of_mem_subdifferential (innerₗ E) hg₀)).symm
  have hxStar_top : ψ xStar ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top _) (hpoint_le x₀ (ψ x₀).toReal hx0_fin)
  have hxStar_fin : ψ xStar = ((ψ xStar).toReal : EReal) :=
    (EReal.coe_toReal hxStar_top (hψ_prop.ne_bot xStar)).symm
  rw [TauCeti.mem_subdifferential_iff]
  refine ⟨hψ_prop.ne_bot xStar, hxStar_top, fun y ↦ ?_⟩
  induction hy : ψ y with
  | bot => exact absurd hy (hψ_prop.ne_bot y)
  | top => exact le_top
  | coe ry =>
    have hle := hpoint_le y ry hy
    rw [hxStar_fin, EReal.coe_le_coe_iff] at hle
    rw [hxStar_fin, innerₗ_apply_apply, real_inner_comm, ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith

/-- Existence and uniqueness of a point `x` with `θ ∈ ∂ψ(x)` on a Hilbert space when `ψ : E → EReal`
is proper, closed, convex, and `lam`-subgradient-strongly-convex on `Set.univ` with respect to `p`
(`0 < lam`) for a dual-norm pair `(p, q)`. -/
theorem existsUnique_mem_subdifferential_of_isSubgradStronglyConvexOn
    {p q : E → ℝ} {lam : ℝ} {ψ : E → EReal}
    (hd : TauCeti.IsDualNormPair p q) (hlam : 0 < lam)
    (hψ_prop : IsProperEReal ψ) (hψ_cl : IsClosedEReal ψ) (hψ_conv : IsConvexEReal ψ)
    (hψ_sc : IsSubgradStronglyConvexOn Set.univ p lam ψ) (θ : E) :
    ∃! x : E, θ ∈ TauCeti.subdifferential (innerₗ E) ψ x := by
  obtain ⟨x, hx⟩ :=
    exists_mem_subdifferential_of_isSubgradStronglyConvexOn hd hlam hψ_prop hψ_cl hψ_conv hψ_sc θ
  refine ⟨x, hx, fun y hy ↦ ?_⟩
  have hmono := inner_sub_subgrad_ge_of_isSubgradStronglyConvexOn
    hψ_sc hd.neg_left (mem_univ y) (mem_univ x) hy hx
  rw [sub_self, inner_zero_left] at hmono
  have hsq : (p (y - x)) ^ 2 ≤ 0 := by nlinarith
  have hp0 : p (y - x) = 0 := sq_eq_zero_iff.1 (le_antisymm hsq (sq_nonneg _))
  exact sub_eq_zero.1 (eq_zero_of_isDualNormPair_left_eq_zero hd hp0)

/-- Global Fréchet differentiability of `(fun θ ↦ (ψ⋆ θ).toReal)` when `ψ : E → EReal` is proper,
closed, convex, and `lam`-subgradient-strongly-convex on `Set.univ` with respect to `p`
(`0 < lam`) for a dual-norm pair `(p, q)` on a Hilbert space. -/
theorem differentiable_toReal_fenchelConjugate_of_isSubgradStronglyConvexOn
    {p q : E → ℝ} {lam : ℝ} {ψ : E → EReal}
    (hd : TauCeti.IsDualNormPair p q) (hlam : 0 < lam)
    (hψ_prop : IsProperEReal ψ) (hψ_cl : IsClosedEReal ψ) (hψ_conv : IsConvexEReal ψ)
    (hψ_sc : IsSubgradStronglyConvexOn Set.univ p lam ψ) :
    Differentiable ℝ (fun θ ↦ (TauCeti.fenchelConjugate (innerₗ E) ψ θ).toReal) := by
  have hex : ∀ θ : E, ∃ x : E, θ ∈ TauCeti.subdifferential (innerₗ E) ψ x :=
    exists_mem_subdifferential_of_isSubgradStronglyConvexOn hd hlam hψ_prop hψ_cl hψ_conv hψ_sc
  choose T hT using hex
  have hT_conj : ∀ θ : E,
      T θ ∈ TauCeti.subdifferential (innerₗ E) (TauCeti.fenchelConjugate (innerₗ E) ψ) θ :=
    fun θ ↦ (mem_subdifferential_iff_mem_subdifferential_fenchelConjugate_of_closed_convex
      hψ_prop hψ_cl hψ_conv).1 (hT θ)
  obtain ⟨Mp, _, hp_le⟩ := norm_le_const_mul_of_isDualNormPair hd.symm
  obtain ⟨Mq, _, hq_le⟩ := dual_norm_le_const_mul_norm hd.symm
  have hT_lip : ∀ θ₁ θ₂ : E, ‖T θ₁ - T θ₂‖ ≤ (Mp * Mq / lam) * ‖θ₁ - θ₂‖ := fun θ₁ θ₂ ↦ by
    have hmono := inner_sub_subgrad_ge_of_isSubgradStronglyConvexOn hψ_sc hd.neg_left
      (mem_univ (T θ₁)) (mem_univ (T θ₂)) (hT θ₁) (hT θ₂)
    have hholder : ⟪θ₁ - θ₂, T θ₁ - T θ₂⟫_ℝ ≤ q (θ₁ - θ₂) * p (T θ₁ - T θ₂) := by
      rw [real_inner_comm, mul_comm]
      exact hd.inner_le (T θ₁ - T θ₂) (θ₁ - θ₂)
    have hp_bound : lam * p (T θ₁ - T θ₂) ≤ q (θ₁ - θ₂) := by
      by_cases hp0 : p (T θ₁ - T θ₂) = 0
      · rw [hp0, mul_zero]; exact hd.nonneg_right _
      · have hp_pos : 0 < p (T θ₁ - T θ₂) :=
          lt_of_le_of_ne (hd.nonneg_left _) (Ne.symm hp0)
        exact le_of_mul_le_mul_right (by nlinarith) hp_pos
    have h1 : ‖T θ₁ - T θ₂‖ ≤ Mp * p (T θ₁ - T θ₂) := hp_le _
    have h2 : q (θ₁ - θ₂) ≤ Mq * ‖θ₁ - θ₂‖ := hq_le _
    calc ‖T θ₁ - T θ₂‖ ≤ Mp * p (T θ₁ - T θ₂) := h1
      _ ≤ Mp * (q (θ₁ - θ₂) / lam) := by
          gcongr; exact (le_div_iff₀ hlam).2 (by linarith)
      _ ≤ Mp * (Mq * ‖θ₁ - θ₂‖ / lam) := by gcongr
      _ = (Mp * Mq / lam) * ‖θ₁ - θ₂‖ := by ring
  have hT_cont : Continuous T :=
    (LipschitzWith.of_dist_le_mul (K := ⟨Mp * Mq / lam, by positivity⟩) fun θ₁ θ₂ ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      change ‖T θ₁ - T θ₂‖ ≤ (Mp * Mq / lam) * ‖θ₁ - θ₂‖
      exact hT_lip θ₁ θ₂).continuous
  intro θ
  exact (TauCeti.hasGradientAt_toReal_of_continuousAt_subgradient hT_cont.continuousAt
    (Eventually.of_forall hT_conj)).differentiableAt

/-- **Strong convexity to conjugate smoothness** for extended-real `ψ : E → EReal` without a
priori smoothness/differentiability assumptions on the conjugate: if `ψ` is proper, closed, convex,
and `lam`-subgradient-strongly-convex on `Set.univ` with respect to `p` (`0 < lam`), then
`θ ↦ (ψ⋆ θ).toReal` is `(1 / lam)`-smooth with respect to `q` on `E`. -/
theorem isSmoothWrt_toReal_fenchelConjugate_of_isSubgradStronglyConvexOn
    {p q : E → ℝ} {lam : ℝ} {ψ : E → EReal}
    (hd : TauCeti.IsDualNormPair p q) (hlam : 0 < lam)
    (hψ_prop : IsProperEReal ψ) (hψ_cl : IsClosedEReal ψ) (hψ_conv : IsConvexEReal ψ)
    (hψ_sc : IsSubgradStronglyConvexOn Set.univ p lam ψ) :
    TauCeti.IsSmoothWrt Set.univ q (1 / lam)
      (fun θ ↦ (TauCeti.fenchelConjugate (innerₗ E) ψ θ).toReal) := by
  have hfin := fenchelConjugate_ne_bot_and_ne_top_of_isSubgradStronglyConvexOn
    hd hlam hψ_prop hψ_cl hψ_conv hψ_sc
  have hdiff := differentiable_toReal_fenchelConjugate_of_isSubgradStronglyConvexOn
    hd hlam hψ_prop hψ_cl hψ_conv hψ_sc
  exact isSmoothWrt_of_isSubgradStronglyConvexOn_univ hd hlam hψ_prop hψ_cl hψ_conv hψ_sc
    (fun θ ↦ EReal.coe_toReal (hfin θ).2 (hfin θ).1) hdiff

/-- **Complete extended-real Fenchel duality** (`\label{thm:duality}`): for a proper, closed,
convex function `ψ : E → EReal` on a Hilbert space and dual-norm pair `(p, q)` (`0 < lam`), `ψ`
is `lam`-subgradient-strongly-convex on `Set.univ` with respect to `p` if and only if `ψ⋆` is
everywhere finite and `θ ↦ (ψ⋆ θ).toReal` is `(1 / lam)`-smooth with respect to `q` on `E`. -/
theorem isSubgradStronglyConvexOn_iff_isSmoothWrt_toReal_fenchelConjugate
    {p q : E → ℝ} {lam : ℝ} {ψ : E → EReal}
    (hd : TauCeti.IsDualNormPair p q) (hlam : 0 < lam)
    (hψ_prop : IsProperEReal ψ) (hψ_cl : IsClosedEReal ψ) (hψ_conv : IsConvexEReal ψ) :
    IsSubgradStronglyConvexOn Set.univ p lam ψ ↔
      (∀ θ, TauCeti.fenchelConjugate (innerₗ E) ψ θ ≠ ⊥ ∧
          TauCeti.fenchelConjugate (innerₗ E) ψ θ ≠ ⊤) ∧
        TauCeti.IsSmoothWrt Set.univ q (1 / lam)
          (fun θ ↦ (TauCeti.fenchelConjugate (innerₗ E) ψ θ).toReal) := by
  constructor
  · intro hsc
    exact ⟨fenchelConjugate_ne_bot_and_ne_top_of_isSubgradStronglyConvexOn
      hd hlam hψ_prop hψ_cl hψ_conv hsc,
      isSmoothWrt_toReal_fenchelConjugate_of_isSubgradStronglyConvexOn
        hd hlam hψ_prop hψ_cl hψ_conv hsc⟩
  · rintro ⟨hfin, hsm⟩
    exact isSubgradStronglyConvexOn_of_isSmoothWrt_fenchelConjugate
      hd hlam hψ_prop hψ_cl hψ_conv (fun θ ↦ EReal.coe_toReal (hfin θ).2 (hfin θ).1) hsm

end DualityTheorems

/-! ### Non-vacuity and separation witnesses -/

section Witnesses
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]

/-- Positive and negative witnesses for `Papers.«arxiv-2306.00201».IsSubgradStronglyConvexOn`
on any nontrivial real inner product space `E`. -/
theorem exists_isSubgradStronglyConvexOn_and_not :
    (∃ f : E → EReal, IsProperEReal f ∧ IsClosedEReal f ∧ IsConvexEReal f ∧
      IsSubgradStronglyConvexOn Set.univ norm 1 f) ∧
    (∃ f : E → EReal, IsProperEReal f ∧ IsClosedEReal f ∧ IsConvexEReal f ∧
      ¬ IsSubgradStronglyConvexOn Set.univ norm 1 f) := by
  refine ⟨⟨fun x ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal), isProperEReal_coe _, ?_, ?_, ?_⟩,
    ⟨fun _ ↦ (0 : EReal), isProperEReal_coe _, ?_, ?_, ?_⟩⟩
  · exact isClosedEReal_coe_iff.2
      ((continuous_const.mul (continuous_norm.pow 2)).lowerSemicontinuous)
  · rw [isConvexEReal_coe_iff]
    exact ((convexOn_univ_iff_bregmanDivergence_nonneg
      (fun x ↦ (hasFDerivAt_half_norm_sq x).differentiableAt)).2 fun x y ↦ by
        rw [bregmanDivergence_half_norm_sq]; positivity)
  · have hsc : TauCeti.IsStronglyConvexWrt Set.univ (norm : E → ℝ) 1
        (fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) := by
      rw [TauCeti.isStronglyConvexWrt_iff_bregmanDivergence_ge convex_univ
        (fun c v ↦ by rw [norm_smul, Real.norm_eq_abs])
        (fun x _ ↦ (hasFDerivAt_half_norm_sq x).differentiableAt)]
      intro _ _ _ _; rw [bregmanDivergence_half_norm_sq]
    exact isSubgradStronglyConvexOn_coe_of_isStronglyConvexWrt hsc
  · exact isClosedEReal_coe_iff.2 continuous_const.lowerSemicontinuous
  · exact isConvexEReal_coe_iff.2 (convexOn_const 0 convex_univ)
  · intro h
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    have h0 : (0 : E) ∈ TauCeti.subdifferential (innerₗ E) (fun _ : E ↦ (0 : EReal)) 0 := by
      rw [TauCeti.mem_subdifferential_iff]
      exact ⟨EReal.coe_ne_bot 0, EReal.coe_ne_top 0, fun y ↦ by simp⟩
    have hle := h.2 (mem_univ (0 : E)) (mem_univ v) h0
    rw [inner_zero_left, EReal.coe_zero, add_zero, zero_add, zero_sub, norm_neg,
      ← EReal.coe_zero, EReal.coe_le_coe_iff] at hle
    nlinarith [norm_pos_iff.2 hv]

/-- Non-closedness witness: on any nontrivial real inner product space `E`, the indicator of the
open unit ball is proper and convex but not closed (`¬ IsClosedEReal`). -/
theorem exists_not_isClosedEReal_indicatorEReal :
    ∃ f : E → EReal, IsProperEReal f ∧ IsConvexEReal f ∧ ¬ IsClosedEReal f := by
  refine ⟨indicatorEReal (Metric.ball (0 : E) 1),
    isProperEReal_indicatorEReal_iff.2 ⟨0, Metric.mem_ball_self zero_lt_one⟩,
    isConvexEReal_indicatorEReal_iff.2 (convex_ball 0 1), fun hcl ↦ ?_⟩
  rw [isClosedEReal_indicatorEReal_iff] at hcl
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hmem : (‖v‖⁻¹ • v) ∈ closure (Metric.ball (0 : E) 1) := by
    rw [closure_ball 0 (one_ne_zero), Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg v)), inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
  rw [hcl.closure_eq, Metric.mem_ball, dist_zero_right, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg v)), inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
    at hmem
  linarith

end Witnesses

section HilbertWitnesses
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Concrete non-vacuity witness instantiating
`isSubgradStronglyConvexOn_iff_isSmoothWrt_toReal_fenchelConjugate` on any real Hilbert space `E`
with `(p, q) = (norm, norm)`, `lam = 1`, and `ψ x = (1 / 2) * ‖x‖ ^ 2`. -/
theorem exists_isSubgradStronglyConvexOn_and_isSmoothWrt_fenchelConjugate :
    ∃ (p q : E → ℝ) (lam : ℝ) (ψ : E → EReal),
      TauCeti.IsDualNormPair p q ∧ 0 < lam ∧
      IsProperEReal ψ ∧ IsClosedEReal ψ ∧ IsConvexEReal ψ ∧
      IsSubgradStronglyConvexOn Set.univ p lam ψ ∧
      (∀ θ, TauCeti.fenchelConjugate (innerₗ E) ψ θ ≠ ⊥ ∧
        TauCeti.fenchelConjugate (innerₗ E) ψ θ ≠ ⊤) ∧
      TauCeti.IsSmoothWrt Set.univ q (1 / lam)
        (fun θ ↦ (TauCeti.fenchelConjugate (innerₗ E) ψ θ).toReal) := by
  let ψ : E → EReal := fun x ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal)
  have hprop : IsProperEReal ψ := isProperEReal_coe _
  have hcl : IsClosedEReal ψ := isClosedEReal_coe_iff.2
    ((continuous_const.mul (continuous_norm.pow 2)).lowerSemicontinuous)
  have hconv : IsConvexEReal ψ := isConvexEReal_coe_iff.2
    ((convexOn_univ_iff_bregmanDivergence_nonneg
      (fun x ↦ (hasFDerivAt_half_norm_sq x).differentiableAt)).2 fun x y ↦ by
        rw [bregmanDivergence_half_norm_sq]; positivity)
  have hsc : IsSubgradStronglyConvexOn Set.univ norm 1 ψ :=
    isSubgradStronglyConvexOn_coe_of_isStronglyConvexWrt <| by
      rw [TauCeti.isStronglyConvexWrt_iff_bregmanDivergence_ge convex_univ
        (fun c v ↦ by rw [norm_smul, Real.norm_eq_abs])
        (fun x _ ↦ (hasFDerivAt_half_norm_sq x).differentiableAt)]
      intro _ _ _ _; rw [bregmanDivergence_half_norm_sq]
  exact ⟨norm, norm, 1, ψ, TauCeti.isDualNormPair_norm, zero_lt_one, hprop, hcl, hconv, hsc,
    (isSubgradStronglyConvexOn_iff_isSmoothWrt_toReal_fenchelConjugate
      TauCeti.isDualNormPair_norm zero_lt_one hprop hcl hconv).1 hsc⟩

end HilbertWitnesses

end Papers.arxiv_2306_00201
end
end
