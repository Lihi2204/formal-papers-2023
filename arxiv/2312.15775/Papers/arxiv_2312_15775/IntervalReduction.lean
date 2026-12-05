module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kamila Dębowska, Irina L. Nizhnik,
   "Spectral analysis of self-adjoint first order differential operators with nonlocal
   potentials", arXiv:2312.15775, https://arxiv.org/abs/2312.15775, DOI:
   https://doi.org/10.1007/s11253-025-02542-9. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_15775.FreeMomentum
public import Papers.arxiv_2312_15775.IntervalAlphaSpectral

/-!
# Finite-Interval Rank-One Kernel Decomposition and Single-Potential Reduction

Formalization of Remark `5.2` (rank-one decomposition of the finite-interval Green's kernel
$g(x, y; z)$ relative to the whole-line Green's function $g_z(x - y)$), Theorem `2th2` (domain
equivalence and rank-two bounded self-adjoint difference between $A(v_1, v_2, \alpha)$ and
$A(v_1 + e^{i\alpha} v_2, 0, \alpha)$), and Remark `k5` (symmetrized single-potential operator
$A(v, \alpha)$) from Section 5 of `arXiv:2312.15775v1`.

## Main declarations

* `Papers.«arxiv-2312.15775».unitAlphaEdgeFun`, `Papers.«arxiv-2312.15775».unitAlphaWeight`,
  `Papers.«arxiv-2312.15775».star_unitAlphaWeight_conj`,
  `Papers.«arxiv-2312.15775».unitAlphaGreen_eq_freeGreen_add_rankOne`: Remark `5.2`.
* `Papers.«arxiv-2312.15775».unitNonlocalOp_domain_eq`,
  `Papers.«arxiv-2312.15775».unitNonlocalOp_domain_eq_iff`,
  `Papers.«arxiv-2312.15775».unitDiffOp`, `Papers.«arxiv-2312.15775».isSelfAdjoint_unitDiffOp`,
  `Papers.«arxiv-2312.15775».finrank_range_unitDiffOp_le_two`,
  `Papers.«arxiv-2312.15775».unitNonlocalOp_eq_vadd`: Theorem `2th2`.
* `Papers.«arxiv-2312.15775».unitSingleOp`,
  `Papers.«arxiv-2312.15775».unitSingleOp_eq_unitNonlocalOp_zero`,
  `Papers.«arxiv-2312.15775».mem_unitSingleOp_domain_iff`,
  `Papers.«arxiv-2312.15775».unitSingleOp_apply`: Remark `k5`.

## Source correspondence

* Formalizes `paper_DN_en_05.tex` (`arXiv:2312.15775v1`, Section 5,
  Remark `5.2` lines 994–1013, Theorem `2th2` lines 1029–1057, and Remark `k5` lines 1084–1095).
-/

public section

namespace Papers.arxiv_2312_15775

noncomputable section

open Complex Filter MeasureTheory Set
open scoped InnerProductSpace LinearPMap

private lemma exp_mul_exp_neg (a b : ℂ) : Complex.exp (a * b) * Complex.exp (-a * b) = 1 := by
  rw [← Complex.exp_add]; ring_nf; simp

private lemma star_exp_I_mul (α : ℝ) :
    star (Complex.exp (I * α)) = Complex.exp (-I * α) := by
  rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]

/-! ### Remark 5.2: rank-one decomposition of `unitAlphaGreen` relative to `freeGreen` -/

section Remark52

/-- Boundary-summed free Green's slice `e(x, z) = g_z(x) + g_z(x - 1)` from Remark `5.2`
(`paper_DN_en_05.tex` line 1009). -/
@[expose] def unitAlphaEdgeFun (z : ℂ) (x : ℝ) : ℂ :=
  freeGreen z x + freeGreen z (x - 1)

/-- Definitional unfolding of `unitAlphaEdgeFun`. -/
theorem unitAlphaEdgeFun_def (z : ℂ) (x : ℝ) :
    unitAlphaEdgeFun z x = freeGreen z x + freeGreen z (x - 1) := rfl

/-- Rank-one scalar weight
`w(z, α) = i [ (e^{iz} - e^{-iα})⁻¹ θ(Im z) - (e^{-iz} - e^{iα})⁻¹ θ(-Im z) ]`
from Remark `5.2` (`paper_DN_en_05.tex` line 1009), totalized to `0` on `z.im = 0`. -/
@[expose] def unitAlphaWeight (z : ℂ) (α : ℝ) : ℂ :=
  if 0 < z.im then I / (Complex.exp (I * z) - Complex.exp (-I * α))
  else if z.im < 0 then -I / (Complex.exp (-I * z) - Complex.exp (I * α))
  else 0

/-- Definitional unfolding of `unitAlphaWeight`. -/
theorem unitAlphaWeight_def (z : ℂ) (α : ℝ) :
    unitAlphaWeight z α =
      if 0 < z.im then I / (Complex.exp (I * z) - Complex.exp (-I * α))
      else if z.im < 0 then -I / (Complex.exp (-I * z) - Complex.exp (I * α))
      else 0 := rfl

/-- Conjugate symmetry `star (w(star z, α)) = w(z, α)` (`paper_DN_en_05.tex` line 1010). -/
theorem star_unitAlphaWeight_conj (z : ℂ) (α : ℝ) :
    star (unitAlphaWeight (star z) α) = unitAlphaWeight z α := by
  have hc (w : ℂ) : star (Complex.exp w) = Complex.exp (star w) := by
    simpa only [Complex.star_def] using (Complex.exp_conj w).symm
  rcases lt_trichotomy z.im 0 with hz | hz | hz
  · have hs : 0 < (star z).im := by simp [hz]
    rw [unitAlphaWeight_def, unitAlphaWeight_def]
    simp only [hs, ↓reduceIte, not_lt.2 hz.le, hz]
    rw [star_div₀, show star I = -I from Complex.conj_I, star_sub, hc, hc]
    congr 2 <;> simp [Complex.conj_I]
  · simp [unitAlphaWeight_def, hz]
  · have hs : (star z).im < 0 := by simp [hz]
    rw [unitAlphaWeight_def, unitAlphaWeight_def]
    simp only [not_lt.2 hs.le, hs, hz, ↓reduceIte]
    rw [star_div₀, star_neg, show star I = -I from Complex.conj_I, neg_neg, star_sub, hc, hc]
    congr 2 <;> simp [Complex.conj_I]

private lemma unitAlphaEdgeFun_on_Ioo {z : ℂ} (hz : z.im ≠ 0) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    unitAlphaEdgeFun z x = (if 0 < z.im then I else -I) *
      Complex.exp (-I * z * (x - (if 0 < z.im then (1 : ℂ) else 0))) := by
  rw [unitAlphaEdgeFun_def]
  have hx1 : x - 1 < 0 := by linarith [hx.2]
  have hx0 : ¬ x < 0 := not_lt.2 hx.1.le
  have hx1_gt : ¬ 0 < x - 1 := not_lt.2 hx1.le
  rcases hz.lt_or_gt with hneg | hpos
  · simp [freeGreen_apply_neg hneg, not_lt.2 hneg.le, hx.1, hx1_gt]
  · simp [hpos, hx0, hx1, Complex.ofReal_sub]

/-- **Remark 5.2 rank-one kernel decomposition**: for nonreal `z` and `x, y ∈ (0, 1)` with
`x ≠ y`, the finite-interval Green's kernel `g(x, y; z)` decomposes as both
`g_z(x - y) + e^{-izx} (β(z, α) - i θ(Im z)) e^{izy}` and
`g_z(x - y) + e(x, z) w(z, α) star (e(y, star z))`. -/
theorem unitAlphaGreen_eq_freeGreen_add_rankOne {z : ℂ} (hz : z.im ≠ 0) (α : ℝ)
    {x y : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) (hxy : x ≠ y) :
    unitAlphaGreen z α x y =
        freeGreen z (x - y) +
          Complex.exp (-I * z * x) *
            (unitAlphaBeta z α - I * (if 0 < z.im then (1 : ℂ) else 0)) *
            Complex.exp (I * z * y) ∧
      unitAlphaGreen z α x y =
        freeGreen z (x - y) +
          unitAlphaEdgeFun z x * unitAlphaWeight z α * star (unitAlphaEdgeFun (star z) y) := by
  have hden : Complex.exp (-I * z) - Complex.exp (I * α) ≠ 0 :=
    exp_neg_I_mul_sub_exp_I_mul_ne_zero_of_im_ne_zero hz α
  have hexp_sub : Complex.exp (-I * z * ((x : ℂ) - y)) =
      Complex.exp (-I * z * x) * Complex.exp (I * z * y) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hc (w : ℂ) : star (Complex.exp w) = Complex.exp (star w) := by
    simpa only [Complex.star_def] using (Complex.exp_conj w).symm
  have hfirst : unitAlphaGreen z α x y =
      freeGreen z (x - y) +
        Complex.exp (-I * z * x) *
          (unitAlphaBeta z α - I * (if 0 < z.im then (1 : ℂ) else 0)) *
          Complex.exp (I * z * y) := by
    rw [unitAlphaGreen_def]
    rcases hz.lt_or_gt with hneg | hpos <;> rcases lt_or_gt_of_ne hxy with hlt | hgt
    · have hsub_lt : ¬ 0 < x - y := not_lt.2 (sub_nonpos.2 hlt.le)
      simp only [freeGreen_apply_neg hneg, hsub_lt, not_lt.2 hlt.le, not_lt.2 hneg.le,
        ↓reduceIte, mul_zero, zero_add, sub_zero]
      rw [hexp_sub]; ring
    · have hsub_gt : 0 < x - y := sub_pos.2 hgt
      simp only [freeGreen_apply_neg hneg, hsub_gt, hgt, not_lt.2 hneg.le, ↓reduceIte,
        mul_one, mul_zero, sub_zero]
      rw [Complex.ofReal_sub, hexp_sub]; ring
    · have hsub_lt : x - y < 0 := sub_neg.2 hlt
      simp only [freeGreen_apply_pos hpos, hsub_lt, not_lt.2 hlt.le, hpos, ↓reduceIte,
        mul_zero, zero_add, mul_one]
      rw [Complex.ofReal_sub, hexp_sub]; ring
    · have hsub_nlt : ¬ x - y < 0 := not_lt.2 (sub_nonneg.2 hgt.le)
      simp only [freeGreen_apply_pos hpos, hsub_nlt, hgt, hpos, ↓reduceIte, mul_one, zero_add]
      rw [hexp_sub]; ring
  refine ⟨hfirst, hfirst.trans ?_⟩
  congr 1
  have hstar : (star z).im ≠ 0 := by simp [hz]
  rw [unitAlphaEdgeFun_on_Ioo hz hx, unitAlphaEdgeFun_on_Ioo hstar hy, unitAlphaWeight_def]
  rcases hz.lt_or_gt with hneg | hpos
  · have hspos : 0 < (star z).im := by simp [hneg]
    simp only [not_lt.2 hneg.le, hneg, hspos, ↓reduceIte, sub_zero, mul_zero]
    have hst : star (I * Complex.exp (-I * star z * ((y : ℂ) - 1))) =
        -I * Complex.exp (I * z * ((y : ℂ) - 1)) := by
      rw [star_mul, show star I = -I from Complex.conj_I, hc, mul_comm]
      refine congrArg (-I * ·) (congrArg Complex.exp ?_)
      rw [star_mul, star_mul, star_neg, show star I = -I from Complex.conj_I, neg_neg, star_star,
        star_sub, star_one, Complex.star_def, Complex.conj_ofReal]; ring
    rw [hst, unitAlphaBeta_def]
    have hexp_y : Complex.exp (I * z * ((y : ℂ) - 1)) =
        Complex.exp (-I * z) * Complex.exp (I * z * y) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hexp_y]
    calc Complex.exp (-I * z * x) *
            (I * Complex.exp (-I * z) / (Complex.exp (-I * z) - Complex.exp (I * α))) *
            Complex.exp (I * z * y)
        = (-(I * I)) * I * Complex.exp (-I * z * x) *
            (1 / (Complex.exp (-I * z) - Complex.exp (I * α))) *
            (Complex.exp (-I * z) * Complex.exp (I * z * y)) := by
              rw [Complex.I_mul_I]; ring
      _ = (-I * Complex.exp (-I * z * x)) *
            (-I / (Complex.exp (-I * z) - Complex.exp (I * α))) *
            (-I * (Complex.exp (-I * z) * Complex.exp (I * z * y))) := by ring
  · have hsneg : ¬ 0 < (star z).im := not_lt.2 (by simp [hpos.le])
    simp only [hpos, hsneg, ↓reduceIte, mul_one, sub_zero]
    have hst : star (-I * Complex.exp (-I * star z * y)) = I * Complex.exp (I * z * y) := by
      rw [star_mul, star_neg, show star I = -I from Complex.conj_I, neg_neg, hc, mul_comm]
      refine congrArg (I * ·) (congrArg Complex.exp ?_)
      rw [star_mul, star_mul, star_neg, show star I = -I from Complex.conj_I, neg_neg, star_star,
        Complex.star_def, Complex.conj_ofReal]; ring
    rw [hst]
    have hden2 : Complex.exp (I * z) - Complex.exp (-I * α) ≠ 0 := by
      intro h0
      apply hden
      calc Complex.exp (-I * z) - Complex.exp (I * α)
          = Complex.exp (-I * z) * (Complex.exp (I * α) * Complex.exp (-I * α)) -
              (Complex.exp (I * z) * Complex.exp (-I * z)) * Complex.exp (I * α) := by
                rw [exp_mul_exp_neg I α, exp_mul_exp_neg I z, mul_one, one_mul]
        _ = -(Complex.exp (-I * z) * Complex.exp (I * α)) *
              (Complex.exp (I * z) - Complex.exp (-I * α)) := by ring
        _ = 0 := by rw [h0, mul_zero]
    have hexp_x : Complex.exp (-I * z * ((x : ℂ) - 1)) =
        Complex.exp (-I * z * x) * Complex.exp (I * z) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hexp_x, unitAlphaBeta_def]
    have hmid : I * Complex.exp (-I * z) / (Complex.exp (-I * z) - Complex.exp (I * α)) - I =
        (I * Complex.exp (I * z)) *
          (I / (Complex.exp (I * z) - Complex.exp (-I * α))) * I := by
      have h1 : I * Complex.exp (-I * z) / (Complex.exp (-I * z) - Complex.exp (I * α)) - I =
          (I * Complex.exp (I * α)) / (Complex.exp (-I * z) - Complex.exp (I * α)) := by
        rw [div_sub' hden]; congr 1; ring
      have h2 : (I * Complex.exp (I * z)) *
            (I / (Complex.exp (I * z) - Complex.exp (-I * α))) * I =
          (-I * Complex.exp (I * z)) / (Complex.exp (I * z) - Complex.exp (-I * α)) := by
        calc (I * Complex.exp (I * z)) *
              (I / (Complex.exp (I * z) - Complex.exp (-I * α))) * I
            = ((I * I) * I * Complex.exp (I * z)) /
                (Complex.exp (I * z) - Complex.exp (-I * α)) := by ring
          _ = (-I * Complex.exp (I * z)) / (Complex.exp (I * z) - Complex.exp (-I * α)) := by
                rw [Complex.I_mul_I]; ring
      rw [h1, h2, div_eq_div_iff hden hden2]
      calc I * Complex.exp (I * α) * (Complex.exp (I * z) - Complex.exp (-I * α))
          = I * Complex.exp (I * α) * Complex.exp (I * z) -
              I * (Complex.exp (I * α) * Complex.exp (-I * α)) := by ring
        _ = I * Complex.exp (I * α) * Complex.exp (I * z) -
              I * (Complex.exp (I * z) * Complex.exp (-I * z)) := by
                rw [exp_mul_exp_neg I α, exp_mul_exp_neg I z]
        _ = -I * Complex.exp (I * z) * (Complex.exp (-I * z) - Complex.exp (I * α)) := by ring
    calc Complex.exp (-I * z * x) *
            (I * Complex.exp (-I * z) / (Complex.exp (-I * z) - Complex.exp (I * α)) - I) *
            Complex.exp (I * z * y)
        = Complex.exp (-I * z * x) *
            ((I * Complex.exp (I * z)) *
              (I / (Complex.exp (I * z) - Complex.exp (-I * α))) * I) *
            Complex.exp (I * z * y) := by rw [hmid]
      _ = I * (Complex.exp (-I * z * x) * Complex.exp (I * z)) *
            (I / (Complex.exp (I * z) - Complex.exp (-I * α))) *
            (I * Complex.exp (I * z * y)) := by ring

end Remark52

/-! ### Theorem 2th2 and Remark k5: reduction of two-potential operators to single potential -/

section Reduction

/-- Domain reduction `dom(A(v₁, v₂, α)) = dom(A(v₁ + e^{iα} v₂, 0, α))`. -/
theorem unitNonlocalOp_domain_eq (v₁ v₂ : L2Unit) (α : ℝ) :
    (unitNonlocalOp v₁ v₂ α).domain =
      (unitNonlocalOp (v₁ + Complex.exp (I * α) • v₂) 0 α).domain := by
  ext ψ
  simp only [mem_unitNonlocalOp_domain_iff]
  refine exists_congr fun h ↦ ?_
  have hinner : Complex.exp (I * α) * ⟪v₁ + Complex.exp (I * α) • v₂, ψ⟫_ℂ =
      Complex.exp (I * α) * ⟪v₁, ψ⟫_ℂ + ⟪v₂, ψ⟫_ℂ := by
    rw [inner_add_left, inner_smul_left, ← Complex.star_def, star_exp_I_mul]
    linear_combination ⟪v₂, ψ⟫_ℂ * exp_mul_exp_neg I α
  simp only [inner_zero_left, mul_zero, add_zero, mul_sub]
  rw [← mul_assoc (Complex.exp (I * α)) I ⟪v₁ + Complex.exp (I * α) • v₂, ψ⟫_ℂ,
    mul_comm (Complex.exp (I * α)) I, mul_assoc I, hinner]
  constructor <;> intro heq <;> linear_combination heq

/-- Exact domain equality criterion: `dom(A(v₁, v₂, α)) = dom(A(w₁, w₂, α))` if and only if
`v₁ + e^{iα} v₂ = w₁ + e^{iα} w₂`. -/
theorem unitNonlocalOp_domain_eq_iff (v₁ v₂ w₁ w₂ : L2Unit) (α : ℝ) :
    (unitNonlocalOp v₁ v₂ α).domain = (unitNonlocalOp w₁ w₂ α).domain ↔
      v₁ + Complex.exp (I * α) • v₂ = w₁ + Complex.exp (I * α) • w₂ := by
  rw [unitNonlocalOp_domain_eq v₁ v₂ α, unitNonlocalOp_domain_eq w₁ w₂ α]
  set v : L2Unit := v₁ + Complex.exp (I * α) • v₂
  set w : L2Unit := w₁ + Complex.exp (I * α) • w₂
  constructor
  · intro hdom
    let u : L2Unit := v - w
    have hortho : ∀ ψ ∈ (unitNonlocalOp v 0 α).domain, ⟪ψ, u⟫_ℂ = 0 := by
      intro ψ hψ
      obtain ⟨h1, hv⟩ := (mem_unitNonlocalOp_domain_iff).1 hψ
      obtain ⟨h2, hw⟩ := (mem_unitNonlocalOp_domain_iff).1 (hdom ▸ hψ)
      have hv' : unitTrace1 ⟨ψ, h2⟩ =
          Complex.exp (I * α) * (unitTrace0 ⟨ψ, h2⟩ - I * ⟪v, ψ⟫_ℂ) := by simpa using hv
      have hw' : unitTrace1 ⟨ψ, h2⟩ =
          Complex.exp (I * α) * (unitTrace0 ⟨ψ, h2⟩ - I * ⟪w, ψ⟫_ℂ) := by simpa using hw
      have hdiff : Complex.exp (I * α) * I * ⟪u, ψ⟫_ℂ = 0 := by
        rw [inner_sub_left]; linear_combination hv' - hw'
      exact inner_eq_zero_symm.1 ((mul_eq_zero.1 hdiff).resolve_left
        (mul_ne_zero (Complex.exp_ne_zero _) I_ne_zero))
    have hu_mem : u ∈ ((unitNonlocalOp v 0 α).domain)ᗮ := (Submodule.mem_orthogonal _ u).2 hortho
    have hbot : ((unitNonlocalOp v 0 α).domain)ᗮ = ⊥ :=
      Submodule.topologicalClosure_eq_top_iff.1
        (Submodule.dense_iff_topologicalClosure_eq_top.1 (dense_unitNonlocalOp_domain v 0 α))
    rw [hbot, Submodule.mem_bot] at hu_mem
    exact sub_eq_zero.1 hu_mem
  · intro heq; rw [heq]

/-- Bounded rank-two difference operator
`ψ ↦ (i / 2) e^{-iα} ⟨ψ, v₂⟩_{L²} v₁ - (i / 2) e^{iα} ⟨ψ, v₁⟩_{L²} v₂` representing
`A(v₁, v₂, α) - A(v₁ + e^{iα} v₂, 0, α)`. -/
def unitDiffOp (v₁ v₂ : L2Unit) (α : ℝ) : L2Unit →L[ℂ] L2Unit :=
  ((I / 2 * Complex.exp (-I * α)) • (innerSL ℂ v₂).smulRight v₁) -
    ((I / 2 * Complex.exp (I * α)) • (innerSL ℂ v₁).smulRight v₂)

/-- Definitional unfolding of `unitDiffOp`. -/
theorem unitDiffOp_def (v₁ v₂ : L2Unit) (α : ℝ) :
    unitDiffOp v₁ v₂ α =
      ((I / 2 * Complex.exp (-I * α)) • (innerSL ℂ v₂).smulRight v₁) -
        ((I / 2 * Complex.exp (I * α)) • (innerSL ℂ v₁).smulRight v₂) := by rfl

@[simp, grind =] theorem unitDiffOp_apply (v₁ v₂ : L2Unit) (α : ℝ) (ψ : L2Unit) :
    unitDiffOp v₁ v₂ α ψ =
      (I / 2 * Complex.exp (-I * α) * ⟪v₂, ψ⟫_ℂ) • v₁ -
        (I / 2 * Complex.exp (I * α) * ⟪v₁, ψ⟫_ℂ) • v₂ := by
  rw [unitDiffOp_def]
  simp only [sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    smul_smul]

/-- `unitDiffOp v₁ v₂ α` is a bounded self-adjoint operator on `L²((0, 1); ℂ)`. -/
theorem isSelfAdjoint_unitDiffOp (v₁ v₂ : L2Unit) (α : ℝ) :
    IsSelfAdjoint (unitDiffOp v₁ v₂ α) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro φ ψ
  change ⟪unitDiffOp v₁ v₂ α φ, ψ⟫_ℂ = ⟪φ, unitDiffOp v₁ v₂ α ψ⟫_ℂ
  simp only [unitDiffOp_apply, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    inner_conj_symm φ v₁, inner_conj_symm φ v₂, map_mul, map_div₀, map_ofNat, Complex.conj_I,
    map_neg, ← Complex.exp_conj, Complex.conj_ofReal, neg_neg, neg_mul]
  ring

/-- The range of `unitDiffOp v₁ v₂ α` has dimension at most `2`. -/
theorem finrank_range_unitDiffOp_le_two (v₁ v₂ : L2Unit) (α : ℝ) :
    Module.finrank ℂ (LinearMap.range (unitDiffOp v₁ v₂ α : L2Unit →ₗ[ℂ] L2Unit)) ≤ 2 := by
  classical
  let F : Finset L2Unit := {v₁, v₂}
  let S : Submodule ℂ L2Unit := Submodule.span ℂ (F : Set L2Unit)
  have _ : Module.Finite ℂ S := FiniteDimensional.span_of_finite ℂ F.finite_toSet
  have hle : LinearMap.range (unitDiffOp v₁ v₂ α : L2Unit →ₗ[ℂ] L2Unit) ≤ S := by
    rintro _ ⟨ψ, rfl⟩
    change unitDiffOp v₁ v₂ α ψ ∈ S
    rw [unitDiffOp_apply]
    exact S.sub_mem (S.smul_mem _ (Submodule.subset_span (by simp [F])))
      (S.smul_mem _ (Submodule.subset_span (by simp [F])))
  have hfinS : Module.finrank ℂ S ≤ 2 :=
    (finrank_span_le_card (F : Set L2Unit)).trans (by simpa [F] using Finset.card_le_two)
  exact (Submodule.finrank_mono hle).trans hfinS

/-- Exact pointwise difference formula
`[A(v₁, v₂, α) - A(v₁ + e^{iα} v₂, 0, α)] ψ = unitDiffOp v₁ v₂ α ψ` on the common domain. -/
theorem unitNonlocalOp_sub_unitNonlocalOp_zero (v₁ v₂ : L2Unit) (α : ℝ)
    (ψ : (unitNonlocalOp v₁ v₂ α).domain) :
    unitNonlocalOp v₁ v₂ α ψ -
      unitNonlocalOp (v₁ + Complex.exp (I * α) • v₂) 0 α
        ⟨(ψ : L2Unit), by rw [← unitNonlocalOp_domain_eq]; exact ψ.2⟩ =
      unitDiffOp v₁ v₂ α (ψ : L2Unit) := by
  obtain ⟨hψ1, hbc⟩ := (mem_unitNonlocalOp_domain_iff).1 ψ.2
  let ψH : h1UnitSubmodule := ⟨(ψ : L2Unit), hψ1⟩
  have h1 : unitNonlocalOp v₁ v₂ α ψ = unitMaxOp v₁ v₂ ψH := unitNonlocalOp_apply ψ hψ1
  have hdom' : (ψ : L2Unit) ∈ (unitNonlocalOp (v₁ + Complex.exp (I * α) • v₂) 0 α).domain := by
    rw [← unitNonlocalOp_domain_eq v₁ v₂ α]; exact ψ.2
  have h2 : unitNonlocalOp (v₁ + Complex.exp (I * α) • v₂) 0 α ⟨(ψ : L2Unit), hdom'⟩ =
      unitMaxOp (v₁ + Complex.exp (I * α) • v₂) 0 ψH :=
    unitNonlocalOp_apply ⟨(ψ : L2Unit), hdom'⟩ hψ1
  rw [h1, h2, unitMaxOp_def, unitMaxOp_def, unitDiffOp_apply]
  have hinner : ⟪v₁ + Complex.exp (I * α) • v₂, (ψ : L2Unit)⟫_ℂ =
      ⟪v₁, (ψ : L2Unit)⟫_ℂ + Complex.exp (-I * α) * ⟪v₂, (ψ : L2Unit)⟫_ℂ := by
    rw [inner_add_left, inner_smul_left, ← Complex.star_def, star_exp_I_mul]
  have hcoe1 : (unitTrace0 ψH - I / 2 * ⟪v₁, (ψ : L2Unit)⟫_ℂ) -
        (unitTrace0 ψH - I / 2 * ⟪v₁ + Complex.exp (I * α) • v₂, (ψ : L2Unit)⟫_ℂ) =
      I / 2 * Complex.exp (-I * α) * ⟪v₂, (ψ : L2Unit)⟫_ℂ := by
    rw [hinner]; ring
  have hcoe2 : (unitTrace1 ψH + I / 2 * ⟪v₂, (ψ : L2Unit)⟫_ℂ) -
        Complex.exp (I * α) *
          (unitTrace0 ψH - I / 2 * ⟪v₁ + Complex.exp (I * α) • v₂, (ψ : L2Unit)⟫_ℂ) =
      -(I / 2 * Complex.exp (I * α) * ⟪v₁, (ψ : L2Unit)⟫_ℂ) := by
    rw [hinner]
    linear_combination hbc + (I / 2 * ⟪v₂, (ψ : L2Unit)⟫_ℂ) * exp_mul_exp_neg I α
  have hcollect :
      (I • unitWeakDeriv ψH + (unitTrace0 ψH - I / 2 * ⟪v₁, (ψ : L2Unit)⟫_ℂ) • v₁ +
          (unitTrace1 ψH + I / 2 * ⟪v₂, (ψ : L2Unit)⟫_ℂ) • v₂) -
        (I • unitWeakDeriv ψH +
          (unitTrace0 ψH - I / 2 * ⟪v₁ + Complex.exp (I * α) • v₂, (ψ : L2Unit)⟫_ℂ) •
            (v₁ + Complex.exp (I * α) • v₂) +
          (unitTrace1 ψH + I / 2 * ⟪0, (ψ : L2Unit)⟫_ℂ) • 0) =
        ((unitTrace0 ψH - I / 2 * ⟪v₁, (ψ : L2Unit)⟫_ℂ) -
          (unitTrace0 ψH - I / 2 * ⟪v₁ + Complex.exp (I * α) • v₂, (ψ : L2Unit)⟫_ℂ)) • v₁ +
        ((unitTrace1 ψH + I / 2 * ⟪v₂, (ψ : L2Unit)⟫_ℂ) -
          Complex.exp (I * α) *
            (unitTrace0 ψH - I / 2 * ⟪v₁ + Complex.exp (I * α) • v₂, (ψ : L2Unit)⟫_ℂ)) • v₂ := by
    simp only [inner_zero_left, mul_zero, add_zero, smul_zero]
    module
  rw [hcollect, hcoe1, hcoe2]
  module

/-- Operator-level decomposition
`A(v₁, v₂, α) = unitDiffOp v₁ v₂ α +ᵥ A(v₁ + e^{iα} v₂, 0, α)`. -/
theorem unitNonlocalOp_eq_vadd (v₁ v₂ : L2Unit) (α : ℝ) :
    unitNonlocalOp v₁ v₂ α =
      (unitDiffOp v₁ v₂ α : L2Unit →ₗ[ℂ] L2Unit) +ᵥ
        unitNonlocalOp (v₁ + Complex.exp (I * α) • v₂) 0 α := by
  refine LinearPMap.ext ((unitNonlocalOp_domain_eq v₁ v₂ α).trans
    (LinearPMap.vadd_domain _ _).symm) fun ψ hx hy ↦ ?_
  rw [LinearPMap.vadd_apply]
  have hsub := unitNonlocalOp_sub_unitNonlocalOp_zero v₁ v₂ α ⟨(ψ : L2Unit), hx⟩
  exact eq_add_of_sub_eq hsub

/-- Symmetrized single-potential operator `A(v, α) = A((1 / 2) v, (1 / 2) e^{-iα} v, α)`. -/
def unitSingleOp (v : L2Unit) (α : ℝ) : L2Unit →ₗ.[ℂ] L2Unit :=
  unitNonlocalOp ((1 / 2 : ℂ) • v) (((1 / 2 : ℂ) * Complex.exp (-I * α)) • v) α

/-- Definitional unfolding of `unitSingleOp`. -/
theorem unitSingleOp_def (v : L2Unit) (α : ℝ) :
    unitSingleOp v α =
      unitNonlocalOp ((1 / 2 : ℂ) • v) (((1 / 2 : ℂ) * Complex.exp (-I * α)) • v) α := by rfl

/-- `unitSingleOp v α` coincides with `unitNonlocalOp v 0 α`. -/
theorem unitSingleOp_eq_unitNonlocalOp_zero (v : L2Unit) (α : ℝ) :
    unitSingleOp v α = unitNonlocalOp v 0 α := by
  have hexp := exp_mul_exp_neg I α
  have hv : (1 / 2 : ℂ) • v + Complex.exp (I * α) • (((1 / 2 : ℂ) * Complex.exp (-I * α)) • v) =
      v := by
    rw [smul_smul, ← add_smul]
    calc ((1 / 2 : ℂ) + Complex.exp (I * α) * ((1 / 2 : ℂ) * Complex.exp (-I * α))) • v
        = ((1 / 2 : ℂ) + (1 / 2 : ℂ) * (Complex.exp (I * α) * Complex.exp (-I * α))) • v := by
          congr 1; ring
      _ = v := by rw [hexp]; norm_num
  have hdiff : unitDiffOp ((1 / 2 : ℂ) • v) (((1 / 2 : ℂ) * Complex.exp (-I * α)) • v) α = 0 := by
    ext1 ψ
    rw [unitDiffOp_apply, zero_apply]
    simp only [inner_smul_left, ← Complex.star_def, map_mul, star_div₀, star_one, star_ofNat]
    have hstar : star (Complex.exp (-I * α)) = Complex.exp (I * α) := by
      rw [Complex.star_def, ← Complex.exp_conj]; simp [Complex.conj_I]
    rw [hstar, smul_smul, smul_smul, ← sub_smul]
    have hcoef : I / 2 * Complex.exp (-I * α) * (1 / 2 * Complex.exp (I * α) * ⟪v, ψ⟫_ℂ) *
          (1 / 2) -
        I / 2 * Complex.exp (I * α) * ((1 / 2 : ℂ) * ⟪v, ψ⟫_ℂ) *
          ((1 / 2 : ℂ) * Complex.exp (-I * α)) = 0 := by
      linear_combination (I / 8 * ⟪v, ψ⟫_ℂ - I / 8 * ⟪v, ψ⟫_ℂ) * hexp
    rw [hcoef, zero_smul]
  rw [unitSingleOp_def, unitNonlocalOp_eq_vadd, hv, hdiff]
  refine LinearPMap.ext (LinearPMap.vadd_domain _ _) fun x hx hx' ↦ ?_
  rw [LinearPMap.vadd_apply]
  simp only [ContinuousLinearMap.toLinearMap_zero, LinearMap.zero_apply, zero_add]

private lemma unitSingle_bc_iff (e1 e2 t0 t1 v : ℂ) (he : e1 * e2 = 1) :
    I * e2 * t1 - I * t0 = v ↔ t1 = e1 * (t0 - I * v) := by
  constructor
  · intro h
    calc t1 = -(I * I) * (e1 * e2) * t1 := by rw [he, Complex.I_mul_I]; ring
      _ = -(I * e1) * (I * e2 * t1) := by ring
      _ = -(I * e1) * (v + I * t0) := by rw [← h]; ring
      _ = e1 * (t0 - I * v) := by
            calc -(I * e1) * (v + I * t0) = -(I * I) * e1 * t0 - I * e1 * v := by ring
              _ = e1 * (t0 - I * v) := by rw [Complex.I_mul_I]; ring
  · intro h
    rw [h]
    calc I * e2 * (e1 * (t0 - I * v)) - I * t0
        = I * (e1 * e2) * t0 - (I * I) * (e1 * e2) * v - I * t0 := by ring
      _ = v := by rw [he, Complex.I_mul_I]; ring

/-- Explicit boundary condition `i e^{-iα} ψ(1) - i ψ(0) = ⟨ψ, v⟩_{L²}` for `unitSingleOp v α`. -/
theorem mem_unitSingleOp_domain_iff (v : L2Unit) (α : ℝ) (ψ : L2Unit) :
    ψ ∈ (unitSingleOp v α).domain ↔
      ∃ h : ψ ∈ h1UnitSubmodule,
        I * Complex.exp (-I * α) * unitTrace1 ⟨ψ, h⟩ - I * unitTrace0 ⟨ψ, h⟩ = ⟪v, ψ⟫_ℂ := by
  rw [unitSingleOp_eq_unitNonlocalOp_zero, mem_unitNonlocalOp_domain_iff]
  refine exists_congr fun h ↦ ?_
  rw [inner_zero_left, mul_zero, add_zero]
  exact (unitSingle_bc_iff (Complex.exp (I * α)) (Complex.exp (-I * α))
    (unitTrace0 ⟨ψ, h⟩) (unitTrace1 ⟨ψ, h⟩) ⟪v, ψ⟫_ℂ (exp_mul_exp_neg I α)).symm

/-- Explicit operator action `A(v, α) ψ = i ψ' + (1 / 2) (ψ(0) + e^{-iα} ψ(1)) v`. -/
theorem unitSingleOp_apply (v : L2Unit) (α : ℝ) (ψ : (unitSingleOp v α).domain)
    (hψ : (ψ : L2Unit) ∈ h1UnitSubmodule) :
    unitSingleOp v α ψ =
      I • unitWeakDeriv ⟨(ψ : L2Unit), hψ⟩ +
        ((1 / 2 : ℂ) *
          (unitTrace0 ⟨(ψ : L2Unit), hψ⟩ +
            Complex.exp (-I * α) * unitTrace1 ⟨(ψ : L2Unit), hψ⟩)) • v := by
  obtain ⟨_, hbc⟩ := (mem_unitSingleOp_domain_iff v α (ψ : L2Unit)).1 ψ.2
  have heq := unitSingleOp_eq_unitNonlocalOp_zero v α
  have hdom : (ψ : L2Unit) ∈ (unitNonlocalOp v 0 α).domain := by rw [← heq]; exact ψ.2
  have hval : unitSingleOp v α ψ = unitNonlocalOp v 0 α ⟨(ψ : L2Unit), hdom⟩ :=
    (LinearPMap.ext_iff.1 heq).2 (x := (ψ : L2Unit)) (hf := ψ.2) (hg := hdom)
  rw [hval, unitNonlocalOp_apply ⟨(ψ : L2Unit), hdom⟩ hψ, unitMaxOp_def]
  simp only [inner_zero_left, mul_zero, add_zero, smul_zero]
  congr 2
  rw [← hbc]
  calc unitTrace0 ⟨(ψ : L2Unit), hψ⟩ -
        I / 2 * (I * Complex.exp (-I * α) * unitTrace1 ⟨(ψ : L2Unit), hψ⟩ -
          I * unitTrace0 ⟨(ψ : L2Unit), hψ⟩)
      = (1 + (I * I) / 2) * unitTrace0 ⟨(ψ : L2Unit), hψ⟩ -
          (I * I) / 2 * Complex.exp (-I * α) * unitTrace1 ⟨(ψ : L2Unit), hψ⟩ := by ring
    _ = 1 / 2 * (unitTrace0 ⟨(ψ : L2Unit), hψ⟩ +
          Complex.exp (-I * α) * unitTrace1 ⟨(ψ : L2Unit), hψ⟩) := by
        rw [Complex.I_mul_I]; ring

end Reduction

end

end Papers.arxiv_2312_15775
