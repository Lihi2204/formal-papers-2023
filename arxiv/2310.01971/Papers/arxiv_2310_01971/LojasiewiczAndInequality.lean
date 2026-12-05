module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ellen H. Fukuda, Kosuke Okabe, "A
   second-order sequential optimality condition for nonlinear second-order cone programming
   problems", arXiv:2310.01971, https://arxiv.org/abs/2310.01971, DOI:
   https://doi.org/10.1007/s10589-025-00649-0. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_01971.Problem
public import PaperLib.Optimization.VariationalAnalysis.LorentzSubdiff

/-!
# Generalized Łojasiewicz Inequality and Second-Order Projection Subdifferential Bounds

Formalization of Section 4.2 (Definition 4.4, Lemma 4.5, Assumption 4.6, and Lemma 4.7)
of Fukuda and Okabe (`arXiv:2310.01971`): generalized Łojasiewicz inequality (Definition 4.4),
penalty
multiplier decay (Lemma 4.5), bounded exterior multipliers (Assumption 4.6), per-cone projection
inequalities, and Lemma 4.7 (both unconditionally via Schur-complement parameters
and with the paper's explicit parameters via `Matrix.posSemidef_socArrowBlock`).

## Main declarations

In `Papers.arxiv_2310_01971`:
- `HasGeneralizedLojasiewiczAt`, `hasGeneralizedLojasiewiczAt_def`,
  `hasGeneralizedLojasiewiczAt_iff`.
- `SocpProblem.tendsto_mult_sq_div_penalty_of_hasGeneralizedLojasiewiczAt`,
  `SocpProblem.HasBoundedExteriorMultAt`, `SocpProblem.HasLojasiewiczOrBoundedBoundaryMult`.
- `proj_zero_le_proj_zero_of_sub_mem`, `mul_proj_neg_zero_le_proj_sub_smul_zero`,
  `posSemidef_akkt2_exterior_paperParams`, `dotProduct_akkt2_exterior_paperParams_nonneg`,
  `exteriorConePenaltyResidual`, `paperBoundaryPhi`, `paperBoundaryGamma`.
- `SocpProblem.exists_secondOrder_projSubdiff_bound_of_mul`,
  `SocpProblem.exists_secondOrder_projSubdiff_bound`,
  `SocpProblem.exists_secondOrder_paperParams_of_decay`,
  `SocpProblem.exists_secondOrder_paperParams_of_assumption`.

## Source correspondence

Anchored to `main.tex`: Lemma 4.3 (591–623, in
`LorentzProjection.lean`), Definition 4.4 (626–634), Lemma 4.5 (636–676),
Assumption 4.6 (680–691), Lemma 4.7 (699–992).

## Formalization notes

None (`exists_secondOrder_projSubdiff_bound` drops Assumption 4.6 via Schur-complement
parameters; `exists_secondOrder_paperParams_of_assumption` makes explicit the positive penalty and
Lagrangian gradient decay assumptions used when invoking Lemma 4.5).
-/

@[expose] public section

namespace Papers.arxiv_2310_01971

open Filter Set Matrix Optimization ProperCone VariationalAnalysis
open scoped Topology BigOperators InnerProductSpace Pointwise

/-! ### 1. Generalized Łojasiewicz Inequality (Definition 4.4) -/

section Lojasiewicz

/-- A scalar function `Q : ℝ^n → ℝ` satisfies the generalized Łojasiewicz inequality at `xStar`
if there exist `δ > 0` and `ϑ : ℝ^n → ℝ` with `ϑ x → 0` as `x → xStar` such that
`|Q x - Q xStar| ≤ ϑ x * ‖gradient Q x‖` for all `x ∈ Metric.ball xStar δ`. -/
def HasGeneralizedLojasiewiczAt {n : ℕ} (Q : EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ (δ : ℝ) (ϑ : EuclideanSpace ℝ (Fin n) → ℝ), 0 < δ ∧ Tendsto ϑ (𝓝 xStar) (𝓝 0) ∧
    ∀ x ∈ Metric.ball xStar δ, |Q x - Q xStar| ≤ ϑ x * ‖gradient Q x‖

/-- Definitional unfolding of `Papers.arxiv_2310_01971.HasGeneralizedLojasiewiczAt`. -/
theorem hasGeneralizedLojasiewiczAt_def {n : ℕ} (Q : EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) : HasGeneralizedLojasiewiczAt Q xStar =
      (∃ (δ : ℝ) (ϑ : EuclideanSpace ℝ (Fin n) → ℝ), 0 < δ ∧ Tendsto ϑ (𝓝 xStar) (𝓝 0) ∧
        ∀ x ∈ Metric.ball xStar δ, |Q x - Q xStar| ≤ ϑ x * ‖gradient Q x‖) := rfl

@[simp, grind =] theorem hasGeneralizedLojasiewiczAt_iff {n : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) → ℝ) (xStar : EuclideanSpace ℝ (Fin n)) :
    HasGeneralizedLojasiewiczAt Q xStar ↔
      ∃ (δ : ℝ) (ϑ : EuclideanSpace ℝ (Fin n) → ℝ), 0 < δ ∧ Tendsto ϑ (𝓝 xStar) (𝓝 0) ∧
        ∀ x ∈ Metric.ball xStar δ, |Q x - Q xStar| ≤ ϑ x * ‖gradient Q x‖ := Iff.rfl

end Lojasiewicz

/-! ### 2. Per-Cone Projection Monotonicity and Subdifferential Matrix Inequalities -/

section ConeInequalities

private lemma continuous_norm_socTail (m : ℕ) :
    Continuous (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ ‖WithLp.toLp 2 (socTail z.ofLp)‖) :=
  continuous_norm.comp ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun j ↦ PiLp.continuous_apply 2 _ j.succ))

private lemma unit_socTail_dotProduct_self {d : ℕ} {g : EuclideanSpace ℝ (Fin (d + 1))}
    (hr : ‖WithLp.toLp 2 (socTail g.ofLp)‖ ≠ 0) : (‖WithLp.toLp 2 (socTail g.ofLp)‖⁻¹ •
      socTail g.ofLp) ⬝ᵥ (‖WithLp.toLp 2 (socTail g.ofLp)‖⁻¹ • socTail g.ofLp) = 1 := by
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← norm_toLp_socTail_sq g.ofLp]
  field_simp [hr]

private lemma sq_dotProduct_le_of_unit {m : ℕ} {w v : Fin m → ℝ} (hw : w ⬝ᵥ w = 1) :
    (w ⬝ᵥ v) ^ 2 ≤ v ⬝ᵥ v := by
  have hsq := pow_le_pow_left₀ (abs_nonneg _)
    (abs_real_inner_le_norm (WithLp.toLp 2 w) (WithLp.toLp 2 v)) 2
  rw [show ⟪WithLp.toLp 2 w, WithLp.toLp 2 v⟫_ℝ = w ⬝ᵥ v by
      simp [PiLp.inner_apply, dotProduct, mul_comm],
    mul_pow, show ‖WithLp.toLp 2 w‖ ^ 2 = 1 by rw [PiLp.norm_sq_eq_of_L2]; simpa [dotProduct, sq],
    show ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v by rw [PiLp.norm_sq_eq_of_L2]; simp [dotProduct, sq],
    one_mul, sq_abs] at hsq
  exact hsq

private lemma dotProduct_lorentzProjJacobian_neg_mulVec {d : ℕ} (ξ : ℝ) (w₀ : Fin d → ℝ)
    (u : Fin (d + 1) → ℝ) :
    u ⬝ᵥ (lorentzProjJacobian ξ (-w₀) *ᵥ u) = (1 / 2 : ℝ) * (u 0 - w₀ ⬝ᵥ socTail u) ^ 2 +
      ((1 + ξ) / 2) * (socTail u ⬝ᵥ socTail u - (w₀ ⬝ᵥ socTail u) ^ 2) := by
  rw [dotProduct_lorentzProjJacobian_mulVec ξ u]; simp only [neg_dotProduct]; ring

private lemma boundaryPos_dotProduct_mulVec_le {d : ℕ} {g : EuclideanSpace ℝ (Fin (d + 1))}
    (hg0 : 0 < g 0) (hrg : ‖WithLp.toLp 2 (socTail g.ofLp)‖ = g 0)
    {V : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hV : V ∈ euclideanCLMToMatrix (d + 1) (d + 1) ''
      clarkeJacobian (euclideanLorentz d).proj (-g)) (u : Fin (d + 1) → ℝ) :
    ∃ α ∈ Icc (0 : ℝ) 1, u ⬝ᵥ (V *ᵥ u) = (α / 2) *
      (u 0 - (‖WithLp.toLp 2 (socTail g.ofLp)‖⁻¹ • socTail g.ofLp) ⬝ᵥ socTail u) ^ 2 := by
  have hg_ne : g ≠ 0 := fun h0 ↦ by subst h0; exact hg0.false
  obtain ⟨V_clm, hV_mem, rfl⟩ := hV
  have hcl := clarkeJacobian_proj_neg_of_mem_boundaryPos
    (mem_boundaryPos_euclideanLorentz_iff.mpr ⟨hrg, hg_ne⟩)
  dsimp only at hcl; rw [hcl] at hV_mem; rcases hV_mem with ⟨α, hα, rfl⟩
  refine ⟨α, hα, ?_⟩
  rw [map_smul, euclideanCLMToMatrix_lorentzProjJacobianCLM, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul, dotProduct_lorentzProjJacobian_neg_mulVec (-1)]; ring

private lemma dotProduct_lorentzSignature_socBoundaryTilde_sq {d : ℕ}
    {g : EuclideanSpace ℝ (Fin (d + 1))} (hr : ‖WithLp.toLp 2 (socTail g.ofLp)‖ ≠ 0)
    (u : Fin (d + 1) → ℝ) : (socBoundaryTilde g.ofLp ⬝ᵥ (Matrix.lorentzSignature d *ᵥ u)) ^ 2 =
      ‖WithLp.toLp 2 (socTail g.ofLp)‖ ^ 2 *
        (u 0 - (‖WithLp.toLp 2 (socTail g.ofLp)‖⁻¹ • socTail g.ofLp) ⬝ᵥ socTail u) ^ 2 := by
  set r := ‖WithLp.toLp 2 (socTail g.ofLp)‖; set w₀ := r⁻¹ • socTail g.ofLp
  rw [dotProduct_eq_head_add_socTail, socBoundaryTilde_zero, lorentzSignature_mulVec_zero,
    socTail_socBoundaryTilde, socTail_lorentzSignature_mulVec, dotProduct_neg, sub_eq_add_neg,
    show socTail g.ofLp ⬝ᵥ socTail u = r * (w₀ ⬝ᵥ socTail u) by
      have hg : socTail g.ofLp = r • w₀ := by
        dsimp [w₀]; rw [smul_smul, mul_inv_cancel₀ hr, one_smul]
      conv_lhs => rw [hg, smul_dotProduct, smul_eq_mul]]; ring

private lemma vecMulVec_socBoundaryTilde_dotProduct_sq {d : ℕ} (g u : Fin (d + 1) → ℝ) :
    u ⬝ᵥ (Matrix.vecMulVec (Matrix.lorentzSignature d *ᵥ socBoundaryTilde g)
        (Matrix.lorentzSignature d *ᵥ socBoundaryTilde g) *ᵥ u) =
      (socBoundaryTilde g ⬝ᵥ (Matrix.lorentzSignature d *ᵥ u)) ^ 2 := by
  rw [Matrix.vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul, dotProduct_comm u,
    sq, ← Matrix.lorentzSignature_transpose d, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec,
    Matrix.lorentzSignature_transpose]

private lemma quadraticForm_akkt2_cone_sub {d : ℕ} {g : EuclideanSpace ℝ (Fin (d + 1))}
    {V : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} {ρ γ c φ : ℝ} (u : EuclideanSpace ℝ (Fin (d + 1)))
    (hquad : 0 ≤ u.ofLp ⬝ᵥ ((-ρ • V + γ • Matrix.vecMulVec
      (Matrix.lorentzSignature d *ᵥ socBoundaryTilde g.ofLp)
      (Matrix.lorentzSignature d *ᵥ socBoundaryTilde g.ofLp) -
      c • Matrix.lorentzSignature d + φ • 1) *ᵥ u.ofLp)) :
    ρ * (u.ofLp ⬝ᵥ (V *ᵥ u.ofLp)) ≤ -c * (u.ofLp ⬝ᵥ (Matrix.lorentzSignature d *ᵥ u.ofLp)) +
      γ * (socBoundaryTilde g.ofLp ⬝ᵥ (Matrix.lorentzSignature d *ᵥ u.ofLp)) ^ 2 + φ * ‖u‖ ^ 2 := by
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    vecMulVec_socBoundaryTilde_dotProduct_sq,
    show u.ofLp ⬝ᵥ u.ofLp = ‖u‖ ^ 2 by
      rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq, Real.norm_eq_abs]] at hquad
  linarith

private lemma euclideanLorentz_proj_zero_eq_half_max {d : ℕ}
    (z : EuclideanSpace ℝ (Fin (d + 1))) : ((euclideanLorentz d).proj z) 0 =
    (max 0 (z 0 - ‖WithLp.toLp 2 (socTail z.ofLp)‖) +
      max 0 (z 0 + ‖WithLp.toLp 2 (socTail z.ofLp)‖)) / 2 := by
  rw [euclideanLorentz_proj_zero]; have hr : 0 ≤ ‖WithLp.toLp 2 (socTail z.ofLp)‖ := norm_nonneg _
  split_ifs with h1 h2
  · rw [max_eq_right (sub_nonneg.mpr h1), max_eq_right (by linarith)]; ring
  · rw [max_eq_left (by linarith), max_eq_left (by linarith)]; ring
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring

private lemma proj_neg_zero_of_mem_exterior {d : ℕ} {g : EuclideanSpace ℝ (Fin (d + 1))}
    (hg : g ∈ ((euclideanLorentz d : Set (EuclideanSpace ℝ (Fin (d + 1)))) ∪
      -(euclideanLorentz d : Set (EuclideanSpace ℝ (Fin (d + 1)))))ᶜ) :
    ((euclideanLorentz d).proj (-g)) 0 = (‖WithLp.toLp 2 (socTail g.ofLp)‖ - g 0) / 2 := by
  have hext := abs_lt.mp (mem_exterior_euclideanLorentz_iff.mp hg)
  rw [euclideanLorentz_proj_zero_eq_half_max]
  have htail : WithLp.toLp 2 (socTail (-g).ofLp) = -WithLp.toLp 2 (socTail g.ofLp) := by ext j; rfl
  change (max 0 ((-g) 0 - ‖WithLp.toLp 2 (socTail (-g).ofLp)‖) +
    max 0 ((-g) 0 + ‖WithLp.toLp 2 (socTail (-g).ofLp)‖)) / 2 = _
  rw [htail, norm_neg, PiLp.neg_apply, max_eq_left (by linarith), max_eq_right (by linarith)]; ring

private lemma proj_neg_eq_zero_of_le {d : ℕ} {g : EuclideanSpace ℝ (Fin (d + 1))}
    (hg : ‖WithLp.toLp 2 (socTail g.ofLp)‖ ≤ g 0) : (euclideanLorentz d).proj (-g) = 0 := by
  rw [proj_eq_zero_iff, mem_polar_euclideanLorentz_iff]
  have htail : WithLp.toLp 2 (socTail (-g).ofLp) = -WithLp.toLp 2 (socTail g.ofLp) := by ext j; rfl
  change ‖WithLp.toLp 2 (socTail (-g).ofLp)‖ ≤ -((-g) 0)
  rw [htail, norm_neg, PiLp.neg_apply, neg_neg]; exact hg

/-- Monotonicity of the head coordinate of metric projection onto `euclideanLorentz d` with
respect to the Lorentz cone order `y - x ∈ euclideanLorentz d`. -/
theorem proj_zero_le_proj_zero_of_sub_mem {d : ℕ}
    {x y : EuclideanSpace ℝ (Fin (d + 1))} (hxy : y - x ∈ euclideanLorentz d) :
    ((euclideanLorentz d).proj x) 0 ≤ ((euclideanLorentz d).proj y) 0 := by
  rw [euclideanLorentz_proj_zero_eq_half_max, euclideanLorentz_proj_zero_eq_half_max]
  set tx := WithLp.toLp 2 (socTail x.ofLp); set ty := WithLp.toLp 2 (socTail y.ofLp)
  set th := WithLp.toLp 2 (socTail (y - x).ofLp)
  have hmem : ‖th‖ ≤ (y - x) 0 := mem_euclideanLorentz_iff.mp hxy
  have hadd_tail : tx + th = ty := by ext i; simp [tx, ty, th, socTail_apply]
  have hy_sub : ‖ty‖ ≤ ‖tx‖ + ‖th‖ := hadd_tail ▸ norm_add_le tx th
  have hx_sub : ‖tx‖ ≤ ‖ty‖ + ‖th‖ := (show tx = ty - th by rw [← hadd_tail]; abel) ▸
    norm_sub_le ty th
  have hhead : (y - x) 0 = y 0 - x 0 := rfl
  exact div_le_div_of_nonneg_right
    (add_le_add (max_le_max_left 0 (by linarith)) (max_le_max_left 0 (by linarith))) (by norm_num)

/-- For any `ωHat ∈ euclideanLorentz d` and `0 ≤ ρ`, the head coordinate of `proj (ωHat - ρ • g)`
dominates `ρ * (proj (-g)) 0`. -/
theorem mul_proj_neg_zero_le_proj_sub_smul_zero {d : ℕ}
    {ωHat g : EuclideanSpace ℝ (Fin (d + 1))} (hω : ωHat ∈ euclideanLorentz d)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ρ * ((euclideanLorentz d).proj (-g)) 0 ≤ ((euclideanLorentz d).proj (ωHat - ρ • g)) 0 := by
  have hmono := proj_zero_le_proj_zero_of_sub_mem
    ((show (ωHat - ρ • g) - (-(ρ • g)) = ωHat by abel) ▸ hω)
  rw [show (euclideanLorentz d).proj (-(ρ • g)) = ρ • (euclideanLorentz d).proj (-g) by
    rw [← smul_neg]; exact (euclideanLorentz d).proj_smul_of_nonneg hρ (-g),
    PiLp.smul_apply, smul_eq_mul] at hmono; exact hmono

/-- **Exact paper-parameter exterior PSD matrix inequality (`main.tex:835-980`)**:
when `g ∉ K_d ∪ -K_d`, `0 < g 0`, and `g 0 / ‖ḡ‖ ≠ 1 / 2`, setting `ω = ρ • Π_{K_d}(-g)`,
`γ = ρ g₀ / ‖ḡ‖³`, and `φ = ρ (‖ḡ‖ - g₀)² / (g₀ ‖ḡ‖)` yields a positive semidefinite matrix
`-ρ V + γ (Γ g̃)(Γ g̃)ᵀ - (ω₀ / g₀) Γ + φ I`, proved via `Matrix.posSemidef_socArrowBlock`. -/
theorem posSemidef_akkt2_exterior_paperParams {d : ℕ}
    {g : EuclideanSpace ℝ (Fin (d + 1))}
    (hg_ext : g ∈ ((euclideanLorentz d : Set (EuclideanSpace ℝ (Fin (d + 1)))) ∪
      -(euclideanLorentz d : Set (EuclideanSpace ℝ (Fin (d + 1)))))ᶜ)
    (hg0 : 0 < g 0) (hg_half : g 0 / ‖WithLp.toLp 2 (socTail g.ofLp)‖ ≠ 1 / 2)
    {V : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hV : V ∈ euclideanCLMToMatrix (d + 1) (d + 1) ''
      clarkeJacobian (euclideanLorentz d).proj (-g))
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    let r := ‖WithLp.toLp 2 (socTail g.ofLp)‖
    let ω := ρ • (euclideanLorentz d).proj (-g)
    let γ := ρ * g 0 / r ^ 3
    let φ := ρ * (r - g 0) ^ 2 / (g 0 * r)
    let Γ := Matrix.lorentzSignature d
    let gTilde := Γ *ᵥ socBoundaryTilde g.ofLp
    (-ρ • V + γ • Matrix.vecMulVec gTilde gTilde - (ω 0 / g 0) • Γ + φ • 1).PosSemidef := by
  intro r ω γ φ Γ gTilde
  have hr_pos : 0 < r := hg0.trans ((le_abs_self (g 0)).trans_lt
    (mem_exterior_euclideanLorentz_iff.mp hg_ext))
  obtain ⟨V_clm, hV_mem, rfl⟩ := hV
  have hcl := clarkeJacobian_proj_neg_of_mem_exterior hg_ext
  dsimp only at hcl; rw [hcl, Set.mem_singleton_iff] at hV_mem
  have hω0 : ω 0 = ρ * ((r - g 0) / 2) := by
    change ρ * ((euclideanLorentz d).proj (-g)) 0 = _; rw [proj_neg_zero_of_mem_exterior hg_ext]
  have hvec : Matrix.vecMulVec gTilde gTilde =
      (2 * r ^ 2) • lorentzProjJacobian (-1) (-(r⁻¹ • socTail g.ofLp)) := by
    dsimp [gTilde, Γ]
    rw [Matrix.vecMulVec_lorentzSignature_socBoundaryTilde, ← norm_toLp_socTail_sq g.ofLp]
  set t := g 0 / r; set w₀ := r⁻¹ • socTail g.ofLp
  set β := (1 - 2 * t) ^ 2 / t; set ξ := 3 * (1 - t) ^ 2 / t; set b := (1 - 2 * t) • w₀
  have h12 : 1 - 2 * t ≠ 0 := fun h0 ↦ hg_half (by change t = 1 / 2; linarith)
  have hr2g : r - 2 * g 0 ≠ 0 := fun h0 ↦
    h12 (by dsimp [t]; rw [sub_eq_zero] at h0 ⊢; field_simp [hr_pos.ne']; linarith)
  have hMat : -ρ • euclideanCLMToMatrix (d + 1) (d + 1) V_clm +
      γ • Matrix.vecMulVec gTilde gTilde - (ω 0 / g 0) • Γ + φ • 1 =
      (ρ / 2) • Matrix.socArrowBlock β ξ b := by
    rw [hV_mem, euclideanCLMToMatrix_lorentzProjJacobianCLM, hvec, hω0]; ext i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply,
        smul_eq_mul, neg_smul, Γ]
    · simp only [lorentzProjJacobian_zero_zero, Matrix.one_apply_eq,
        lorentzSignature_apply_zero_zero, socArrowBlock_zero_zero]
      dsimp [γ, φ, β, t]; field_simp [hg0.ne', hr_pos.ne']; ring
    · simp only [lorentzProjJacobian_zero_succ, Pi.neg_apply,
        Matrix.one_apply_ne (Fin.succ_ne_zero j').symm, lorentzSignature_apply_zero_succ,
        socArrowBlock_zero_succ, mul_zero, add_zero]
      dsimp [γ, w₀, b, t]; field_simp [hr_pos.ne']; ring
    · simp only [lorentzProjJacobian_succ_zero, Pi.neg_apply,
        Matrix.one_apply_ne (Fin.succ_ne_zero i'), lorentzSignature_apply_succ_zero,
        socArrowBlock_succ_zero, mul_zero, add_zero]
      dsimp [γ, w₀, b, t]; field_simp [hr_pos.ne']; ring
    · simp only [lorentzProjJacobian_succ_succ, Pi.neg_apply, Matrix.one_apply, Fin.succ_inj,
        socArrowBlock_succ_succ]
      dsimp [γ, φ, β, ξ, b, w₀, t]; split_ifs with hij
      · subst hij; rw [lorentzSignature_apply_succ_succ]
        field_simp [hg0.ne', hr_pos.ne', h12, hr2g]; ring
      · rw [lorentzSignature_def, Matrix.diagonal_apply_ne _ (Fin.succ_injective _ |>.ne hij)]
        field_simp [hg0.ne', hr_pos.ne', h12, hr2g]; ring
  rw [hMat]
  have hpsd := Matrix.posSemidef_socArrowBlock (div_pos (sq_pos_of_ne_zero h12)
    (div_pos hg0 hr_pos)) (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (sq_nonneg (1 - t)))
      (div_pos hg0 hr_pos).le) b
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun u ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]; change ((ρ / 2) • Matrix.socArrowBlock β ξ b)ᵀ = _
    rw [Matrix.transpose_smul, Matrix.socArrowBlock_transpose]
  · rw [star_trivial, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg (by linarith)
      (by simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg u)

/-- Quadratic-form version of `posSemidef_akkt2_exterior_paperParams`. -/
theorem dotProduct_akkt2_exterior_paperParams_nonneg {d : ℕ}
    {g : EuclideanSpace ℝ (Fin (d + 1))}
    (hg_ext : g ∈ ((euclideanLorentz d : Set (EuclideanSpace ℝ (Fin (d + 1)))) ∪
      -(euclideanLorentz d : Set (EuclideanSpace ℝ (Fin (d + 1)))))ᶜ)
    (hg0 : 0 < g 0) (hg_half : g 0 / ‖WithLp.toLp 2 (socTail g.ofLp)‖ ≠ 1 / 2)
    {V : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hV : V ∈ euclideanCLMToMatrix (d + 1) (d + 1) ''
      clarkeJacobian (euclideanLorentz d).proj (-g))
    {ρ : ℝ} (hρ : 0 ≤ ρ) (u : Fin (d + 1) → ℝ) :
    let r := ‖WithLp.toLp 2 (socTail g.ofLp)‖
    let ω := ρ • (euclideanLorentz d).proj (-g)
    let γ := ρ * g 0 / r ^ 3
    let φ := ρ * (r - g 0) ^ 2 / (g 0 * r)
    let Γ := Matrix.lorentzSignature d
    let gTilde := Γ *ᵥ socBoundaryTilde g.ofLp
    0 ≤ u ⬝ᵥ ((-ρ • V + γ • Matrix.vecMulVec gTilde gTilde - (ω 0 / g 0) • Γ + φ • 1) *ᵥ u) :=
  by simpa only [star_trivial] using
    (posSemidef_akkt2_exterior_paperParams hg_ext hg0 hg_half hV hρ).dotProduct_mulVec_nonneg u

private lemma dotProduct_akkt2_posHead_schur_nonneg {d : ℕ}
    {g : EuclideanSpace ℝ (Fin (d + 1))}
    (hg0 : 0 < g 0) (hr : 0 < ‖WithLp.toLp 2 (socTail g.ofLp)‖)
    {V : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hV : V ∈ euclideanCLMToMatrix (d + 1) (d + 1) ''
      clarkeJacobian (euclideanLorentz d).proj (-g))
    {ρ φ c : ℝ} (hρ : 0 ≤ ρ) (hφ : 0 < φ)
    (hc : ρ * ((euclideanLorentz d).proj (-g)) 0 / g 0 ≤ c) (u : Fin (d + 1) → ℝ) :
    let r := ‖WithLp.toLp 2 (socTail g.ofLp)‖
    let γ := (ρ + c ^ 2 / φ) / (2 * r ^ 2)
    let Γ := Matrix.lorentzSignature d
    let gTilde := Γ *ᵥ socBoundaryTilde g.ofLp
    0 ≤ u ⬝ᵥ ((-ρ • V + γ • Matrix.vecMulVec gTilde gTilde - c • Γ + φ • 1) *ᵥ u) := by
  intro r γ Γ gTilde; have hr_ne : r ≠ 0 := hr.ne'
  set w₀ := r⁻¹ • socTail g.ofLp; set t := w₀ ⬝ᵥ socTail u; set s := socTail u ⬝ᵥ socTail u - t ^ 2
  have hw₀ : w₀ ⬝ᵥ w₀ = 1 := unit_socTail_dotProduct_self hr_ne
  have hs_nn : 0 ≤ s := sub_nonneg.mpr (sq_dotProduct_le_of_unit hw₀)
  have hc_nn : 0 ≤ c := le_trans (div_nonneg (mul_nonneg hρ ((norm_nonneg _).trans
    (mem_euclideanLorentz_iff.mp ((euclideanLorentz d).proj_mem (-g))))) hg0.le) hc
  have hV_bound : ρ * (u ⬝ᵥ (V *ᵥ u)) ≤ (ρ / 2) * (u 0 - t) ^ 2 + c * s := by
    rcases lt_trichotomy r (g 0) with hrg | hrg | hgr
    · obtain ⟨V_clm, hV_mem, rfl⟩ := hV
      rw [clarkeJacobian_proj_neg_of_mem_interior_self (mem_interior_euclideanLorentz_iff.mpr hrg),
        Set.mem_singleton_iff] at hV_mem
      rw [hV_mem, map_zero, Matrix.zero_mulVec, dotProduct_zero, mul_zero]
      exact add_nonneg (by positivity) (mul_nonneg hc_nn hs_nn)
    · obtain ⟨α, hα, hdot⟩ := boundaryPos_dotProduct_mulVec_le hg0 hrg hV u
      rw [hdot]; change ρ * ((α / 2) * (u 0 - t) ^ 2) ≤ _
      rw [← mul_assoc]
      linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (show α / 2 ≤ 1 / 2 by
        linarith [hα.2]) hρ) (sq_nonneg (u 0 - t)), mul_nonneg hc_nn hs_nn]
    · obtain ⟨V_clm, hV_mem, rfl⟩ := hV
      have hg_ext : g ∈ ((euclideanLorentz d : Set (EuclideanSpace ℝ (Fin (d + 1)))) ∪
          -(euclideanLorentz d : Set (EuclideanSpace ℝ (Fin (d + 1)))))ᶜ :=
        mem_exterior_euclideanLorentz_iff.mpr (by rwa [abs_of_pos hg0])
      have hcl := clarkeJacobian_proj_neg_of_mem_exterior hg_ext
      dsimp only at hcl; rw [hcl, Set.mem_singleton_iff] at hV_mem
      rw [hV_mem, euclideanCLMToMatrix_lorentzProjJacobianCLM,
        dotProduct_lorentzProjJacobian_neg_mulVec (-(g 0 / r)) w₀ u, mul_add, ← mul_assoc]
      have hc' : ρ * ((r - g 0) / 2) / g 0 ≤ c := by
        rwa [proj_neg_zero_of_mem_exterior hg_ext] at hc
      have hslope : (1 + -(g 0 / r)) / 2 ≤ ((r - g 0) / 2) / g 0 := by
        rw [show (1 + -(g 0 / r)) / 2 = ((r - g 0) / 2) / r by field_simp [hr_ne]; ring]
        exact div_le_div_of_nonneg_left (by linarith) hg0 hgr.le
      have hcoeff : ρ * ((1 + -(g 0 / r)) / 2) ≤ c :=
        (mul_le_mul_of_nonneg_left hslope hρ).trans (by ring_nf at hc' ⊢; exact hc')
      linarith [mul_le_mul_of_nonneg_right hcoeff hs_nn]
  simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_sub,
    dotProduct_add, dotProduct_smul, smul_eq_mul,
    show u ⬝ᵥ (Matrix.vecMulVec gTilde gTilde *ᵥ u) = r ^ 2 * (u 0 - t) ^ 2 by
      dsimp [gTilde, Γ]; rw [vecMulVec_socBoundaryTilde_dotProduct_sq,
        dotProduct_lorentzSignature_socBoundaryTilde_sq hr_ne],
    show u ⬝ᵥ (Γ *ᵥ u) = u 0 ^ 2 - (t ^ 2 + s) by
      dsimp [Γ]; rw [dotProduct_eq_head_add_socTail, lorentzSignature_mulVec_zero,
        socTail_lorentzSignature_mulVec, dotProduct_neg]; dsimp [s, t]; ring,
    show u ⬝ᵥ ((1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) *ᵥ u) = u 0 ^ 2 + (t ^ 2 + s) by
      rw [Matrix.one_mulVec, dotProduct_eq_head_add_socTail]; dsimp [s, t]; ring]
  have hγ_cancel : γ * (r ^ 2 * (u 0 - t) ^ 2) = ((ρ + c ^ 2 / φ) / 2) * (u 0 - t) ^ 2 := by
    dsimp [γ]; field_simp [hr_ne]
  have hsq_id : -(ρ / 2 * (u 0 - t) ^ 2 + c * s) + ((ρ + c ^ 2 / φ) / 2) * (u 0 - t) ^ 2 -
      c * (u 0 ^ 2 - (t ^ 2 + s)) + φ * (u 0 ^ 2 + (t ^ 2 + s)) =
      (φ / 2) * ((u 0 + t) - (c / φ) * (u 0 - t)) ^ 2 + (φ / 2) * (u 0 - t) ^ 2 + φ * s := by
    field_simp [hφ.ne']; ring
  linarith [show 0 ≤ (φ / 2) * ((u 0 + t) - (c / φ) * (u 0 - t)) ^ 2 +
    (φ / 2) * (u 0 - t) ^ 2 + φ * s by positivity]

private lemma dotProduct_akkt2_exterior_schur_nonneg {d : ℕ}
    {g : EuclideanSpace ℝ (Fin (d + 1))}
    (hg0 : 0 < g 0) (hgr : g 0 < ‖WithLp.toLp 2 (socTail g.ofLp)‖)
    {V : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hV : V ∈ euclideanCLMToMatrix (d + 1) (d + 1) ''
      clarkeJacobian (euclideanLorentz d).proj (-g))
    {ρ φ c : ℝ} (hρ : 0 ≤ ρ) (hφ : 0 < φ)
    (hc : ρ * ((euclideanLorentz d).proj (-g)) 0 / g 0 ≤ c) (u : Fin (d + 1) → ℝ) :
    let r := ‖WithLp.toLp 2 (socTail g.ofLp)‖
    let γ := (ρ + c ^ 2 / φ) / (2 * r ^ 2)
    let Γ := Matrix.lorentzSignature d
    let gTilde := Γ *ᵥ socBoundaryTilde g.ofLp
    0 ≤ u ⬝ᵥ ((-ρ • V + γ • Matrix.vecMulVec gTilde gTilde - c • Γ + φ • 1) *ᵥ u) :=
  dotProduct_akkt2_posHead_schur_nonneg hg0 (hg0.trans hgr) hV hρ hφ hc u

/-- Exterior cone penalty residual `ρ * (‖ḡ‖ - g₀)²` supported on `(K_d ∪ -K_d)ᶜ`. -/
noncomputable def exteriorConePenaltyResidual {d : ℕ} (ρ : ℝ)
    (g : EuclideanSpace ℝ (Fin (d + 1))) : ℝ := by
  classical exact if g ∈ (euclideanLorentz d : Set _) ∪ -(euclideanLorentz d : Set _) then 0
    else ρ * (‖WithLp.toLp 2 (socTail g.ofLp)‖ - g 0) ^ 2

/-- Definitional unfolding of `exteriorConePenaltyResidual`. -/
theorem exteriorConePenaltyResidual_def {d : ℕ} (ρ : ℝ) (g : EuclideanSpace ℝ (Fin (d + 1)))
    [Decidable (g ∈ (euclideanLorentz d : Set (EuclideanSpace ℝ (Fin (d + 1)))) ∪
      -(euclideanLorentz d : Set (EuclideanSpace ℝ (Fin (d + 1)))))] :
    exteriorConePenaltyResidual ρ g =
      if g ∈ (euclideanLorentz d : Set _) ∪ -(euclideanLorentz d : Set _) then 0
      else ρ * (‖WithLp.toLp 2 (socTail g.ofLp)‖ - g 0) ^ 2 := by
  dsimp only [exteriorConePenaltyResidual]; split_ifs <;> rfl

@[simp, grind =] theorem exteriorConePenaltyResidual_zero {d : ℕ}
    (g : EuclideanSpace ℝ (Fin (d + 1))) : exteriorConePenaltyResidual 0 g = 0 := by
  classical rw [exteriorConePenaltyResidual_def]; simp

/-- Paper boundary parameter `φ` (`main.tex:835`) for penalty `ρ` and constraint value `g`. -/
noncomputable def paperBoundaryPhi {d : ℕ} (ρ : ℝ) (g : EuclideanSpace ℝ (Fin (d + 1))) : ℝ := by
  classical exact if g ∈ (euclideanLorentz d : Set _) ∪ -(euclideanLorentz d : Set _) then 0
    else ρ * (‖WithLp.toLp 2 (socTail g.ofLp)‖ - g 0) ^ 2 /
      (g 0 * ‖WithLp.toLp 2 (socTail g.ofLp)‖)

/-- Definitional unfolding of `paperBoundaryPhi`. -/
theorem paperBoundaryPhi_def {d : ℕ} (ρ : ℝ) (g : EuclideanSpace ℝ (Fin (d + 1)))
    [Decidable (g ∈ (euclideanLorentz d : Set (EuclideanSpace ℝ (Fin (d + 1)))) ∪
      -(euclideanLorentz d : Set (EuclideanSpace ℝ (Fin (d + 1)))))] : paperBoundaryPhi ρ g =
      if g ∈ (euclideanLorentz d : Set _) ∪ -(euclideanLorentz d : Set _) then 0
      else ρ * (‖WithLp.toLp 2 (socTail g.ofLp)‖ - g 0) ^ 2 /
        (g 0 * ‖WithLp.toLp 2 (socTail g.ofLp)‖) := by
  dsimp only [paperBoundaryPhi]; split_ifs <;> rfl

@[simp, grind =] theorem paperBoundaryPhi_zero {d : ℕ}
    (g : EuclideanSpace ℝ (Fin (d + 1))) : paperBoundaryPhi 0 g = 0 := by
  classical rw [paperBoundaryPhi_def]; simp

/-- Unconditional identity expressing `paperBoundaryPhi` via `exteriorConePenaltyResidual`. -/
theorem paperBoundaryPhi_eq_div {d : ℕ} (ρ : ℝ) (g : EuclideanSpace ℝ (Fin (d + 1))) :
    paperBoundaryPhi ρ g = exteriorConePenaltyResidual ρ g /
      (g 0 * ‖WithLp.toLp 2 (socTail g.ofLp)‖) := by
  classical rw [paperBoundaryPhi_def, exteriorConePenaltyResidual_def]; split_ifs <;> simp

/-- Paper boundary parameter `γ` (`main.tex:845`) for penalty `ρ` and constraint value `g`. -/
noncomputable def paperBoundaryGamma {d : ℕ} (ρ : ℝ) (g : EuclideanSpace ℝ (Fin (d + 1))) : ℝ := by
  classical exact if g ∈ interior (euclideanLorentz d : Set _) then 0
    else ρ * g 0 / ‖WithLp.toLp 2 (socTail g.ofLp)‖ ^ 3

/-- Definitional unfolding of `paperBoundaryGamma`. -/
theorem paperBoundaryGamma_def {d : ℕ} (ρ : ℝ) (g : EuclideanSpace ℝ (Fin (d + 1)))
    [Decidable (g ∈ interior (euclideanLorentz d : Set (EuclideanSpace ℝ (Fin (d + 1)))))] :
    paperBoundaryGamma ρ g = if g ∈ interior (euclideanLorentz d : Set _) then 0
      else ρ * g 0 / ‖WithLp.toLp 2 (socTail g.ofLp)‖ ^ 3 := by
  dsimp only [paperBoundaryGamma]; split_ifs <;> rfl

@[simp, grind =] theorem paperBoundaryGamma_zero {d : ℕ}
    (g : EuclideanSpace ℝ (Fin (d + 1))) : paperBoundaryGamma 0 g = 0 := by
  classical rw [paperBoundaryGamma_def]; simp

end ConeInequalities

namespace SocpProblem

section LojasiewiczAndBounded

variable {n p r : ℕ} {d : Fin r → ℕ} (P : SocpProblem n p r d)

/-- **Lemma 4.5 (`main.tex:636-676`)**: if `P` is $C^2$, `xStar` is feasible,
`P.feasibilityMeasure` satisfies the generalized Łojasiewicz inequality at `xStar`, `xSeq → xStar`,
`0 < ρSeq k` eventually, and `P.lagrangianGrad (xSeq k) (μSeq k) (ωSeq k) → 0` for
`μSeq k = ρSeq k • h(xSeq k)` and `ωSeq k i = ρSeq k • Π_{K_i}(-g_i(xSeq k))`, then
`‖μSeq k‖² / ρSeq k → 0`, `(μSeq k j)² / ρSeq k → 0`, `‖ωSeq k i‖² / ρSeq k → 0`, and
`ρSeq k * P.feasibilityMeasure (xSeq k) → 0`. -/
theorem tendsto_mult_sq_div_penalty_of_hasGeneralizedLojasiewiczAt
    (hP : P.IsC2) {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : P.IsFeasible xStar)
    (hLoj : HasGeneralizedLojasiewiczAt P.feasibilityMeasure xStar)
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} {ρSeq : ℕ → ℝ}
    (hx : Tendsto xSeq atTop (𝓝 xStar)) (hρ : ∀ᶠ k in atTop, 0 < ρSeq k)
    (hGrad : Tendsto (fun k ↦ P.lagrangianGrad (xSeq k) (ρSeq k • P.eqCon (xSeq k))
      (fun i ↦ ρSeq k • (euclideanLorentz (d i)).proj (-(P.socCon i (xSeq k)))))
      atTop (𝓝 0)) :
    Tendsto (fun k ↦ ‖ρSeq k • P.eqCon (xSeq k)‖ ^ 2 / ρSeq k) atTop (𝓝 0) ∧
      (∀ j : Fin p,
        Tendsto (fun k ↦ ((ρSeq k • P.eqCon (xSeq k)) j) ^ 2 / ρSeq k) atTop (𝓝 0)) ∧
      (∀ i : Fin r, Tendsto (fun k ↦
        ‖ρSeq k • (euclideanLorentz (d i)).proj (-(P.socCon i (xSeq k)))‖ ^ 2 / ρSeq k)
        atTop (𝓝 0)) ∧
      Tendsto (fun k ↦ ρSeq k * P.feasibilityMeasure (xSeq k)) atTop (𝓝 0) := by
  let μSeq : ℕ → EuclideanSpace ℝ (Fin p) := fun k ↦ ρSeq k • P.eqCon (xSeq k)
  let ωSeq : ℕ → (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1)) :=
    fun k i ↦ ρSeq k • (euclideanLorentz (d i)).proj (-(P.socCon i (xSeq k)))
  have hQStar : P.feasibilityMeasure xStar = 0 :=
    (P.feasibilityMeasure_eq_zero_iff_isFeasible xStar).mpr hxStar
  obtain ⟨δ, ϑ, hδ, hϑ_lim, hϑ_bound⟩ := hLoj
  have hρGrad : ∀ k, ρSeq k • gradient P.feasibilityMeasure (xSeq k) =
      P.lagrangianGrad (xSeq k) (μSeq k) (ωSeq k) - gradient P.obj (xSeq k) := fun k ↦ by
    rw [(P.hasGradientAt_feasibilityMeasure hP (xSeq k)).gradient, P.lagrangianGrad_eq hP,
      smul_sub, ← map_smul, Finset.smul_sum, Finset.sum_congr rfl fun i _ ↦
        (map_smul (fderiv ℝ (P.socCon i) (xSeq k)).adjoint (ρSeq k) _).symm]
    change (fderiv ℝ P.eqCon (xSeq k)).adjoint (μSeq k) - _ = _; abel
  have hgradObj : Continuous (gradient P.obj) := by
    rw [show gradient P.obj = fun x ↦ (InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ P.obj x) by ext x v; rfl]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
      (hP.1.continuous_fderiv (by norm_num))
  have hQ_lim : Tendsto (fun k ↦ ρSeq k * P.feasibilityMeasure (xSeq k)) atTop (𝓝 0) := by
    refine squeeze_zero' (hρ.mono fun k hk ↦ mul_nonneg hk.le (P.feasibilityMeasure_nonneg _)) ?_
      (by simpa only [zero_mul, Function.comp_apply] using
        (hϑ_lim.comp hx).mul (hGrad.sub ((hgradObj.tendsto xStar).comp hx)).norm)
    filter_upwards [hρ, hx.eventually (Metric.ball_mem_nhds xStar hδ)] with k hkρ hkx
    have hQ_abs := hϑ_bound (xSeq k) hkx
    rw [hQStar, sub_zero, abs_of_nonneg (P.feasibilityMeasure_nonneg (xSeq k))] at hQ_abs
    have h1 := mul_le_mul_of_nonneg_left hQ_abs hkρ.le
    rwa [show ρSeq k * (ϑ (xSeq k) * ‖gradient P.feasibilityMeasure (xSeq k)‖) =
        ϑ (xSeq k) * ‖ρSeq k • gradient P.feasibilityMeasure (xSeq k)‖ by
      rw [norm_smul, Real.norm_of_nonneg hkρ.le]; ring, hρGrad k] at h1
  have h2Q_eq : ∀ᶠ k in atTop, 2 * (ρSeq k * P.feasibilityMeasure (xSeq k)) =
      ‖μSeq k‖ ^ 2 / ρSeq k + ∑ i : Fin r, ‖ωSeq k i‖ ^ 2 / ρSeq k := by
    filter_upwards [hρ] with k hkρ; rw [P.feasibilityMeasure_def]
    simp_rw [show ∀ i, ‖ωSeq k i‖ ^ 2 / ρSeq k =
        ρSeq k * ‖(euclideanLorentz (d i)).proj (-(P.socCon i (xSeq k)))‖ ^ 2 from fun i ↦ by
      dsimp [ωSeq]; rw [norm_smul, Real.norm_of_nonneg hkρ.le, mul_pow]; field_simp [hkρ.ne'],
      ← Finset.mul_sum, show ‖μSeq k‖ ^ 2 / ρSeq k = ρSeq k * ‖P.eqCon (xSeq k)‖ ^ 2 by
        dsimp [μSeq]; rw [norm_smul, Real.norm_of_nonneg hkρ.le, mul_pow]; field_simp [hkρ.ne']]
    ring
  have h2Q_lim : Tendsto (fun k ↦ 2 * (ρSeq k * P.feasibilityMeasure (xSeq k))) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hQ_lim
  have hμ_lim : Tendsto (fun k ↦ ‖μSeq k‖ ^ 2 / ρSeq k) atTop (𝓝 0) := by
    refine squeeze_zero' (hρ.mono fun k hkρ ↦ div_nonneg (sq_nonneg _) hkρ.le) ?_ h2Q_lim
    filter_upwards [hρ, h2Q_eq] with k hkρ heq
    linarith [Finset.sum_nonneg (s := Finset.univ)
      fun (i : Fin r) _ ↦ div_nonneg (sq_nonneg ‖ωSeq k i‖) hkρ.le]
  refine ⟨hμ_lim, fun j ↦ squeeze_zero' (hρ.mono fun k hk ↦ div_nonneg (sq_nonneg _) hk.le)
    (hρ.mono fun k hk ↦ div_le_div_of_nonneg_right (by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) (by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (μSeq k) j) 2
      rwa [sq_abs] at h1) hk.le) hμ_lim, fun i ↦ ?_, hQ_lim⟩
  refine squeeze_zero' (hρ.mono fun k hkρ ↦ div_nonneg (sq_nonneg _) hkρ.le) ?_ h2Q_lim
  filter_upwards [hρ, h2Q_eq] with k hkρ heq
  linarith [div_nonneg (sq_nonneg ‖μSeq k‖) hkρ.le,
    Finset.single_le_sum (f := fun i' ↦ ‖ωSeq k i'‖ ^ 2 / ρSeq k)
      (fun i' _ ↦ div_nonneg (sq_nonneg _) hkρ.le) (Finset.mem_univ i)]

/-- **Assumption 4.6(a) (`main.tex:680-691`)**: for every `i ∈ I_B(xStar)`,
`|ωSeq k i 0|` remains bounded over `k` where `g_i(xSeq k) ∉ K_i ∪ -K_i`. -/
def HasBoundedExteriorMultAt (xStar : EuclideanSpace ℝ (Fin n))
    (xSeq : ℕ → EuclideanSpace ℝ (Fin n))
    (ωSeq : ℕ → (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))) : Prop :=
  ∀ i ∈ P.bdPosActiveSet xStar, ∃ C : ℝ, ∀ k, P.socCon i (xSeq k) ∉
    (euclideanLorentz (d i) : Set _) ∪ -(euclideanLorentz (d i) : Set _) → |ωSeq k i 0| ≤ C

/-- Definitional unfolding of `SocpProblem.HasBoundedExteriorMultAt`. -/
theorem hasBoundedExteriorMultAt_def (xStar : EuclideanSpace ℝ (Fin n))
    (xSeq : ℕ → EuclideanSpace ℝ (Fin n))
    (ωSeq : ℕ → (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))) :
    P.HasBoundedExteriorMultAt xStar xSeq ωSeq = (∀ i ∈ P.bdPosActiveSet xStar, ∃ C : ℝ, ∀ k,
      P.socCon i (xSeq k) ∉ (euclideanLorentz (d i) : Set _) ∪ -(euclideanLorentz (d i) : Set _) →
        |ωSeq k i 0| ≤ C) := rfl

@[simp, grind =] theorem hasBoundedExteriorMultAt_iff (xStar : EuclideanSpace ℝ (Fin n))
    (xSeq : ℕ → EuclideanSpace ℝ (Fin n))
    (ωSeq : ℕ → (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))) :
    P.HasBoundedExteriorMultAt xStar xSeq ωSeq ↔ (∀ i ∈ P.bdPosActiveSet xStar, ∃ C : ℝ, ∀ k,
      P.socCon i (xSeq k) ∉ (euclideanLorentz (d i) : Set _) ∪ -(euclideanLorentz (d i) : Set _) →
        |ωSeq k i 0| ≤ C) := Iff.rfl

/-- **Assumption 4.6 (`main.tex:680-691`)**: either `P.feasibilityMeasure`
satisfies the generalized Łojasiewicz inequality at `xStar`, or the penalty boundary multipliers
`ρSeq k • Π_{K_i}(-g_i(xSeq k))` satisfy `HasBoundedExteriorMultAt` on `I_B(xStar)`. -/
def HasLojasiewiczOrBoundedBoundaryMult (xStar : EuclideanSpace ℝ (Fin n)) (ρSeq : ℕ → ℝ)
    (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) : Prop :=
  HasGeneralizedLojasiewiczAt P.feasibilityMeasure xStar ∨ P.HasBoundedExteriorMultAt xStar xSeq
    (fun k i ↦ ρSeq k • (euclideanLorentz (d i)).proj (-(P.socCon i (xSeq k))))

/-- Definitional unfolding of `SocpProblem.HasLojasiewiczOrBoundedBoundaryMult`. -/
theorem hasLojasiewiczOrBoundedBoundaryMult_def (xStar : EuclideanSpace ℝ (Fin n))
    (ρSeq : ℕ → ℝ) (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) :
    P.HasLojasiewiczOrBoundedBoundaryMult xStar ρSeq xSeq =
      (HasGeneralizedLojasiewiczAt P.feasibilityMeasure xStar ∨
        P.HasBoundedExteriorMultAt xStar xSeq
          (fun k i ↦ ρSeq k • (euclideanLorentz (d i)).proj (-(P.socCon i (xSeq k))))) := rfl

@[simp, grind =] theorem hasLojasiewiczOrBoundedBoundaryMult_iff
    (xStar : EuclideanSpace ℝ (Fin n)) (ρSeq : ℕ → ℝ) (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) :
    P.HasLojasiewiczOrBoundedBoundaryMult xStar ρSeq xSeq ↔
      HasGeneralizedLojasiewiczAt P.feasibilityMeasure xStar ∨
        P.HasBoundedExteriorMultAt xStar xSeq
          (fun k i ↦ ρSeq k • (euclideanLorentz (d i)).proj (-(P.socCon i (xSeq k)))) := Iff.rfl

end LojasiewiczAndBounded

/-! ### 3. Crucial Second-Order Matrix Inequality (Lemma 4.7) -/

section SecondOrderInequality

variable {n p r : ℕ} {d : Fin r → ℕ} (P : SocpProblem n p r d)

private lemma dotProduct_sigmaTermAt_mulVec (xStar x : EuclideanSpace ℝ (Fin n))
    (ω : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1)))
    (dVec : EuclideanSpace ℝ (Fin n)) [DecidablePred (· ∈ P.bdPosActiveSet xStar)] :
    dVec.ofLp ⬝ᵥ (P.sigmaTermAt xStar x ω *ᵥ dVec.ofLp) =
      ∑ i : Fin r, if i ∈ P.bdPosActiveSet xStar then
        -(ω i 0 / P.socCon i x 0) * ((fderiv ℝ (P.socCon i) x dVec).ofLp ⬝ᵥ
          (Matrix.lorentzSignature (d i) *ᵥ (fderiv ℝ (P.socCon i) x dVec).ofLp)) else 0 := by
  rw [P.sigmaTermAt_eq, Matrix.neg_mulVec, dotProduct_neg, Matrix.sum_mulVec, dotProduct_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ P.bdPosActiveSet xStar
  · simp only [hi, ↓reduceIte, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, jacobianMatrix_mulVec (P.socCon i) x dVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, jacobianMatrix_mulVec (P.socCon i) x dVec]
    ring
  · simp [hi]

private lemma tendsto_sum_bdPos_mul_norm_fderiv_sq (hP : P.IsC2)
    {xStar : EuclideanSpace ℝ (Fin n)} {xSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    (hx : Tendsto xSeq atTop (𝓝 xStar)) {φ : ℕ → Fin r → ℝ}
    (hφ : ∀ i ∈ P.bdPosActiveSet xStar, Tendsto (fun k ↦ φ k i) atTop (𝓝 0))
    [DecidablePred (· ∈ P.bdPosActiveSet xStar)] :
    Tendsto (fun k ↦ ∑ i : Fin r, if i ∈ P.bdPosActiveSet xStar then
      φ k i * ‖fderiv ℝ (P.socCon i) (xSeq k)‖ ^ 2 else 0) atTop (𝓝 0) := by
  have hsum : Tendsto (fun k ↦ ∑ i : Fin r, if i ∈ P.bdPosActiveSet xStar then
      φ k i * ‖fderiv ℝ (P.socCon i) (xSeq k)‖ ^ 2 else 0) atTop (𝓝 (∑ _ : Fin r, (0 : ℝ))) :=
    tendsto_finsetSum Finset.univ fun i _ ↦ by
      by_cases hi : i ∈ P.bdPosActiveSet xStar
      · simp only [hi, ↓reduceIte]
        have hdf : Tendsto (fun k ↦ ‖fderiv ℝ (P.socCon i) (xSeq k)‖ ^ 2) atTop
            (𝓝 (‖fderiv ℝ (P.socCon i) xStar‖ ^ 2)) :=
          ((((hP.2.2 i).continuous_fderiv (by norm_num)).norm.pow 2).tendsto xStar).comp hx
        simpa only [zero_mul] using (hφ i hi).mul hdf
      · simp only [hi, ↓reduceIte]; exact tendsto_const_nhds
  simpa only [Finset.sum_const_zero] using hsum

private lemma eventually_mem_interior_all (hP : P.IsC2)
    {xStar : EuclideanSpace ℝ (Fin n)} {xSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    (hx : Tendsto xSeq atTop (𝓝 xStar)) : ∀ᶠ k in atTop, ∀ i : Fin r, i ∈ P.intActiveSet xStar →
      P.socCon i (xSeq k) ∈ interior (euclideanLorentz (d i) : Set _) := by
  rw [Filter.eventually_all (ι := Fin r)]; intro i
  by_cases hi : i ∈ P.intActiveSet xStar
  · exact (P.eventually_mem_interior_of_mem_intActiveSet hx hi
      (hP.continuous_socCon i).continuousAt).mono fun k hk _ ↦ hk
  · exact Eventually.of_forall fun k h ↦ absurd h hi

private lemma eventually_pos_and_ne_half_all (hP : P.IsC2)
    {xStar : EuclideanSpace ℝ (Fin n)} {xSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    (hx : Tendsto xSeq atTop (𝓝 xStar)) :
    ∀ᶠ k in atTop, ∀ i : Fin r, i ∈ P.bdPosActiveSet xStar →
      0 < (P.socCon i (xSeq k)) 0 ∧ 0 < ‖WithLp.toLp 2 (socTail (P.socCon i (xSeq k)).ofLp)‖ ∧
        (P.socCon i (xSeq k)) 0 / ‖WithLp.toLp 2 (socTail (P.socCon i (xSeq k)).ofLp)‖ ≠ 1 / 2 := by
  rw [Filter.eventually_all (ι := Fin r)]; intro i
  by_cases hi : i ∈ P.bdPosActiveSet xStar
  · obtain ⟨_, hg0_pos, hr_pos, hstar_eq⟩ := P.pos_head_and_norm_tail_of_mem_bdPosActiveSet hi
    have hg_lim := ((hP.continuous_socCon i).tendsto xStar).comp hx
    have hratio : Tendsto (fun k ↦ P.socCon i (xSeq k) 0 /
        ‖WithLp.toLp 2 (socTail (P.socCon i (xSeq k)).ofLp)‖) atTop (𝓝 1) := by
      have hd := (((PiLp.continuous_apply 2 _ 0).tendsto _).comp hg_lim).div
        (((continuous_norm_socTail (d i)).tendsto _).comp hg_lim) hr_pos.ne'
      rwa [hstar_eq, div_self hg0_pos.ne'] at hd
    exact ((P.eventually_pos_of_mem_bdPosActiveSet hx hi
      (hP.continuous_socCon i).continuousAt).and
      (hratio.eventually (isOpen_ne.mem_nhds (by norm_num)))).mono fun k ⟨⟨h1, h2⟩, h3⟩ _ ↦
      ⟨h1, h2, h3⟩
  · exact Eventually.of_forall fun k h ↦ absurd h hi

private lemma sum_activeSet_projSubdiff_le {xStar x : EuclideanSpace ℝ (Fin n)}
    (hxStar : P.IsFeasible xStar) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {ω : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))}
    {V : (i : Fin r) → Matrix (Fin (d i + 1)) (Fin (d i + 1)) ℝ}
    (hV : ∀ i, V i ∈ euclideanCLMToMatrix (d i + 1) (d i + 1) ''
      clarkeJacobian (euclideanLorentz (d i)).proj (-(P.socCon i x)))
    (hInt : ∀ i ∈ P.intActiveSet xStar, P.socCon i x ∈ interior (euclideanLorentz (d i) : Set _))
    {θ γ φ : Fin r → ℝ} (hθ : ∀ i ∈ P.zeroActiveSet xStar, θ i = ρ)
    (hφ_nn : ∀ i ∈ P.bdPosActiveSet xStar, 0 ≤ φ i)
    (hB : ∀ i ∈ P.bdPosActiveSet xStar, ∀ u : EuclideanSpace ℝ (Fin (d i + 1)),
      ρ * (u.ofLp ⬝ᵥ (V i *ᵥ u.ofLp)) ≤
        -(ω i 0 / P.socCon i x 0) * (u.ofLp ⬝ᵥ (Matrix.lorentzSignature (d i) *ᵥ u.ofLp)) +
          γ i * (socBoundaryTilde (P.socCon i x).ofLp ⬝ᵥ
            (Matrix.lorentzSignature (d i) *ᵥ u.ofLp)) ^ 2 + φ i * ‖u‖ ^ 2)
    [DecidablePred (· ∈ P.zeroActiveSet xStar)] [DecidablePred (· ∈ P.bdPosActiveSet xStar)]
    (dVec : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin r, ρ * ((fderiv ℝ (P.socCon i) x dVec).ofLp ⬝ᵥ
        (V i *ᵥ (fderiv ℝ (P.socCon i) x dVec).ofLp)) ≤
      dVec.ofLp ⬝ᵥ (P.sigmaTermAt xStar x ω *ᵥ dVec.ofLp) +
        ∑ i : Fin r, (if i ∈ P.zeroActiveSet xStar then θ i else 0) *
          ‖fderiv ℝ (P.socCon i) x dVec‖ ^ 2 +
        ∑ i : Fin r, (if i ∈ P.bdPosActiveSet xStar then γ i else 0) *
          (socBoundaryTilde (P.socCon i x).ofLp ⬝ᵥ
            (Matrix.lorentzSignature (d i) *ᵥ (fderiv ℝ (P.socCon i) x dVec).ofLp)) ^ 2 +
        (∑ i : Fin r,
          if i ∈ P.bdPosActiveSet xStar then φ i * ‖fderiv ℝ (P.socCon i) x‖ ^ 2 else 0) *
          ‖dVec‖ ^ 2 := by
  rw [P.dotProduct_sigmaTermAt_mulVec xStar x ω dVec, Finset.sum_mul,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_; set uVec := fderiv ℝ (P.socCon i) x dVec
  rcases P.mem_activeSets_of_isFeasible hxStar i with hi0 | hiB | hiI
  · have hiB : i ∉ P.bdPosActiveSet xStar :=
      Set.disjoint_left.mp (P.zeroActiveSet_disjoint_bdPosActiveSet xStar) hi0
    simp only [hi0, hiB, ↓reduceIte, zero_mul, add_zero, zero_add, hθ i hi0]
    obtain ⟨V_clm, hV_clm, hV_eq⟩ := hV i
    have hle := (inner_nonneg_and_le_norm_sq_of_mem_clarkeJacobian_proj hV_clm uVec).2
    rw [show ⟪uVec, V_clm uVec⟫_ℝ = uVec.ofLp ⬝ᵥ (V i *ᵥ uVec.ofLp) by
      have hV_mul : (V_clm uVec).ofLp = V i *ᵥ uVec.ofLp := by
        rw [← hV_eq, ← ofLp_euclideanCLMToMatrix_symm_apply, LinearEquiv.symm_apply_apply]
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm,
        hV_mul]] at hle
    exact mul_le_mul_of_nonneg_left hle hρ
  · have hi0 : i ∉ P.zeroActiveSet xStar :=
      Set.disjoint_right.mp (P.zeroActiveSet_disjoint_bdPosActiveSet xStar) hiB
    simp only [hi0, hiB, ↓reduceIte, zero_mul, add_zero]
    have h1 := pow_le_pow_left₀ (norm_nonneg _) ((fderiv ℝ (P.socCon i) x).le_opNorm dVec) 2
    rw [mul_pow] at h1
    linarith [hB i hiB uVec,
      mul_le_mul_of_nonneg_left h1 (hφ_nn i hiB) |>.trans_eq (mul_assoc _ _ _).symm]
  · have hi0 : i ∉ P.zeroActiveSet xStar :=
      Set.disjoint_right.mp (P.zeroActiveSet_disjoint_intActiveSet xStar) hiI
    have hiB : i ∉ P.bdPosActiveSet xStar :=
      Set.disjoint_right.mp (P.bdPosActiveSet_disjoint_intActiveSet xStar) hiI
    simp only [hi0, hiB, ↓reduceIte, zero_mul, add_zero]
    obtain ⟨V_clm, hV_clm, hV_eq⟩ := hV i
    rw [clarkeJacobian_proj_neg_of_mem_interior_self (hInt i hiI), Set.mem_singleton_iff] at hV_clm
    rw [hV_clm, map_zero] at hV_eq; rw [← hV_eq, Matrix.zero_mulVec, dotProduct_zero, mul_zero]

private lemma paperParams_cone_ineq {m : ℕ} {g : EuclideanSpace ℝ (Fin (m + 1))}
    (hg0 : 0 < g 0) (hr : 0 < ‖WithLp.toLp 2 (socTail g.ofLp)‖)
    (hhalf : g 0 / ‖WithLp.toLp 2 (socTail g.ofLp)‖ ≠ 1 / 2)
    {V : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hV : V ∈ euclideanCLMToMatrix (m + 1) (m + 1) ''
      clarkeJacobian (euclideanLorentz m).proj (-g))
    {ρ : ℝ} (hρ : 0 ≤ ρ) (u : EuclideanSpace ℝ (Fin (m + 1))) :
    let ω := ρ • (euclideanLorentz m).proj (-g)
    ρ * (u.ofLp ⬝ᵥ (V *ᵥ u.ofLp)) ≤
      -(ω 0 / g 0) * (u.ofLp ⬝ᵥ (Matrix.lorentzSignature m *ᵥ u.ofLp)) +
        paperBoundaryGamma ρ g *
          (socBoundaryTilde g.ofLp ⬝ᵥ (Matrix.lorentzSignature m *ᵥ u.ofLp)) ^ 2 +
        paperBoundaryPhi ρ g * ‖u‖ ^ 2 := by
  classical
  intro ω; set rVal := ‖WithLp.toLp 2 (socTail g.ofLp)‖
  rcases lt_trichotomy rVal (g 0) with hrg | hrg | hgr
  · have hg_int : g ∈ interior (euclideanLorentz m : Set _) :=
      mem_interior_euclideanLorentz_iff.mpr hrg
    obtain ⟨V_clm, hV_clm, hV_eq⟩ := hV
    rw [clarkeJacobian_proj_neg_of_mem_interior_self hg_int, Set.mem_singleton_iff] at hV_clm
    rw [hV_clm, map_zero] at hV_eq
    rw [← hV_eq, Matrix.zero_mulVec, dotProduct_zero, mul_zero,
      show ω 0 = 0 by simp [ω, proj_neg_eq_zero_of_le hrg.le],
      show paperBoundaryGamma ρ g = 0 by rw [paperBoundaryGamma_def]; simp [hg_int],
      show paperBoundaryPhi ρ g = 0 by
        rw [paperBoundaryPhi_def]; simp [interior_subset hg_int]]; simp
  · have hg_ne : g ≠ 0 := fun h0 ↦ by subst h0; exact hg0.false
    have hg_bd := mem_boundaryPos_euclideanLorentz_iff.mpr ⟨hrg, hg_ne⟩
    have hγ_eq : paperBoundaryGamma ρ g = ρ / rVal ^ 2 := by
      rw [paperBoundaryGamma_def, ite_eq_right (fun ha ↦ absurd ha
        (mem_boundaryPos_iff.mp hg_bd).2.2)]
      change ρ * g 0 / rVal ^ 3 = ρ / rVal ^ 2; rw [← hrg]; field_simp [hr.ne']
    obtain ⟨α, hα, hdotV⟩ := boundaryPos_dotProduct_mulVec_le hg0 hrg hV u.ofLp
    rw [show ω 0 = 0 by simp [ω, proj_neg_eq_zero_of_le hrg.le],
      show paperBoundaryPhi ρ g = 0 by
        rw [paperBoundaryPhi_def]; simp [(mem_boundaryPos_iff.mp hg_bd).1], hγ_eq, hdotV,
      dotProduct_lorentzSignature_socBoundaryTilde_sq hr.ne' u.ofLp]
    simp only [zero_div, neg_zero, zero_mul, zero_add, add_zero]
    set w₀ := rVal⁻¹ • socTail g.ofLp
    rw [show (ρ / rVal ^ 2) * (rVal ^ 2 * (u.ofLp 0 - w₀ ⬝ᵥ socTail u.ofLp) ^ 2) =
        ρ * (u.ofLp 0 - w₀ ⬝ᵥ socTail u.ofLp) ^ 2 by field_simp [hr.ne'], ← mul_assoc]
    have hα2 : ρ * (α / 2) ≤ ρ * 1 := mul_le_mul_of_nonneg_left (by linarith [hα.2]) hρ
    rw [mul_one] at hα2; exact mul_le_mul_of_nonneg_right hα2 (sq_nonneg _)
  · have hg_ext : g ∈ ((euclideanLorentz m : Set _) ∪ -(euclideanLorentz m : Set _))ᶜ :=
      mem_exterior_euclideanLorentz_iff.mpr (by rwa [abs_of_pos hg0])
    have hγ_eq : paperBoundaryGamma ρ g = ρ * g 0 / rVal ^ 3 := by
      rw [paperBoundaryGamma_def, ite_eq_right (fun hm ↦ hg_ext (Or.inl (interior_subset hm)))]
    have hφ_eq : paperBoundaryPhi ρ g = ρ * (rVal - g 0) ^ 2 / (g 0 * rVal) := by
      rw [paperBoundaryPhi_def, ite_eq_right (fun ha ↦ absurd ha hg_ext)]
    have hquad := dotProduct_akkt2_exterior_paperParams_nonneg hg_ext hg0 hhalf hV hρ u.ofLp
    dsimp only at hquad; rw [← hγ_eq, ← hφ_eq] at hquad
    exact quadraticForm_akkt2_cone_sub u hquad

/-- **Unconditional generalized Lemma 4.7 for arbitrary multipliers**:
for any `C^2` SOCP, feasible `xStar`, `xSeq → xStar`, eventually nonnegative `ρSeq`, Clarke
subgradients `VSeq k i ∈ ∂Π_{K_i}(-g_i(xSeq k))`, and multipliers `ωSeq k i` satisfying
`ρSeq k * (Π_{K_i}(-g_i(xSeq k)))_0 ≤ (ωSeq k i)_0` on `I_B(xStar)`, there exist
`θSeq`, `γSeq`, and `δSeq ≥ 0` with `δSeq → 0` satisfying the second-order projection
subdifferential inequality without any Łojasiewicz or boundedness assumptions. -/
theorem exists_secondOrder_projSubdiff_bound_of_mul
    (hP : P.IsC2) {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : P.IsFeasible xStar)
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} (hx : Tendsto xSeq atTop (𝓝 xStar))
    {ρSeq : ℕ → ℝ} (hρ : ∀ᶠ k in atTop, 0 ≤ ρSeq k)
    {ωSeq : ℕ → (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))}
    (hω : ∀ᶠ k in atTop, ∀ i ∈ P.bdPosActiveSet xStar,
      ρSeq k * ((euclideanLorentz (d i)).proj (-(P.socCon i (xSeq k)))) 0 ≤ ωSeq k i 0)
    {VSeq : ℕ → (i : Fin r) → Matrix (Fin (d i + 1)) (Fin (d i + 1)) ℝ}
    (hV : ∀ᶠ k in atTop, ∀ i, VSeq k i ∈
      euclideanCLMToMatrix (d i + 1) (d i + 1) ''
        clarkeJacobian (euclideanLorentz (d i)).proj (-(P.socCon i (xSeq k))))
    [DecidablePred (· ∈ P.zeroActiveSet xStar)]
    [DecidablePred (· ∈ P.bdPosActiveSet xStar)] :
    ∃ (θSeq : ℕ → Fin r → ℝ) (γSeq : ℕ → Fin r → ℝ) (δSeq : ℕ → ℝ),
      (∀ k, 0 ≤ δSeq k) ∧ Tendsto δSeq atTop (𝓝 0) ∧
      ∀ᶠ k in atTop, ∀ dVec : EuclideanSpace ℝ (Fin n),
        ∑ i : Fin r, ρSeq k * ((fderiv ℝ (P.socCon i) (xSeq k) dVec).ofLp ⬝ᵥ
            (VSeq k i *ᵥ (fderiv ℝ (P.socCon i) (xSeq k) dVec).ofLp)) ≤
          dVec.ofLp ⬝ᵥ (P.sigmaTermAt xStar (xSeq k) (ωSeq k) *ᵥ dVec.ofLp) +
            ∑ i : Fin r, (if i ∈ P.zeroActiveSet xStar then θSeq k i else 0) *
              ‖fderiv ℝ (P.socCon i) (xSeq k) dVec‖ ^ 2 +
            ∑ i : Fin r, (if i ∈ P.bdPosActiveSet xStar then γSeq k i else 0) *
              (socBoundaryTilde (P.socCon i (xSeq k)).ofLp ⬝ᵥ
                (Matrix.lorentzSignature (d i) *ᵥ
                  (fderiv ℝ (P.socCon i) (xSeq k) dVec).ofLp)) ^ 2 +
            δSeq k * ‖dVec‖ ^ 2 := by
  let φSeq : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have hφ_pos : ∀ k, 0 < φSeq k := fun k ↦ by dsimp [φSeq]; positivity
  have hφ_lim : Tendsto φSeq atTop (𝓝 0) := by
    simpa [φSeq, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  let θSeq : ℕ → Fin r → ℝ := fun k _ ↦ ρSeq k
  let γSeq : ℕ → Fin r → ℝ := fun k i ↦
    (ρSeq k + (ωSeq k i 0 / P.socCon i (xSeq k) 0) ^ 2 / φSeq k) /
      (2 * ‖WithLp.toLp 2 (socTail (P.socCon i (xSeq k)).ofLp)‖ ^ 2)
  let δSeq : ℕ → ℝ := fun k ↦ ∑ i : Fin r,
    if i ∈ P.bdPosActiveSet xStar then φSeq k * ‖fderiv ℝ (P.socCon i) (xSeq k)‖ ^ 2 else 0
  refine ⟨θSeq, γSeq, δSeq, fun k ↦ Finset.sum_nonneg fun i _ ↦ ?_,
    tendsto_sum_bdPos_mul_norm_fderiv_sq P hP hx fun _ _ ↦ hφ_lim, ?_⟩
  · by_cases hi : i ∈ P.bdPosActiveSet xStar
    · simp only [hi, ↓reduceIte]; exact mul_nonneg (hφ_pos k).le (sq_nonneg _)
    · simp [hi]
  · filter_upwards [hρ, hω, hV, eventually_mem_interior_all P hP hx,
      eventually_pos_and_ne_half_all P hP hx] with k hkρ hkω hkV hkInt hkBd dVec
    refine sum_activeSet_projSubdiff_le P hxStar hkρ hkV hkInt (fun _ _ ↦ rfl)
      (fun _ _ ↦ (hφ_pos k).le) (fun i hiB uVec ↦ ?_) dVec
    obtain ⟨hg0, hr, _⟩ := hkBd i hiB
    exact quadraticForm_akkt2_cone_sub uVec (dotProduct_akkt2_posHead_schur_nonneg hg0 hr (hkV i)
      hkρ (hφ_pos k) (div_le_div_of_nonneg_right (hkω i hiB) hg0.le) uVec.ofLp)

/-- **Unconditional Lemma 4.7 (`main.tex:699-992`)**:
specialization of `SocpProblem.exists_secondOrder_projSubdiff_bound_of_mul` to
`ωSeq k i = ρSeq k • Π_{K_i}(-g_i(xSeq k))`, holding without `Assumption 4.6`. -/
theorem exists_secondOrder_projSubdiff_bound
    (hP : P.IsC2) {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : P.IsFeasible xStar)
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} (hx : Tendsto xSeq atTop (𝓝 xStar))
    {ρSeq : ℕ → ℝ} (hρ : ∀ᶠ k in atTop, 0 ≤ ρSeq k)
    {VSeq : ℕ → (i : Fin r) → Matrix (Fin (d i + 1)) (Fin (d i + 1)) ℝ}
    (hV : ∀ᶠ k in atTop, ∀ i, VSeq k i ∈
      euclideanCLMToMatrix (d i + 1) (d i + 1) ''
        clarkeJacobian (euclideanLorentz (d i)).proj (-(P.socCon i (xSeq k))))
    [DecidablePred (· ∈ P.zeroActiveSet xStar)]
    [DecidablePred (· ∈ P.bdPosActiveSet xStar)] :
    ∃ (θSeq : ℕ → Fin r → ℝ) (γSeq : ℕ → Fin r → ℝ) (δSeq : ℕ → ℝ),
      (∀ k, 0 ≤ δSeq k) ∧ Tendsto δSeq atTop (𝓝 0) ∧
      ∀ᶠ k in atTop, ∀ dVec : EuclideanSpace ℝ (Fin n),
        ∑ i : Fin r, ρSeq k * ((fderiv ℝ (P.socCon i) (xSeq k) dVec).ofLp ⬝ᵥ
            (VSeq k i *ᵥ (fderiv ℝ (P.socCon i) (xSeq k) dVec).ofLp)) ≤
          dVec.ofLp ⬝ᵥ (P.sigmaTermAt xStar (xSeq k)
            (fun i ↦ ρSeq k • (euclideanLorentz (d i)).proj (-(P.socCon i (xSeq k)))) *ᵥ
              dVec.ofLp) +
            ∑ i : Fin r, (if i ∈ P.zeroActiveSet xStar then θSeq k i else 0) *
              ‖fderiv ℝ (P.socCon i) (xSeq k) dVec‖ ^ 2 +
            ∑ i : Fin r, (if i ∈ P.bdPosActiveSet xStar then γSeq k i else 0) *
              (socBoundaryTilde (P.socCon i (xSeq k)).ofLp ⬝ᵥ
                (Matrix.lorentzSignature (d i) *ᵥ
                  (fderiv ℝ (P.socCon i) (xSeq k) dVec).ofLp)) ^ 2 +
            δSeq k * ‖dVec‖ ^ 2 :=
  P.exists_secondOrder_projSubdiff_bound_of_mul hP hxStar hx hρ
    (Eventually.of_forall fun _ _ _ ↦ le_rfl) hV

private lemma exteriorConePenaltyResidual_nonneg {m : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (g : EuclideanSpace ℝ (Fin (m + 1))) : 0 ≤ exteriorConePenaltyResidual ρ g := by
  classical rw [exteriorConePenaltyResidual_def]
  split_ifs <;> [exact le_rfl; exact mul_nonneg hρ (sq_nonneg _)]

private lemma tendsto_exterior_penalty_sq_of_hasBoundedExteriorMultAt
    {xStar : EuclideanSpace ℝ (Fin n)} {xSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    (hx : Tendsto xSeq atTop (𝓝 xStar)) {ρSeq : ℕ → ℝ} (hρ : ∀ᶠ k in atTop, 0 ≤ ρSeq k)
    (hcont : ∀ i, Continuous (P.socCon i))
    (hBd : P.HasBoundedExteriorMultAt xStar xSeq
      (fun k i ↦ ρSeq k • (euclideanLorentz (d i)).proj (-(P.socCon i (xSeq k))))) :
    ∀ i ∈ P.bdPosActiveSet xStar,
      Tendsto (fun k ↦ exteriorConePenaltyResidual (ρSeq k) (P.socCon i (xSeq k))) atTop (𝓝 0) := by
  classical
  intro i hiB
  by_cases hex : ∃ k, P.socCon i (xSeq k) ∉
      (euclideanLorentz (d i) : Set _) ∪ -(euclideanLorentz (d i) : Set _)
  · obtain ⟨C, hC⟩ := hBd i hiB; obtain ⟨k₀, hk₀⟩ := hex
    have hC_nn : 0 ≤ C := (abs_nonneg _).trans (hC k₀ hk₀)
    obtain ⟨_, _, _, hstar_eq⟩ := P.pos_head_and_norm_tail_of_mem_bdPosActiveSet hiB
    have hg_lim := ((hcont i).tendsto xStar).comp hx
    have hdiff_lim : Tendsto (fun k ↦ 2 * C * |‖WithLp.toLp 2 (socTail (P.socCon i (xSeq k)).ofLp)‖
        - P.socCon i (xSeq k) 0|) atTop (𝓝 0) := by
      have h0 := (((continuous_norm_socTail (d i)).tendsto _).comp hg_lim |>.sub
        (((PiLp.continuous_apply 2 _ 0).tendsto _).comp hg_lim)).abs
      rw [hstar_eq, sub_self, abs_zero] at h0
      simpa only [mul_zero, Function.comp_apply] using tendsto_const_nhds.mul h0
    refine squeeze_zero' (hρ.mono fun k hk ↦ exteriorConePenaltyResidual_nonneg hk _) ?_ hdiff_lim
    filter_upwards [hρ] with k hkρ; rw [exteriorConePenaltyResidual_def]
    by_cases hmem : P.socCon i (xSeq k) ∈
        (euclideanLorentz (d i) : Set _) ∪ -(euclideanLorentz (d i) : Set _)
    · simp only [hmem, ↓reduceIte]; positivity
    · simp only [hmem, ↓reduceIte]
      have hext := abs_lt.mp (mem_exterior_euclideanLorentz_iff.mp hmem)
      set g := P.socCon i (xSeq k); set r := ‖WithLp.toLp 2 (socTail g.ofLp)‖
      have hbd := hC k hmem; dsimp only at hbd
      rw [PiLp.smul_apply, smul_eq_mul, proj_neg_zero_of_mem_exterior hmem] at hbd
      have hr_gt : 0 ≤ r - g 0 := by linarith [hext.2]
      rw [show ρSeq k * (r - g 0) ^ 2 = 2 * (ρSeq k * ((r - g 0) / 2)) * (r - g 0) by ring,
        abs_of_nonneg hr_gt]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hbd) zero_le_two) hr_gt
  · push Not at hex
    have h0 : (fun k ↦ exteriorConePenaltyResidual (ρSeq k) (P.socCon i (xSeq k))) = fun _ ↦ 0 := by
      ext k; rw [exteriorConePenaltyResidual_def]; simp [hex k]
    rw [h0]; exact tendsto_const_nhds

private lemma tendsto_exterior_penalty_sq_of_hasGeneralizedLojasiewiczAt
    (hP : P.IsC2) {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : P.IsFeasible xStar)
    (hLoj : HasGeneralizedLojasiewiczAt P.feasibilityMeasure xStar)
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} {ρSeq : ℕ → ℝ}
    (hx : Tendsto xSeq atTop (𝓝 xStar)) (hρ : ∀ᶠ k in atTop, 0 < ρSeq k)
    (hGrad : Tendsto (fun k ↦ P.lagrangianGrad (xSeq k) (ρSeq k • P.eqCon (xSeq k))
      (fun i ↦ ρSeq k • (euclideanLorentz (d i)).proj (-(P.socCon i (xSeq k)))))
      atTop (𝓝 0)) :
    ∀ i ∈ P.bdPosActiveSet xStar,
      Tendsto (fun k ↦ exteriorConePenaltyResidual (ρSeq k) (P.socCon i (xSeq k))) atTop (𝓝 0) := by
  classical
  intro i _
  have h4ω : Tendsto (fun k ↦
      4 * (‖ρSeq k • (euclideanLorentz (d i)).proj (-(P.socCon i (xSeq k)))‖ ^ 2 / ρSeq k))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul
      ((P.tendsto_mult_sq_div_penalty_of_hasGeneralizedLojasiewiczAt
        hP hxStar hLoj hx hρ hGrad).2.2.1 i)
  refine squeeze_zero' (hρ.mono fun k hk ↦ exteriorConePenaltyResidual_nonneg hk.le _) ?_ h4ω
  filter_upwards [hρ] with k hkρ; rw [exteriorConePenaltyResidual_def]
  by_cases hmem : P.socCon i (xSeq k) ∈
      (euclideanLorentz (d i) : Set _) ∪ -(euclideanLorentz (d i) : Set _)
  · simp only [hmem, ↓reduceIte]; positivity
  · simp only [hmem, ↓reduceIte]
    have heq_lhs : ρSeq k * (‖WithLp.toLp 2 (socTail (P.socCon i (xSeq k)).ofLp)‖ -
        P.socCon i (xSeq k) 0) ^ 2 =
        4 * ((ρSeq k • (euclideanLorentz (d i)).proj (-(P.socCon i (xSeq k)))) 0) ^ 2 / ρSeq k :=
      by rw [PiLp.smul_apply, smul_eq_mul, proj_neg_zero_of_mem_exterior hmem]; field_simp [hkρ.ne']
         ring
    have h1 := PiLp.norm_apply_le
      (ρSeq k • (euclideanLorentz (d i)).proj (-(P.socCon i (xSeq k)))) 0
    rw [Real.norm_eq_abs] at h1
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2; rw [sq_abs] at h2
    rw [heq_lhs, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h2 hkρ.le) (by norm_num)

/-- **Exact paper-parameter Lemma 4.7 (`main.tex:699-992`) under exterior decay**:
using the paper's explicit parameters `θ_i^k = ρ_k`, `paperBoundaryGamma`, `paperBoundaryPhi`, and
`δ_k = ∑_{i ∈ I_B(x^*)} φ_i^k ‖Dg_i(x^k)‖²`, proves `δ_k → 0` and the second-order inequality via
`posSemidef_akkt2_exterior_paperParams` (`Matrix.posSemidef_socArrowBlock`). -/
theorem exists_secondOrder_paperParams_of_decay
    (hP : P.IsC2) {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : P.IsFeasible xStar)
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} (hx : Tendsto xSeq atTop (𝓝 xStar))
    {ρSeq : ℕ → ℝ} (hρ : ∀ᶠ k in atTop, 0 ≤ ρSeq k)
    {VSeq : ℕ → (i : Fin r) → Matrix (Fin (d i + 1)) (Fin (d i + 1)) ℝ}
    (hV : ∀ᶠ k in atTop, ∀ i, VSeq k i ∈
      euclideanCLMToMatrix (d i + 1) (d i + 1) ''
        clarkeJacobian (euclideanLorentz (d i)).proj (-(P.socCon i (xSeq k))))
    (hDecay : ∀ i ∈ P.bdPosActiveSet xStar,
      Tendsto (fun k ↦ exteriorConePenaltyResidual (ρSeq k) (P.socCon i (xSeq k))) atTop (𝓝 0))
    [DecidablePred (· ∈ P.zeroActiveSet xStar)]
    [DecidablePred (· ∈ P.bdPosActiveSet xStar)] :
    ∃ (θSeq : ℕ → Fin r → ℝ) (γSeq : ℕ → Fin r → ℝ) (δSeq : ℕ → ℝ),
      (∀ k i, θSeq k i = ρSeq k) ∧
      (∀ k i, γSeq k i = paperBoundaryGamma (ρSeq k) (P.socCon i (xSeq k))) ∧
      (∀ k, δSeq k = ∑ i : Fin r, if i ∈ P.bdPosActiveSet xStar then
        paperBoundaryPhi (ρSeq k) (P.socCon i (xSeq k)) *
          ‖fderiv ℝ (P.socCon i) (xSeq k)‖ ^ 2 else 0) ∧
      (∀ᶠ k in atTop, 0 ≤ δSeq k) ∧ Tendsto δSeq atTop (𝓝 0) ∧
      ∀ᶠ k in atTop, ∀ dVec : EuclideanSpace ℝ (Fin n),
        ∑ i : Fin r, ρSeq k * ((fderiv ℝ (P.socCon i) (xSeq k) dVec).ofLp ⬝ᵥ
            (VSeq k i *ᵥ (fderiv ℝ (P.socCon i) (xSeq k) dVec).ofLp)) ≤
          dVec.ofLp ⬝ᵥ (P.sigmaTermAt xStar (xSeq k)
            (fun i ↦ ρSeq k • (euclideanLorentz (d i)).proj (-(P.socCon i (xSeq k)))) *ᵥ
              dVec.ofLp) +
            ∑ i : Fin r, (if i ∈ P.zeroActiveSet xStar then θSeq k i else 0) *
              ‖fderiv ℝ (P.socCon i) (xSeq k) dVec‖ ^ 2 +
            ∑ i : Fin r, (if i ∈ P.bdPosActiveSet xStar then γSeq k i else 0) *
              (socBoundaryTilde (P.socCon i (xSeq k)).ofLp ⬝ᵥ
                (Matrix.lorentzSignature (d i) *ᵥ
                  (fderiv ℝ (P.socCon i) (xSeq k) dVec).ofLp)) ^ 2 +
            δSeq k * ‖dVec‖ ^ 2 := by
  classical
  let θ : ℕ → Fin r → ℝ := fun k _ ↦ ρSeq k
  let φ : ℕ → Fin r → ℝ := fun k i ↦ paperBoundaryPhi (ρSeq k) (P.socCon i (xSeq k))
  let γ : ℕ → Fin r → ℝ := fun k i ↦ paperBoundaryGamma (ρSeq k) (P.socCon i (xSeq k))
  let δ : ℕ → ℝ := fun k ↦ ∑ i : Fin r,
    if i ∈ P.bdPosActiveSet xStar then φ k i * ‖fderiv ℝ (P.socCon i) (xSeq k)‖ ^ 2 else 0
  have hφ_nn : ∀ {m : ℕ} {ρ : ℝ} {g : EuclideanSpace ℝ (Fin (m + 1))},
      0 ≤ ρ → 0 < g 0 → 0 < ‖WithLp.toLp 2 (socTail g.ofLp)‖ →
      0 ≤ paperBoundaryPhi ρ g := fun {m ρ g} hρ' hg0 hr ↦ by
    rw [paperBoundaryPhi_def]; split_ifs
    · exact le_rfl
    · exact div_nonneg (mul_nonneg hρ' (sq_nonneg _)) (mul_nonneg hg0.le hr.le)
  refine ⟨θ, γ, δ, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl, ?_, ?_, ?_⟩
  · filter_upwards [hρ, eventually_pos_and_ne_half_all P hP hx] with k hkρ hkBd
    refine Finset.sum_nonneg fun i _ ↦ ?_
    by_cases hiB : i ∈ P.bdPosActiveSet xStar
    · obtain ⟨hg0, hr, _⟩ := hkBd i hiB
      simp only [hiB, ↓reduceIte]; exact mul_nonneg (hφ_nn hkρ hg0 hr) (sq_nonneg _)
    · simp [hiB]
  · refine tendsto_sum_bdPos_mul_norm_fderiv_sq P hP hx fun i hiB ↦ ?_
    obtain ⟨_, hg0_pos, hr_pos, _⟩ := P.pos_head_and_norm_tail_of_mem_bdPosActiveSet hiB
    have hg_lim := ((hP.continuous_socCon i).tendsto xStar).comp hx
    have hden_lim := (((PiLp.continuous_apply 2 _ 0).tendsto _).comp hg_lim).mul
      (((continuous_norm_socTail (d i)).tendsto _).comp hg_lim)
    have hdiv := (hDecay i hiB).div hden_lim (mul_ne_zero hg0_pos.ne' hr_pos.ne')
    rw [zero_div] at hdiv
    exact hdiv.congr fun k ↦ (paperBoundaryPhi_eq_div (ρSeq k) (P.socCon i (xSeq k))).symm
  · filter_upwards [hρ, hV, eventually_mem_interior_all P hP hx,
      eventually_pos_and_ne_half_all P hP hx] with k hkρ hkV hkInt hkBd dVec
    refine sum_activeSet_projSubdiff_le P hxStar hkρ hkV hkInt (fun _ _ ↦ rfl)
      (fun i hiB ↦ let ⟨hg0, hr, _⟩ := hkBd i hiB; hφ_nn hkρ hg0 hr)
      (fun i hiB uVec ↦ ?_) dVec
    obtain ⟨hg0, hr, hhalf⟩ := hkBd i hiB
    exact paperParams_cone_ineq hg0 hr hhalf (hkV i) hkρ uVec

/-- **Exact paper-parameter Lemma 4.7 (`main.tex:699-992`) under Assumption 4.6**:
combines `exists_secondOrder_paperParams_of_decay` with Lemma 4.5 and Assumption 4.6
using `0 < ρSeq k` and `∇_x L(xSeq k, μSeq k, ωSeq k) → 0`. -/
theorem exists_secondOrder_paperParams_of_assumption
    (hP : P.IsC2) {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : P.IsFeasible xStar)
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} (hx : Tendsto xSeq atTop (𝓝 xStar))
    {ρSeq : ℕ → ℝ} (hρ : ∀ᶠ k in atTop, 0 < ρSeq k)
    (hGrad : Tendsto (fun k ↦ P.lagrangianGrad (xSeq k) (ρSeq k • P.eqCon (xSeq k))
      (fun i ↦ ρSeq k • (euclideanLorentz (d i)).proj (-(P.socCon i (xSeq k)))))
      atTop (𝓝 0))
    (hAssum : P.HasLojasiewiczOrBoundedBoundaryMult xStar ρSeq xSeq)
    {VSeq : ℕ → (i : Fin r) → Matrix (Fin (d i + 1)) (Fin (d i + 1)) ℝ}
    (hV : ∀ᶠ k in atTop, ∀ i, VSeq k i ∈
      euclideanCLMToMatrix (d i + 1) (d i + 1) ''
        clarkeJacobian (euclideanLorentz (d i)).proj (-(P.socCon i (xSeq k))))
    [DecidablePred (· ∈ P.zeroActiveSet xStar)]
    [DecidablePred (· ∈ P.bdPosActiveSet xStar)] :
    ∃ (θSeq : ℕ → Fin r → ℝ) (γSeq : ℕ → Fin r → ℝ) (δSeq : ℕ → ℝ),
      (∀ k i, θSeq k i = ρSeq k) ∧
      (∀ k i, γSeq k i = paperBoundaryGamma (ρSeq k) (P.socCon i (xSeq k))) ∧
      (∀ k, δSeq k = ∑ i : Fin r, if i ∈ P.bdPosActiveSet xStar then
        paperBoundaryPhi (ρSeq k) (P.socCon i (xSeq k)) *
          ‖fderiv ℝ (P.socCon i) (xSeq k)‖ ^ 2 else 0) ∧
      (∀ᶠ k in atTop, 0 ≤ δSeq k) ∧ Tendsto δSeq atTop (𝓝 0) ∧
      ∀ᶠ k in atTop, ∀ dVec : EuclideanSpace ℝ (Fin n),
        ∑ i : Fin r, ρSeq k * ((fderiv ℝ (P.socCon i) (xSeq k) dVec).ofLp ⬝ᵥ
            (VSeq k i *ᵥ (fderiv ℝ (P.socCon i) (xSeq k) dVec).ofLp)) ≤
          dVec.ofLp ⬝ᵥ (P.sigmaTermAt xStar (xSeq k)
            (fun i ↦ ρSeq k • (euclideanLorentz (d i)).proj (-(P.socCon i (xSeq k)))) *ᵥ
              dVec.ofLp) +
            ∑ i : Fin r, (if i ∈ P.zeroActiveSet xStar then θSeq k i else 0) *
              ‖fderiv ℝ (P.socCon i) (xSeq k) dVec‖ ^ 2 +
            ∑ i : Fin r, (if i ∈ P.bdPosActiveSet xStar then γSeq k i else 0) *
              (socBoundaryTilde (P.socCon i (xSeq k)).ofLp ⬝ᵥ
                (Matrix.lorentzSignature (d i) *ᵥ
                  (fderiv ℝ (P.socCon i) (xSeq k) dVec).ofLp)) ^ 2 +
            δSeq k * ‖dVec‖ ^ 2 := by
  have hρ_nn : ∀ᶠ k in atTop, 0 ≤ ρSeq k := hρ.mono fun _ hk ↦ hk.le
  have hDecay : ∀ i ∈ P.bdPosActiveSet xStar,
      Tendsto (fun k ↦ exteriorConePenaltyResidual (ρSeq k) (P.socCon i (xSeq k))) atTop (𝓝 0) := by
    rcases hAssum with hLoj | hBd
    · exact tendsto_exterior_penalty_sq_of_hasGeneralizedLojasiewiczAt
        P hP hxStar hLoj hx hρ hGrad
    · exact tendsto_exterior_penalty_sq_of_hasBoundedExteriorMultAt
        P hx hρ_nn hP.continuous_socCon hBd
  exact P.exists_secondOrder_paperParams_of_decay hP hxStar hx hρ_nn hV hDecay

end SecondOrderInequality

end SocpProblem

end Papers.arxiv_2310_01971
