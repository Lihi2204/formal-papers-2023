module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fredy M. Sobrado Suárez, Lesly D. Barbosa
   Sobrado, Gabriel L. Lacerda de Araujo, Filomena B. Rodrigues Mendes, "Stability and
   Regularity for Double Wall Carbon Nanotubes Modeled as Timoshenko Beams with Thermoelastic
   Effects and Intermediate Damping", arXiv:2309.04906 (v1), https://arxiv.org/abs/2309.04906.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_04906.System2Stability

/-!
# Shared Resolvent Estimates for System 02 Regularity on $[0, 1]^3$

This module proves the all-$[0, 1]^3$ imaginary-axis resolvent estimates for System 02
(`arXiv:2309.04906v1`, Section 3.3.1) shared by both the analyticity theorem on $[1/2, 1]^3$ and
the Gevrey-class analysis on $(0, 1)^3$, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2309.04906».inner_dirichletLaplacian_coupled`
* `Papers.«arxiv-2309.04906».fracNegPow_dirichletLaplacian_coupled`
* `Papers.«arxiv-2309.04906».lemma62`
* `Papers.«arxiv-2309.04906».lemma52_i`
* `Papers.«arxiv-2309.04906».lemma52_iv_reduction`
* `Papers.«arxiv-2309.04906».lemma52_v_reduction`
* `Papers.«arxiv-2309.04906».lemma72`
* `Papers.«arxiv-2309.04906».lemma82_i`
* `Papers.«arxiv-2309.04906».lemma82_iii_reduction`

## Source correspondence

* `DWCNTsFredy.tex` (`arXiv:2309.04906v1`), Section 3.3.1, lines 945–1166: `Lemma \ref{Lemma62}`
  (`\eqref{EcA12v}`), `Lemma \ref{Lemma52}` item `(i)` (`\eqref{Item01Lemma52}`), the all-$[0, 1]^3$
  reductions `\eqref{Eq04Lemma052}` and `\eqref{Eq06Lemma052}` in items `(iv)` and `(v)`,
  `Lemma \ref{Lemma72}` (`\eqref{EcLambdav}`), `Lemma \ref{Lemma82}` item `(i)`
  (`\eqref{Item01Lemma82}`), and the all-$[0, 1]^3$ reduction `\eqref{Ec-wZ}` in item `(iii)`.

## Formalization notes

None.
-/

public section

noncomputable section

open InnerProductSpace
open scoped ComplexConjugate InnerProductSpace Real

namespace Papers.arxiv_2309_04906

/-! ### 1. Algebraic and Spectral Coupling Helpers -/

section Helpers

private lemma young_mul_le {a b η : ℝ} (hη : 0 < η) :
    a * b ≤ (4 * η)⁻¹ * a ^ 2 + η * b ^ 2 := by
  rw [← sub_nonneg]
  have h : (4 * η)⁻¹ * a ^ 2 + η * b ^ 2 - a * b = (4 * η)⁻¹ * (a - 2 * η * b) ^ 2 := by
    field_simp; ring
  rw [h]; positivity

private lemma am_gm_mul_le (a b : ℝ) : a * b ≤ (1 / 2 : ℝ) * a ^ 2 + (1 / 2 : ℝ) * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

private lemma inner_self_c {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (x : H) :
    ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by simp

private lemma conj_ofReal_mul_I (lam : ℝ) :
    starRingEnd ℂ ((lam : ℂ) * Complex.I) = -((lam : ℂ) * Complex.I) := by
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; ring

private lemma neg_I_mul_ofReal_mul_I (lam : ℝ) :
    (-Complex.I) * ((lam : ℂ) * Complex.I) = (lam : ℂ) := by
  rw [mul_left_comm, neg_mul, Complex.I_mul_I, neg_neg, mul_one]

private lemma re_inner_le_norm_mul {l : ℝ} (x y : L2Interval l) :
    (⟪x, y⟫_ℂ).re ≤ ‖x‖ * ‖y‖ :=
  (Complex.re_le_norm _).trans (norm_inner_le_norm x y)

private lemma abs_re_inner_le {l : ℝ} (x y : L2Interval l) :
    |(⟪x, y⟫_ℂ).re| ≤ ‖x‖ * ‖y‖ :=
  (Complex.abs_re_le_norm _).trans (norm_inner_le_norm x y)

private lemma abs_im_inner_le {l : ℝ} (x y : L2Interval l) :
    |(⟪x, y⟫_ℂ).im| ≤ ‖x‖ * ‖y‖ :=
  (Complex.abs_im_le_norm _).trans (norm_inner_le_norm x y)

private lemma abs_mul_sq (lam a : ℝ) : |lam * a ^ 2| = |lam| * a ^ 2 := by
  rw [abs_mul, abs_of_nonneg (sq_nonneg a)]

private lemma abs_mul_mul_sq {c : ℝ} (hc : 0 < c) (lam a : ℝ) :
    |c * lam * a ^ 2| = c * (|lam| * a ^ 2) := by
  rw [mul_assoc, abs_mul, abs_of_pos hc, abs_mul_sq]

private lemma abs_mul_im_inner_le {c : ℝ} (hc : 0 < c) {l : ℝ} (x y : L2Interval l) :
    |c * (⟪x, y⟫_ℂ).im| ≤ c * (‖x‖ * ‖y‖) := by
  rw [abs_mul, abs_of_pos hc]
  exact mul_le_mul_of_nonneg_left (abs_im_inner_le x y) hc.le

private lemma abs_re_I_mul_inner_le {r : ℝ} (hr : 0 < r) {l : ℝ} (x y : L2Interval l) :
    |((Complex.I * (r : ℂ)) * ⟪x, y⟫_ℂ).re| ≤ r * (‖x‖ * ‖y‖) := by
  calc |((Complex.I * (r : ℂ)) * ⟪x, y⟫_ℂ).re|
      ≤ ‖(Complex.I * (r : ℂ)) * ⟪x, y⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ = ‖Complex.I‖ * ‖(r : ℂ)‖ * ‖⟪x, y⟫_ℂ‖ := by rw [norm_mul, norm_mul]
    _ = r * ‖⟪x, y⟫_ℂ‖ := by
        rw [Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    _ ≤ r * (‖x‖ * ‖y‖) := mul_le_mul_of_nonneg_left (norm_inner_le_norm x y) hr.le

private lemma scale_div_le {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b) (h : (a / b) * x ≤ y) :
    x ≤ (b / a) * y := by
  have h1 := mul_le_mul_of_nonneg_left h (div_pos hb ha).le
  have hcancel : (b / a) * (a / b) = 1 := by field_simp [ha.ne', hb.ne']
  calc x = ((b / a) * (a / b)) * x := by rw [hcancel, one_mul]
    _ = (b / a) * ((a / b) * x) := by ring
    _ ≤ (b / a) * y := h1

private lemma norm_sq_le_of_apriori_all_real (P : NanotubeSystem2Coeffs) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ (lam : ℝ) (U : opB2Domain P) {F : PhaseSpace2 P},
      ((lam : ℂ) * Complex.I) • (U : PhaseSpace2 P) - opB2 P U = F →
        ‖(U : PhaseSpace2 P)‖ ^ 2 ≤ K₀ * ‖F‖ * ‖(U : PhaseSpace2 P)‖ := by
  obtain ⟨K₀, hK₀, hbd⟩ := apriori_sys2_all_real P
  refine ⟨K₀, hK₀, fun lam U F hF ↦ ?_⟩
  have h1 := hbd lam U
  rw [hF] at h1
  calc ‖(U : PhaseSpace2 P)‖ ^ 2
      = ‖(U : PhaseSpace2 P)‖ * ‖(U : PhaseSpace2 P)‖ := sq _
    _ ≤ (K₀ * ‖F‖) * ‖(U : PhaseSpace2 P)‖ :=
        mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

private lemma norm_weakDeriv_theta_sq_le (P : NanotubeSystem2Coeffs) (lam : ℝ)
    (U : opB2Domain P) {F : PhaseSpace2 P}
    (hF : ((lam : ℂ) * Complex.I) • (U : PhaseSpace2 P) - opB2 P U = F) :
    ‖weakDeriv P.l P.hl ⟨U.1.θ, theta_mem_h1Zero_of_mem_opB2Domain U.2⟩‖ ^ 2 ≤
      P.K⁻¹ * (‖F‖ * ‖(U : PhaseSpace2 P)‖) := by
  have hdis := dis2_estimate P lam U hF
  have h1 : 0 ≤ P.γ₁ * ‖fracPowLinear P.l P.hl (P.β₁ / 2) ⟨U.1.u,
      fracSubmodule_mono P.hl (by linarith [P.hβ₁.2])
        ((fracSubmodule_half_eq_h1Zero P.l P.hl).ge
          ((mem_opB2Domain_iff P U.1).mp U.2).u_mem)⟩‖ ^ 2 := by
    positivity [P.hγ₁.le]
  have h2 : 0 ≤ P.γ₂ * ‖fracPowLinear P.l P.hl (P.β₂ / 2) ⟨U.1.s,
      fracSubmodule_mono P.hl (by linarith [P.hβ₂.2])
        ((fracSubmodule_half_eq_h1Zero P.l P.hl).ge
          ((mem_opB2Domain_iff P U.1).mp U.2).s_mem)⟩‖ ^ 2 := by
    positivity [P.hγ₂.le]
  have h3 : 0 ≤ P.γ₃ * ‖fracPowLinear P.l P.hl (P.β₃ / 2) ⟨U.1.w,
      fracSubmodule_mono P.hl (by linarith [P.hβ₃.2])
        ((fracSubmodule_half_eq_h1Zero P.l P.hl).ge
          ((mem_opB2Domain_iff P U.1).mp U.2).w_mem)⟩‖ ^ 2 := by
    positivity [P.hγ₃.le]
  rw [inv_mul_eq_div, le_div_iff₀' P.hK]
  linarith only [hdis, h1, h2, h3]

private lemma fracNegPow_neg_one_dirichletLaplacian {l : ℝ} (hl : 0 < l)
    (W : h2DirichletSubmodule l) :
    fracNegPowCLM l hl (by norm_num : (-1 : ℝ) ≤ 0) (dirichletLaplacian l hl W) =
      (W : L2Interval l) := by
  have hW1 : (W : L2Interval l) ∈ fracSubmodule l hl 1 :=
    (fracSubmodule_one_eq_h2Dirichlet l hl).ge W.2
  have hA : dirichletLaplacian l hl W = fracPowLinear l hl 1 ⟨W.1, hW1⟩ :=
    (fracPow_one_eq_dirichletLaplacian hl hW1 W.2).symm
  rw [hA]
  exact fracNegPowCLM_fracPowLinear_eq_self hl (by norm_num : (0 : ℝ) ≤ 1) ⟨W.1, hW1⟩

private lemma prod_bound_UU {l : ℝ} {P : NanotubeSystem2Coeffs} {x y : L2Interval l}
    {cx cy K₀ : ℝ} {U F : PhaseSpace2 P}
    (hcx : 0 ≤ cx) (hcy : 0 ≤ cy)
    (hx : ‖x‖ ≤ cx * ‖U‖) (hy : ‖y‖ ≤ cy * ‖U‖)
    (hU : ‖U‖ ^ 2 ≤ K₀ * ‖F‖ * ‖U‖) :
    ‖x‖ * ‖y‖ ≤ (cx * cy * K₀) * (‖F‖ * ‖U‖) := by
  have h1 : ‖x‖ * ‖y‖ ≤ (cx * cy) * ‖U‖ ^ 2 :=
    (mul_le_mul hx hy (norm_nonneg _) (mul_nonneg hcx (norm_nonneg _))).trans_eq (by ring)
  exact (h1.trans (mul_le_mul_of_nonneg_left hU (mul_nonneg hcx hcy))).trans_eq (by ring)

private lemma prod_bound_FU {l : ℝ} {P : NanotubeSystem2Coeffs} {x y : L2Interval l}
    {cx cy : ℝ} {U F : PhaseSpace2 P}
    (hcx : 0 ≤ cx) (hx : ‖x‖ ≤ cx * ‖F‖) (hy : ‖y‖ ≤ cy * ‖U‖) :
    ‖x‖ * ‖y‖ ≤ (cx * cy) * (‖F‖ * ‖U‖) :=
  (mul_le_mul hx hy (norm_nonneg _) (mul_nonneg hcx (norm_nonneg _))).trans_eq (by ring)

private lemma prod_bound_UF {l : ℝ} {P : NanotubeSystem2Coeffs} {x y : L2Interval l}
    {cx cy : ℝ} {U F : PhaseSpace2 P}
    (hcx : 0 ≤ cx) (hx : ‖x‖ ≤ cx * ‖U‖) (hy : ‖y‖ ≤ cy * ‖F‖) :
    ‖x‖ * ‖y‖ ≤ (cx * cy) * (‖F‖ * ‖U‖) :=
  (mul_le_mul hx hy (norm_nonneg _) (mul_nonneg hcx (norm_nonneg _))).trans_eq (by ring)

/-- Coupled Dirichlet-Laplacian pairing identity: when $c_1 \varphi + c_2 A^{\beta - 1} u \in
\mathfrak{D}(A)$ with $\varphi, u \in H_0^1(0, l)$ and $\beta \le 1$,
$\langle A(c_1 \varphi + c_2 A^{\beta - 1} u), u \rangle = c_1 \langle \varphi_x, u_x \rangle +
c_2 \|A^{\beta / 2} u\|^2$. -/
theorem inner_dirichletLaplacian_coupled {l : ℝ} (hl : 0 < l) {β : ℝ} (hβ : β ≤ 1)
    (c₁ c₂ : ℝ) (φ u : h1ZeroSubmodule l)
    (hmem : (c₁ : ℂ) • (φ : L2Interval l) +
        (c₂ : ℂ) • fracNegPowCLM l hl (sub_nonpos.mpr hβ) (u : L2Interval l) ∈
          h2DirichletSubmodule l) :
    ⟪dirichletLaplacian l hl ⟨_, hmem⟩, (u : L2Interval l)⟫_ℂ =
      (c₁ : ℂ) * ⟪weakDeriv l hl φ, weakDeriv l hl u⟫_ℂ +
        (c₂ : ℂ) * ((‖fracPowLinear l hl (β / 2)
          ⟨(u : L2Interval l), fracSubmodule_mono hl (by linarith)
            ((fracSubmodule_half_eq_h1Zero l hl).ge u.2)⟩‖ ^ 2 : ℝ) : ℂ) := by
  have hu_half : (u : L2Interval l) ∈ fracSubmodule l hl (1 / 2) :=
    (fracSubmodule_half_eq_h1Zero l hl).ge u.2
  have hneg_mem_h1 : fracNegPowCLM l hl (sub_nonpos.mpr hβ) (u : L2Interval l) ∈
      h1ZeroSubmodule l := by
    refine (fracSubmodule_half_eq_h1Zero l hl).le ?_
    rw [fracNegPowCLM_apply, fracPowLinear_mem_fracSubmodule_iff hl]
    exact fracSubmodule_mono hl (by linarith) hu_half
  let v_neg : h1ZeroSubmodule l := ⟨_, hneg_mem_h1⟩
  have hW_eq : (⟨_, h2DirichletSubmodule_le_h1ZeroSubmodule l hmem⟩ : h1ZeroSubmodule l) =
      (c₁ : ℂ) • φ + (c₂ : ℂ) • v_neg := by ext; rfl
  refine (inner_dirichletLaplacian_left hl ⟨_, hmem⟩ u).trans ?_
  rw [hW_eq, map_add, map_smul, map_smul, inner_add_left, inner_smul_left, inner_smul_left,
    Complex.conj_ofReal, Complex.conj_ofReal]
  congr 1
  have hv_half : (v_neg : L2Interval l) ∈ fracSubmodule l hl (1 / 2) :=
    (fracSubmodule_half_eq_h1Zero l hl).ge v_neg.2
  rw [← inner_fracPow_half_eq_inner_weakDeriv hl hv_half hu_half v_neg.2 u.2]
  have hcomp : fracPowLinear l hl (1 / 2) ⟨(v_neg : L2Interval l), hv_half⟩ =
      fracPowLinear l hl (1 / 2 + (β - 1))
        ⟨(u : L2Interval l), fracSubmodule_mono hl (by linarith) hu_half⟩ := by
    have hcomp' := fracPowLinear_comp hl (σ₁ := 1 / 2) (σ₂ := β - 1) (u : L2Interval l)
      ((fracSubmodule_eq_top_of_nonpos l hl (sub_nonpos.mpr hβ)).symm ▸ Submodule.mem_top)
      (fracSubmodule_mono hl (by linarith) hu_half)
    simpa only [v_neg, fracNegPowCLM_apply] using hcomp'
  rw [hcomp]
  have hsplit := inner_fracPow_eq_inner_fracPow_of_add_eq hl
    (show (1 / 2 + (β - 1)) + 1 / 2 = β / 2 + β / 2 by ring)
    (fracSubmodule_mono hl (by linarith) hu_half) hu_half
    (fracSubmodule_mono hl (by linarith) hu_half)
    (fracSubmodule_mono hl (by linarith) hu_half)
  rw [hsplit, inner_self_c]

/-- Spectral reduction of $A^{-\beta} A(c_1 \varphi + c_2 A^{\beta - 1} u)$ for
$1/2 \le \beta \le 1$: when $\varphi \in H_0^1(0, l)$ and $c_1 \varphi + c_2 A^{\beta - 1} u \in
\mathfrak{D}(A)$, $A^{-\beta} A(c_1 \varphi + c_2 A^{\beta - 1} u) = c_1 A^{1 - \beta} \varphi +
c_2 u$. -/
theorem fracNegPow_dirichletLaplacian_coupled {l : ℝ} (hl : 0 < l) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hβ_half : 1 / 2 ≤ β)
    (c₁ c₂ : ℝ) (φ : h1ZeroSubmodule l) (u : L2Interval l)
    (hmem : (c₁ : ℂ) • (φ : L2Interval l) +
        (c₂ : ℂ) • fracNegPowCLM l hl (sub_nonpos.mpr hβ1) u ∈
          h2DirichletSubmodule l) :
    fracNegPowCLM l hl (neg_nonpos.mpr hβ0) (dirichletLaplacian l hl ⟨_, hmem⟩) =
      (c₁ : ℂ) • fracPowLinear l hl (1 - β)
          ⟨(φ : L2Interval l), fracSubmodule_mono hl (by linarith)
            ((fracSubmodule_half_eq_h1Zero l hl).ge φ.2)⟩ +
        (c₂ : ℂ) • u := by
  have hW1 : (c₁ : ℂ) • (φ : L2Interval l) +
      (c₂ : ℂ) • fracNegPowCLM l hl (sub_nonpos.mpr hβ1) u ∈ fracSubmodule l hl 1 :=
    (fracSubmodule_one_eq_h2Dirichlet l hl).ge hmem
  have hA : dirichletLaplacian l hl ⟨_, hmem⟩ = fracPowLinear l hl 1 ⟨_, hW1⟩ :=
    (fracPow_one_eq_dirichletLaplacian hl hW1 hmem).symm
  rw [hA]
  refine (sineBasis l hl).repr.injective (lp.ext (funext fun k ↦ ?_))
  have hL1 := sineBasis_repr_fracNegPowCLM l hl (neg_nonpos.mpr hβ0)
    (fracPowLinear l hl 1 ⟨_, hW1⟩) k
  have hL2 := sineBasis_repr_fracPow l hl 1 ⟨_, hW1⟩ k
  have hneg := sineBasis_repr_fracNegPowCLM l hl (sub_nonpos.mpr hβ1) u k
  have hRφ := sineBasis_repr_fracPow l hl (1 - β)
    ⟨(φ : L2Interval l), fracSubmodule_mono hl (by linarith)
      ((fracSubmodule_half_eq_h1Zero l hl).ge φ.2)⟩ k
  have hpos := dirichletEigval_pos hl k
  rw [hL1, hL2, map_add, map_smul, map_smul, map_add, map_smul, map_smul]
  change ((dirichletEigval l k ^ (-β) : ℝ) : ℂ) * (((dirichletEigval l k ^ (1 : ℝ) : ℝ) : ℂ) *
      ((c₁ : ℂ) * (sineBasis l hl).repr (φ : L2Interval l) k +
        (c₂ : ℂ) * (sineBasis l hl).repr (fracNegPowCLM l hl (sub_nonpos.mpr hβ1) u) k)) =
    (c₁ : ℂ) * (sineBasis l hl).repr (fracPowLinear l hl (1 - β) _) k +
      (c₂ : ℂ) * (sineBasis l hl).repr u k
  rw [hneg, hRφ]
  have hc1 : ((dirichletEigval l k ^ (-β) : ℝ) : ℂ) * ((dirichletEigval l k ^ (1 : ℝ) : ℝ) : ℂ) =
      ((dirichletEigval l k ^ (1 - β) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add hpos, show -β + 1 = 1 - β by ring]
  have hc2 : ((dirichletEigval l k ^ (1 - β) : ℝ) : ℂ) *
      ((dirichletEigval l k ^ (β - 1) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add hpos,
      show (1 - β) + (β - 1) = 0 by ring, Real.rpow_zero, Complex.ofReal_one]
  set e1 : ℂ := ((dirichletEigval l k ^ (-β) : ℝ) : ℂ)
  set e2 : ℂ := ((dirichletEigval l k ^ (1 : ℝ) : ℝ) : ℂ)
  set e3 : ℂ := ((dirichletEigval l k ^ (1 - β) : ℝ) : ℂ)
  set e4 : ℂ := ((dirichletEigval l k ^ (β - 1) : ℝ) : ℂ)
  set a : ℂ := (sineBasis l hl).repr (φ : L2Interval l) k
  set b : ℂ := (sineBasis l hl).repr u k
  calc e1 * (e2 * ((c₁ : ℂ) * a + (c₂ : ℂ) * (e4 * b)))
      = (e1 * e2) * ((c₁ : ℂ) * a + (c₂ : ℂ) * (e4 * b)) := by ring
    _ = e3 * ((c₁ : ℂ) * a + (c₂ : ℂ) * (e4 * b)) := by rw [hc1]
    _ = (c₁ : ℂ) * (e3 * a) + (c₂ : ℂ) * ((e3 * e4) * b) := by ring
    _ = (c₁ : ℂ) * (e3 * a) + (c₂ : ℂ) * b := by rw [hc2, one_mul]

end Helpers

/-! ### 2. All-$[0, 1]^3$ Resolvent Estimates (`Lemma62`, `Lemma52`, `Lemma72`, `Lemma82`) -/

section AllExponentsEstimates

/-- Lemma `Lemma62` (`\eqref{EcA12v}`): for all $(\beta_1, \beta_2, \beta_3) \in [0, 1]^3$,
there exists $C > 0$ independent of $\lambda \in \mathbb{R}$ such that
$\|A^{1/2} v\|^2 = \|\partial_x v\|^2 \le C \|F\|_{\mathbb{H}_2} \|U\|_{\mathbb{H}_2}$. -/
theorem lemma62 (P : NanotubeSystem2Coeffs) :
    ∃ C : ℝ, 0 < C ∧ ∀ (lam : ℝ) (U : opB2Domain P) {F : PhaseSpace2 P},
      ((lam : ℂ) * Complex.I) • (U : PhaseSpace2 P) - opB2 P U = F →
        ‖weakDeriv P.l P.hl ⟨U.1.v, ((mem_opB2Domain_iff P U.1).mp U.2).v_mem⟩‖ ^ 2 ≤
          C * ‖F‖ * ‖(U : PhaseSpace2 P)‖ := by
  obtain ⟨K₀, hK₀, hU_ap⟩ := norm_sq_le_of_apriori_all_real P
  let cψ' : ℝ := (Real.sqrt P.b₁)⁻¹
  let cφψ : ℝ := (Real.sqrt P.κ₁)⁻¹
  let cθ : ℝ := (Real.sqrt P.ρ₅)⁻¹
  let cv : ℝ := (Real.sqrt P.ρ₂)⁻¹
  let cK : ℝ := P.K⁻¹
  let η : ℝ := P.δ / (2 * P.ρ₅)
  have hη : 0 < η := by positivity [P.hδ, P.hρ₅]
  let C_raw : ℝ := (P.b₁ / P.ρ₂) * ((1 / 2) * cK + (1 / 2) * (cψ' ^ 2 * K₀)) +
    (P.δ / P.ρ₂) * cK + (P.κ₁ / P.ρ₂) * (cθ * cφψ * K₀) + cθ * cv +
    (4 * η)⁻¹ * (P.K / P.ρ₅) ^ 2 * cK + cθ * cv
  let C : ℝ := (2 * P.ρ₅ / P.δ) * C_raw + 1
  have hC_pos : 0 < C := by
    have hraw : 0 ≤ C_raw := by
      positivity [P.hb₁.le, P.hρ₂.le, P.hδ.le, P.hκ₁.le, P.hK.le, P.hρ₅.le, hK₀.le, hη.le]
    have hcoeff : 0 ≤ 2 * P.ρ₅ / P.δ := by positivity [P.hρ₅.le, P.hδ.le]
    dsimp only [C]; nlinarith
  refine ⟨C, hC_pos, fun lam U F hF ↦ ?_⟩
  have hm := (mem_opB2Domain_iff P U.1).mp U.2
  obtain ⟨_, _, _, h4, _, _, _, _, h9⟩ := system2_resolvent_eq P lam U hF
  let v₁ : h1ZeroSubmodule P.l := ⟨U.1.v, hm.v_mem⟩
  let θ₁ : h1ZeroSubmodule P.l := ⟨U.1.θ, theta_mem_h1Zero_of_mem_opB2Domain U.2⟩
  let Wθ : h2DirichletSubmodule P.l := ⟨(P.K : ℂ) • U.1.θ + (P.δ : ℂ) • U.1.v, hm.theta_coupled_mem⟩
  let Wψ : h2DirichletSubmodule P.l :=
    ⟨(P.b₁ : ℂ) • (U.1.ψ : L2Interval P.l) - (P.δ : ℂ) • U.1.θ, hm.psi_coupled_mem⟩
  have hWθ_h1 : (⟨(Wθ : L2Interval P.l), h2DirichletSubmodule_le_h1ZeroSubmodule P.l Wθ.2⟩ :
      h1ZeroSubmodule P.l) = (P.K : ℂ) • θ₁ + (P.δ : ℂ) • v₁ := by ext; rfl
  have hWψ_h1 : (⟨(Wψ : L2Interval P.l), h2DirichletSubmodule_le_h1ZeroSubmodule P.l Wψ.2⟩ :
      h1ZeroSubmodule P.l) = (P.b₁ : ℂ) • U.1.ψ - (P.δ : ℂ) • θ₁ := by ext; rfl
  have hAWθ : ⟪dirichletLaplacian P.l P.hl Wθ, (v₁ : L2Interval P.l)⟫_ℂ =
      (P.K : ℂ) * ⟪weakDeriv P.l P.hl θ₁, weakDeriv P.l P.hl v₁⟫_ℂ +
        (P.δ : ℂ) * ((‖weakDeriv P.l P.hl v₁‖ ^ 2 : ℝ) : ℂ) := by
    refine (inner_dirichletLaplacian_left P.hl Wθ v₁).trans ?_
    rw [hWθ_h1, map_add, map_smul, map_smul, inner_add_left, inner_smul_left, inner_smul_left,
      Complex.conj_ofReal, Complex.conj_ofReal, inner_self_c]
  have hAWψ : ⟪(θ₁ : L2Interval P.l), dirichletLaplacian P.l P.hl Wψ⟫_ℂ =
      (P.b₁ : ℂ) * ⟪weakDeriv P.l P.hl θ₁, weakDeriv P.l P.hl U.1.ψ⟫_ℂ -
        (P.δ : ℂ) * ((‖weakDeriv P.l P.hl θ₁‖ ^ 2 : ℝ) : ℂ) := by
    refine (inner_dirichletLaplacian_right P.hl Wψ θ₁).trans ?_
    rw [hWψ_h1, map_sub, map_smul, map_smul, inner_sub_right, inner_smul_right, inner_smul_right,
      inner_self_c]
  have hilamv : ((lam : ℂ) * Complex.I) • U.1.v =
      (-(P.ρ₂⁻¹ : ℂ)) • dirichletLaplacian P.l P.hl Wψ +
        (P.κ₁ / P.ρ₂ : ℂ) • (weakDeriv P.l P.hl U.1.φ - (U.1.ψ : L2Interval P.l)) + F.v := by
    rw [← h4]; module
  have hθ_ilamv : ⟪((lam : ℂ) * Complex.I) • U.1.θ, (v₁ : L2Interval P.l)⟫_ℂ =
      -⟪(θ₁ : L2Interval P.l), ((lam : ℂ) * Complex.I) • U.1.v⟫_ℂ := by
    rw [inner_smul_left, inner_smul_right, conj_ofReal_mul_I]; ring
  have hθ_ilamv' : ⟪(θ₁ : L2Interval P.l), ((lam : ℂ) * Complex.I) • U.1.v⟫_ℂ =
      -((P.b₁ / P.ρ₂ : ℝ) : ℂ) * ⟪weakDeriv P.l P.hl θ₁, weakDeriv P.l P.hl U.1.ψ⟫_ℂ +
        ((P.δ / P.ρ₂ : ℝ) : ℂ) * ((‖weakDeriv P.l P.hl θ₁‖ ^ 2 : ℝ) : ℂ) +
        ((P.κ₁ / P.ρ₂ : ℝ) : ℂ) * ⟪U.1.θ, weakDeriv P.l P.hl U.1.φ - (U.1.ψ : L2Interval P.l)⟫_ℂ +
        ⟪U.1.θ, F.v⟫_ℂ := by
    rw [hilamv, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, hAWψ]
    push_cast; ring
  have hpair := congrArg (fun x : L2Interval P.l ↦ ⟪x, (v₁ : L2Interval P.l)⟫_ℂ) h9
  have hid : ((P.δ / P.ρ₅ : ℝ) : ℂ) * ((‖weakDeriv P.l P.hl v₁‖ ^ 2 : ℝ) : ℂ) =
      -((P.b₁ / P.ρ₂ : ℝ) : ℂ) * ⟪weakDeriv P.l P.hl θ₁, weakDeriv P.l P.hl U.1.ψ⟫_ℂ +
        ((P.δ / P.ρ₂ : ℝ) : ℂ) * ((‖weakDeriv P.l P.hl θ₁‖ ^ 2 : ℝ) : ℂ) +
        ((P.κ₁ / P.ρ₂ : ℝ) : ℂ) * ⟪U.1.θ, weakDeriv P.l P.hl U.1.φ - (U.1.ψ : L2Interval P.l)⟫_ℂ +
        ⟪U.1.θ, F.v⟫_ℂ -
        ((P.K / P.ρ₅ : ℝ) : ℂ) * ⟪weakDeriv P.l P.hl θ₁, weakDeriv P.l P.hl v₁⟫_ℂ +
        ⟪F.θ, U.1.v⟫_ℂ := by
    rw [inner_add_left, hθ_ilamv, hθ_ilamv', inner_smul_left, map_inv₀, Complex.conj_ofReal]
      at hpair
    dsimp only [Wθ] at hAWθ
    rw [hAWθ] at hpair
    push_cast at hpair ⊢
    linear_combination hpair
  have hre := congrArg Complex.re hid
  simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.neg_im, neg_zero, zero_mul, sub_zero] at hre
  have hdθ := norm_weakDeriv_theta_sq_le P lam U hF
  have hU_sq := hU_ap lam U hF
  have hnn_FU : 0 ≤ ‖F‖ * ‖(U : PhaseSpace2 P)‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hψ_sq : ‖weakDeriv P.l P.hl U.1.ψ‖ ^ 2 ≤ (cψ' ^ 2 * K₀) * (‖F‖ * ‖(U : PhaseSpace2 P)‖) := by
    have h2 : ‖weakDeriv P.l P.hl U.1.ψ‖ ^ 2 ≤ cψ' ^ 2 * ‖(U : PhaseSpace2 P)‖ ^ 2 :=
      ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr
        (PhaseSpace2.norm_weakDeriv_psi_le U.1)).trans_eq (by ring)
    exact (h2.trans (mul_le_mul_of_nonneg_left hU_sq (sq_nonneg _))).trans_eq (by ring)
  have ht1 : -(P.b₁ / P.ρ₂ * (⟪weakDeriv P.l P.hl θ₁, weakDeriv P.l P.hl U.1.ψ⟫_ℂ).re) ≤
      (P.b₁ / P.ρ₂) * ((1 / 2) * cK + (1 / 2) * (cψ' ^ 2 * K₀)) *
        (‖F‖ * ‖(U : PhaseSpace2 P)‖) := by
    have h1 := ((neg_le_abs _).trans (abs_re_inner_le (weakDeriv P.l P.hl θ₁)
      (weakDeriv P.l P.hl U.1.ψ))).trans (am_gm_mul_le _ _)
    have h2 : (1 / 2 : ℝ) * ‖weakDeriv P.l P.hl θ₁‖ ^ 2 +
        (1 / 2 : ℝ) * ‖weakDeriv P.l P.hl U.1.ψ‖ ^ 2 ≤
        ((1 / 2) * cK + (1 / 2) * (cψ' ^ 2 * K₀)) * (‖F‖ * ‖(U : PhaseSpace2 P)‖) := by
      dsimp only [cK]; linarith only [hdθ, hψ_sq]
    have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) (div_pos P.hb₁ P.hρ₂).le
    linarith only [h3]
  have ht2 : P.δ / P.ρ₂ * ‖weakDeriv P.l P.hl θ₁‖ ^ 2 ≤
      (P.δ / P.ρ₂) * cK * (‖F‖ * ‖(U : PhaseSpace2 P)‖) :=
    (mul_le_mul_of_nonneg_left hdθ (div_pos P.hδ P.hρ₂).le).trans_eq (by ring)
  have ht3 : P.κ₁ / P.ρ₂ *
      (⟪U.1.θ, weakDeriv P.l P.hl U.1.φ - (U.1.ψ : L2Interval P.l)⟫_ℂ).re ≤
      (P.κ₁ / P.ρ₂) * (cθ * cφψ * K₀) * (‖F‖ * ‖(U : PhaseSpace2 P)‖) := by
    have h1 := (re_inner_le_norm_mul U.1.θ _).trans (prod_bound_UU (by positivity) (by positivity)
      (PhaseSpace2.norm_theta_le U.1) (PhaseSpace2.norm_weakDeriv_phi_sub_psi_le U.1) hU_sq)
    exact (mul_le_mul_of_nonneg_left h1 (div_pos P.hκ₁ P.hρ₂).le).trans_eq (by ring)
  have ht4 : (⟪U.1.θ, F.v⟫_ℂ).re ≤ (cθ * cv) * (‖F‖ * ‖(U : PhaseSpace2 P)‖) :=
    (re_inner_le_norm_mul U.1.θ F.v).trans
      (prod_bound_UF (by positivity) (PhaseSpace2.norm_theta_le U.1) (PhaseSpace2.norm_v_le F))
  have ht5 : -(P.K / P.ρ₅ * (⟪weakDeriv P.l P.hl θ₁, weakDeriv P.l P.hl v₁⟫_ℂ).re) ≤
      (4 * η)⁻¹ * (P.K / P.ρ₅) ^ 2 * cK * (‖F‖ * ‖(U : PhaseSpace2 P)‖) +
        η * ‖weakDeriv P.l P.hl v₁‖ ^ 2 := by
    have h1 : -(⟪weakDeriv P.l P.hl θ₁, weakDeriv P.l P.hl v₁⟫_ℂ).re ≤
        ‖weakDeriv P.l P.hl θ₁‖ * ‖weakDeriv P.l P.hl v₁‖ :=
      (neg_le_abs _).trans (abs_re_inner_le _ _)
    have h2 : P.K / P.ρ₅ * (-(⟪weakDeriv P.l P.hl θ₁, weakDeriv P.l P.hl v₁⟫_ℂ).re) ≤
        (P.K / P.ρ₅ * ‖weakDeriv P.l P.hl θ₁‖) * ‖weakDeriv P.l P.hl v₁‖ := by
      have hm1 := mul_le_mul_of_nonneg_left h1 (div_pos P.hK P.hρ₅).le
      linarith only [hm1]
    have h3 := h2.trans (young_mul_le hη)
    have h4 : (4 * η)⁻¹ * (P.K / P.ρ₅ * ‖weakDeriv P.l P.hl θ₁‖) ^ 2 ≤
        (4 * η)⁻¹ * (P.K / P.ρ₅) ^ 2 * cK * (‖F‖ * ‖(U : PhaseSpace2 P)‖) := by
      rw [mul_pow]
      have hm2 := mul_le_mul_of_nonneg_left hdθ (by positivity [hη, P.hK, P.hρ₅] :
        0 ≤ (4 * η)⁻¹ * (P.K / P.ρ₅) ^ 2)
      linarith only [hm2]
    linarith only [h3, h4]
  have ht6 : (⟪F.θ, U.1.v⟫_ℂ).re ≤ (cθ * cv) * (‖F‖ * ‖(U : PhaseSpace2 P)‖) :=
    (re_inner_le_norm_mul F.θ U.1.v).trans
      (prod_bound_FU (by positivity) (PhaseSpace2.norm_theta_le F) (PhaseSpace2.norm_v_le U.1))
  have hhalf : (P.δ / (2 * P.ρ₅)) * ‖weakDeriv P.l P.hl v₁‖ ^ 2 ≤
      C_raw * (‖F‖ * ‖(U : PhaseSpace2 P)‖) := by
    have hcomb : (P.δ / P.ρ₅) * ‖weakDeriv P.l P.hl v₁‖ ^ 2 ≤
        C_raw * (‖F‖ * ‖(U : PhaseSpace2 P)‖) + η * ‖weakDeriv P.l P.hl v₁‖ ^ 2 := by
      dsimp only [C_raw]; linarith only [hre, ht1, ht2, ht3, ht4, ht5, ht6]
    have hsub : P.δ / P.ρ₅ - η = P.δ / (2 * P.ρ₅) := by
      dsimp only [η]; field_simp [P.hρ₅.ne']; ring
    linarith only [hcomb, show (P.δ / P.ρ₅ - η) * ‖weakDeriv P.l P.hl v₁‖ ^ 2 =
      (P.δ / (2 * P.ρ₅)) * ‖weakDeriv P.l P.hl v₁‖ ^ 2 by rw [hsub]]
  have hmul_inv := scale_div_le P.hδ (mul_pos two_pos P.hρ₅) hhalf
  dsimp only [C]
  nlinarith only [hmul_inv, hnn_FU]

/-- Lemma `Lemma52` item `(i)` (`\eqref{Item01Lemma52}`): for all
$(\beta_1, \beta_2, \beta_3) \in [0, 1]^3$ and every $\delta > 0$, there exists $C > 0$ such that
$|\lambda| \|\theta\|^2 \le C \|F\|_{\mathbb{H}_2} \|U\|_{\mathbb{H}_2}$ when
$|\lambda| > \delta$. -/
theorem lemma52_i (P : NanotubeSystem2Coeffs) :
    ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ lam : ℝ, δ < |lam| →
      ∀ (U : opB2Domain P) {F : PhaseSpace2 P},
        ((lam : ℂ) * Complex.I) • (U : PhaseSpace2 P) - opB2 P U = F →
          |lam| * ‖U.1.θ‖ ^ 2 ≤ C * ‖F‖ * ‖(U : PhaseSpace2 P)‖ := by
  intro δ _
  obtain ⟨C₆₂, hC₆₂_pos, h62⟩ := lemma62 P
  let cθ : ℝ := (Real.sqrt P.ρ₅)⁻¹
  let C : ℝ := cθ ^ 2 + (P.δ / P.ρ₅) * ((1 / 2) * P.K⁻¹ + (1 / 2) * C₆₂) + 1
  have hC_pos : 0 < C := by positivity [P.hρ₅, P.hδ, P.hK, hC₆₂_pos]
  refine ⟨C, hC_pos, fun lam _ U F hF ↦ ?_⟩
  have hm := (mem_opB2Domain_iff P U.1).mp U.2
  obtain ⟨_, _, _, _, _, _, _, _, h9⟩ := system2_resolvent_eq P lam U hF
  let v₁ : h1ZeroSubmodule P.l := ⟨U.1.v, hm.v_mem⟩
  let θ₁ : h1ZeroSubmodule P.l := ⟨U.1.θ, theta_mem_h1Zero_of_mem_opB2Domain U.2⟩
  let Wθ : h2DirichletSubmodule P.l := ⟨(P.K : ℂ) • U.1.θ + (P.δ : ℂ) • U.1.v, hm.theta_coupled_mem⟩
  have hWθ_h1 : (⟨(Wθ : L2Interval P.l), h2DirichletSubmodule_le_h1ZeroSubmodule P.l Wθ.2⟩ :
      h1ZeroSubmodule P.l) = (P.K : ℂ) • θ₁ + (P.δ : ℂ) • v₁ := by ext; rfl
  have hAWθ : ⟪(θ₁ : L2Interval P.l), dirichletLaplacian P.l P.hl Wθ⟫_ℂ =
      (P.K : ℂ) * ((‖weakDeriv P.l P.hl θ₁‖ ^ 2 : ℝ) : ℂ) +
        (P.δ : ℂ) * ⟪weakDeriv P.l P.hl θ₁, weakDeriv P.l P.hl v₁⟫_ℂ := by
    refine (inner_dirichletLaplacian_right P.hl Wθ θ₁).trans ?_
    rw [hWθ_h1, map_add, map_smul, map_smul, inner_add_right, inner_smul_right, inner_smul_right,
      inner_self_c]
  have hpair := congrArg (fun x : L2Interval P.l ↦ ⟪(θ₁ : L2Interval P.l), x⟫_ℂ) h9
  have hid : ((lam : ℂ) * Complex.I) * ((‖U.1.θ‖ ^ 2 : ℝ) : ℂ) =
      ⟪U.1.θ, F.θ⟫_ℂ - ((P.K / P.ρ₅ : ℝ) : ℂ) * ((‖weakDeriv P.l P.hl θ₁‖ ^ 2 : ℝ) : ℂ) -
        ((P.δ / P.ρ₅ : ℝ) : ℂ) * ⟪weakDeriv P.l P.hl θ₁, weakDeriv P.l P.hl v₁⟫_ℂ := by
    rw [inner_add_right, inner_smul_right, inner_smul_right, inner_self_c, hAWθ] at hpair
    push_cast at hpair ⊢
    linear_combination hpair
  have him := congrArg Complex.im hid
  simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_one, mul_zero, zero_mul, add_zero, sub_zero, zero_add] at him
  have habs : |lam| * ‖U.1.θ‖ ^ 2 ≤
      ‖U.1.θ‖ * ‖F.θ‖ + (P.δ / P.ρ₅) * (‖weakDeriv P.l P.hl θ₁‖ * ‖weakDeriv P.l P.hl v₁‖) := by
    rw [← abs_mul_sq lam ‖U.1.θ‖, him]
    exact (abs_sub _ _).trans (add_le_add (abs_im_inner_le _ _)
      (abs_mul_im_inner_le (div_pos P.hδ P.hρ₅) _ _))
  have ht1 : ‖U.1.θ‖ * ‖F.θ‖ ≤ cθ ^ 2 * (‖F‖ * ‖(U : PhaseSpace2 P)‖) := by
    simpa only [sq] using prod_bound_UF (by positivity)
      (PhaseSpace2.norm_theta_le U.1) (PhaseSpace2.norm_theta_le F)
  have hdθ := norm_weakDeriv_theta_sq_le P lam U hF
  have hdv := h62 lam U hF
  have ht2 : (P.δ / P.ρ₅) * (‖weakDeriv P.l P.hl θ₁‖ * ‖weakDeriv P.l P.hl v₁‖) ≤
      (P.δ / P.ρ₅) * ((1 / 2) * P.K⁻¹ + (1 / 2) * C₆₂) * (‖F‖ * ‖(U : PhaseSpace2 P)‖) := by
    have h1 := am_gm_mul_le ‖weakDeriv P.l P.hl θ₁‖ ‖weakDeriv P.l P.hl v₁‖
    have h2 : (1 / 2) * ‖weakDeriv P.l P.hl θ₁‖ ^ 2 + (1 / 2) * ‖weakDeriv P.l P.hl v₁‖ ^ 2 ≤
        ((1 / 2) * P.K⁻¹ + (1 / 2) * C₆₂) * (‖F‖ * ‖(U : PhaseSpace2 P)‖) := by
      linarith only [hdθ, hdv]
    exact (mul_le_mul_of_nonneg_left (h1.trans h2) (div_pos P.hδ P.hρ₅).le).trans_eq (by ring)
  have hnn_FU : 0 ≤ ‖F‖ * ‖(U : PhaseSpace2 P)‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  dsimp only [C]
  nlinarith only [habs, ht1, ht2, hnn_FU]

/-- All-$[0, 1]^3$ reduction `\eqref{Eq04Lemma052}` in `Lemma \ref{Lemma52} (iv)`:
$|\lambda| \|\varphi_x - \psi\|^2 \le
C (|\lambda| \|u\|^2 + \|F\|_{\mathbb{H}_2} \|U\|_{\mathbb{H}_2})$. -/
theorem lemma52_iv_reduction (P : NanotubeSystem2Coeffs) :
    ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ lam : ℝ, δ < |lam| →
      ∀ (U : opB2Domain P) {F : PhaseSpace2 P},
        ((lam : ℂ) * Complex.I) • (U : PhaseSpace2 P) - opB2 P U = F →
          |lam| * ‖weakDeriv P.l P.hl U.1.φ - (U.1.ψ : L2Interval P.l)‖ ^ 2 ≤
            C * (|lam| * ‖U.1.u‖ ^ 2 + ‖F‖ * ‖(U : PhaseSpace2 P)‖) := by
  intro δ _
  obtain ⟨K₀, _, hU_ap⟩ := norm_sq_le_of_apriori_all_real P
  let cu : ℝ := (Real.sqrt P.ρ₁)⁻¹
  let cv : ℝ := (Real.sqrt P.ρ₂)⁻¹
  let cj : ℝ := (Real.sqrt P.jmath)⁻¹
  let cφψ : ℝ := (Real.sqrt P.κ₁)⁻¹
  let C_rem : ℝ := (P.ρ₁ / P.κ₁) * (cu * cu) + (P.jmath / P.κ₁) * (cj * cu * K₀) +
    cφψ * cv * K₀ + cφψ * cφψ
  let C : ℝ := max (P.ρ₁ / P.κ₁) C_rem + 1
  have hC_pos : 0 < C := by
    have h1 : 0 ≤ max (P.ρ₁ / P.κ₁) C_rem := le_trans (div_pos P.hρ₁ P.hκ₁).le (le_max_left _ _)
    dsimp only [C]; linarith
  refine ⟨C, hC_pos, fun lam _ U F hF ↦ ?_⟩
  have hm := (mem_opB2Domain_iff P U.1).mp U.2
  obtain ⟨h1, h2, h3, _, _, _, _, _, _⟩ := system2_resolvent_eq P lam U hF
  let u₁ : h1ZeroSubmodule P.l := ⟨U.1.u, hm.u_mem⟩
  let Wφ : h2DirichletSubmodule P.l :=
    ⟨(P.κ₁ : ℂ) • (U.1.φ : L2Interval P.l) +
      (P.γ₁ : ℂ) • fracNegPowCLM P.l P.hl (sub_nonpos.mpr P.hβ₁.2) U.1.u, hm.phi_coupled_mem⟩
  let d : L2Interval P.l := weakDeriv P.l P.hl U.1.φ - (U.1.ψ : L2Interval P.l)
  let df : L2Interval P.l := weakDeriv P.l P.hl F.φ - (F.ψ : L2Interval P.l)
  have hd1 : ((lam : ℂ) * Complex.I) • weakDeriv P.l P.hl U.1.φ - weakDeriv P.l P.hl u₁ =
      weakDeriv P.l P.hl F.φ := by
    simpa only [map_sub, map_smul] using congrArg (weakDeriv P.l P.hl) h1
  have h3_l2 : ((lam : ℂ) * Complex.I) • (U.1.ψ : L2Interval P.l) - U.1.v =
      (F.ψ : L2Interval P.l) := by
    simpa only [Submodule.coe_sub, Submodule.coe_smul] using
      congrArg (fun x : h1ZeroSubmodule P.l ↦ (x : L2Interval P.l)) h3
  have hdiff : ((lam : ℂ) * Complex.I) • d = (weakDeriv P.l P.hl u₁ - U.1.v) + df := by
    dsimp only [d, df]; rw [← hd1, ← h3_l2, smul_sub]; abel
  have hAWφ := inner_dirichletLaplacian_coupled P.hl P.hβ₁.2 P.κ₁ P.γ₁ U.1.φ u₁ hm.phi_coupled_mem
  have hAWφ_eq : dirichletLaplacian P.l P.hl Wφ =
      (P.ρ₁ : ℂ) • F.u - ((P.ρ₁ : ℂ) * ((lam : ℂ) * Complex.I)) • U.1.u -
        (P.κ₁ : ℂ) • weakDeriv P.l P.hl U.1.ψ +
        (P.jmath : ℂ) • ((U.1.y : L2Interval P.l) - (U.1.φ : L2Interval P.l)) := by
    have hρ₁ : (P.ρ₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.hρ₁.ne'
    have hmul := congrArg (fun x : L2Interval P.l ↦ (P.ρ₁ : ℂ) • x) h2
    simp only [smul_add, smul_sub, smul_smul] at hmul
    rw [mul_inv_cancel₀ hρ₁, one_smul, mul_div_cancel₀ _ hρ₁, mul_div_cancel₀ _ hρ₁] at hmul
    rw [← hmul]; module
  have hdu : (P.κ₁ : ℂ) * ⟪d, weakDeriv P.l P.hl u₁⟫_ℂ =
      ((P.ρ₁ : ℂ) * ((lam : ℂ) * Complex.I)) * ((‖U.1.u‖ ^ 2 : ℝ) : ℂ) -
        (P.γ₁ : ℂ) * ((‖fracPowLinear P.l P.hl (P.β₁ / 2)
          ⟨U.1.u, fracSubmodule_mono P.hl (by linarith [P.hβ₁.2])
            ((fracSubmodule_half_eq_h1Zero P.l P.hl).ge hm.u_mem)⟩‖ ^ 2 : ℝ) : ℂ) +
        (P.ρ₁ : ℂ) * ⟪F.u, U.1.u⟫_ℂ +
        (P.jmath : ℂ) * ⟪(U.1.y : L2Interval P.l) - (U.1.φ : L2Interval P.l), U.1.u⟫_ℂ := by
    have hpair2 := congrArg (fun x : L2Interval P.l ↦ ⟪x, U.1.u⟫_ℂ) hAWφ_eq
    rw [inner_add_left, inner_sub_left, inner_sub_left, inner_smul_left, inner_smul_left,
      inner_smul_left, inner_smul_left, Complex.conj_ofReal, Complex.conj_ofReal,
      Complex.conj_ofReal, map_mul, Complex.conj_ofReal, conj_ofReal_mul_I, inner_self_c,
      inner_weakDeriv_left P.hl U.1.ψ u₁] at hpair2
    have hpair2' := hAWφ.symm.trans hpair2
    dsimp only [d]; rw [inner_sub_left]
    linear_combination hpair2'
  have hmain : ((lam : ℂ) * Complex.I) * ((‖d‖ ^ 2 : ℝ) : ℂ) =
      (((P.ρ₁ / P.κ₁ : ℝ) : ℂ) * ((lam : ℂ) * Complex.I)) * ((‖U.1.u‖ ^ 2 : ℝ) : ℂ) -
        ((P.γ₁ / P.κ₁ : ℝ) : ℂ) * ((‖fracPowLinear P.l P.hl (P.β₁ / 2)
          ⟨U.1.u, fracSubmodule_mono P.hl (by linarith [P.hβ₁.2])
            ((fracSubmodule_half_eq_h1Zero P.l P.hl).ge hm.u_mem)⟩‖ ^ 2 : ℝ) : ℂ) +
        ((P.ρ₁ / P.κ₁ : ℝ) : ℂ) * ⟪F.u, U.1.u⟫_ℂ +
        ((P.jmath / P.κ₁ : ℝ) : ℂ) *
          ⟪(U.1.y : L2Interval P.l) - (U.1.φ : L2Interval P.l), U.1.u⟫_ℂ -
        ⟪d, U.1.v⟫_ℂ + ⟪d, df⟫_ℂ := by
    have hκ₁ : (P.κ₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.hκ₁.ne'
    have hpair1 := congrArg (fun x : L2Interval P.l ↦ ⟪d, x⟫_ℂ) hdiff
    rw [inner_smul_right, inner_self_c, inner_add_right, inner_sub_right] at hpair1
    have hdiv : ⟪d, weakDeriv P.l P.hl u₁⟫_ℂ =
        (P.κ₁ : ℂ)⁻¹ * ((P.κ₁ : ℂ) * ⟪d, weakDeriv P.l P.hl u₁⟫_ℂ) := by
      rw [← mul_assoc, inv_mul_cancel₀ hκ₁, one_mul]
    rw [hdiv, hdu] at hpair1
    push_cast at hpair1 ⊢
    field_simp [hκ₁] at hpair1 ⊢
    linear_combination hpair1
  have him := congrArg Complex.im hmain
  simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_one, mul_zero, zero_mul, add_zero, sub_zero, zero_add] at him
  have hU_sq := hU_ap lam U hF
  have habs : |lam| * ‖d‖ ^ 2 ≤
      (P.ρ₁ / P.κ₁) * (|lam| * ‖U.1.u‖ ^ 2) +
        (P.ρ₁ / P.κ₁) * (‖F.u‖ * ‖U.1.u‖) +
        (P.jmath / P.κ₁) * (‖(U.1.y : L2Interval P.l) - (U.1.φ : L2Interval P.l)‖ * ‖U.1.u‖) +
        ‖d‖ * ‖U.1.v‖ + ‖d‖ * ‖df‖ := by
    rw [← abs_mul_sq lam ‖d‖, him]
    have htri : ∀ a b c e f : ℝ, |a + b + c - e + f| ≤ |a| + |b| + |c| + |e| + |f| := by
      intro a b c e f
      have h1 := abs_add_le (a + b + c - e) f
      have h2 := abs_sub (a + b + c) e
      have h3 := abs_add_le (a + b) c
      have h4 := abs_add_le a b
      linarith only [h1, h2, h3, h4]
    refine (htri _ _ _ _ _).trans ?_
    linarith only [abs_mul_mul_sq (div_pos P.hρ₁ P.hκ₁) lam ‖U.1.u‖,
      abs_mul_im_inner_le (div_pos P.hρ₁ P.hκ₁) F.u U.1.u,
      abs_mul_im_inner_le (div_pos P.hjmath P.hκ₁)
        ((U.1.y : L2Interval P.l) - (U.1.φ : L2Interval P.l)) U.1.u,
      abs_im_inner_le d U.1.v, abs_im_inner_le d df]
  have hb1 := mul_le_mul_of_nonneg_left
    (prod_bound_FU (by positivity) (PhaseSpace2.norm_u_le F) (PhaseSpace2.norm_u_le U.1))
    (div_pos P.hρ₁ P.hκ₁).le
  have hb2 := mul_le_mul_of_nonneg_left
    (prod_bound_UU (by positivity) (by positivity) (PhaseSpace2.norm_y_sub_phi_le U.1)
      (PhaseSpace2.norm_u_le U.1) hU_sq)
    (div_pos P.hjmath P.hκ₁).le
  have hb3 := prod_bound_UU (by positivity) (by positivity)
    (PhaseSpace2.norm_weakDeriv_phi_sub_psi_le U.1) (PhaseSpace2.norm_v_le U.1) hU_sq
  have hb4 := prod_bound_UF (by positivity)
    (PhaseSpace2.norm_weakDeriv_phi_sub_psi_le U.1) (PhaseSpace2.norm_weakDeriv_phi_sub_psi_le F)
  have hstep : |lam| * ‖d‖ ^ 2 ≤
      (P.ρ₁ / P.κ₁) * (|lam| * ‖U.1.u‖ ^ 2) + C_rem * (‖F‖ * ‖(U : PhaseSpace2 P)‖) := by
    dsimp only [C_rem, d, df] at *; linarith only [habs, hb1, hb2, hb3, hb4]
  have hnn_u : 0 ≤ |lam| * ‖U.1.u‖ ^ 2 := mul_nonneg (abs_nonneg _) (sq_nonneg _)
  have hnn_FU : 0 ≤ ‖F‖ * ‖(U : PhaseSpace2 P)‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hC1 : P.ρ₁ / P.κ₁ ≤ C := by dsimp only [C]; linarith only [le_max_left (P.ρ₁ / P.κ₁) C_rem]
  have hC2 : C_rem ≤ C := by dsimp only [C]; linarith only [le_max_right (P.ρ₁ / P.κ₁) C_rem]
  nlinarith only [hstep, hC1, hC2, hnn_u, hnn_FU]

/-- All-$[0, 1]^3$ reduction `\eqref{Eq06Lemma052}` in `Lemma \ref{Lemma52} (v)`:
$|\lambda| \|y_x - z\|^2 \le C (|\lambda| \|s\|^2 + \|F\|_{\mathbb{H}_2} \|U\|_{\mathbb{H}_2})$. -/
theorem lemma52_v_reduction (P : NanotubeSystem2Coeffs) :
    ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ lam : ℝ, δ < |lam| →
      ∀ (U : opB2Domain P) {F : PhaseSpace2 P},
        ((lam : ℂ) * Complex.I) • (U : PhaseSpace2 P) - opB2 P U = F →
          |lam| * ‖weakDeriv P.l P.hl U.1.y - (U.1.z : L2Interval P.l)‖ ^ 2 ≤
            C * (|lam| * ‖U.1.s‖ ^ 2 + ‖F‖ * ‖(U : PhaseSpace2 P)‖) := by
  intro δ _
  obtain ⟨K₀, _, hU_ap⟩ := norm_sq_le_of_apriori_all_real P
  let cs : ℝ := (Real.sqrt P.ρ₃)⁻¹
  let cw : ℝ := (Real.sqrt P.ρ₄)⁻¹
  let cj : ℝ := (Real.sqrt P.jmath)⁻¹
  let cyz : ℝ := (Real.sqrt P.κ₂)⁻¹
  let C_rem : ℝ := (P.ρ₃ / P.κ₂) * (cs * cs) + (P.jmath / P.κ₂) * (cj * cs * K₀) +
    cyz * cw * K₀ + cyz * cyz
  let C : ℝ := max (P.ρ₃ / P.κ₂) C_rem + 1
  have hC_pos : 0 < C := by
    have h1 : 0 ≤ max (P.ρ₃ / P.κ₂) C_rem := le_trans (div_pos P.hρ₃ P.hκ₂).le (le_max_left _ _)
    dsimp only [C]; linarith
  refine ⟨C, hC_pos, fun lam _ U F hF ↦ ?_⟩
  have hm := (mem_opB2Domain_iff P U.1).mp U.2
  obtain ⟨_, _, _, _, h5, h6, h7, _, _⟩ := system2_resolvent_eq P lam U hF
  let s₁ : h1ZeroSubmodule P.l := ⟨U.1.s, hm.s_mem⟩
  let Wy : h2DirichletSubmodule P.l :=
    ⟨(P.κ₂ : ℂ) • (U.1.y : L2Interval P.l) +
      (P.γ₂ : ℂ) • fracNegPowCLM P.l P.hl (sub_nonpos.mpr P.hβ₂.2) U.1.s, hm.y_coupled_mem⟩
  let d : L2Interval P.l := weakDeriv P.l P.hl U.1.y - (U.1.z : L2Interval P.l)
  let df : L2Interval P.l := weakDeriv P.l P.hl F.y - (F.z : L2Interval P.l)
  have hd5 : ((lam : ℂ) * Complex.I) • weakDeriv P.l P.hl U.1.y - weakDeriv P.l P.hl s₁ =
      weakDeriv P.l P.hl F.y := by
    simpa only [map_sub, map_smul] using congrArg (weakDeriv P.l P.hl) h5
  have h7_l2 : ((lam : ℂ) * Complex.I) • (U.1.z : L2Interval P.l) - U.1.w =
      (F.z : L2Interval P.l) := by
    simpa only [Submodule.coe_sub, Submodule.coe_smul] using
      congrArg (fun x : h1ZeroSubmodule P.l ↦ (x : L2Interval P.l)) h7
  have hdiff : ((lam : ℂ) * Complex.I) • d = (weakDeriv P.l P.hl s₁ - U.1.w) + df := by
    dsimp only [d, df]; rw [← hd5, ← h7_l2, smul_sub]; abel
  have hAWy := inner_dirichletLaplacian_coupled P.hl P.hβ₂.2 P.κ₂ P.γ₂ U.1.y s₁ hm.y_coupled_mem
  have hAWy_eq : dirichletLaplacian P.l P.hl Wy =
      (P.ρ₃ : ℂ) • F.s - ((P.ρ₃ : ℂ) * ((lam : ℂ) * Complex.I)) • U.1.s -
        (P.κ₂ : ℂ) • weakDeriv P.l P.hl U.1.z -
        (P.jmath : ℂ) • ((U.1.y : L2Interval P.l) - (U.1.φ : L2Interval P.l)) := by
    have hρ₃ : (P.ρ₃ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.hρ₃.ne'
    have hmul := congrArg (fun x : L2Interval P.l ↦ (P.ρ₃ : ℂ) • x) h6
    simp only [smul_add, smul_sub, smul_smul] at hmul
    rw [mul_inv_cancel₀ hρ₃, one_smul, mul_div_cancel₀ _ hρ₃, mul_div_cancel₀ _ hρ₃] at hmul
    rw [← hmul]; module
  have hds : (P.κ₂ : ℂ) * ⟪d, weakDeriv P.l P.hl s₁⟫_ℂ =
      ((P.ρ₃ : ℂ) * ((lam : ℂ) * Complex.I)) * ((‖U.1.s‖ ^ 2 : ℝ) : ℂ) -
        (P.γ₂ : ℂ) * ((‖fracPowLinear P.l P.hl (P.β₂ / 2)
          ⟨U.1.s, fracSubmodule_mono P.hl (by linarith [P.hβ₂.2])
            ((fracSubmodule_half_eq_h1Zero P.l P.hl).ge hm.s_mem)⟩‖ ^ 2 : ℝ) : ℂ) +
        (P.ρ₃ : ℂ) * ⟪F.s, U.1.s⟫_ℂ -
        (P.jmath : ℂ) * ⟪(U.1.y : L2Interval P.l) - (U.1.φ : L2Interval P.l), U.1.s⟫_ℂ := by
    have hpair2 := congrArg (fun x : L2Interval P.l ↦ ⟪x, U.1.s⟫_ℂ) hAWy_eq
    rw [inner_sub_left, inner_sub_left, inner_sub_left, inner_smul_left, inner_smul_left,
      inner_smul_left, inner_smul_left, Complex.conj_ofReal, Complex.conj_ofReal,
      Complex.conj_ofReal, map_mul, Complex.conj_ofReal, conj_ofReal_mul_I, inner_self_c,
      inner_weakDeriv_left P.hl U.1.z s₁] at hpair2
    have hpair2' := hAWy.symm.trans hpair2
    dsimp only [d]; rw [inner_sub_left]
    linear_combination hpair2'
  have hmain : ((lam : ℂ) * Complex.I) * ((‖d‖ ^ 2 : ℝ) : ℂ) =
      (((P.ρ₃ / P.κ₂ : ℝ) : ℂ) * ((lam : ℂ) * Complex.I)) * ((‖U.1.s‖ ^ 2 : ℝ) : ℂ) -
        ((P.γ₂ / P.κ₂ : ℝ) : ℂ) * ((‖fracPowLinear P.l P.hl (P.β₂ / 2)
          ⟨U.1.s, fracSubmodule_mono P.hl (by linarith [P.hβ₂.2])
            ((fracSubmodule_half_eq_h1Zero P.l P.hl).ge hm.s_mem)⟩‖ ^ 2 : ℝ) : ℂ) +
        ((P.ρ₃ / P.κ₂ : ℝ) : ℂ) * ⟪F.s, U.1.s⟫_ℂ -
        ((P.jmath / P.κ₂ : ℝ) : ℂ) *
          ⟪(U.1.y : L2Interval P.l) - (U.1.φ : L2Interval P.l), U.1.s⟫_ℂ -
        ⟪d, U.1.w⟫_ℂ + ⟪d, df⟫_ℂ := by
    have hκ₂ : (P.κ₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.hκ₂.ne'
    have hpair1 := congrArg (fun x : L2Interval P.l ↦ ⟪d, x⟫_ℂ) hdiff
    rw [inner_smul_right, inner_self_c, inner_add_right, inner_sub_right] at hpair1
    have hdiv : ⟪d, weakDeriv P.l P.hl s₁⟫_ℂ =
        (P.κ₂ : ℂ)⁻¹ * ((P.κ₂ : ℂ) * ⟪d, weakDeriv P.l P.hl s₁⟫_ℂ) := by
      rw [← mul_assoc, inv_mul_cancel₀ hκ₂, one_mul]
    rw [hdiv, hds] at hpair1
    push_cast at hpair1 ⊢
    field_simp [hκ₂] at hpair1 ⊢
    linear_combination hpair1
  have him := congrArg Complex.im hmain
  simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_one, mul_zero, zero_mul, add_zero, sub_zero, zero_add] at him
  have hU_sq := hU_ap lam U hF
  have habs : |lam| * ‖d‖ ^ 2 ≤
      (P.ρ₃ / P.κ₂) * (|lam| * ‖U.1.s‖ ^ 2) +
        (P.ρ₃ / P.κ₂) * (‖F.s‖ * ‖U.1.s‖) +
        (P.jmath / P.κ₂) * (‖(U.1.y : L2Interval P.l) - (U.1.φ : L2Interval P.l)‖ * ‖U.1.s‖) +
        ‖d‖ * ‖U.1.w‖ + ‖d‖ * ‖df‖ := by
    rw [← abs_mul_sq lam ‖d‖, him]
    have htri : ∀ a b c e f : ℝ, |a + b - c - e + f| ≤ |a| + |b| + |c| + |e| + |f| := by
      intro a b c e f
      have h1 := abs_add_le (a + b - c - e) f
      have h2 := abs_sub (a + b - c) e
      have h3 := abs_sub (a + b) c
      have h4 := abs_add_le a b
      linarith only [h1, h2, h3, h4]
    refine (htri _ _ _ _ _).trans ?_
    linarith only [abs_mul_mul_sq (div_pos P.hρ₃ P.hκ₂) lam ‖U.1.s‖,
      abs_mul_im_inner_le (div_pos P.hρ₃ P.hκ₂) F.s U.1.s,
      abs_mul_im_inner_le (div_pos P.hjmath P.hκ₂)
        ((U.1.y : L2Interval P.l) - (U.1.φ : L2Interval P.l)) U.1.s,
      abs_im_inner_le d U.1.w, abs_im_inner_le d df]
  have hb1 := mul_le_mul_of_nonneg_left
    (prod_bound_FU (by positivity) (PhaseSpace2.norm_s_le F) (PhaseSpace2.norm_s_le U.1))
    (div_pos P.hρ₃ P.hκ₂).le
  have hb2 := mul_le_mul_of_nonneg_left
    (prod_bound_UU (by positivity) (by positivity) (PhaseSpace2.norm_y_sub_phi_le U.1)
      (PhaseSpace2.norm_s_le U.1) hU_sq)
    (div_pos P.hjmath P.hκ₂).le
  have hb3 := prod_bound_UU (by positivity) (by positivity)
    (PhaseSpace2.norm_weakDeriv_y_sub_z_le U.1) (PhaseSpace2.norm_w_le U.1) hU_sq
  have hb4 := prod_bound_UF (by positivity)
    (PhaseSpace2.norm_weakDeriv_y_sub_z_le U.1) (PhaseSpace2.norm_weakDeriv_y_sub_z_le F)
  have hstep : |lam| * ‖d‖ ^ 2 ≤
      (P.ρ₃ / P.κ₂) * (|lam| * ‖U.1.s‖ ^ 2) + C_rem * (‖F‖ * ‖(U : PhaseSpace2 P)‖) := by
    dsimp only [C_rem, d, df] at *; linarith only [habs, hb1, hb2, hb3, hb4]
  have hnn_s : 0 ≤ |lam| * ‖U.1.s‖ ^ 2 := mul_nonneg (abs_nonneg _) (sq_nonneg _)
  have hnn_FU : 0 ≤ ‖F‖ * ‖(U : PhaseSpace2 P)‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hC1 : P.ρ₃ / P.κ₂ ≤ C := by dsimp only [C]; linarith only [le_max_left (P.ρ₃ / P.κ₂) C_rem]
  have hC2 : C_rem ≤ C := by dsimp only [C]; linarith only [le_max_right (P.ρ₃ / P.κ₂) C_rem]
  nlinarith only [hstep, hC1, hC2, hnn_s, hnn_FU]

/-- Lemma `Lemma72` (`\eqref{EcLambdav}`): for all $(\beta_1, \beta_2, \beta_3) \in [0, 1]^3$ and
every $\delta > 0$, there exists $C > 0$ such that
$|\lambda| \|v\|^2 \le C \|F\|_{\mathbb{H}_2} \|U\|_{\mathbb{H}_2}$ for $|\lambda| > \delta$. -/
theorem lemma72 (P : NanotubeSystem2Coeffs) :
    ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ lam : ℝ, δ < |lam| →
      ∀ (U : opB2Domain P) {F : PhaseSpace2 P},
        ((lam : ℂ) * Complex.I) • (U : PhaseSpace2 P) - opB2 P U = F →
          |lam| * ‖U.1.v‖ ^ 2 ≤ C * ‖F‖ * ‖(U : PhaseSpace2 P)‖ := by
  intro δ hδ
  obtain ⟨C₅₂, hC₅₂_pos, h52⟩ := lemma52_i P δ hδ
  obtain ⟨K₀, hK₀, hU_ap⟩ := norm_sq_le_of_apriori_all_real P
  let cθ : ℝ := (Real.sqrt P.ρ₅)⁻¹
  let cv : ℝ := (Real.sqrt P.ρ₂)⁻¹
  let cψ : ℝ := (P.l / Real.pi) * (Real.sqrt P.b₁)⁻¹
  let cφψ : ℝ := (Real.sqrt P.κ₁)⁻¹
  let η : ℝ := P.δ / (2 * P.ρ₅)
  have hη : 0 < η := by positivity [P.hδ, P.hρ₅]
  let C_raw : ℝ := ((4 * η)⁻¹ * (P.K / P.ρ₅) ^ 2 + P.δ / P.ρ₂) * C₅₂ +
    (P.b₁ / P.ρ₂) * (cθ * cv * K₀) + (P.b₁ / P.ρ₂) * (cθ * cψ) +
    (P.κ₁ * P.K / (P.ρ₂ * P.ρ₅)) * (cθ * cφψ * K₀) +
    (P.κ₁ * P.δ / (P.ρ₂ * P.ρ₅)) * (cv * cφψ * K₀) +
    (P.K / P.ρ₅) * (cθ * cv) + (P.δ / P.ρ₅) * (cv * cv) +
    (P.b₁ / P.ρ₂) * (cθ * cψ) + (P.δ / P.ρ₂) * (cθ * cθ)
  let C : ℝ := (2 * P.ρ₅ / P.δ) * C_raw + 1
  have hC_pos : 0 < C := by
    have hraw : 0 ≤ C_raw := by
      positivity [hη.le, P.hK.le, P.hρ₅.le, P.hδ.le, P.hρ₂.le, hC₅₂_pos.le, P.hb₁.le, hK₀.le,
        P.hκ₁.le, P.hl.le, Real.pi_pos.le]
    have hcoeff : 0 ≤ 2 * P.ρ₅ / P.δ := by positivity [P.hρ₅.le, P.hδ.le]
    dsimp only [C]; nlinarith
  refine ⟨C, hC_pos, fun lam hlam U F hF ↦ ?_⟩
  have hm := (mem_opB2Domain_iff P U.1).mp U.2
  obtain ⟨_, _, h3, h4, _, _, _, _, h9⟩ := system2_resolvent_eq P lam U hF
  let Ainv : L2Interval P.l →L[ℂ] L2Interval P.l :=
    fracNegPowCLM P.l P.hl (by norm_num : (-1 : ℝ) ≤ 0)
  let Wθ : h2DirichletSubmodule P.l := ⟨(P.K : ℂ) • U.1.θ + (P.δ : ℂ) • U.1.v, hm.theta_coupled_mem⟩
  let Wψ : h2DirichletSubmodule P.l :=
    ⟨(P.b₁ : ℂ) • (U.1.ψ : L2Interval P.l) - (P.δ : ℂ) • U.1.θ, hm.psi_coupled_mem⟩
  have hlamψ : (lam : ℂ) • (U.1.ψ : L2Interval P.l) =
      (-Complex.I) • U.1.v + (-Complex.I) • (F.ψ : L2Interval P.l) := by
    have h3_l2 : ((lam : ℂ) * Complex.I) • (U.1.ψ : L2Interval P.l) =
        U.1.v + (F.ψ : L2Interval P.l) := by
      have h := congrArg (fun x : h1ZeroSubmodule P.l ↦ (x : L2Interval P.l)) h3
      simp only [Submodule.coe_sub, Submodule.coe_smul] at h
      rw [← h]; abel
    have hmul := congrArg (fun x : L2Interval P.l ↦ (-Complex.I) • x) h3_l2
    rw [smul_smul, smul_add, neg_I_mul_ofReal_mul_I] at hmul
    exact hmul
  have hilamv : ((lam : ℂ) * Complex.I) • U.1.v =
      (-(P.ρ₂⁻¹ : ℂ)) • dirichletLaplacian P.l P.hl Wψ +
        (P.κ₁ / P.ρ₂ : ℂ) • (weakDeriv P.l P.hl U.1.φ - (U.1.ψ : L2Interval P.l)) + F.v := by
    rw [← h4]; module
  have hlamAθ : (lam : ℂ) • Ainv U.1.θ =
      (Complex.I * (P.ρ₅⁻¹ : ℂ)) • (Wθ : L2Interval P.l) - Complex.I • Ainv F.θ := by
    have h9' : ((lam : ℂ) * Complex.I) • U.1.θ =
        (-(P.ρ₅⁻¹ : ℂ)) • dirichletLaplacian P.l P.hl Wθ + F.θ := by
      rw [← h9]; module
    have hA := congrArg (fun x : L2Interval P.l ↦ (-Complex.I) • Ainv x) h9'
    rw [map_smul, map_add, map_smul, fracNegPow_neg_one_dirichletLaplacian P.hl Wθ,
      smul_smul, smul_add, smul_smul, neg_I_mul_ofReal_mul_I] at hA
    rw [hA]; module
  have hlamAv : (lam : ℂ) • Ainv U.1.v =
      (Complex.I * (P.ρ₂⁻¹ : ℂ)) • (Wψ : L2Interval P.l) -
        (Complex.I * (P.κ₁ / P.ρ₂ : ℂ)) •
          Ainv (weakDeriv P.l P.hl U.1.φ - (U.1.ψ : L2Interval P.l)) -
        Complex.I • Ainv F.v := by
    have hA := congrArg (fun x : L2Interval P.l ↦ (-Complex.I) • Ainv x) hilamv
    rw [map_smul, map_add, map_add, map_smul, map_smul,
      fracNegPow_neg_one_dirichletLaplacian P.hl Wψ, smul_smul, smul_add, smul_add,
      smul_smul, smul_smul, neg_I_mul_ofReal_mul_I] at hA
    rw [hA]; module
  have hAWθ_Ainv : ⟪dirichletLaplacian P.l P.hl Wθ, Ainv U.1.v⟫_ℂ =
      (P.K : ℂ) * ⟪U.1.θ, U.1.v⟫_ℂ + (P.δ : ℂ) * ((‖U.1.v‖ ^ 2 : ℝ) : ℂ) := by
    rw [← inner_fracNegPowCLM_comm P.hl (by norm_num : (-1 : ℝ) ≤ 0),
      fracNegPow_neg_one_dirichletLaplacian P.hl Wθ]
    change ⟪(P.K : ℂ) • U.1.θ + (P.δ : ℂ) • U.1.v, U.1.v⟫_ℂ = _
    rw [inner_add_left, inner_smul_left, inner_smul_left, Complex.conj_ofReal, Complex.conj_ofReal,
      inner_self_c]
  have hAθ_AWψ : ⟪Ainv U.1.θ, dirichletLaplacian P.l P.hl Wψ⟫_ℂ =
      (P.b₁ : ℂ) * ⟪U.1.θ, (U.1.ψ : L2Interval P.l)⟫_ℂ - (P.δ : ℂ) * ((‖U.1.θ‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_fracNegPowCLM_comm P.hl (by norm_num : (-1 : ℝ) ≤ 0),
      fracNegPow_neg_one_dirichletLaplacian P.hl Wψ]
    change ⟪U.1.θ, (P.b₁ : ℂ) • (U.1.ψ : L2Interval P.l) - (P.δ : ℂ) • U.1.θ⟫_ℂ = _
    rw [inner_sub_right, inner_smul_right, inner_smul_right, inner_self_c]
  have hterm1 : ⟪((lam : ℂ) * Complex.I) • U.1.θ, (lam : ℂ) • Ainv U.1.v⟫_ℂ =
      -⟪(lam : ℂ) • Ainv U.1.θ, ((lam : ℂ) * Complex.I) • U.1.v⟫_ℂ := by
    rw [inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      conj_ofReal_mul_I, Complex.conj_ofReal,
      inner_fracNegPowCLM_comm P.hl (by norm_num : (-1 : ℝ) ≤ 0)]
    ring
  have hterm1_expand : ⟪(lam : ℂ) • Ainv U.1.θ, ((lam : ℂ) * Complex.I) • U.1.v⟫_ℂ =
      -(P.ρ₂⁻¹ : ℂ) * ((P.b₁ : ℂ) * ((-Complex.I) * ⟪U.1.θ, U.1.v⟫_ℂ +
          (-Complex.I) * ⟪U.1.θ, (F.ψ : L2Interval P.l)⟫_ℂ) -
        (P.δ : ℂ) * (lam : ℂ) * ((‖U.1.θ‖ ^ 2 : ℝ) : ℂ)) +
      (P.κ₁ / P.ρ₂ : ℂ) *
        ((-Complex.I * (P.ρ₅⁻¹ : ℂ)) * ((P.K : ℂ) * ⟪U.1.θ, weakDeriv P.l P.hl U.1.φ -
            (U.1.ψ : L2Interval P.l)⟫_ℂ +
          (P.δ : ℂ) * ⟪U.1.v, weakDeriv P.l P.hl U.1.φ - (U.1.ψ : L2Interval P.l)⟫_ℂ) +
        Complex.I * ⟪Ainv F.θ, weakDeriv P.l P.hl U.1.φ - (U.1.ψ : L2Interval P.l)⟫_ℂ) +
      ((-Complex.I * (P.ρ₅⁻¹ : ℂ)) * ((P.K : ℂ) * ⟪U.1.θ, F.v⟫_ℂ + (P.δ : ℂ) * ⟪U.1.v, F.v⟫_ℂ) +
        Complex.I * ⟪Ainv F.θ, F.v⟫_ℂ) := by
    rw [hilamv, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right]
    have hp1 : ⟪(lam : ℂ) • Ainv U.1.θ, dirichletLaplacian P.l P.hl Wψ⟫_ℂ =
        (P.b₁ : ℂ) * ((-Complex.I) * ⟪U.1.θ, U.1.v⟫_ℂ +
            (-Complex.I) * ⟪U.1.θ, (F.ψ : L2Interval P.l)⟫_ℂ) -
          (P.δ : ℂ) * (lam : ℂ) * ((‖U.1.θ‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_smul_left, Complex.conj_ofReal, hAθ_AWψ]
      have hψ' : (lam : ℂ) * ⟪U.1.θ, (U.1.ψ : L2Interval P.l)⟫_ℂ =
          (-Complex.I) * ⟪U.1.θ, U.1.v⟫_ℂ + (-Complex.I) * ⟪U.1.θ, (F.ψ : L2Interval P.l)⟫_ℂ := by
        rw [← inner_smul_right, hlamψ, inner_add_right, inner_smul_right, inner_smul_right]
      linear_combination (P.b₁ : ℂ) * hψ'
    have hp2 : ∀ y : L2Interval P.l, ⟪(lam : ℂ) • Ainv U.1.θ, y⟫_ℂ =
        (-Complex.I * (P.ρ₅⁻¹ : ℂ)) * ((P.K : ℂ) * ⟪U.1.θ, y⟫_ℂ + (P.δ : ℂ) * ⟪U.1.v, y⟫_ℂ) +
          Complex.I * ⟪Ainv F.θ, y⟫_ℂ := fun y ↦ by
      rw [hlamAθ, inner_sub_left, inner_smul_left, inner_smul_left, map_mul, Complex.conj_I,
        map_inv₀, Complex.conj_ofReal]
      change (-Complex.I * (P.ρ₅⁻¹ : ℂ)) * ⟪(P.K : ℂ) • U.1.θ + (P.δ : ℂ) • U.1.v, y⟫_ℂ -
        (-Complex.I) * ⟪Ainv F.θ, y⟫_ℂ = _
      rw [inner_add_left, inner_smul_left, inner_smul_left, Complex.conj_ofReal,
        Complex.conj_ofReal]
      ring
    rw [hp1, hp2 _, hp2 _]
  have hrhs_expand : ⟪F.θ, (lam : ℂ) • Ainv U.1.v⟫_ℂ =
      (Complex.I * (P.ρ₂⁻¹ : ℂ)) *
          ((P.b₁ : ℂ) * ⟪F.θ, (U.1.ψ : L2Interval P.l)⟫_ℂ - (P.δ : ℂ) * ⟪F.θ, U.1.θ⟫_ℂ) -
        (Complex.I * (P.κ₁ / P.ρ₂ : ℂ)) *
          ⟪Ainv F.θ, weakDeriv P.l P.hl U.1.φ - (U.1.ψ : L2Interval P.l)⟫_ℂ -
        Complex.I * ⟪Ainv F.θ, F.v⟫_ℂ := by
    have hAinv_comm : ∀ x y : L2Interval P.l, ⟪x, Ainv y⟫_ℂ = ⟪Ainv x, y⟫_ℂ := fun x y ↦
      (inner_fracNegPowCLM_comm P.hl (by norm_num : (-1 : ℝ) ≤ 0) x y).symm
    rw [hlamAv, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right,
      inner_smul_right, hAinv_comm F.θ _, hAinv_comm F.θ F.v]
    have hWψ_in : ⟪F.θ, (Wψ : L2Interval P.l)⟫_ℂ =
        (P.b₁ : ℂ) * ⟪F.θ, (U.1.ψ : L2Interval P.l)⟫_ℂ - (P.δ : ℂ) * ⟪F.θ, U.1.θ⟫_ℂ := by
      change ⟪F.θ, (P.b₁ : ℂ) • (U.1.ψ : L2Interval P.l) - (P.δ : ℂ) • U.1.θ⟫_ℂ = _
      rw [inner_sub_right, inner_smul_right, inner_smul_right]
    rw [hWψ_in]
  have hpair := congrArg (fun x : L2Interval P.l ↦ ⟪x, (lam : ℂ) • Ainv U.1.v⟫_ℂ) h9
  have hid : ((P.δ / P.ρ₅ : ℝ) : ℂ) * ((lam * ‖U.1.v‖ ^ 2 : ℝ) : ℂ) =
      -((P.K / P.ρ₅ : ℝ) : ℂ) * ((lam : ℂ) * ⟪U.1.θ, U.1.v⟫_ℂ) +
        ((P.δ / P.ρ₂ : ℝ) : ℂ) * ((lam * ‖U.1.θ‖ ^ 2 : ℝ) : ℂ) +
        (Complex.I * ((P.b₁ / P.ρ₂ : ℝ) : ℂ)) * ⟪U.1.θ, U.1.v⟫_ℂ +
        (Complex.I * ((P.b₁ / P.ρ₂ : ℝ) : ℂ)) * ⟪U.1.θ, (F.ψ : L2Interval P.l)⟫_ℂ -
        (Complex.I * ((P.κ₁ * P.K / (P.ρ₂ * P.ρ₅) : ℝ) : ℂ)) *
          ⟪U.1.θ, weakDeriv P.l P.hl U.1.φ - (U.1.ψ : L2Interval P.l)⟫_ℂ -
        (Complex.I * ((P.κ₁ * P.δ / (P.ρ₂ * P.ρ₅) : ℝ) : ℂ)) *
          ⟪U.1.v, weakDeriv P.l P.hl U.1.φ - (U.1.ψ : L2Interval P.l)⟫_ℂ -
        (Complex.I * ((P.K / P.ρ₅ : ℝ) : ℂ)) * ⟪U.1.θ, F.v⟫_ℂ -
        (Complex.I * ((P.δ / P.ρ₅ : ℝ) : ℂ)) * ⟪U.1.v, F.v⟫_ℂ +
        (Complex.I * ((P.b₁ / P.ρ₂ : ℝ) : ℂ)) * ⟪F.θ, (U.1.ψ : L2Interval P.l)⟫_ℂ -
        (Complex.I * ((P.δ / P.ρ₂ : ℝ) : ℂ)) * ⟪F.θ, U.1.θ⟫_ℂ := by
    rw [inner_add_left, hterm1, hterm1_expand, inner_smul_left, map_inv₀, Complex.conj_ofReal,
      inner_smul_right, hAWθ_Ainv, hrhs_expand] at hpair
    push_cast at hpair ⊢
    linear_combination hpair
  have hre := congrArg Complex.re hid
  have hlhs_re : (((P.δ / P.ρ₅ : ℝ) : ℂ) * ((lam * ‖U.1.v‖ ^ 2 : ℝ) : ℂ)).re =
      (P.δ / P.ρ₅) * (lam * ‖U.1.v‖ ^ 2) := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hlhs_re] at hre
  have hre_R : ∀ (r : ℝ) (z : ℂ), |((r : ℂ) * z).re| ≤ |r| * ‖z‖ := fun r z ↦ by
    calc |((r : ℂ) * z).re| ≤ ‖(r : ℂ) * z‖ := Complex.abs_re_le_norm _
      _ = |r| * ‖z‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have habs_main : (P.δ / P.ρ₅) * (|lam| * ‖U.1.v‖ ^ 2) ≤
      (P.K / P.ρ₅) * (|lam| * (‖U.1.θ‖ * ‖U.1.v‖)) +
        (P.δ / P.ρ₂) * (|lam| * ‖U.1.θ‖ ^ 2) +
        (P.b₁ / P.ρ₂) * (‖U.1.θ‖ * ‖U.1.v‖) +
        (P.b₁ / P.ρ₂) * (‖U.1.θ‖ * ‖(F.ψ : L2Interval P.l)‖) +
        (P.κ₁ * P.K / (P.ρ₂ * P.ρ₅)) *
          (‖U.1.θ‖ * ‖weakDeriv P.l P.hl U.1.φ - (U.1.ψ : L2Interval P.l)‖) +
        (P.κ₁ * P.δ / (P.ρ₂ * P.ρ₅)) *
          (‖U.1.v‖ * ‖weakDeriv P.l P.hl U.1.φ - (U.1.ψ : L2Interval P.l)‖) +
        (P.K / P.ρ₅) * (‖U.1.θ‖ * ‖F.v‖) +
        (P.δ / P.ρ₅) * (‖U.1.v‖ * ‖F.v‖) +
        (P.b₁ / P.ρ₂) * (‖F.θ‖ * ‖(U.1.ψ : L2Interval P.l)‖) +
        (P.δ / P.ρ₂) * (‖F.θ‖ * ‖U.1.θ‖) := by
    have hlhs : |(P.δ / P.ρ₅) * (lam * ‖U.1.v‖ ^ 2)| = (P.δ / P.ρ₅) * (|lam| * ‖U.1.v‖ ^ 2) := by
      rw [abs_mul, abs_of_pos (div_pos P.hδ P.hρ₅), abs_mul_sq]
    rw [← hlhs, hre]
    simp only [Complex.add_re, Complex.sub_re]
    have htri10 : ∀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ : ℝ,
        |-a₁ + a₂ + a₃ + a₄ - a₅ - a₆ - a₇ - a₈ + a₉ - a₁₀| ≤
          |a₁| + |a₂| + |a₃| + |a₄| + |a₅| + |a₆| + |a₇| + |a₈| + |a₉| + |a₁₀| := by
      intro a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀
      have h1 := abs_sub (-a₁ + a₂ + a₃ + a₄ - a₅ - a₆ - a₇ - a₈ + a₉) a₁₀
      have h2 := abs_add_le (-a₁ + a₂ + a₃ + a₄ - a₅ - a₆ - a₇ - a₈) a₉
      have h3 := abs_sub (-a₁ + a₂ + a₃ + a₄ - a₅ - a₆ - a₇) a₈
      have h4 := abs_sub (-a₁ + a₂ + a₃ + a₄ - a₅ - a₆) a₇
      have h5 := abs_sub (-a₁ + a₂ + a₃ + a₄ - a₅) a₆
      have h6 := abs_sub (-a₁ + a₂ + a₃ + a₄) a₅
      have h7 := abs_add_le (-a₁ + a₂ + a₃) a₄
      have h8 := abs_add_le (-a₁ + a₂) a₃
      have h9 := abs_add_le (-a₁) a₂
      rw [abs_neg] at h9
      linarith only [h1, h2, h3, h4, h5, h6, h7, h8, h9]
    have hb1 : |(((P.K / P.ρ₅ : ℝ) : ℂ) * ((lam : ℂ) * ⟪U.1.θ, U.1.v⟫_ℂ)).re| ≤
        (P.K / P.ρ₅) * (|lam| * (‖U.1.θ‖ * ‖U.1.v‖)) := by
      refine (hre_R (P.K / P.ρ₅) _).trans ?_
      rw [abs_of_pos (div_pos P.hK P.hρ₅), norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (abs_nonneg _))
        (div_pos P.hK P.hρ₅).le
    have hb2 : |(((P.δ / P.ρ₂ : ℝ) : ℂ) * ((lam * ‖U.1.θ‖ ^ 2 : ℝ) : ℂ)).re| ≤
        (P.δ / P.ρ₂) * (|lam| * ‖U.1.θ‖ ^ 2) := by
      refine (hre_R (P.δ / P.ρ₂) _).trans ?_
      rw [abs_of_pos (div_pos P.hδ P.hρ₂), Complex.norm_real, Real.norm_eq_abs, abs_mul_sq]
    rw [neg_mul, Complex.neg_re]
    refine (htri10 _ _ _ _ _ _ _ _ _ _).trans ?_
    linarith only [hb1, hb2,
      abs_re_I_mul_inner_le (div_pos P.hb₁ P.hρ₂) U.1.θ U.1.v,
      abs_re_I_mul_inner_le (div_pos P.hb₁ P.hρ₂) U.1.θ (F.ψ : L2Interval P.l),
      abs_re_I_mul_inner_le (r := P.κ₁ * P.K / (P.ρ₂ * P.ρ₅))
        (by positivity [P.hκ₁, P.hK, P.hρ₂, P.hρ₅]) U.1.θ
        (weakDeriv P.l P.hl U.1.φ - (U.1.ψ : L2Interval P.l)),
      abs_re_I_mul_inner_le (r := P.κ₁ * P.δ / (P.ρ₂ * P.ρ₅))
        (by positivity [P.hκ₁, P.hδ, P.hρ₂, P.hρ₅]) U.1.v
        (weakDeriv P.l P.hl U.1.φ - (U.1.ψ : L2Interval P.l)),
      abs_re_I_mul_inner_le (div_pos P.hK P.hρ₅) U.1.θ F.v,
      abs_re_I_mul_inner_le (div_pos P.hδ P.hρ₅) U.1.v F.v,
      abs_re_I_mul_inner_le (div_pos P.hb₁ P.hρ₂) F.θ (U.1.ψ : L2Interval P.l),
      abs_re_I_mul_inner_le (div_pos P.hδ P.hρ₂) F.θ U.1.θ]
  have hyoung : (P.K / P.ρ₅) * (|lam| * (‖U.1.θ‖ * ‖U.1.v‖)) ≤
      (4 * η)⁻¹ * (P.K / P.ρ₅) ^ 2 * (|lam| * ‖U.1.θ‖ ^ 2) + η * (|lam| * ‖U.1.v‖ ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left
      (young_mul_le (a := (P.K / P.ρ₅) * ‖U.1.θ‖) (b := ‖U.1.v‖) hη) (abs_nonneg lam)
    linarith only [h1, show |lam| * ((P.K / P.ρ₅ * ‖U.1.θ‖) * ‖U.1.v‖) =
        (P.K / P.ρ₅) * (|lam| * (‖U.1.θ‖ * ‖U.1.v‖)) by ring,
      show |lam| * ((4 * η)⁻¹ * (P.K / P.ρ₅ * ‖U.1.θ‖) ^ 2 + η * ‖U.1.v‖ ^ 2) =
        (4 * η)⁻¹ * (P.K / P.ρ₅) ^ 2 * (|lam| * ‖U.1.θ‖ ^ 2) + η * (|lam| * ‖U.1.v‖ ^ 2) by ring]
  have hθ52 := h52 lam hlam U hF
  have hU_sq := hU_ap lam U hF
  have hnn_FU : 0 ≤ ‖F‖ * ‖(U : PhaseSpace2 P)‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have ht_θ : ((4 * η)⁻¹ * (P.K / P.ρ₅) ^ 2 + P.δ / P.ρ₂) * (|lam| * ‖U.1.θ‖ ^ 2) ≤
      ((4 * η)⁻¹ * (P.K / P.ρ₅) ^ 2 + P.δ / P.ρ₂) * C₅₂ * (‖F‖ * ‖(U : PhaseSpace2 P)‖) :=
    (mul_le_mul_of_nonneg_left hθ52
      (by positivity [hη.le, P.hK.le, P.hρ₅.le, P.hδ.le, P.hρ₂.le])).trans_eq (by ring)
  have hb3 := mul_le_mul_of_nonneg_left
    (prod_bound_UU (by positivity) (by positivity) (PhaseSpace2.norm_theta_le U.1)
      (PhaseSpace2.norm_v_le U.1) hU_sq) (div_pos P.hb₁ P.hρ₂).le
  have hb4 := mul_le_mul_of_nonneg_left
    (prod_bound_UF (by positivity) (PhaseSpace2.norm_theta_le U.1) (PhaseSpace2.norm_psi_le F))
    (div_pos P.hb₁ P.hρ₂).le
  have hb5 := mul_le_mul_of_nonneg_left
    (prod_bound_UU (by positivity) (by positivity) (PhaseSpace2.norm_theta_le U.1)
      (PhaseSpace2.norm_weakDeriv_phi_sub_psi_le U.1) hU_sq)
    (by positivity [P.hκ₁, P.hK, P.hρ₂, P.hρ₅] : 0 ≤ P.κ₁ * P.K / (P.ρ₂ * P.ρ₅))
  have hb6 := mul_le_mul_of_nonneg_left
    (prod_bound_UU (by positivity) (by positivity) (PhaseSpace2.norm_v_le U.1)
      (PhaseSpace2.norm_weakDeriv_phi_sub_psi_le U.1) hU_sq)
    (by positivity [P.hκ₁, P.hδ, P.hρ₂, P.hρ₅] : 0 ≤ P.κ₁ * P.δ / (P.ρ₂ * P.ρ₅))
  have hb7 := mul_le_mul_of_nonneg_left
    (prod_bound_UF (by positivity) (PhaseSpace2.norm_theta_le U.1) (PhaseSpace2.norm_v_le F))
    (div_pos P.hK P.hρ₅).le
  have hb8 := mul_le_mul_of_nonneg_left
    (prod_bound_UF (by positivity) (PhaseSpace2.norm_v_le U.1) (PhaseSpace2.norm_v_le F))
    (div_pos P.hδ P.hρ₅).le
  have hb9 := mul_le_mul_of_nonneg_left
    (prod_bound_FU (by positivity) (PhaseSpace2.norm_theta_le F) (PhaseSpace2.norm_psi_le U.1))
    (div_pos P.hb₁ P.hρ₂).le
  have hb10 := mul_le_mul_of_nonneg_left
    (prod_bound_FU (by positivity) (PhaseSpace2.norm_theta_le F) (PhaseSpace2.norm_theta_le U.1))
    (div_pos P.hδ P.hρ₂).le
  have hhalf : (P.δ / (2 * P.ρ₅)) * (|lam| * ‖U.1.v‖ ^ 2) ≤
      C_raw * (‖F‖ * ‖(U : PhaseSpace2 P)‖) := by
    have hcomb : (P.δ / P.ρ₅) * (|lam| * ‖U.1.v‖ ^ 2) ≤
        C_raw * (‖F‖ * ‖(U : PhaseSpace2 P)‖) + η * (|lam| * ‖U.1.v‖ ^ 2) := by
      dsimp only [C_raw]
      linarith only [habs_main, hyoung, ht_θ, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10]
    have hsub : P.δ / P.ρ₅ - η = P.δ / (2 * P.ρ₅) := by
      dsimp only [η]; field_simp [P.hρ₅.ne']; ring
    linarith only [hcomb, show (P.δ / P.ρ₅ - η) * (|lam| * ‖U.1.v‖ ^ 2) =
      (P.δ / (2 * P.ρ₅)) * (|lam| * ‖U.1.v‖ ^ 2) by rw [hsub]]
  have hmul_inv := scale_div_le P.hδ (mul_pos two_pos P.hρ₅) hhalf
  dsimp only [C]
  nlinarith only [hmul_inv, hnn_FU]

/-- Lemma `Lemma82` item `(i)` (`\eqref{Item01Lemma82}`): for all
$(\beta_1, \beta_2, \beta_3) \in [0, 1]^3$ and every $\delta > 0$, there exists $C > 0$ such that
$|\lambda| \|A^{1/2} \psi\|^2 = |\lambda| \|\partial_x \psi\|^2 \le C \|F\|_{\mathbb{H}_2}
\|U\|_{\mathbb{H}_2}$ for $|\lambda| > \delta$. -/
theorem lemma82_i (P : NanotubeSystem2Coeffs) :
    ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ lam : ℝ, δ < |lam| →
      ∀ (U : opB2Domain P) {F : PhaseSpace2 P},
        ((lam : ℂ) * Complex.I) • (U : PhaseSpace2 P) - opB2 P U = F →
          |lam| * ‖weakDeriv P.l P.hl U.1.ψ‖ ^ 2 ≤ C * ‖F‖ * ‖(U : PhaseSpace2 P)‖ := by
  intro δ hδ
  obtain ⟨C₆₂, hC₆₂_pos, h62⟩ := lemma62 P
  obtain ⟨C₇₂, hC₇₂_pos, h72⟩ := lemma72 P δ hδ
  obtain ⟨K₀, hK₀, hU_ap⟩ := norm_sq_le_of_apriori_all_real P
  let cψ' : ℝ := (Real.sqrt P.b₁)⁻¹
  let cφψ : ℝ := (Real.sqrt P.κ₁)⁻¹
  let cv : ℝ := (Real.sqrt P.ρ₂)⁻¹
  let C_raw : ℝ := C₇₂ + (P.b₁ / P.ρ₂) * (cψ' * cψ') +
    (P.δ / P.ρ₂) * ((1 / 2) * P.K⁻¹ + (1 / 2) * C₆₂) +
    (P.κ₁ / P.ρ₂) * (cφψ * cv * K₀) + cv * cv
  let C : ℝ := (P.ρ₂ / P.b₁) * C_raw + 1
  have hC_pos : 0 < C := by
    have hraw : 0 ≤ C_raw := by
      positivity [hC₇₂_pos.le, P.hb₁.le, P.hρ₂.le, P.hδ.le, P.hK.le, hC₆₂_pos.le, P.hκ₁.le, hK₀.le]
    have hcoeff : 0 ≤ P.ρ₂ / P.b₁ := by positivity [P.hρ₂.le, P.hb₁.le]
    dsimp only [C]; nlinarith
  refine ⟨C, hC_pos, fun lam hlam U F hF ↦ ?_⟩
  have hm := (mem_opB2Domain_iff P U.1).mp U.2
  obtain ⟨_, _, h3, h4, _, _, _, _, _⟩ := system2_resolvent_eq P lam U hF
  let v₁ : h1ZeroSubmodule P.l := ⟨U.1.v, hm.v_mem⟩
  let θ₁ : h1ZeroSubmodule P.l := ⟨U.1.θ, theta_mem_h1Zero_of_mem_opB2Domain U.2⟩
  let Wψ : h2DirichletSubmodule P.l :=
    ⟨(P.b₁ : ℂ) • (U.1.ψ : L2Interval P.l) - (P.δ : ℂ) • U.1.θ, hm.psi_coupled_mem⟩
  have hWψ_h1 : (⟨(Wψ : L2Interval P.l), h2DirichletSubmodule_le_h1ZeroSubmodule P.l Wψ.2⟩ :
      h1ZeroSubmodule P.l) = (P.b₁ : ℂ) • U.1.ψ - (P.δ : ℂ) • θ₁ := by ext; rfl
  have hdv_eq : weakDeriv P.l P.hl v₁ =
      ((lam : ℂ) * Complex.I) • weakDeriv P.l P.hl U.1.ψ - weakDeriv P.l P.hl F.ψ := by
    have h := congrArg (weakDeriv P.l P.hl) h3
    simp only [map_sub, map_smul] at h
    rw [← h]; abel
  have hAWψ : ⟪dirichletLaplacian P.l P.hl Wψ, (v₁ : L2Interval P.l)⟫_ℂ =
      (P.b₁ : ℂ) * (((lam : ℂ) * Complex.I) * ((‖weakDeriv P.l P.hl U.1.ψ‖ ^ 2 : ℝ) : ℂ) -
          ⟪weakDeriv P.l P.hl U.1.ψ, weakDeriv P.l P.hl F.ψ⟫_ℂ) -
        (P.δ : ℂ) * ⟪weakDeriv P.l P.hl θ₁, weakDeriv P.l P.hl v₁⟫_ℂ := by
    refine (inner_dirichletLaplacian_left P.hl Wψ v₁).trans ?_
    rw [hWψ_h1, map_sub, map_smul, map_smul, inner_sub_left, inner_smul_left, inner_smul_left,
      Complex.conj_ofReal, Complex.conj_ofReal, hdv_eq, inner_sub_right, inner_smul_right,
      inner_self_c]
  have hpair := congrArg (fun x : L2Interval P.l ↦ ⟪x, (v₁ : L2Interval P.l)⟫_ℂ) h4
  have hid : (((P.b₁ / P.ρ₂ : ℝ) : ℂ) * ((lam : ℂ) * Complex.I)) *
        ((‖weakDeriv P.l P.hl U.1.ψ‖ ^ 2 : ℝ) : ℂ) =
      ((lam : ℂ) * Complex.I) * ((‖U.1.v‖ ^ 2 : ℝ) : ℂ) +
        ((P.b₁ / P.ρ₂ : ℝ) : ℂ) * ⟪weakDeriv P.l P.hl U.1.ψ, weakDeriv P.l P.hl F.ψ⟫_ℂ +
        ((P.δ / P.ρ₂ : ℝ) : ℂ) * ⟪weakDeriv P.l P.hl θ₁, weakDeriv P.l P.hl v₁⟫_ℂ +
        ((P.κ₁ / P.ρ₂ : ℝ) : ℂ) *
          ⟪weakDeriv P.l P.hl U.1.φ - (U.1.ψ : L2Interval P.l), U.1.v⟫_ℂ +
        ⟪F.v, U.1.v⟫_ℂ := by
    rw [inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left,
      conj_ofReal_mul_I, map_inv₀, map_div₀, Complex.conj_ofReal, Complex.conj_ofReal,
      inner_self_c] at hpair
    dsimp only [Wψ] at hAWψ
    rw [hAWψ] at hpair
    push_cast at hpair ⊢
    linear_combination hpair
  have him := congrArg Complex.im hid
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_one, mul_zero, zero_mul, add_zero, zero_add] at him
  have habs : (P.b₁ / P.ρ₂) * (|lam| * ‖weakDeriv P.l P.hl U.1.ψ‖ ^ 2) ≤
      |lam| * ‖U.1.v‖ ^ 2 +
        (P.b₁ / P.ρ₂) * (‖weakDeriv P.l P.hl U.1.ψ‖ * ‖weakDeriv P.l P.hl F.ψ‖) +
        (P.δ / P.ρ₂) * (‖weakDeriv P.l P.hl θ₁‖ * ‖weakDeriv P.l P.hl v₁‖) +
        (P.κ₁ / P.ρ₂) * (‖weakDeriv P.l P.hl U.1.φ - (U.1.ψ : L2Interval P.l)‖ * ‖U.1.v‖) +
        ‖F.v‖ * ‖U.1.v‖ := by
    rw [← abs_mul_mul_sq (div_pos P.hb₁ P.hρ₂) lam ‖weakDeriv P.l P.hl U.1.ψ‖, him]
    have htri5 : ∀ a b c e f : ℝ, |a + b + c + e + f| ≤ |a| + |b| + |c| + |e| + |f| := by
      intro a b c e f
      have h1 := abs_add_le (a + b + c + e) f
      have h2 := abs_add_le (a + b + c) e
      have h3 := abs_add_le (a + b) c
      have h4 := abs_add_le a b
      linarith only [h1, h2, h3, h4]
    refine (htri5 _ _ _ _ _).trans ?_
    linarith only [abs_mul_sq lam ‖U.1.v‖,
      abs_mul_im_inner_le (div_pos P.hb₁ P.hρ₂) (weakDeriv P.l P.hl U.1.ψ)
        (weakDeriv P.l P.hl F.ψ),
      abs_mul_im_inner_le (div_pos P.hδ P.hρ₂) (weakDeriv P.l P.hl θ₁) (weakDeriv P.l P.hl v₁),
      abs_mul_im_inner_le (div_pos P.hκ₁ P.hρ₂)
        (weakDeriv P.l P.hl U.1.φ - (U.1.ψ : L2Interval P.l)) U.1.v,
      abs_im_inner_le F.v U.1.v]
  have hv72 := h72 lam hlam U hF
  have hdθ := norm_weakDeriv_theta_sq_le P lam U hF
  have hdv := h62 lam U hF
  have hU_sq := hU_ap lam U hF
  have hnn_FU : 0 ≤ ‖F‖ * ‖(U : PhaseSpace2 P)‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hb2 := mul_le_mul_of_nonneg_left
    (prod_bound_UF (by positivity) (PhaseSpace2.norm_weakDeriv_psi_le U.1)
      (PhaseSpace2.norm_weakDeriv_psi_le F)) (div_pos P.hb₁ P.hρ₂).le
  have hb3 : (P.δ / P.ρ₂) * (‖weakDeriv P.l P.hl θ₁‖ * ‖weakDeriv P.l P.hl v₁‖) ≤
      (P.δ / P.ρ₂) * ((1 / 2) * P.K⁻¹ + (1 / 2) * C₆₂) * (‖F‖ * ‖(U : PhaseSpace2 P)‖) := by
    have h1 := am_gm_mul_le ‖weakDeriv P.l P.hl θ₁‖ ‖weakDeriv P.l P.hl v₁‖
    have h2 : (1 / 2) * ‖weakDeriv P.l P.hl θ₁‖ ^ 2 + (1 / 2) * ‖weakDeriv P.l P.hl v₁‖ ^ 2 ≤
        ((1 / 2) * P.K⁻¹ + (1 / 2) * C₆₂) * (‖F‖ * ‖(U : PhaseSpace2 P)‖) := by
      linarith only [hdθ, hdv]
    exact (mul_le_mul_of_nonneg_left (h1.trans h2) (div_pos P.hδ P.hρ₂).le).trans_eq (by ring)
  have hb4 := mul_le_mul_of_nonneg_left
    (prod_bound_UU (by positivity) (by positivity) (PhaseSpace2.norm_weakDeriv_phi_sub_psi_le U.1)
      (PhaseSpace2.norm_v_le U.1) hU_sq) (div_pos P.hκ₁ P.hρ₂).le
  have hb5 := prod_bound_FU (by positivity) (PhaseSpace2.norm_v_le F) (PhaseSpace2.norm_v_le U.1)
  have hraw : (P.b₁ / P.ρ₂) * (|lam| * ‖weakDeriv P.l P.hl U.1.ψ‖ ^ 2) ≤
      C_raw * (‖F‖ * ‖(U : PhaseSpace2 P)‖) := by
    dsimp only [C_raw]; linarith only [habs, hv72, hb2, hb3, hb4, hb5]
  have hmul_inv := scale_div_le P.hb₁ P.hρ₂ hraw
  dsimp only [C]
  nlinarith only [hmul_inv, hnn_FU]

/-- All-$[0, 1]^3$ reduction `\eqref{Ec-wZ}` in `Lemma \ref{Lemma82} (iii)`:
$|\lambda| \|A^{1/2} z\|^2 = |\lambda| \|\partial_x z\|^2 \le
C (|\lambda| \|w\|^2 + \|F\|_{\mathbb{H}_2} \|U\|_{\mathbb{H}_2})$. -/
theorem lemma82_iii_reduction (P : NanotubeSystem2Coeffs) :
    ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ lam : ℝ, δ < |lam| →
      ∀ (U : opB2Domain P) {F : PhaseSpace2 P},
        ((lam : ℂ) * Complex.I) • (U : PhaseSpace2 P) - opB2 P U = F →
          |lam| * ‖weakDeriv P.l P.hl U.1.z‖ ^ 2 ≤
            C * (|lam| * ‖U.1.w‖ ^ 2 + ‖F‖ * ‖(U : PhaseSpace2 P)‖) := by
  intro δ _
  obtain ⟨K₀, _, hU_ap⟩ := norm_sq_le_of_apriori_all_real P
  let cz' : ℝ := (Real.sqrt P.b₂)⁻¹
  let cyz : ℝ := (Real.sqrt P.κ₂)⁻¹
  let cw : ℝ := (Real.sqrt P.ρ₄)⁻¹
  let C_rem : ℝ := cz' * cz' + (P.κ₂ / P.b₂) * (cyz * cw * K₀) + (P.ρ₄ / P.b₂) * (cw * cw)
  let C : ℝ := max (P.ρ₄ / P.b₂) C_rem + 1
  have hC_pos : 0 < C := by
    have h1 : 0 ≤ max (P.ρ₄ / P.b₂) C_rem := le_trans (div_pos P.hρ₄ P.hb₂).le (le_max_left _ _)
    dsimp only [C]; linarith
  refine ⟨C, hC_pos, fun lam _ U F hF ↦ ?_⟩
  have hm := (mem_opB2Domain_iff P U.1).mp U.2
  obtain ⟨_, _, _, _, _, _, h7, h8, _⟩ := system2_resolvent_eq P lam U hF
  let w₁ : h1ZeroSubmodule P.l := ⟨U.1.w, hm.w_mem⟩
  have hdw_eq : weakDeriv P.l P.hl w₁ =
      ((lam : ℂ) * Complex.I) • weakDeriv P.l P.hl U.1.z - weakDeriv P.l P.hl F.z := by
    have h := congrArg (weakDeriv P.l P.hl) h7
    simp only [map_sub, map_smul] at h
    rw [← h]; abel
  have hAWz := inner_dirichletLaplacian_coupled P.hl P.hβ₃.2 P.b₂ P.γ₃ U.1.z w₁ hm.z_coupled_mem
  have hpair := congrArg (fun x : L2Interval P.l ↦ ⟪x, (w₁ : L2Interval P.l)⟫_ℂ) h8
  have hid : (((P.b₂ / P.ρ₄ : ℝ) : ℂ) * ((lam : ℂ) * Complex.I)) *
        ((‖weakDeriv P.l P.hl U.1.z‖ ^ 2 : ℝ) : ℂ) =
      ((lam : ℂ) * Complex.I) * ((‖U.1.w‖ ^ 2 : ℝ) : ℂ) -
        ((P.γ₃ / P.ρ₄ : ℝ) : ℂ) * ((‖fracPowLinear P.l P.hl (P.β₃ / 2)
          ⟨U.1.w, fracSubmodule_mono P.hl (by linarith [P.hβ₃.2])
            ((fracSubmodule_half_eq_h1Zero P.l P.hl).ge hm.w_mem)⟩‖ ^ 2 : ℝ) : ℂ) +
        ((P.b₂ / P.ρ₄ : ℝ) : ℂ) * ⟪weakDeriv P.l P.hl U.1.z, weakDeriv P.l P.hl F.z⟫_ℂ +
        ((P.κ₂ / P.ρ₄ : ℝ) : ℂ) *
          ⟪weakDeriv P.l P.hl U.1.y - (U.1.z : L2Interval P.l), U.1.w⟫_ℂ +
        ⟪F.w, U.1.w⟫_ℂ := by
    rw [inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left,
      conj_ofReal_mul_I, map_inv₀, map_div₀, Complex.conj_ofReal, Complex.conj_ofReal,
      inner_self_c] at hpair
    have hAWz' : ⟪dirichletLaplacian P.l P.hl
          (⟨_, hm.z_coupled_mem⟩ : h2DirichletSubmodule P.l), (w₁ : L2Interval P.l)⟫_ℂ =
        (P.b₂ : ℂ) * ⟪weakDeriv P.l P.hl U.1.z, weakDeriv P.l P.hl w₁⟫_ℂ +
          (P.γ₃ : ℂ) * ((‖fracPowLinear P.l P.hl (P.β₃ / 2)
            ⟨U.1.w, fracSubmodule_mono P.hl (by linarith [P.hβ₃.2])
              ((fracSubmodule_half_eq_h1Zero P.l P.hl).ge hm.w_mem)⟩‖ ^ 2 : ℝ) : ℂ) := hAWz
    rw [hdw_eq, inner_sub_right, inner_smul_right, inner_self_c] at hAWz'
    push_cast at hpair hAWz' ⊢
    linear_combination hpair - (P.ρ₄ : ℂ)⁻¹ * hAWz'
  have him := congrArg Complex.im hid
  simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_one, mul_zero, zero_mul, add_zero, sub_zero, zero_add] at him
  have habs : (P.b₂ / P.ρ₄) * (|lam| * ‖weakDeriv P.l P.hl U.1.z‖ ^ 2) ≤
      |lam| * ‖U.1.w‖ ^ 2 +
        (P.b₂ / P.ρ₄) * (‖weakDeriv P.l P.hl U.1.z‖ * ‖weakDeriv P.l P.hl F.z‖) +
        (P.κ₂ / P.ρ₄) * (‖weakDeriv P.l P.hl U.1.y - (U.1.z : L2Interval P.l)‖ * ‖U.1.w‖) +
        ‖F.w‖ * ‖U.1.w‖ := by
    rw [← abs_mul_mul_sq (div_pos P.hb₂ P.hρ₄) lam ‖weakDeriv P.l P.hl U.1.z‖, him]
    have htri4 : ∀ a b c e : ℝ, |a + b + c + e| ≤ |a| + |b| + |c| + |e| := by
      intro a b c e
      have h1 := abs_add_le (a + b + c) e
      have h2 := abs_add_le (a + b) c
      have h3 := abs_add_le a b
      linarith only [h1, h2, h3]
    refine (htri4 _ _ _ _).trans ?_
    linarith only [abs_mul_sq lam ‖U.1.w‖,
      abs_mul_im_inner_le (div_pos P.hb₂ P.hρ₄) (weakDeriv P.l P.hl U.1.z)
        (weakDeriv P.l P.hl F.z),
      abs_mul_im_inner_le (div_pos P.hκ₂ P.hρ₄)
        (weakDeriv P.l P.hl U.1.y - (U.1.z : L2Interval P.l)) U.1.w,
      abs_im_inner_le F.w U.1.w]
  have hU_sq := hU_ap lam U hF
  have hb2 := prod_bound_UF (by positivity)
    (PhaseSpace2.norm_weakDeriv_z_le U.1) (PhaseSpace2.norm_weakDeriv_z_le F)
  have hb3 := prod_bound_UU (by positivity) (by positivity)
    (PhaseSpace2.norm_weakDeriv_y_sub_z_le U.1) (PhaseSpace2.norm_w_le U.1) hU_sq
  have hb4 := prod_bound_FU (by positivity) (PhaseSpace2.norm_w_le F) (PhaseSpace2.norm_w_le U.1)
  have hscaled := scale_div_le P.hb₂ P.hρ₄ habs
  have hmul_inv : |lam| * ‖weakDeriv P.l P.hl U.1.z‖ ^ 2 ≤
      (P.ρ₄ / P.b₂) * (|lam| * ‖U.1.w‖ ^ 2) + C_rem * (‖F‖ * ‖(U : PhaseSpace2 P)‖) := by
    have hstep1 : (P.ρ₄ / P.b₂) * (|lam| * ‖U.1.w‖ ^ 2 +
        (P.b₂ / P.ρ₄) * (‖weakDeriv P.l P.hl U.1.z‖ * ‖weakDeriv P.l P.hl F.z‖) +
        (P.κ₂ / P.ρ₄) * (‖weakDeriv P.l P.hl U.1.y - (U.1.z : L2Interval P.l)‖ * ‖U.1.w‖) +
        ‖F.w‖ * ‖U.1.w‖) =
        (P.ρ₄ / P.b₂) * (|lam| * ‖U.1.w‖ ^ 2) +
          ‖weakDeriv P.l P.hl U.1.z‖ * ‖weakDeriv P.l P.hl F.z‖ +
          (P.κ₂ / P.b₂) * (‖weakDeriv P.l P.hl U.1.y - (U.1.z : L2Interval P.l)‖ * ‖U.1.w‖) +
          (P.ρ₄ / P.b₂) * (‖F.w‖ * ‖U.1.w‖) := by
      field_simp [P.hρ₄.ne', P.hb₂.ne']
    have h2 := mul_le_mul_of_nonneg_left hb3 (div_pos P.hκ₂ P.hb₂).le
    have h3 := mul_le_mul_of_nonneg_left hb4 (div_pos P.hρ₄ P.hb₂).le
    dsimp only [C_rem]
    linarith only [hscaled, hstep1, hb2, h2, h3]
  have hnn_w : 0 ≤ |lam| * ‖U.1.w‖ ^ 2 := mul_nonneg (abs_nonneg _) (sq_nonneg _)
  have hnn_FU : 0 ≤ ‖F‖ * ‖(U : PhaseSpace2 P)‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hC1 : P.ρ₄ / P.b₂ ≤ C := by dsimp only [C]; linarith only [le_max_left (P.ρ₄ / P.b₂) C_rem]
  have hC2 : C_rem ≤ C := by dsimp only [C]; linarith only [le_max_right (P.ρ₄ / P.b₂) C_rem]
  nlinarith only [hmul_inv, hC1, hC2, hnn_w, hnn_FU]

end AllExponentsEstimates

end Papers.arxiv_2309_04906
