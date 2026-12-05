module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianjiao Li, Guanghui Lan, "A simple
   uniformly optimal method without line search for convex optimization", arXiv:2310.10082,
   https://arxiv.org/abs/2310.10082, DOI: https://doi.org/10.1007/s10107-025-02250-z. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Papers.arxiv_2310_10082.Defs

/-!
# Primal-Dual Saddle-Point Reformulation of AC-FGM

Section 2 saddle-point reformulation, $(1 / L)$-strong convexity of the Fenchel conjugate $J_f$,
conjugate subgradient Bregman divergence $D_f$, generalized dual Bregman prox-mapping (Lan 2015,
Lemma 1), and exact primal-dual equivalence for the Auto-Conditioned Fast Gradient Method (AC-FGM)
on a real inner product space `H` (`arXiv:2310.10082`, source `arxiv_20240816.tex`).

## Main declarations

- **Saddle-point reformulation & conjugate strong convexity**: `acfgm_saddle_point_eq`,
  `acfgmCompositeObj_eq_iSup_dual`, `mem_subdifferential_fenchelConjugate_of_isSubgradOn`,
  `mem_subdifferential_fenchelConjugate_iff_eq_grad`, `fenchelConjugate_strongConvex_subgrad`.
- **Conjugate Bregman divergence**: `conjugateBregmanDiv`, `conjugateBregmanDiv_def`,
  `conjugateBregmanDiv_eq_sub_of_grad`, `conjugateBregmanDiv_self_of_ne_top`,
  `conjugateBregmanDiv_nonneg`, `conjugateBregmanDiv_ge_norm_sq_div`,
  `conjugateBregmanDiv_grad_ge_norm_sq_div`.
- **Generalized Bregman prox-mapping**: `acfgmDualProxObj`, `acfgmDualProxObj_def`,
  `acfgmDualProxObj_apply`, `acfgmDualProxObj_eq_mul_sub`, `acfgm_dual_prox_value`,
  `acfgm_dual_prox_isMaxOn`, `acfgm_dual_prox_quadratic_bound`, `acfgm_dual_prox_unique`,
  `existsUnique_isMaxOn_acfgmDualProxObj`,
  `existsUnique_isMaxOn_acfgmDualProxObj_of_mem_subdifferential`.
- **Primal-dual AC-FGM equivalence**: `IsACFGMPrimalDualSeq`, `isACFGMPrimalDualSeq_def`,
  `isACFGMPrimalDualSeq_iff`, `IsACFGMSeq.isACFGMPrimalDualSeq`,
  `IsACFGMPrimalDualSeq.dual_eq_grad_and_isACFGMSeq`, `isACFGMSeq_iff_isACFGMPrimalDualSeq`,
  `isACFGMSeq_iff_existsUnique_isACFGMPrimalDualSeq`.

## Source correspondence

Read against `arxiv_20240816.tex` (`arXiv:2310.10082`):
- Saddle-point reformulation of `\eqref{main_prob}` (lines 460–464):
  `acfgm_saddle_point_eq`, `acfgmCompositeObj_eq_iSup_dual`.
- $(1 / L)$-strong convexity of $J_f$ under `\eqref{eq:smooth_1}` / `\eqref{eq:smooth_2}` and
  Bregman divergence $D_f(\tilde{\varsigma}, \varsigma)$ (lines 464–468):
  `mem_subdifferential_fenchelConjugate_iff_eq_grad`, `fenchelConjugate_strongConvex_subgrad`,
  `conjugateBregmanDiv`, `conjugateBregmanDiv_nonneg`, `conjugateBregmanDiv_ge_norm_sq_div`,
  `conjugateBregmanDiv_grad_ge_norm_sq_div`.
- `\eqref{gendprox}` and Lan (2015) Lemma 1 maximizer characterization (lines 468–479):
  `acfgmDualProxObj`, `acfgmDualProxObj_eq_mul_sub`, `acfgm_dual_prox_value`,
  `acfgm_dual_prox_isMaxOn`, `acfgm_dual_prox_quadratic_bound`, `acfgm_dual_prox_unique`,
  `existsUnique_isMaxOn_acfgmDualProxObj`,
  `existsUnique_isMaxOn_acfgmDualProxObj_of_mem_subdifferential`.
- `\eqref{game_step_1}`–`\eqref{game_step_3}` equivalence with Algorithm 1 (`\label{alg1}`,
  `\eqref{prox-mapping}`–`\eqref{output_series_2}`, lines 480–490): `IsACFGMPrimalDualSeq`,
  `IsACFGMSeq.isACFGMPrimalDualSeq`, `IsACFGMPrimalDualSeq.dual_eq_grad_and_isACFGMSeq`,
  `isACFGMSeq_iff_isACFGMPrimalDualSeq`, `isACFGMSeq_iff_existsUnique_isACFGMPrimalDualSeq`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace Papers.arxiv_2310_10082

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma flip_innerₗ_eq : (innerₗ H).flip = innerₗ H := by
  ext x y; simp [innerₗ_apply_apply]

private lemma fenchelConjugate_coe_ne_bot (f : H → ℝ) (ς : H) :
    TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) ς ≠ ⊥ :=
  TauCeti.fenchelConjugate_ne_bot (innerₗ H) (x := 0) (EReal.coe_ne_top (f 0)) ς

private lemma fenchelConjugate_at_grad {f : H → ℝ} {g : H → H}
    (hg : IsSubgradOn f g Set.univ) (x : H) :
    TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) (g x) =
      ((⟪x, g x⟫_ℝ - f x : ℝ) : EReal) := by
  simpa only [innerₗ_apply_apply, EReal.coe_sub] using
    TauCeti.fenchelConjugate_eq_of_mem_subdifferential (innerₗ H)
      (isSubgradOn_univ_iff_mem_subdifferential.mp hg x)

private lemma fenchelConjugate_eq_coe_toReal {f : H → ℝ} {x ς : H}
    (hx : x ∈ TauCeti.subdifferential (innerₗ H)
      (TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal))) ς) :
    TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) ς =
      ((TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) ς).toReal : EReal) :=
  (EReal.coe_toReal (TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hx)
    (TauCeti.ne_bot_of_mem_subdifferential (innerₗ H) hx)).symm

private lemma isSubgradOn_univ_of_hasLipschitzGrad {f : H → ℝ} {g : H → H} {L : ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g) :
    IsSubgradOn f g Set.univ :=
  isSubgradOn_iff.mpr fun x _ y _ ↦ hf.add_inner_le_of_hasFDerivAt (hsmooth.hasFDerivAt x) y

/-! ### Saddle-point reformulation and conjugate strong convexity -/

section SaddlePointAndStrongConvexity
variable {f h : H → ℝ} {g : H → H} {L : ℝ}

/-- Saddle-point representation of a convex function `f : H → ℝ` admitting a global subgradient
oracle `g : H → H`: for every `x : H`, `g x` globally maximizes `ς ↦ ⟪x, ς⟫_ℝ - J_f(ς)` on `H`
and attains value `(f x : EReal)`. -/
theorem acfgm_saddle_point_eq (hg : IsSubgradOn f g Set.univ) (x : H) :
    IsMaxOn (fun ς ↦ (⟪x, ς⟫_ℝ : EReal) -
          TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) ς) Set.univ (g x) ∧
      (⟪x, g x⟫_ℝ : EReal) -
        TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) (g x) = (f x : EReal) := by
  have heq : (⟪x, g x⟫_ℝ : EReal) -
      TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) (g x) = (f x : EReal) := by
    rw [fenchelConjugate_at_grad hg x, ← EReal.coe_sub]; congr 1; ring
  refine ⟨fun ς _ ↦ ?_, heq⟩
  simp only [Set.mem_ofPred_eq, heq]
  exact EReal.coe_sub_le_comm.mpr (by
    simpa only [innerₗ_apply_apply] using
      TauCeti.sub_le_fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) x ς)
/-- Saddle-point reformulation of the composite objective `acfgmCompositeObj f h`: when `f` admits
a global subgradient oracle `g`, `(acfgmCompositeObj f h x : EReal)` equals
`(⨆ ς : H, (⟪x, ς⟫_ℝ : EReal) - J_f(ς)) + (h x : EReal)`. -/
theorem acfgmCompositeObj_eq_iSup_dual (hg : IsSubgradOn f g Set.univ) (x : H) :
    (acfgmCompositeObj f h x : EReal) =
      (⨆ ς : H, ((⟪x, ς⟫_ℝ : EReal) -
        TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) ς)) + (h x : EReal) := by
  obtain ⟨hmax, heq⟩ := acfgm_saddle_point_eq hg x
  have hsup : (⨆ ς : H, ((⟪x, ς⟫_ℝ : EReal) -
      TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) ς)) = (f x : EReal) :=
    le_antisymm (iSup_le fun ς ↦ (hmax (Set.mem_univ ς)).trans_eq heq)
      (heq.symm.trans_le (le_iSup (fun ς ↦ (⟪x, ς⟫_ℝ : EReal) -
        TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) ς) (g x)))
  rw [acfgmCompositeObj_apply, EReal.coe_add, hsup]
/-- Conjugate-subgradient reciprocity from a global subgradient oracle: if
`IsSubgradOn f g Set.univ`, then `x ∈ ∂J_f(g x)` for every `x : H`. -/
theorem mem_subdifferential_fenchelConjugate_of_isSubgradOn
    (hg : IsSubgradOn f g Set.univ) (x : H) :
    x ∈ TauCeti.subdifferential (innerₗ H)
      (TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal))) (g x) := by
  have hrec := TauCeti.mem_subdifferential_fenchelConjugate_of_mem_subdifferential (innerₗ H)
    (isSubgradOn_univ_iff_mem_subdifferential.mp hg x)
  rwa [flip_innerₗ_eq] at hrec

private lemma mem_subdifferential_fenchelConjugate_iff_eq_grad_aux (hg : IsSubgradOn f g Set.univ)
    (hsmooth : ∀ u v : H, f v ≤ f u + ⟪g u, v - u⟫_ℝ + (L / 2) * ‖v - u‖ ^ 2) (x ς : H) :
    x ∈ TauCeti.subdifferential (innerₗ H)
        (TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal))) ς ↔ ς = g x := by
  refine ⟨fun hx ↦ ?_, fun h ↦ h ▸ mem_subdifferential_fenchelConjugate_of_isSubgradOn hg x⟩
  have hbiconj := TauCeti.fenchelConjugate_flip_fenchelConjugate_eq_of_mem_subdifferential
    (innerₗ H) (isSubgradOn_univ_iff_mem_subdifferential.mp hg x)
  have hrec := TauCeti.mem_subdifferential_fenchelConjugate_iff (innerₗ H) (y := ς) hbiconj
  rw [flip_innerₗ_eq] at hrec
  set d : H := ς - g x; set t : ℝ := (|L| + 1)⁻¹
  have ht_pos : 0 < t := inv_pos.mpr (by linarith [abs_nonneg L])
  have hlow := (TauCeti.mem_subdifferential_coe_iff (innerₗ H) f).mp (hrec.mp hx) (x + t • d)
  have hup := hsmooth x (x + t • d)
  rw [add_sub_cancel_left, innerₗ_apply_apply, real_inner_comm] at hlow
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow] at hup
  have hdiff : ⟪ς, t • d⟫_ℝ - ⟪g x, t • d⟫_ℝ = t * ‖d‖ ^ 2 := by
    rw [← inner_sub_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hLt : L * t ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_right ((le_abs_self L).trans (by linarith : |L| ≤ |L| + 1))
      ht_pos.le
    rwa [mul_inv_cancel₀ (by linarith [abs_nonneg L] : |L| + 1 ≠ 0)] at h1
  have hquad : (L / 2) * (t ^ 2 * ‖d‖ ^ 2) ≤ (t / 2) * ‖d‖ ^ 2 := by
    rw [show (L / 2) * (t ^ 2 * ‖d‖ ^ 2) = (L * t) * ((t / 2) * ‖d‖ ^ 2) by ring]
    nlinarith [mul_le_mul_of_nonneg_right hLt (mul_nonneg (half_pos ht_pos).le (sq_nonneg ‖d‖))]
  have hsq : ‖d‖ ^ 2 ≤ 0 := by nlinarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg ‖d‖))))

/-- For a convex `L`-smooth function `f : H → ℝ` (`TauCeti.HasLipschitzGrad L f g`), a point
`x : H` lies in `∂J_f(ς)` if and only if `ς = g x`. -/
theorem mem_subdifferential_fenchelConjugate_iff_eq_grad (hf : ConvexOn ℝ Set.univ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (x ς : H) :
    x ∈ TauCeti.subdifferential (innerₗ H)
        (TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal))) ς ↔ ς = g x :=
  mem_subdifferential_fenchelConjugate_iff_eq_grad_aux
    (isSubgradOn_univ_of_hasLipschitzGrad hf hsmooth)
    hsmooth.apply_le_add_inner_add_div_norm_sq x ς

private lemma fenchelConjugate_strongConvex_subgrad_aux (hL : 0 < L)
    (hg : IsSubgradOn f g Set.univ)
    (hsmooth : ∀ u v : H, f v ≤ f u + ⟪g u, v - u⟫_ℝ + (L / 2) * ‖v - u‖ ^ 2) {x₁ ς₁ : H}
    (hx₁ : x₁ ∈ TauCeti.subdifferential (innerₗ H)
      (TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal))) ς₁) (ς₂ : H) :
    TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) ς₁ +
        ((⟪x₁, ς₂ - ς₁⟫_ℝ + ‖ς₂ - ς₁‖ ^ 2 / (2 * L) : ℝ) : EReal) ≤
      TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) ς₂ := by
  have hς₁ : ς₁ = g x₁ :=
    (mem_subdifferential_fenchelConjugate_iff_eq_grad_aux hg hsmooth x₁ ς₁).mp hx₁
  subst hς₁; set d : H := ς₂ - g x₁; set u : H := x₁ + L⁻¹ • d
  have hfy : ((⟪u, ς₂⟫_ℝ - f u : ℝ) : EReal) ≤
      TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) ς₂ := by
    simpa only [innerₗ_apply_apply, EReal.coe_sub] using
      TauCeti.sub_le_fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) u ς₂
  have hup := hsmooth x₁ u
  rw [show u - x₁ = L⁻¹ • d from add_sub_cancel_left x₁ _] at hup
  have hinner : ⟪u, ς₂⟫_ℝ - ⟪g x₁, L⁻¹ • d⟫_ℝ = ⟪x₁, g x₁⟫_ℝ + ⟪x₁, d⟫_ℝ + ‖d‖ ^ 2 / L := by
    have h1 : ⟪u, ς₂⟫_ℝ = ⟪x₁, ς₂⟫_ℝ + L⁻¹ * ⟪d, ς₂⟫_ℝ := by
      rw [inner_add_left, real_inner_smul_left]
    have h2 : ⟪g x₁, L⁻¹ • d⟫_ℝ = L⁻¹ * ⟪d, g x₁⟫_ℝ := by
      rw [real_inner_smul_right, real_inner_comm]
    have h3 : L⁻¹ * ⟪d, ς₂⟫_ℝ - L⁻¹ * ⟪d, g x₁⟫_ℝ = ‖d‖ ^ 2 / L := by
      rw [← mul_sub, ← inner_sub_right, show ς₂ - g x₁ = d from rfl,
        real_inner_self_eq_norm_sq, div_eq_inv_mul]
    have h4 : ⟪x₁, ς₂⟫_ℝ = ⟪x₁, g x₁⟫_ℝ + ⟪x₁, d⟫_ℝ := by rw [inner_sub_right]; ring
    linarith
  have hquad : (L / 2) * ‖L⁻¹ • d‖ ^ 2 = ‖d‖ ^ 2 / (2 * L) := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le), mul_pow]; field_simp [hL.ne']
  have hreal : (⟪x₁, g x₁⟫_ℝ - f x₁) + (⟪x₁, d⟫_ℝ + ‖d‖ ^ 2 / (2 * L)) ≤ ⟪u, ς₂⟫_ℝ - f u := by
    have hhalf : ‖d‖ ^ 2 / L - ‖d‖ ^ 2 / (2 * L) = ‖d‖ ^ 2 / (2 * L) := by ring
    linarith
  rw [fenchelConjugate_at_grad hg x₁, ← EReal.coe_add]
  exact (EReal.coe_le_coe_iff.mpr hreal).trans hfy

/-- Strong convexity of the Fenchel conjugate `J_f` with modulus `1 / L`: if `f : H → ℝ` is convex
on `H` and `L`-smooth (`TauCeti.HasLipschitzGrad L f g`, `0 < L`), then for every `ς₁, ς₂ : H` and
`x₁ ∈ ∂J_f(ς₁)`, `J_f(ς₁) + ⟪x₁, ς₂ - ς₁⟫_ℝ + ‖ς₂ - ς₁‖ ^ 2 / (2 * L) ≤ J_f(ς₂)` in `EReal`. -/
theorem fenchelConjugate_strongConvex_subgrad (hL : 0 < L) (hf : ConvexOn ℝ Set.univ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) {x₁ ς₁ : H}
    (hx₁ : x₁ ∈ TauCeti.subdifferential (innerₗ H)
      (TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal))) ς₁) (ς₂ : H) :
    TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) ς₁ +
        ((⟪x₁, ς₂ - ς₁⟫_ℝ + ‖ς₂ - ς₁‖ ^ 2 / (2 * L) : ℝ) : EReal) ≤
      TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) ς₂ :=
  fenchelConjugate_strongConvex_subgrad_aux hL (isSubgradOn_univ_of_hasLipschitzGrad hf hsmooth)
    hsmooth.apply_le_add_inner_add_div_norm_sq hx₁ ς₂
end SaddlePointAndStrongConvexity

/-! ### Subgradient Bregman divergence of the Fenchel conjugate -/

section ConjugateBregmanDiv
/-- Extended-real subgradient Bregman divergence
$D_f(\tilde{\varsigma}, \varsigma) = J_f(\varsigma) - (J_f(\tilde{\varsigma}) +
\langle x_{\mathrm{prev}}, \varsigma - \tilde{\varsigma} \rangle)$
associated with the Fenchel conjugate $J_f$ of `f : H → ℝ` and subgradient choice `xPrev` at
`ςTilde`. -/
def conjugateBregmanDiv (f : H → ℝ) (xPrev ςTilde ς : H) : EReal :=
  TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) ς -
    (TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) ςTilde +
      (⟪xPrev, ς - ςTilde⟫_ℝ : EReal))
/-- Definitional unfolding of `conjugateBregmanDiv`. -/
theorem conjugateBregmanDiv_def (f : H → ℝ) (xPrev ςTilde ς : H) :
    conjugateBregmanDiv f xPrev ςTilde ς =
      TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) ς -
        (TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) ςTilde +
          (⟪xPrev, ς - ςTilde⟫_ℝ : EReal)) := rfl

variable {f : H → ℝ} {g : H → H} {L : ℝ}

/-- Closed-form identity for `conjugateBregmanDiv` at a gradient point `ςTilde = g xPrev`:
`D_f(g xPrev, ς) = J_f(ς) - (⟪xPrev, ς⟫_ℝ - f xPrev)`. -/
theorem conjugateBregmanDiv_eq_sub_of_grad (hg : IsSubgradOn f g Set.univ) (xPrev ς : H) :
    conjugateBregmanDiv f xPrev (g xPrev) ς =
      TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) ς -
        ((⟪xPrev, ς⟫_ℝ - f xPrev : ℝ) : EReal) := by
  rw [conjugateBregmanDiv_def, fenchelConjugate_at_grad hg xPrev, ← EReal.coe_add]
  congr 2; rw [inner_sub_right]; ring
/-- When `J_f(ςTilde)` is finite, `conjugateBregmanDiv f xPrev ςTilde ςTilde = 0`. -/
theorem conjugateBregmanDiv_self_of_ne_top {ςTilde : H}
    (hfin : TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) ςTilde ≠ ⊤) (xPrev : H) :
    conjugateBregmanDiv f xPrev ςTilde ςTilde = 0 := by
  have hr : TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) ςTilde =
      ((TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) ςTilde).toReal : EReal) :=
    (EReal.coe_toReal hfin (fenchelConjugate_coe_ne_bot f ςTilde)).symm
  rw [conjugateBregmanDiv_def, hr, sub_self, inner_zero_right, EReal.coe_zero, add_zero,
    ← EReal.coe_sub, sub_self, EReal.coe_zero]
/-- Nonnegativity of `conjugateBregmanDiv f xPrev ςTilde ς` for every `ς : H` whenever
`xPrev ∈ ∂J_f(ςTilde)`. -/
theorem conjugateBregmanDiv_nonneg {xPrev ςTilde : H}
    (hxPrev : xPrev ∈ TauCeti.subdifferential (innerₗ H)
      (TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal))) ςTilde) (ς : H) :
    (0 : EReal) ≤ conjugateBregmanDiv f xPrev ςTilde ς := by
  have hr := fenchelConjugate_eq_coe_toReal hxPrev
  have hsub := TauCeti.add_le_of_mem_subdifferential (innerₗ H) hxPrev ς
  rw [hr, innerₗ_apply_apply, real_inner_comm, ← EReal.coe_add] at hsub
  rw [conjugateBregmanDiv_def, hr, ← EReal.coe_add,
    EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _)), zero_add]
  exact hsub
/-- Quadratic lower bound `‖ς - ςTilde‖ ^ 2 / (2 * L) ≤ conjugateBregmanDiv f xPrev ςTilde ς`
for every `ς : H`, when `f` is convex on `H` and `L`-smooth (`0 < L`) and `xPrev ∈ ∂J_f(ςTilde)`. -/
theorem conjugateBregmanDiv_ge_norm_sq_div (hL : 0 < L) (hf : ConvexOn ℝ Set.univ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) {xPrev ςTilde : H}
    (hxPrev : xPrev ∈ TauCeti.subdifferential (innerₗ H)
      (TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal))) ςTilde) (ς : H) :
    ((‖ς - ςTilde‖ ^ 2 / (2 * L) : ℝ) : EReal) ≤ conjugateBregmanDiv f xPrev ςTilde ς := by
  have hsc := fenchelConjugate_strongConvex_subgrad hL hf hsmooth hxPrev ς
  have hr := fenchelConjugate_eq_coe_toReal hxPrev
  rw [conjugateBregmanDiv_def, hr, ← EReal.coe_add,
    EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _)),
    ← EReal.coe_add]
  rw [hr, ← EReal.coe_add] at hsc
  exact le_trans (le_of_eq (by congr 1; ring)) hsc
/-- Quadratic lower bound `‖ς - g xPrev‖ ^ 2 / (2 * L) ≤ conjugateBregmanDiv f xPrev (g xPrev) ς`
at a gradient point `ςTilde = g xPrev` for convex `L`-smooth `f` (`0 < L`). -/
theorem conjugateBregmanDiv_grad_ge_norm_sq_div (hL : 0 < L) (hf : ConvexOn ℝ Set.univ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (xPrev ς : H) :
    ((‖ς - g xPrev‖ ^ 2 / (2 * L) : ℝ) : EReal) ≤ conjugateBregmanDiv f xPrev (g xPrev) ς :=
  conjugateBregmanDiv_ge_norm_sq_div hL hf hsmooth
    (mem_subdifferential_fenchelConjugate_of_isSubgradOn
      (isSubgradOn_univ_of_hasLipschitzGrad hf hsmooth) xPrev) ς
end ConjugateBregmanDiv

/-! ### Generalized dual Bregman prox-mapping -/

section DualProxMapping
/-- Objective function
$\varsigma \mapsto \langle \tilde{x}, \varsigma \rangle - J_f(\varsigma) -
\tau D_f(\tilde{\varsigma}, \varsigma)$
of the generalized dual Bregman prox-mapping with subgradient choice `xPrev` at `ςTilde`. -/
def acfgmDualProxObj (f : H → ℝ) (τ : ℝ) (xTilde xPrev ςTilde ς : H) : EReal :=
  (⟪xTilde, ς⟫_ℝ : EReal) -
    TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) ς -
    (τ : EReal) * conjugateBregmanDiv f xPrev ςTilde ς
/-- Definitional unfolding of `acfgmDualProxObj`. -/
theorem acfgmDualProxObj_def (f : H → ℝ) (τ : ℝ) (xTilde xPrev ςTilde : H) :
    acfgmDualProxObj f τ xTilde xPrev ςTilde = fun ς ↦
      (⟪xTilde, ς⟫_ℝ : EReal) -
        TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) ς -
        (τ : EReal) * conjugateBregmanDiv f xPrev ςTilde ς := rfl
@[simp, grind =]
theorem acfgmDualProxObj_apply (f : H → ℝ) (τ : ℝ) (xTilde xPrev ςTilde ς : H) :
    acfgmDualProxObj f τ xTilde xPrev ςTilde ς =
      (⟪xTilde, ς⟫_ℝ : EReal) -
        TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) ς -
        (τ : EReal) * conjugateBregmanDiv f xPrev ςTilde ς := rfl

variable {f : H → ℝ} {g : H → H} {L τ : ℝ} {xTilde xPrev ςTilde xBar : H}

/-- Exact reduction of `acfgmDualProxObj` in `EReal` when `ςTilde = g xPrev` and `0 ≤ τ`: with
`xBar = (1 + τ)⁻¹ • (xTilde + τ • xPrev)`,
`acfgmDualProxObj f τ xTilde xPrev ςTilde ς = (1 + τ) * (⟪xBar, ς⟫_ℝ - J_f(ς)) - τ * f xPrev`
for every `ς : H`. -/
theorem acfgmDualProxObj_eq_mul_sub (hg : IsSubgradOn f g Set.univ) (hτ : 0 ≤ τ)
    (hς : ςTilde = g xPrev) (ς : H) :
    acfgmDualProxObj f τ xTilde xPrev ςTilde ς =
      ((1 + τ : ℝ) : EReal) *
        ((⟪(1 + τ)⁻¹ • (xTilde + τ • xPrev), ς⟫_ℝ : EReal) -
          TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) ς) -
      ((τ * f xPrev : ℝ) : EReal) := by
  subst hς; have h1τ : 0 < 1 + τ := by linarith
  have hne := fenchelConjugate_coe_ne_bot f ς
  rw [acfgmDualProxObj_apply, conjugateBregmanDiv_eq_sub_of_grad hg xPrev ς]
  generalize hJ : TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) ς = J at hne ⊢
  cases J with
  | bot => exact absurd rfl hne
  | top =>
    have hst (c : ℝ) : (c : EReal) - ⊤ = ⊥ := by simp [sub_eq_add_neg]
    have hts (c : ℝ) : (⊤ : EReal) - (c : EReal) = ⊤ := by simp [sub_eq_add_neg]
    have hbs (c : ℝ) : (⊥ : EReal) - (c : EReal) = ⊥ := by simp [sub_eq_add_neg]
    rw [hst, hst, hts, EReal.coe_mul_bot_of_pos h1τ, hbs]
    rcases hτ.eq_or_lt with rfl | hτ_pos
    · simp
    · rw [EReal.coe_mul_top_of_pos hτ_pos]; rfl
  | coe s =>
    simp only [← EReal.coe_sub, ← EReal.coe_mul]; congr 1
    rw [real_inner_smul_left, inner_add_left, real_inner_smul_left]
    field_simp [h1τ.ne']; ring
/-- Exact value of `acfgmDualProxObj` at `g xBar` when `ςTilde = g xPrev`,
`xBar = (1 + τ)⁻¹ • (xTilde + τ • xPrev)`, and `0 ≤ τ`. -/
theorem acfgm_dual_prox_value (hg : IsSubgradOn f g Set.univ) (hτ : 0 ≤ τ)
    (hς : ςTilde = g xPrev) (hxBar : xBar = (1 + τ)⁻¹ • (xTilde + τ • xPrev)) :
    acfgmDualProxObj f τ xTilde xPrev ςTilde (g xBar) =
      (((1 + τ) * f xBar - τ * f xPrev : ℝ) : EReal) := by
  rw [acfgmDualProxObj_eq_mul_sub hg hτ hς (g xBar), ← hxBar, (acfgm_saddle_point_eq hg xBar).2,
    ← EReal.coe_mul, ← EReal.coe_sub]
/-- Maximizer characterization for the generalized dual Bregman prox-mapping: under
`IsSubgradOn f g Set.univ`, `0 ≤ τ`, `ςTilde = g xPrev`, and
`xBar = (1 + τ)⁻¹ • (xTilde + τ • xPrev)`, `g xBar` globally maximizes
`acfgmDualProxObj f τ xTilde xPrev ςTilde` on `H`. -/
theorem acfgm_dual_prox_isMaxOn (hg : IsSubgradOn f g Set.univ) (hτ : 0 ≤ τ)
    (hς : ςTilde = g xPrev) (hxBar : xBar = (1 + τ)⁻¹ • (xTilde + τ • xPrev)) :
    IsMaxOn (acfgmDualProxObj f τ xTilde xPrev ςTilde) Set.univ (g xBar) := fun ς _ ↦ by
  rw [Set.mem_ofPred_eq, acfgmDualProxObj_eq_mul_sub hg hτ hς ς,
    acfgmDualProxObj_eq_mul_sub hg hτ hς (g xBar), ← hxBar]
  exact EReal.sub_le_sub (mul_le_mul_of_nonneg_left
    ((acfgm_saddle_point_eq hg xBar).1 (Set.mem_univ ς))
    (EReal.coe_nonneg.mpr (by linarith))) le_rfl

private lemma acfgm_dual_prox_quadratic_bound_aux (hL : 0 < L) (hg : IsSubgradOn f g Set.univ)
    (hsmooth : ∀ u v : H, f v ≤ f u + ⟪g u, v - u⟫_ℝ + (L / 2) * ‖v - u‖ ^ 2)
    (hτ : 0 ≤ τ) (hς : ςTilde = g xPrev) (hxBar : xBar = (1 + τ)⁻¹ • (xTilde + τ • xPrev))
    (ς : H) :
    acfgmDualProxObj f τ xTilde xPrev ςTilde ς +
        (((1 + τ) / (2 * L) * ‖ς - g xBar‖ ^ 2 : ℝ) : EReal) ≤
      acfgmDualProxObj f τ xTilde xPrev ςTilde (g xBar) := by
  have h1τ : 0 < 1 + τ := by linarith
  have hne := fenchelConjugate_coe_ne_bot f ς
  have hsc := fenchelConjugate_strongConvex_subgrad_aux hL hg hsmooth
    (mem_subdifferential_fenchelConjugate_of_isSubgradOn hg xBar) ς
  rw [fenchelConjugate_at_grad hg xBar, ← EReal.coe_add] at hsc
  rw [acfgmDualProxObj_eq_mul_sub hg hτ hς ς, acfgm_dual_prox_value hg hτ hς hxBar, ← hxBar]
  generalize hJ : TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) ς = J at hne hsc ⊢
  cases J with
  | bot => exact absurd rfl hne
  | top =>
    have hst : (⟪xBar, ς⟫_ℝ : EReal) - ⊤ = ⊥ := by simp [sub_eq_add_neg]
    have hbs : (⊥ : EReal) - ((τ * f xPrev : ℝ) : EReal) = ⊥ := by simp [sub_eq_add_neg]
    rw [hst, EReal.coe_mul_bot_of_pos h1τ, hbs, EReal.bot_add]; exact bot_le
  | coe s =>
    rw [EReal.coe_le_coe_iff] at hsc
    simp only [← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hinner : ⟪xBar, g xBar⟫_ℝ + ⟪xBar, ς - g xBar⟫_ℝ = ⟪xBar, ς⟫_ℝ := by
      rw [inner_sub_right]; ring
    have hmul := mul_le_mul_of_nonneg_left
      (show ⟪xBar, ς⟫_ℝ - s + ‖ς - g xBar‖ ^ 2 / (2 * L) ≤ f xBar by linarith) h1τ.le
    have hcoef : (1 + τ) * (‖ς - g xBar‖ ^ 2 / (2 * L)) =
        (1 + τ) / (2 * L) * ‖ς - g xBar‖ ^ 2 := by ring
    linarith

/-- Quadratic growth upper bound for the generalized dual Bregman prox-mapping objective when `f`
is convex on `H` and `L`-smooth (`0 < L`): for every `ς : H`,
`acfgmDualProxObj f τ xTilde xPrev ςTilde ς + ((1 + τ) / (2 * L)) * ‖ς - g xBar‖ ^ 2 ≤
acfgmDualProxObj f τ xTilde xPrev ςTilde (g xBar)`. -/
theorem acfgm_dual_prox_quadratic_bound (hL : 0 < L) (hf : ConvexOn ℝ Set.univ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hτ : 0 ≤ τ) (hς : ςTilde = g xPrev)
    (hxBar : xBar = (1 + τ)⁻¹ • (xTilde + τ • xPrev)) (ς : H) :
    acfgmDualProxObj f τ xTilde xPrev ςTilde ς +
        (((1 + τ) / (2 * L) * ‖ς - g xBar‖ ^ 2 : ℝ) : EReal) ≤
      acfgmDualProxObj f τ xTilde xPrev ςTilde (g xBar) :=
  acfgm_dual_prox_quadratic_bound_aux hL (isSubgradOn_univ_of_hasLipschitzGrad hf hsmooth)
    hsmooth.apply_le_add_inner_add_div_norm_sq hτ hς hxBar ς

private lemma acfgm_dual_prox_unique_aux (hL : 0 < L) (hg : IsSubgradOn f g Set.univ)
    (hsmooth : ∀ u v : H, f v ≤ f u + ⟪g u, v - u⟫_ℝ + (L / 2) * ‖v - u‖ ^ 2)
    (hτ : 0 ≤ τ) (hς : ςTilde = g xPrev) (hxBar : xBar = (1 + τ)⁻¹ • (xTilde + τ • xPrev)) :
    ∀ ς : H, IsMaxOn (acfgmDualProxObj f τ xTilde xPrev ςTilde) Set.univ ς → ς = g xBar := by
  intro ς hmax
  have hval := acfgm_dual_prox_value hg hτ hς hxBar
  have heq : acfgmDualProxObj f τ xTilde xPrev ςTilde ς =
      (((1 + τ) * f xBar - τ * f xPrev : ℝ) : EReal) :=
    (le_antisymm (acfgm_dual_prox_isMaxOn hg hτ hς hxBar (Set.mem_univ ς))
      (hmax (Set.mem_univ (g xBar)))).trans hval
  have hq := acfgm_dual_prox_quadratic_bound_aux hL hg hsmooth hτ hς hxBar ς
  rw [heq, hval, ← EReal.coe_add, EReal.coe_le_coe_iff] at hq
  have hcoef : 0 < (1 + τ) / (2 * L) := div_pos (by linarith) (by positivity)
  have hsq : ‖ς - g xBar‖ ^ 2 ≤ 0 := by nlinarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))

/-- Uniqueness of the maximizer of the generalized dual Bregman prox-mapping when `f` is convex on
`H` and `L`-smooth (`0 < L`): every global maximizer of `acfgmDualProxObj f τ xTilde xPrev ςTilde`
on `H` equals `g xBar`. -/
theorem acfgm_dual_prox_unique (hL : 0 < L) (hf : ConvexOn ℝ Set.univ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hτ : 0 ≤ τ) (hς : ςTilde = g xPrev)
    (hxBar : xBar = (1 + τ)⁻¹ • (xTilde + τ • xPrev)) :
    ∀ ς : H, IsMaxOn (acfgmDualProxObj f τ xTilde xPrev ςTilde) Set.univ ς → ς = g xBar :=
  acfgm_dual_prox_unique_aux hL (isSubgradOn_univ_of_hasLipschitzGrad hf hsmooth)
    hsmooth.apply_le_add_inner_add_div_norm_sq hτ hς hxBar
/-- Existence and uniqueness of the maximizer of `acfgmDualProxObj f τ xTilde xPrev ςTilde` on
`H` for convex `L`-smooth `f` (`0 < L`). -/
theorem existsUnique_isMaxOn_acfgmDualProxObj (hL : 0 < L) (hf : ConvexOn ℝ Set.univ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hτ : 0 ≤ τ) (hς : ςTilde = g xPrev) :
    ∃! ς : H, IsMaxOn (acfgmDualProxObj f τ xTilde xPrev ςTilde) Set.univ ς :=
  ⟨g ((1 + τ)⁻¹ • (xTilde + τ • xPrev)),
    acfgm_dual_prox_isMaxOn (isSubgradOn_univ_of_hasLipschitzGrad hf hsmooth) hτ hς rfl,
    acfgm_dual_prox_unique hL hf hsmooth hτ hς rfl⟩
/-- Subdifferential-indexed form of the generalized dual Bregman prox-mapping maximizer theorem:
for convex `L`-smooth `f` (`0 < L`), `0 ≤ τ`, and any `xPrev ∈ ∂J_f(ςTilde)`, the unique global
maximizer of `acfgmDualProxObj f τ xTilde xPrev ςTilde` on `H` is
`g ((1 + τ)⁻¹ • (xTilde + τ • xPrev))`. -/
theorem existsUnique_isMaxOn_acfgmDualProxObj_of_mem_subdifferential (hL : 0 < L)
    (hf : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g) (hτ : 0 ≤ τ)
    (hxPrev : xPrev ∈ TauCeti.subdifferential (innerₗ H)
      (TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal))) ςTilde) :
    IsMaxOn (acfgmDualProxObj f τ xTilde xPrev ςTilde) Set.univ
        (g ((1 + τ)⁻¹ • (xTilde + τ • xPrev))) ∧
      ∀ ς : H, IsMaxOn (acfgmDualProxObj f τ xTilde xPrev ςTilde) Set.univ ς →
        ς = g ((1 + τ)⁻¹ • (xTilde + τ • xPrev)) := by
  have hς := (mem_subdifferential_fenchelConjugate_iff_eq_grad hf hsmooth xPrev ςTilde).mp hxPrev
  exact ⟨acfgm_dual_prox_isMaxOn (isSubgradOn_univ_of_hasLipschitzGrad hf hsmooth) hτ hς rfl,
    acfgm_dual_prox_unique hL hf hsmooth hτ hς rfl⟩
end DualProxMapping

/-! ### Primal-dual AC-FGM trajectory predicate and exact equivalence -/

section PrimalDualEquivalence
/-- Primal-dual trajectory predicate for AC-FGM: starting from `z 0 ∈ X`, `y 0 = z 0`,
`x 0 = z 0`, and `ς 0 = g (x 0)`, for every `t ≥ 1` the primal iterate `z t ∈ X` minimizes the
composite Euclidean proximal subproblem driven by `ς (t - 1)`,
`y t = (1 - β t) • y (t - 1) + β t • z t`, `x t = (1 + τ t)⁻¹ • (z t + τ t • x (t - 1))`, and
the dual iterate `ς t` globally maximizes `acfgmDualProxObj f (τ t) (z t) (x (t - 1)) (ς (t - 1))`
on `H`. -/
def IsACFGMPrimalDualSeq (X : Set H) (f h : H → ℝ) (g : H → H) (β η τ : ℕ → ℝ)
    (x y z ς : ℕ → H) : Prop :=
  z 0 ∈ X ∧ y 0 = z 0 ∧ x 0 = z 0 ∧ ς 0 = g (x 0) ∧
    (∀ t, 1 ≤ t → z t ∈ X ∧ IsMinOn (acfgmProxObj h (ς (t - 1)) (η t) (y (t - 1))) X (z t)) ∧
    (∀ t, 1 ≤ t → y t = (1 - β t) • y (t - 1) + β t • z t) ∧
    (∀ t, 1 ≤ t → x t = (1 + τ t)⁻¹ • (z t + τ t • x (t - 1))) ∧
    (∀ t, 1 ≤ t → IsMaxOn (acfgmDualProxObj f (τ t) (z t) (x (t - 1)) (ς (t - 1))) Set.univ (ς t))
/-- Definitional unfolding of `IsACFGMPrimalDualSeq`. -/
theorem isACFGMPrimalDualSeq_def (X : Set H) (f h : H → ℝ) (g : H → H) (β η τ : ℕ → ℝ)
    (x y z ς : ℕ → H) :
    IsACFGMPrimalDualSeq X f h g β η τ x y z ς =
      (z 0 ∈ X ∧ y 0 = z 0 ∧ x 0 = z 0 ∧ ς 0 = g (x 0) ∧
        (∀ t, 1 ≤ t → z t ∈ X ∧
          IsMinOn (acfgmProxObj h (ς (t - 1)) (η t) (y (t - 1))) X (z t)) ∧
        (∀ t, 1 ≤ t → y t = (1 - β t) • y (t - 1) + β t • z t) ∧
        (∀ t, 1 ≤ t → x t = (1 + τ t)⁻¹ • (z t + τ t • x (t - 1))) ∧
        (∀ t, 1 ≤ t →
          IsMaxOn (acfgmDualProxObj f (τ t) (z t) (x (t - 1)) (ς (t - 1))) Set.univ (ς t))) := rfl

variable {X : Set H} {f h : H → ℝ} {g : H → H} {L : ℝ} {β η τ : ℕ → ℝ} {x y z ς : ℕ → H}

@[simp, grind =]
theorem isACFGMPrimalDualSeq_iff :
    IsACFGMPrimalDualSeq X f h g β η τ x y z ς ↔
      z 0 ∈ X ∧ y 0 = z 0 ∧ x 0 = z 0 ∧ ς 0 = g (x 0) ∧
        (∀ t, 1 ≤ t → z t ∈ X ∧
          IsMinOn (acfgmProxObj h (ς (t - 1)) (η t) (y (t - 1))) X (z t)) ∧
        (∀ t, 1 ≤ t → y t = (1 - β t) • y (t - 1) + β t • z t) ∧
        (∀ t, 1 ≤ t → x t = (1 + τ t)⁻¹ • (z t + τ t • x (t - 1))) ∧
        (∀ t, 1 ≤ t →
          IsMaxOn (acfgmDualProxObj f (τ t) (z t) (x (t - 1)) (ς (t - 1))) Set.univ (ς t)) :=
  Iff.rfl
/-- Initial feasibility `z 0 ∈ X` of a primal-dual AC-FGM trajectory. -/
theorem IsACFGMPrimalDualSeq.z_zero_mem
    (hpd : IsACFGMPrimalDualSeq X f h g β η τ x y z ς) : z 0 ∈ X := hpd.1
/-- Initial equality `y 0 = z 0` of a primal-dual AC-FGM trajectory. -/
theorem IsACFGMPrimalDualSeq.y_zero
    (hpd : IsACFGMPrimalDualSeq X f h g β η τ x y z ς) : y 0 = z 0 := hpd.2.1
/-- Initial equality `x 0 = z 0` of a primal-dual AC-FGM trajectory. -/
theorem IsACFGMPrimalDualSeq.x_zero
    (hpd : IsACFGMPrimalDualSeq X f h g β η τ x y z ς) : x 0 = z 0 := hpd.2.2.1
/-- Initial dual equality `ς 0 = g (x 0)` of a primal-dual AC-FGM trajectory. -/
theorem IsACFGMPrimalDualSeq.dual_zero
    (hpd : IsACFGMPrimalDualSeq X f h g β η τ x y z ς) : ς 0 = g (x 0) := hpd.2.2.2.1
/-- Primal feasibility `z t ∈ X` for `1 ≤ t`. -/
theorem IsACFGMPrimalDualSeq.z_mem
    (hpd : IsACFGMPrimalDualSeq X f h g β η τ x y z ς) {t : ℕ} (ht : 1 ≤ t) : z t ∈ X :=
  (hpd.2.2.2.2.1 t ht).1
/-- Primal proximal optimality of `z t` driven by `ς (t - 1)` for `1 ≤ t`. -/
theorem IsACFGMPrimalDualSeq.z_isMinOn
    (hpd : IsACFGMPrimalDualSeq X f h g β η τ x y z ς) {t : ℕ} (ht : 1 ≤ t) :
    IsMinOn (acfgmProxObj h (ς (t - 1)) (η t) (y (t - 1))) X (z t) := (hpd.2.2.2.2.1 t ht).2
/-- Prox-center recursion `y t = (1 - β t) • y (t - 1) + β t • z t` for `1 ≤ t`. -/
theorem IsACFGMPrimalDualSeq.y_step
    (hpd : IsACFGMPrimalDualSeq X f h g β η τ x y z ς) {t : ℕ} (ht : 1 ≤ t) :
    y t = (1 - β t) • y (t - 1) + β t • z t := hpd.2.2.2.2.2.1 t ht
/-- Output iterate recursion `x t = (1 + τ t)⁻¹ • (z t + τ t • x (t - 1))` for `1 ≤ t`. -/
theorem IsACFGMPrimalDualSeq.x_step
    (hpd : IsACFGMPrimalDualSeq X f h g β η τ x y z ς) {t : ℕ} (ht : 1 ≤ t) :
    x t = (1 + τ t)⁻¹ • (z t + τ t • x (t - 1)) := hpd.2.2.2.2.2.2.1 t ht
/-- Dual generalized Bregman prox-mapping optimality of `ς t` for `1 ≤ t`. -/
theorem IsACFGMPrimalDualSeq.dual_isMaxOn
    (hpd : IsACFGMPrimalDualSeq X f h g β η τ x y z ς) {t : ℕ} (ht : 1 ≤ t) :
    IsMaxOn (acfgmDualProxObj f (τ t) (z t) (x (t - 1)) (ς (t - 1))) Set.univ (ς t) :=
  hpd.2.2.2.2.2.2.2 t ht

/-- Forward primal-dual lift: every AC-FGM trajectory `(x, y, z)` lifts to a primal-dual
trajectory with dual iterates `ς t = g (x t)` whenever `f` admits the global subgradient oracle
`g` and `0 ≤ τ t` for all `t ≥ 1`. -/
theorem IsACFGMSeq.isACFGMPrimalDualSeq (hseq : IsACFGMSeq X h g β η τ x y z)
    (hg : IsSubgradOn f g Set.univ) (hτ : ∀ t, 1 ≤ t → 0 ≤ τ t) :
    IsACFGMPrimalDualSeq X f h g β η τ x y z (fun t ↦ g (x t)) :=
  isACFGMPrimalDualSeq_iff.mpr
    ⟨hseq.z_zero_mem, hseq.y_zero, hseq.x_zero, rfl,
      fun _ ht ↦ ⟨hseq.z_mem ht, hseq.z_isMinOn ht⟩, fun _ ht ↦ hseq.y_step ht,
      fun _ ht ↦ hseq.x_step ht,
      fun t ht ↦ acfgm_dual_prox_isMaxOn hg (hτ t ht) rfl (hseq.x_step ht)⟩
private lemma dual_eq_grad_and_isACFGMSeq_aux
    (hpd : IsACFGMPrimalDualSeq X f h g β η τ x y z ς) (hL : 0 < L)
    (hg : IsSubgradOn f g Set.univ)
    (hsmooth : ∀ u v : H, f v ≤ f u + ⟪g u, v - u⟫_ℝ + (L / 2) * ‖v - u‖ ^ 2)
    (hτ : ∀ t, 1 ≤ t → 0 ≤ τ t) :
    (∀ t, ς t = g (x t)) ∧ IsACFGMSeq X h g β η τ x y z := by
  have hς : ∀ t, ς t = g (x t) := fun t ↦ by
    induction t with
    | zero => exact hpd.dual_zero
    | succ k ih =>
      have hk : 1 ≤ k + 1 := Nat.succ_le_succ k.zero_le
      have hmax := hpd.dual_isMaxOn hk; have hx := hpd.x_step hk
      rw [Nat.add_sub_cancel] at hmax hx
      exact acfgm_dual_prox_unique_aux hL hg hsmooth (hτ (k + 1) hk) ih hx (ς (k + 1)) hmax
  refine ⟨hς, isACFGMSeq_iff.mpr ⟨hpd.z_zero_mem, hpd.y_zero, hpd.x_zero, fun t ht ↦
    ⟨hpd.z_mem ht, by simpa only [hς (t - 1)] using hpd.z_isMinOn ht⟩,
    fun _ ht ↦ hpd.y_step ht, fun _ ht ↦ hpd.x_step ht⟩⟩

/-- Backward primal-dual reduction: when `f` is convex on `H` and `L`-smooth (`0 < L`) and `0 ≤ τ t`
for all `t ≥ 1`, every primal-dual AC-FGM trajectory `(x, y, z, ς)` satisfies `ς t = g (x t)` for
all `t : ℕ` and its primal iterates `(x, y, z)` satisfy `IsACFGMSeq`. -/
theorem IsACFGMPrimalDualSeq.dual_eq_grad_and_isACFGMSeq
    (hpd : IsACFGMPrimalDualSeq X f h g β η τ x y z ς) (hL : 0 < L)
    (hf : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hτ : ∀ t, 1 ≤ t → 0 ≤ τ t) :
    (∀ t, ς t = g (x t)) ∧ IsACFGMSeq X h g β η τ x y z :=
  dual_eq_grad_and_isACFGMSeq_aux hpd hL (isSubgradOn_univ_of_hasLipschitzGrad hf hsmooth)
    hsmooth.apply_le_add_inner_add_div_norm_sq hτ
/-- Exact equivalence between primal AC-FGM trajectories (`IsACFGMSeq`) paired with `ς t = g (x t)`
and primal-dual AC-FGM trajectories (`IsACFGMPrimalDualSeq`), for convex `L`-smooth `f` (`0 < L`)
and nonnegative weights `τ t ≥ 0` (`t ≥ 1`). -/
theorem isACFGMSeq_iff_isACFGMPrimalDualSeq (hL : 0 < L) (hf : ConvexOn ℝ Set.univ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hτ : ∀ t, 1 ≤ t → 0 ≤ τ t) :
    (IsACFGMSeq X h g β η τ x y z ∧ ∀ t, ς t = g (x t)) ↔
      IsACFGMPrimalDualSeq X f h g β η τ x y z ς :=
  ⟨fun ⟨hseq, hς⟩ ↦ (funext hς : ς = fun t ↦ g (x t)) ▸
      hseq.isACFGMPrimalDualSeq (isSubgradOn_univ_of_hasLipschitzGrad hf hsmooth) hτ,
    fun hpd ↦ (hpd.dual_eq_grad_and_isACFGMSeq hL hf hsmooth hτ).symm⟩
/-- Existence-and-uniqueness formulation of the primal-dual equivalence: for convex `L`-smooth `f`
(`0 < L`) and `τ t ≥ 0` (`t ≥ 1`), `(x, y, z)` satisfies `IsACFGMSeq` if and only if there exists
a unique dual sequence `ς` such that `(x, y, z, ς)` satisfies `IsACFGMPrimalDualSeq`. -/
theorem isACFGMSeq_iff_existsUnique_isACFGMPrimalDualSeq (hL : 0 < L)
    (hf : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hτ : ∀ t, 1 ≤ t → 0 ≤ τ t) :
    IsACFGMSeq X h g β η τ x y z ↔
      ∃! ς : ℕ → H, IsACFGMPrimalDualSeq X f h g β η τ x y z ς :=
  ⟨fun hseq ↦ ⟨fun t ↦ g (x t),
      hseq.isACFGMPrimalDualSeq (isSubgradOn_univ_of_hasLipschitzGrad hf hsmooth) hτ,
      fun _ hpd ↦ funext (hpd.dual_eq_grad_and_isACFGMSeq hL hf hsmooth hτ).1⟩,
    fun ⟨_, hpd, _⟩ ↦ (hpd.dual_eq_grad_and_isACFGMSeq hL hf hsmooth hτ).2⟩
end PrimalDualEquivalence

end Papers.arxiv_2310_10082

end

end
