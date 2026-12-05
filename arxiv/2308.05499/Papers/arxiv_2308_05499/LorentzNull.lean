module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhittin Evren Aydin, Ayla Erdur Kara,
   "Singular Minimal Ruled Surfaces", arXiv:2308.05499 (v1), https://arxiv.org/abs/2308.05499.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_05499.LorentzSurfaces
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lorentzian Ruled Surfaces with Lightlike Director Derivative (Section 4b)

Formalization of Section 4b (null-director ruled surfaces) of Muhittin Evren Aydin and
Ayla Erdur Kara, *"Singular Minimal Ruled Surfaces"*, with standard Lean axioms
(see `LorentzNullTheorem.lean` for general non-unit-speed/non-affine `w'` and
`LorentzNullExamples.lean` for sharpness counterexamples at `α = 0` and `α = -1/4`):

- **Null-director affine line lemma**: `deriv_deriv_proportional_of_isLightlikeVec3`,
  `eq_affine_null_line_of_isLightlikeVec3`, `lorentzCross_affine_null_line`.
- **Null-director frame**: `nullDirectorQ`, `nullDirectorQ_def`, `nullDirectorQ_ne_zero`,
  `deriv_affine_null_eq_nullDirectorQ`, `deriv_deriv_gamma_null_frame`,
  `hasDerivAt_nullDirectorQ`.
- **Repaired Theorem (`lorentz_L2_nonexistence`)**: proves nonexistence of non-cylindrical
  $\alpha$-singular maximal spacelike ruled surfaces with affine lightlike $w'(s)$ for all
  $\alpha \neq 0$, repairing the factor-of-$2$ and sign errors in the source proof.

## Source correspondence

- `main.tex`, Section 4 (lines 365–436).

## Formalization Notes

- For $\alpha = 0$, `minimal_unitSpeed_bScroll_zero` (`LorentzNullExamples.lean`) exhibits a
  unit-speed non-cylindrical, non-planar minimal spacelike ruled surface with affine lightlike $w'$.
- In the proof of `\label{L-2}` (lines 425–435), the source writes
  $Q'\langle\gamma,\vec{v}\rangle_L + \alpha Q b = 0$, $Q' a + 2\alpha Q^2 b = 0$, and
  deduces $\langle\gamma,\vec{v}\rangle_L = a / Q$ instead of $a / (2Q)$ (with sign depending on
  $w \times_L w' = \sigma_0 w'$). Moreover, without assuming $w'' = 0$ (which cannot in general
  be maintained simultaneously with unit-speed parametrization of $\gamma$),
  `unitSpeed_bScroll_neg_quarter` (`LorentzNullExamples.lean`) gives a unit-speed non-cylindrical,
  non-planar $(-1/4)$-singular maximal surface (`SatisfiesLorentzAuxEqOn (-1) (-1/2)`).
-/

public section

open Function Matrix Set
open scoped ContDiff Matrix Topology

noncomputable section

namespace Papers.arxiv_2308_05499

local notation "𝕃³" => (Fin 3 → ℝ)

/-! ### 1. Null-Director Affine Line Lemma -/

section NullAffineLine

private lemma deriv_diff_of_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {I : Set ℝ} (hI : IsOpen I) (hf : ContDiffOn ℝ 2 f I) {s : ℝ} (hs : s ∈ I) :
    DifferentiableAt ℝ (deriv f) s :=
  ((hf.contDiffAt (hI.mem_nhds hs)).derivWithin (by norm_num)).differentiableAt one_ne_zero

private lemma isConst_of_deriv_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {I : Set ℝ} (hI : IsOpen I) (hIp : IsPreconnected I) (hf : DifferentiableOn ℝ f I)
    (hf' : ∀ s ∈ I, deriv f s = 0) {s₀ s : ℝ} (hs₀ : s₀ ∈ I) (hs : s ∈ I) : f s = f s₀ := by
  refine (isPreconnected_iff_ordConnected.mp hIp).convex.is_const_of_fderivWithin_eq_zero hf
    (fun x hx ↦ ?_) hs hs₀
  rw [fderivWithin_of_isOpen hI hx]
  exact ContinuousLinearMap.ext_ring (by rw [fderiv_eq_smul_deriv, one_smul, hf' x hx]; rfl)

private lemma lightlike_third_ne_zero {v : 𝕃³} (hv : IsLightlikeVec3 v) : v 2 ≠ 0 := by
  intro h0
  have hsq : v 0 ^ 2 + v 1 ^ 2 = 0 := by
    have := hv.1; rw [lorentzInner_apply, h0] at this; linarith
  have hv0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have hv1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  exact hv.2 (by ext i; fin_cases i <;> assumption)

private lemma lightlike_collinear {u v : 𝕃³} (hu : lorentzInner u u = 0)
    (hv : IsLightlikeVec3 v) (huv : lorentzInner u v = 0) : u = (u 2 / v 2) • v := by
  have hv2 := lightlike_third_ne_zero hv
  let z := u - (u 2 / v 2) • v
  have hz2 : z 2 = 0 := by simp [z, div_mul_cancel₀ _ hv2]
  have hzz : lorentzInner z z = 0 := by
    simp only [z, lorentzInner_sub_left, lorentzInner_sub_right, lorentzInner_smul_left,
      lorentzInner_smul_right, lorentzInner_comm v u, hu, huv, hv.1, mul_zero, sub_zero]
  have hz01 : z 0 ^ 2 + z 1 ^ 2 = 0 := by rw [lorentzInner_apply, hz2] at hzz; linarith
  have hz0 : z 0 = 0 := by nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
  have hz1 : z 1 = 0 := by nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
  exact sub_eq_zero.mp (by ext i; fin_cases i <;> assumption)

private lemma lorentzCross_eq_pm_of_unit_lightlike {w w' : 𝕃³} (hww : lorentzInner w w = 1)
    (hww' : lorentzInner w w' = 0) (hw' : IsLightlikeVec3 w') :
    ∃ σ : ℝ, σ ^ 2 = 1 ∧ lorentzCross w w' = σ • w' := by
  let u := lorentzCross w w'
  have huu : lorentzInner u u = 0 := by
    rw [lorentzInner_lorentzCross_self, hww, hw'.1, hww']; norm_num
  have hu_col := lightlike_collinear huu hw' (lorentzInner_lorentzCross_right w w')
  let σ := u 2 / w' 2
  have hwu : lorentzCross w u = w' := by
    rw [lorentzCross_lorentzCross_right, hww, hww', one_smul, zero_smul, sub_zero]
  refine ⟨σ, ?_, hu_col⟩
  by_contra hne
  have h1 : lorentzCross w u = σ • u := by
    conv_lhs => rhs; rw [hu_col]
    rw [lorentzCross_smul_right]
  rw [hwu, hu_col, smul_smul, ← sq] at h1
  have hzero : (σ ^ 2 - 1) • w' = 0 := by rw [sub_smul, one_smul, ← h1, sub_self]
  exact hw'.2 ((smul_eq_zero_iff_right (sub_ne_zero.mpr hne)).mp hzero)

private lemma deriv_lorentzInner_const {u : ℝ → 𝕃³} {I : Set ℝ} {c : ℝ} (hI : IsOpen I)
    (hu : DifferentiableOn ℝ u I) (hconst : ∀ s ∈ I, lorentzInner (u s) (u s) = c)
    {s : ℝ} (hs : s ∈ I) : lorentzInner (u s) (deriv u s) = 0 := by
  have h_ev : (fun t ↦ lorentzInner (u t) (u t)) =ᶠ[nhds s] fun _ ↦ c := by
    filter_upwards [hI.mem_nhds hs] with t ht using hconst t ht
  have hud := (hu.differentiableAt (hI.mem_nhds hs)).hasDerivAt
  have hd := (hasDerivAt_lorentzInner hud hud).deriv
  rw [h_ev.deriv_eq, deriv_const, lorentzInner_comm (deriv u s) (u s)] at hd
  linarith

/-- If $w : \mathbb{R} \to \mathbb{L}^3$ is $C^2$ on an open set $I$ with
$\langle w(s), w(s) \rangle_L = 1$ and $w'(s)$ lightlike, then $w''(s)$ is proportional to
$w'(s)$ at every $s \in I$. -/
theorem deriv_deriv_proportional_of_isLightlikeVec3 {w : ℝ → 𝕃³} {I : Set ℝ}
    (hI : IsOpen I) (hw : ContDiffOn ℝ 2 w I)
    (hw1 : ∀ s ∈ I, lorentzInner (w s) (w s) = 1)
    (hw' : ∀ s ∈ I, IsLightlikeVec3 (deriv w s)) {s : ℝ} (hs : s ∈ I) :
    ∃ c : ℝ, deriv (deriv w) s = c • deriv w s := by
  have hw_d : DifferentiableOn ℝ w I := hw.differentiableOn (by norm_num)
  have hdw_d : DifferentiableOn ℝ (deriv w) I :=
    fun t ht ↦ (deriv_diff_of_contDiff hI hw ht).differentiableWithinAt
  have h_ww' : ∀ t ∈ I, lorentzInner (w t) (deriv w t) = 0 :=
    fun t ht ↦ deriv_lorentzInner_const hI hw_d hw1 ht
  have h_ww'_ev : (fun t ↦ lorentzInner (w t) (deriv w t)) =ᶠ[nhds s] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hI.mem_nhds hs] with t ht using h_ww' t ht
  have h_ww'' : lorentzInner (w s) (deriv (deriv w) s) = 0 := by
    have hd := (hasDerivAt_lorentzInner (hw_d.differentiableAt (hI.mem_nhds hs)).hasDerivAt
      (deriv_diff_of_contDiff hI hw hs).hasDerivAt).deriv
    rw [h_ww'_ev.deriv_eq, deriv_const, (hw' s hs).1, zero_add] at hd
    exact hd.symm
  have h_w'w'' : lorentzInner (deriv w s) (deriv (deriv w) s) = 0 :=
    deriv_lorentzInner_const hI hdw_d (fun t ht ↦ (hw' t ht).1) hs
  obtain ⟨σ, hσ2, hcross⟩ := lorentzCross_eq_pm_of_unit_lightlike (hw1 s hs) (h_ww' s hs) (hw' s hs)
  have hw'2 := lightlike_third_ne_zero (hw' s hs)
  let c := deriv (deriv w) s 2 / deriv w s 2
  let z := deriv (deriv w) s - c • deriv w s
  have hz2 : z 2 = 0 := by simp [z, c, div_mul_cancel₀ _ hw'2]
  have hzw : lorentzInner z (w s) = 0 := by
    change lorentzInner (deriv (deriv w) s - c • deriv w s) (w s) = 0
    rw [lorentzInner_sub_left, lorentzInner_smul_left, lorentzInner_comm (deriv (deriv w) s),
      lorentzInner_comm (deriv w s), h_ww'', h_ww' s hs, mul_zero, sub_zero]
  have hzw' : lorentzInner z (deriv w s) = 0 := by
    change lorentzInner (deriv (deriv w) s - c • deriv w s) (deriv w s) = 0
    rw [lorentzInner_sub_left, lorentzInner_smul_left, lorentzInner_comm (deriv (deriv w) s),
      h_w'w'', (hw' s hs).1, mul_zero, sub_zero]
  have hdet_ne : w s 0 * deriv w s 1 - w s 1 * deriv w s 0 ≠ 0 := by
    have hc2 := congr_fun hcross 2
    rw [lorentzCross_apply_two, Pi.smul_apply, smul_eq_mul] at hc2
    intro h0; rw [h0, neg_zero] at hc2
    exact mul_ne_zero (fun hs0 ↦ by rw [hs0, zero_pow two_ne_zero] at hσ2; norm_num at hσ2)
      hw'2 hc2.symm
  have hlin0 : z 0 * w s 0 + z 1 * w s 1 = 0 := by
    rw [lorentzInner_apply, hz2, zero_mul, sub_zero] at hzw; exact hzw
  have hlin1 : z 0 * deriv w s 0 + z 1 * deriv w s 1 = 0 := by
    rw [lorentzInner_apply, hz2, zero_mul, sub_zero] at hzw'; exact hzw'
  have hz0 : z 0 = 0 := by
    have h : (w s 0 * deriv w s 1 - w s 1 * deriv w s 0) * z 0 =
        deriv w s 1 * (z 0 * w s 0 + z 1 * w s 1) -
          w s 1 * (z 0 * deriv w s 0 + z 1 * deriv w s 1) := by ring
    rw [hlin0, hlin1, mul_zero, mul_zero, sub_zero] at h
    exact (mul_eq_zero.mp h).resolve_left hdet_ne
  have hz1 : z 1 = 0 := by
    have h : (w s 0 * deriv w s 1 - w s 1 * deriv w s 0) * z 1 =
        w s 0 * (z 0 * deriv w s 0 + z 1 * deriv w s 1) -
          deriv w s 0 * (z 0 * w s 0 + z 1 * w s 1) := by ring
    rw [hlin0, hlin1, mul_zero, mul_zero, sub_zero] at h
    exact (mul_eq_zero.mp h).resolve_left hdet_ne
  exact ⟨c, sub_eq_zero.mp (by ext i; fin_cases i <;> assumption)⟩

/-- **Null-director affine line lemma** (`[Dillen1999ruled]`): if $w : \mathbb{R} \to \mathbb{L}^3$
is $C^2$ on an open preconnected interval $I$ with $\langle w(s), w(s) \rangle_L = 1$ and
$w'(s)$ lightlike, then $w(I)$ lies on an affine null line $\tau(s) a_0 + b_0$ with $a_0$
lightlike, $\langle a_0, b_0 \rangle_L = 0$, and $\langle b_0, b_0 \rangle_L = 1$. -/
theorem eq_affine_null_line_of_isLightlikeVec3 {w : ℝ → 𝕃³} {I : Set ℝ}
    (hI : IsOpen I) (hIp : IsPreconnected I) (hw : ContDiffOn ℝ 2 w I)
    (hw1 : ∀ s ∈ I, lorentzInner (w s) (w s) = 1)
    (hw' : ∀ s ∈ I, IsLightlikeVec3 (deriv w s)) {s₀ : ℝ} (hs₀ : s₀ ∈ I) :
    ∃ a₀ b₀ : 𝕃³, ∃ τ : ℝ → ℝ,
      IsLightlikeVec3 a₀ ∧ lorentzInner a₀ b₀ = 0 ∧ lorentzInner b₀ b₀ = 1 ∧
        ∀ s ∈ I, w s = τ s • a₀ + b₀ := by
  let u : ℝ → 𝕃³ := fun s ↦ (deriv w s 2)⁻¹ • deriv w s
  have hdw2_ne : ∀ s ∈ I, deriv w s 2 ≠ 0 := fun s hs ↦ lightlike_third_ne_zero (hw' s hs)
  have hu_diff : DifferentiableOn ℝ u I := fun s hs ↦ by
    have hdw_d := deriv_diff_of_contDiff hI hw hs
    exact (((differentiableAt_pi.mp hdw_d) 2).inv (hdw2_ne s hs)).smul hdw_d
      |>.differentiableWithinAt
  have hu_deriv : ∀ s ∈ I, deriv u s = 0 := fun s hs ↦ by
    have hdw_d := deriv_diff_of_contDiff hI hw hs
    obtain ⟨c, hc⟩ := deriv_deriv_proportional_of_isLightlikeVec3 hI hw hw1 hw' hs
    have hcomp_d : deriv (fun t ↦ deriv w t 2) s = c * deriv w s 2 := by
      have hhd : HasDerivAt (fun t ↦ deriv w t 2) (deriv (deriv w) s 2) s :=
        hasDerivAt_pi.mp hdw_d.hasDerivAt 2
      rw [hhd.deriv, hc, Pi.smul_apply, smul_eq_mul]
    have hd_inv : HasDerivAt (fun t ↦ (deriv w t 2)⁻¹)
        (-(c * deriv w s 2) / (deriv w s 2) ^ 2) s := by
      rw [← hcomp_d]
      exact ((differentiableAt_pi.mp hdw_d) 2).hasDerivAt.inv (hdw2_ne s hs)
    have hdu : HasDerivAt u _ s := hd_inv.smul hdw_d.hasDerivAt
    rw [hdu.deriv, hc]
    have hne := hdw2_ne s hs
    ext i; simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hne]; ring
  have hu_const : ∀ s ∈ I, u s = u s₀ :=
    fun s hs ↦ isConst_of_deriv_eq_zero hI hIp hu_diff hu_deriv hs₀ hs
  let a₀ := u s₀
  have ha₀ : IsLightlikeVec3 a₀ := by
    refine ⟨?_, fun h0 ↦ ?_⟩
    · simp only [a₀, u, lorentzInner_smul_left, lorentzInner_smul_right, (hw' s₀ hs₀).1, mul_zero]
    · have ha2 := congr_fun h0 2
      simp only [a₀, u, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        inv_mul_cancel₀ (hdw2_ne s₀ hs₀)] at ha2
      norm_num at ha2
  let b₀ := w s₀ - (w s₀ 2) • a₀
  let r : ℝ → 𝕃³ := fun s ↦ w s - (w s 2) • a₀
  have hr_diff : DifferentiableOn ℝ r I := fun s hs ↦ by
    have hw_dt := (hw.contDiffAt (hI.mem_nhds hs)).differentiableAt (by norm_num)
    exact (hw_dt.sub (((differentiableAt_pi.mp hw_dt) 2).smul_const a₀)).differentiableWithinAt
  have hr_deriv : ∀ s ∈ I, deriv r s = 0 := fun s hs ↦ by
    have hw_dt := (hw.contDiffAt (hI.mem_nhds hs)).differentiableAt (by norm_num)
    have hdr : HasDerivAt r (deriv w s - deriv w s 2 • a₀) s :=
      hw_dt.hasDerivAt.sub ((hasDerivAt_pi.mp hw_dt.hasDerivAt 2).smul_const a₀)
    rw [hdr.deriv]
    have hdw_eq : deriv w s = (deriv w s 2) • a₀ := by
      have h1 := congrArg (fun v : 𝕃³ ↦ (deriv w s 2) • v) (hu_const s hs)
      dsimp [u] at h1; rwa [smul_smul, mul_inv_cancel₀ (hdw2_ne s hs), one_smul] at h1
    rw [← hdw_eq, sub_self]
  have hr_const : ∀ s ∈ I, r s = b₀ :=
    fun s hs ↦ isConst_of_deriv_eq_zero hI hIp hr_diff hr_deriv hs₀ hs
  have hwa₀ : lorentzInner (w s₀) a₀ = 0 := by
    have hww'0 := deriv_lorentzInner_const hI (hw.differentiableOn (by norm_num)) hw1 hs₀
    simp only [a₀, u, lorentzInner_smul_right, hww'0, mul_zero]
  refine ⟨a₀, b₀, fun s ↦ w s 2, ha₀, ?_, ?_, fun s hs ↦ ?_⟩
  · simp only [b₀, lorentzInner_sub_right, lorentzInner_smul_right, lorentzInner_comm a₀ (w s₀),
      ha₀.1, hwa₀, mul_zero, sub_zero]
  · simp only [b₀, lorentzInner_sub_left, lorentzInner_sub_right, lorentzInner_smul_left,
      lorentzInner_smul_right, lorentzInner_comm a₀ (w s₀), hwa₀, ha₀.1, hw1 s₀ hs₀, mul_zero,
      sub_zero]
  · exact (eq_add_of_sub_eq (hr_const s hs)).trans (add_comm _ _)

/-- For an affine null line $w(s) = s \cdot a + b$ with $a$ lightlike, $\langle a, b \rangle_L = 0$,
and $\langle b, b \rangle_L = 1$, there exists $\sigma_0 \in \{1, -1\}$ such that
$w(s) \times_L w'(s) = -\sigma_0 w'(s)$ and $\langle w(s), w(s) \rangle_L = 1$ for all $s$. -/
theorem lorentzCross_affine_null_line {a b : 𝕃³} (ha : IsLightlikeVec3 a)
    (hab : lorentzInner a b = 0) (hbb : lorentzInner b b = 1) :
    ∃ σ₀ : ℝ, σ₀ ^ 2 = 1 ∧
      ∀ s : ℝ,
        lorentzInner (s • a + b) (s • a + b) = 1 ∧
          deriv (fun t : ℝ ↦ t • a + b) s = a ∧
          deriv (deriv (fun t : ℝ ↦ t • a + b)) s = 0 ∧
          lorentzCross (s • a + b) a = -(σ₀ • a) := by
  obtain ⟨σ, hσ2, hcross⟩ := lorentzCross_eq_pm_of_unit_lightlike hbb
    (by rw [lorentzInner_comm]; exact hab) ha
  have hd : ∀ t : ℝ, deriv (fun r : ℝ ↦ r • a + b) t = a := fun t ↦
    (((hasDerivAt_id' t).smul_const a).add_const b).congr_deriv (by simp) |>.deriv
  refine ⟨-σ, by rw [neg_sq]; exact hσ2, fun s ↦ ⟨?_, hd s, ?_, ?_⟩⟩
  · simp only [lorentzInner_add_left, lorentzInner_add_right, lorentzInner_smul_left,
      lorentzInner_smul_right, lorentzInner_comm b a, ha.1, hab, hbb, mul_zero, add_zero, zero_add]
  · have hfn : deriv (fun r : ℝ ↦ r • a + b) = fun _ ↦ a := funext hd
    rw [hfn, deriv_const]
  · rw [lorentzCross_add_left, lorentzCross_smul_left, lorentzCross_self, smul_zero, zero_add,
      hcross, neg_smul, neg_neg]

end NullAffineLine

/-! ### 2. Coordinate-Free Null-Director Frame -/

section NullDirectorFrame

/-- Coupling function $Q(s) = \langle \gamma'(s), w'(s) \rangle_L$ along a null-director
ruled surface. -/
@[expose] def nullDirectorQ (γ w : ℝ → 𝕃³) (s : ℝ) : ℝ :=
  lorentzInner (deriv γ s) (deriv w s)

theorem nullDirectorQ_def (γ w : ℝ → 𝕃³) (s : ℝ) :
    nullDirectorQ γ w s = lorentzInner (deriv γ s) (deriv w s) := rfl

private lemma expand_in_null_frame {e₁ e₂ v : 𝕃³}
    (he₁ : lorentzInner e₁ e₁ = 1) (he₂ : lorentzInner e₂ e₂ = 1)
    (he₁₂ : lorentzInner e₁ e₂ = 0) :
    v = lorentzInner e₁ v • e₁ + lorentzInner e₂ v • e₂ -
        det3 e₁ e₂ v • lorentzCross e₁ e₂ := by
  let e₃ := lorentzCross e₁ e₂
  let r := v - (lorentzInner e₁ v • e₁ + lorentzInner e₂ v • e₂ - det3 e₁ e₂ v • e₃)
  have he₁₃ : lorentzInner e₁ e₃ = 0 := by
    rw [lorentzInner_comm]; exact lorentzInner_lorentzCross_left e₁ e₂
  have he₂₃ : lorentzInner e₂ e₃ = 0 := by
    rw [lorentzInner_comm]; exact lorentzInner_lorentzCross_right e₁ e₂
  have he₃₃ : lorentzInner e₃ e₃ = -1 := by
    rw [lorentzInner_lorentzCross_self, he₁, he₂, he₁₂]; norm_num
  have hr₁ : lorentzInner e₁ r = 0 := by
    simp only [r, e₃, lorentzInner_sub_right, lorentzInner_add_right, lorentzInner_smul_right,
      he₁, he₁₂, he₁₃, mul_one, mul_zero, add_zero, sub_zero, sub_self]
  have hr₂ : lorentzInner e₂ r = 0 := by
    simp only [r, e₃, lorentzInner_sub_right, lorentzInner_add_right, lorentzInner_smul_right,
      lorentzInner_comm e₂ e₁, he₂, he₁₂, he₂₃, mul_one, mul_zero, zero_add, sub_zero, sub_self]
  have hr₃ : lorentzInner e₃ r = 0 := by
    simp only [r, e₃, lorentzInner_sub_right, lorentzInner_add_right, lorentzInner_smul_right,
      lorentzInner_comm e₃ e₁, lorentzInner_comm e₃ e₂, he₁₃, he₂₃, he₃₃,
      lorentzInner_lorentzCross_eq_det3, mul_zero, add_zero, mul_neg, mul_one,
      sub_neg_eq_add, sub_add_cancel_right]
    ring
  let J : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![e₁, e₂, e₃]
  let r' : 𝕃³ := ![r 0, r 1, -r 2]
  have hM : J *ᵥ r' = 0 := by
    ext i; fin_cases i <;> dsimp <;> simp only [J, r', Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    · have := hr₁; rw [lorentzInner_apply] at this; linarith
    · have := hr₂; rw [lorentzInner_apply] at this; linarith
    · have := hr₃; rw [lorentzInner_apply] at this; linarith
  have hdet_M : J.det ≠ 0 := by
    change det3 e₁ e₂ e₃ ≠ 0
    rw [← lorentzInner_lorentzCross_eq_det3, ← show e₃ = lorentzCross e₁ e₂ from rfl, he₃₃]
    norm_num
  have hr'0 : r' = 0 := by
    have hinv := congrArg (fun x ↦ J⁻¹ *ᵥ x) hM
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet_M),
      one_mulVec, Matrix.mulVec_zero] at hinv
  have hr0 : r = 0 := by
    ext i; fin_cases i <;> dsimp
    · simpa [r'] using congr_fun hr'0 0
    · simpa [r'] using congr_fun hr'0 1
    · have h2 := congr_fun hr'0 2; simp [r'] at h2; linarith
  exact sub_eq_zero.mp hr0

/-- Nonvanishing of $Q(s) = \langle \gamma'(s), w'(s) \rangle_L$ whenever
$\langle \gamma', \gamma' \rangle_L = 1$, $\langle \gamma', w \rangle_L = 0$,
$\langle w, w \rangle_L = 1$, and $w'(s)$ is lightlike. -/
theorem nullDirectorQ_ne_zero {γ w : ℝ → 𝕃³} {s : ℝ}
    (hγγ : lorentzInner (deriv γ s) (deriv γ s) = 1)
    (hγw : lorentzInner (deriv γ s) (w s) = 0)
    (hww : lorentzInner (w s) (w s) = 1)
    (hww' : lorentzInner (w s) (deriv w s) = 0)
    (hw' : IsLightlikeVec3 (deriv w s)) :
    nullDirectorQ γ w s ≠ 0 := by
  intro hQ0
  have hexp := expand_in_null_frame hγγ hww hγw (v := deriv w s)
  rw [show lorentzInner (deriv γ s) (deriv w s) = 0 from hQ0, hww', zero_smul, zero_smul,
    zero_add] at hexp
  have hsq : lorentzInner (deriv w s) (deriv w s) = -(det3 (deriv γ s) (w s) (deriv w s)) ^ 2 := by
    conv_lhs => rw [hexp]
    rw [zero_sub, lorentzInner_neg_left, lorentzInner_neg_right, neg_neg, lorentzInner_smul_left,
      lorentzInner_smul_right, lorentzInner_lorentzCross_self, hγγ, hww, hγw]
    ring
  rw [hw'.1] at hsq
  have hdet0 : det3 (deriv γ s) (w s) (deriv w s) = 0 := by nlinarith
  rw [hdet0, zero_smul, sub_zero] at hexp
  exact hw'.2 hexp

/-- Frame identity for $w'(s)$:
$w'(s) = Q(s) \cdot (\gamma'(s) + \sigma_0 (\gamma'(s) \times_L w(s)))$ when
$w(s) \times_L w'(s) = -\sigma_0 w'(s)$. -/
theorem deriv_affine_null_eq_nullDirectorQ {γ w : ℝ → 𝕃³} {s σ₀ : ℝ}
    (hγγ : lorentzInner (deriv γ s) (deriv γ s) = 1)
    (hγw : lorentzInner (deriv γ s) (w s) = 0)
    (hww : lorentzInner (w s) (w s) = 1)
    (hww' : lorentzInner (w s) (deriv w s) = 0)
    (hcross : lorentzCross (w s) (deriv w s) = -(σ₀ • deriv w s)) :
    deriv w s = nullDirectorQ γ w s • (deriv γ s + σ₀ • lorentzCross (deriv γ s) (w s)) := by
  have hexp := expand_in_null_frame hγγ hww hγw (v := deriv w s)
  have hdet : det3 (deriv γ s) (w s) (deriv w s) = -(σ₀ * nullDirectorQ γ w s) := by
    rw [det3_cyclic, ← lorentzInner_lorentzCross_eq_det3, hcross, lorentzInner_neg_left,
      lorentzInner_smul_left, lorentzInner_comm, nullDirectorQ_def]
  rw [hww', zero_smul, add_zero, hdet, neg_smul, sub_neg_eq_add] at hexp
  rw [smul_add, smul_smul, mul_comm (nullDirectorQ γ w s) σ₀]
  exact hexp

/-- Frame identity for $\gamma''(s)$:
$\gamma''(s) = -Q(s) w(s) - \det_3(\gamma'(s), w(s), \gamma''(s)) (\gamma'(s) \times_L w(s))$. -/
theorem deriv_deriv_gamma_null_frame {γ w : ℝ → 𝕃³} {I : Set ℝ}
    (hI : IsOpen I) (hγ : ContDiffOn ℝ 2 γ I) (hw : ContDiffOn ℝ 2 w I)
    (hγγ : ∀ s ∈ I, lorentzInner (deriv γ s) (deriv γ s) = 1)
    (hγw : ∀ s ∈ I, lorentzInner (deriv γ s) (w s) = 0)
    (hww : ∀ s ∈ I, lorentzInner (w s) (w s) = 1) {s : ℝ} (hs : s ∈ I) :
    deriv (deriv γ) s =
      -(nullDirectorQ γ w s • w s) -
        det3 (deriv γ s) (w s) (deriv (deriv γ) s) • lorentzCross (deriv γ s) (w s) := by
  have hdγ_d := deriv_diff_of_contDiff hI hγ hs
  have hw_d := (hw.contDiffAt (hI.mem_nhds hs)).differentiableAt (by norm_num)
  have hγ''γ' : lorentzInner (deriv γ s) (deriv (deriv γ) s) = 0 :=
    deriv_lorentzInner_const hI
      (fun t ht ↦ (deriv_diff_of_contDiff hI hγ ht).differentiableWithinAt) hγγ hs
  have hγ''w : lorentzInner (w s) (deriv (deriv γ) s) = -nullDirectorQ γ w s := by
    have hev : (fun t ↦ lorentzInner (deriv γ t) (w t)) =ᶠ[nhds s] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hI.mem_nhds hs] with t ht using hγw t ht
    have hd := (hasDerivAt_lorentzInner hdγ_d.hasDerivAt hw_d.hasDerivAt).deriv
    rw [hev.deriv_eq, deriv_const, lorentzInner_comm (deriv (deriv γ) s) (w s)] at hd
    rw [nullDirectorQ_def]; linarith
  have hexp := expand_in_null_frame (hγγ s hs) (hww s hs) (hγw s hs) (v := deriv (deriv γ) s)
  rwa [hγ''γ', zero_smul, zero_add, hγ''w, neg_smul] at hexp

/-- Derivative of $Q(s)$ when $w''(s) = 0$:
$Q'(s) = \sigma_0 Q(s) \det_3(\gamma'(s), w(s), \gamma''(s))$. -/
theorem hasDerivAt_nullDirectorQ {γ w : ℝ → 𝕃³} {I : Set ℝ} {σ₀ : ℝ}
    (hI : IsOpen I) (hγ : ContDiffOn ℝ 2 γ I) (hw : ContDiffOn ℝ 2 w I)
    (hγγ : ∀ s ∈ I, lorentzInner (deriv γ s) (deriv γ s) = 1)
    (hw'' : ∀ s ∈ I, deriv (deriv w) s = 0)
    (hQ_eq : ∀ s ∈ I, deriv w s =
      nullDirectorQ γ w s • (deriv γ s + σ₀ • lorentzCross (deriv γ s) (w s)))
    {s : ℝ} (hs : s ∈ I) :
    HasDerivAt (nullDirectorQ γ w)
      (σ₀ * nullDirectorQ γ w s * det3 (deriv γ s) (w s) (deriv (deriv γ) s)) s := by
  have hdγ_d := deriv_diff_of_contDiff hI hγ hs
  have hdw_d := deriv_diff_of_contDiff hI hw hs
  have hγ''γ' : lorentzInner (deriv (deriv γ) s) (deriv γ s) = 0 := by
    rw [lorentzInner_comm]
    exact deriv_lorentzInner_const hI
      (fun t ht ↦ (deriv_diff_of_contDiff hI hγ ht).differentiableWithinAt) hγγ hs
  have hd := hasDerivAt_lorentzInner hdγ_d.hasDerivAt hdw_d.hasDerivAt
  rw [hw'' s hs, lorentzInner_zero_right, add_zero] at hd
  refine hd.congr_deriv ?_
  rw [hQ_eq s hs, lorentzInner_smul_right, lorentzInner_add_right, lorentzInner_smul_right,
    hγ''γ', zero_add, lorentzInner_comm, lorentzInner_lorentzCross_eq_det3]
  ring

private lemma lorentzEFG_cross_null_frame {γ w : ℝ → 𝕃³} {s t σ₀ : ℝ}
    (hγ_d : DifferentiableAt ℝ γ s) (hw_d : DifferentiableAt ℝ w s)
    (hγγ : lorentzInner (deriv γ s) (deriv γ s) = 1)
    (hγw : lorentzInner (deriv γ s) (w s) = 0) (hww : lorentzInner (w s) (w s) = 1)
    (hww' : lorentzInner (w s) (deriv w s) = 0) (hσ₀ : σ₀ ^ 2 = 1)
    (hQ_eq : deriv w s =
      nullDirectorQ γ w s • (deriv γ s + σ₀ • lorentzCross (deriv γ s) (w s))) :
    let X := lorentzRuledSurface γ w
    lorentzE X ![s, t] = 1 + 2 * nullDirectorQ γ w s * t ∧
      lorentzF X ![s, t] = 0 ∧
      lorentzG X ![s, t] = 1 ∧
      lorentzNormalCross X ![s, t] =
        (1 + nullDirectorQ γ w s * t) • lorentzCross (deriv γ s) (w s) +
          (σ₀ * nullDirectorQ γ w s * t) • deriv γ s := by
  intro X
  have hp0 : PseudoEuclidean.coordPartial 0 X ![s, t] = deriv γ s + t • deriv w s := by
    simpa using coordPartial_lorentzRuledSurface (p := ![s, t]) hγ_d hw_d 0
  have hp1 : PseudoEuclidean.coordPartial 1 X ![s, t] = w s := by
    simpa using coordPartial_lorentzRuledSurface (p := ![s, t]) hγ_d hw_d 1
  have hw'_sq : lorentzInner (deriv w s) (deriv w s) = 0 := by
    rw [hQ_eq, lorentzInner_smul_left, lorentzInner_smul_right, lorentzInner_add_left,
      lorentzInner_add_right, lorentzInner_add_right, lorentzInner_smul_left,
      lorentzInner_smul_right, lorentzInner_smul_left, lorentzInner_smul_right,
      lorentzInner_comm (deriv γ s) (lorentzCross (deriv γ s) (w s)),
      lorentzInner_lorentzCross_left, lorentzInner_lorentzCross_self, hγγ, hww, hγw]
    linear_combination -(nullDirectorQ γ w s) ^ 2 * hσ₀
  have hcw : lorentzCross (lorentzCross (deriv γ s) (w s)) (w s) = deriv γ s := by
    rw [lorentzCross_lorentzCross_left, hww, hγw, one_smul, zero_smul, sub_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lorentzE_def, hp0, lorentzInner_add_left, lorentzInner_add_right, lorentzInner_add_right,
      lorentzInner_smul_left, lorentzInner_smul_right, lorentzInner_smul_left,
      lorentzInner_smul_right, lorentzInner_comm (deriv w s) (deriv γ s), hγγ, hw'_sq,
      ← nullDirectorQ_def]
    ring
  · rw [lorentzF_def, hp0, hp1, lorentzInner_add_left, lorentzInner_smul_left, hγw,
      lorentzInner_comm (deriv w s) (w s), hww', mul_zero, add_zero]
  · rw [lorentzG_def, hp1, hww]
  · rw [lorentzNormalCross_def, hp0, hp1, lorentzCross_add_left, lorentzCross_smul_left, hQ_eq,
      lorentzCross_smul_left, lorentzCross_add_left, lorentzCross_smul_left, hcw]
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma poly3_eq_zero {A₀ A₁ A₂ : ℝ} {J : Set ℝ}
    (hJ : ∃ t₁ t₂ t₃ : ℝ, t₁ ∈ J ∧ t₂ ∈ J ∧ t₃ ∈ J ∧ t₁ ≠ t₂ ∧ t₁ ≠ t₃ ∧ t₂ ≠ t₃)
    (hpoly : ∀ t ∈ J, A₀ + A₁ * t + A₂ * t ^ 2 = 0) : A₀ = 0 ∧ A₁ = 0 ∧ A₂ = 0 := by
  obtain ⟨t₁, t₂, t₃, ht₁, ht₂, ht₃, h12, h13, h23⟩ := hJ
  have p1 := hpoly t₁ ht₁; have p2 := hpoly t₂ ht₂; have p3 := hpoly t₃ ht₃
  have q12 : (t₁ - t₂) * (A₁ + A₂ * (t₁ + t₂)) = 0 := by linear_combination p1 - p2
  have q23 : (t₂ - t₃) * (A₁ + A₂ * (t₂ + t₃)) = 0 := by linear_combination p2 - p3
  have r12 : A₁ + A₂ * (t₁ + t₂) = 0 := (mul_eq_zero.mp q12).resolve_left (sub_ne_zero.mpr h12)
  have r23 : A₁ + A₂ * (t₂ + t₃) = 0 := (mul_eq_zero.mp q23).resolve_left (sub_ne_zero.mpr h23)
  have hdiff : (t₁ - t₃) * A₂ = 0 := by linear_combination r12 - r23
  have hA2 : A₂ = 0 := (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr h13)
  have hA1 : A₁ = 0 := by linear_combination r12 - (t₁ + t₂) * hA2
  have hA0 : A₀ = 0 := by linear_combination p1 - t₁ * hA1 - t₁ ^ 2 * hA2
  exact ⟨hA0, hA1, hA2⟩

end NullDirectorFrame

/-! ### 3. Repaired Theorem `\label{L-2}` (`lorentz_L2_nonexistence`) -/

section TheoremL2

/-- **Repaired Theorem `\label{L-2}` (nonexistence of non-cylindrical $\alpha$-singular maximal
ruled surfaces with lightlike $w'$)**: for every $\alpha \neq 0$, timelike
$\vec{v} \in \mathbb{L}^3$, $C^2$ unit-speed spacelike curve $\gamma : \mathbb{R} \to \mathbb{L}^3$
on a nonempty open preconnected interval $I$, affine null director $w(s) = s \cdot a + b$ with
$a$ lightlike, $\langle a, b \rangle_L = 0$, $\langle b, b \rangle_L = 1$,
$\langle \gamma'(s), w(s) \rangle_L = 0$, and any set $J \subseteq \mathbb{R}$ with at least three
distinct points, $X(s, t) = \gamma(s) + t w(s)$ cannot be an $\alpha$-singular maximal surface
on $I \times J$. -/
theorem lorentz_L2_nonexistence {α : ℝ} (hα : α ≠ 0) {v a b : 𝕃³} {γ : ℝ → 𝕃³} {I J : Set ℝ}
    (hv : IsTimelikeVec3 v) (hI : IsOpen I) (hIp : IsPreconnected I) (hIne : I.Nonempty)
    (hJ : ∃ t₁ t₂ t₃ : ℝ, t₁ ∈ J ∧ t₂ ∈ J ∧ t₃ ∈ J ∧ t₁ ≠ t₂ ∧ t₁ ≠ t₃ ∧ t₂ ≠ t₃)
    (hγ : ContDiffOn ℝ 2 γ I)
    (ha : IsLightlikeVec3 a) (hab : lorentzInner a b = 0) (hbb : lorentzInner b b = 1)
    (hγγ : ∀ s ∈ I, lorentzInner (deriv γ s) (deriv γ s) = 1)
    (hγw : ∀ s ∈ I, lorentzInner (deriv γ s) (s • a + b) = 0) :
    ¬ IsAlphaSingularMaximalOn α v (lorentzRuledSurface γ (fun s ↦ s • a + b))
        {p : Fin 2 → ℝ | p 0 ∈ I ∧ p 1 ∈ J} := by
  intro hmax
  let w : ℝ → 𝕃³ := fun s ↦ s • a + b
  let X := lorentzRuledSurface γ w
  have hw_cd : ContDiffOn ℝ 2 w I := fun _ _ ↦
    ((contDiffAt_id.smul contDiffAt_const).add contDiffAt_const).contDiffWithinAt
  obtain ⟨σ₀, hσ₀, hline⟩ := lorentzCross_affine_null_line ha hab hbb
  have hσ₀_ne : σ₀ ≠ 0 := fun h0 ↦ by rw [h0, zero_pow two_ne_zero] at hσ₀; norm_num at hσ₀
  have hww : ∀ s ∈ I, lorentzInner (w s) (w s) = 1 := fun s _ ↦ (hline s).1
  have hdw : ∀ s, deriv w s = a := fun s ↦ (hline s).2.1
  have hw'' : ∀ s ∈ I, deriv (deriv w) s = 0 := fun s _ ↦ (hline s).2.2.1
  have hww' : ∀ s ∈ I, lorentzInner (w s) (deriv w s) = 0 := fun s _ ↦ by
    rw [hdw s, lorentzInner_add_left, lorentzInner_smul_left, ha.1, lorentzInner_comm b a, hab,
      mul_zero, add_zero]
  have hQ_ne : ∀ s ∈ I, nullDirectorQ γ w s ≠ 0 := fun s hs ↦
    nullDirectorQ_ne_zero (hγγ s hs) (hγw s hs) (hww s hs) (hww' s hs) (by rw [hdw s]; exact ha)
  have hQ_eq : ∀ s ∈ I, deriv w s =
      nullDirectorQ γ w s • (deriv γ s + σ₀ • lorentzCross (deriv γ s) (w s)) := fun s hs ↦
    deriv_affine_null_eq_nullDirectorQ (hγγ s hs) (hγw s hs) (hww s hs) (hww' s hs)
      (by rw [hdw s]; exact (hline s).2.2.2)
  have haux := (isAlphaSingularMaximalOn_iff_satisfiesLorentzAuxEqOn α v X
    {p | p 0 ∈ I ∧ p 1 ∈ J}).mp hmax
  have hcoeffs : ∀ s ∈ I,
      let Q := nullDirectorQ γ w s
      let Q' := deriv (nullDirectorQ γ w) s
      (σ₀ * Q' / Q * lorentzInner (γ s) v + 2 * α * det3 (deriv γ s) (w s) v = 0) ∧
      (σ₀ * Q' / Q * lorentzInner (w s) v + σ₀ * Q' * lorentzInner (γ s) v +
        2 * α * Q * (3 * det3 (deriv γ s) (w s) v + σ₀ * lorentzInner (deriv γ s) v) = 0) ∧
      (σ₀ * Q' * lorentzInner (w s) v +
        4 * α * Q ^ 2 * (det3 (deriv γ s) (w s) v + σ₀ * lorentzInner (deriv γ s) v) = 0) := by
    intro s hs
    let Q := nullDirectorQ γ w s
    let Q' := deriv (nullDirectorQ γ w) s
    have hγ_cd := hγ.contDiffAt (hI.mem_nhds hs)
    have hw_cd_at := hw_cd.contDiffAt (hI.mem_nhds hs)
    have hγ_d := hγ_cd.differentiableAt (by norm_num)
    have hw_d := hw_cd_at.differentiableAt (by norm_num)
    have hQ0 := hQ_ne s hs
    have hQ'_eq : Q' = σ₀ * Q * det3 (deriv γ s) (w s) (deriv (deriv γ) s) :=
      (hasDerivAt_nullDirectorQ hI hγ hw_cd hγγ hw'' hQ_eq hs).deriv
    refine poly3_eq_zero hJ fun t ht ↦ ?_
    have hp : ![s, t] ∈ {p : Fin 2 → ℝ | p 0 ∈ I ∧ p 1 ∈ J} := ⟨hs, ht⟩
    have hXv0 : lorentzInner (X ![s, t]) v ≠ 0 := (haux.1 ![s, t] hp).2.ne'
    have heq := haux.2 ![s, t] hp
    obtain ⟨hE, hF, hG, hnc⟩ := lorentzEFG_cross_null_frame (t := t) hγ_d hw_d (hγγ s hs)
      (hγw s hs) (hww s hs) (hww' s hs) hσ₀ (hQ_eq s hs)
    have hdisc : lorentzMetricDisc X ![s, t] = 1 + 2 * Q * t := by
      rw [lorentzMetricDisc_def, hE, hF, hG]; ring
    have hs11 : PseudoEuclidean.secondPartial 1 1 X ![s, t] = 0 :=
      secondPartial_lorentzRuledSurface (p := ![s, t]) hγ_cd hw_cd_at 1 1
    have hs00 : PseudoEuclidean.secondPartial 0 0 X ![s, t] = deriv (deriv γ) s := by
      simpa [hw'' s hs] using secondPartial_lorentzRuledSurface (p := ![s, t]) hγ_cd hw_cd_at 0 0
    have hdet00 : Q * det3 (PseudoEuclidean.coordPartial 0 X ![s, t])
          (PseudoEuclidean.coordPartial 1 X ![s, t]) (PseudoEuclidean.secondPartial 0 0 X ![s, t]) =
        σ₀ * Q' * (1 + Q * t) := by
      rw [← lorentzInner_lorentzCross_eq_det3]
      change Q * lorentzInner (lorentzNormalCross X ![s, t])
          (PseudoEuclidean.secondPartial 0 0 X ![s, t]) = _
      rw [hnc, hs00, deriv_deriv_gamma_null_frame hI hγ hw_cd hγγ hγw hww hs]
      have hcc : lorentzInner (lorentzCross (deriv γ s) (w s))
          (lorentzCross (deriv γ s) (w s)) = -1 := by
        rw [lorentzInner_lorentzCross_self, hγγ s hs, hww s hs, hγw s hs]; norm_num
      have hcw : lorentzInner (lorentzCross (deriv γ s) (w s)) (w s) = 0 :=
        lorentzInner_lorentzCross_right _ _
      have hγ'c : lorentzInner (deriv γ s) (lorentzCross (deriv γ s) (w s)) = 0 := by
        rw [lorentzInner_comm]; exact lorentzInner_lorentzCross_left _ _
      have hγw_s : lorentzInner (deriv γ s) (w s) = 0 := hγw s hs
      simp only [lorentzInner_add_left, lorentzInner_sub_right, lorentzInner_smul_left,
        lorentzInner_smul_right, lorentzInner_neg_right, hcw, hcc, hγ'c, hγw_s,
        mul_zero, mul_neg, mul_one]
      rw [hQ'_eq]
      have hsub : σ₀ ^ 2 * det3 (deriv γ s) (w s) (deriv (deriv γ) s) * Q * (1 + Q * t) =
          det3 (deriv γ s) (w s) (deriv (deriv γ) s) * Q * (1 + Q * t) := by
        rw [hσ₀, one_mul]
      linarith
    have hdetv : det3 (PseudoEuclidean.coordPartial 0 X ![s, t])
          (PseudoEuclidean.coordPartial 1 X ![s, t]) v =
        (1 + Q * t) * det3 (deriv γ s) (w s) v + σ₀ * Q * t * lorentzInner (deriv γ s) v := by
      rw [← lorentzInner_lorentzCross_eq_det3]
      change lorentzInner (lorentzNormalCross X ![s, t]) v = _
      rw [hnc, lorentzInner_add_left, lorentzInner_smul_left, lorentzInner_smul_left,
        lorentzInner_lorentzCross_eq_det3]
    have hXv : lorentzInner (X ![s, t]) v = lorentzInner (γ s) v + t * lorentzInner (w s) v := by
      simp only [X, lorentzRuledSurface_apply, lorentzInner_add_left, lorentzInner_smul_left]
    rw [hG, hF, hE, hdisc, hs11, det3_zero_right] at heq
    simp only [mul_zero, zero_mul, sub_zero, add_zero, one_mul] at heq
    rw [hdetv] at heq
    have heq' := congrArg (fun z ↦ Q * lorentzInner (X ![s, t]) v * z) heq
    have hL : Q * lorentzInner (X ![s, t]) v *
        det3 (PseudoEuclidean.coordPartial 0 X ![s, t])
          (PseudoEuclidean.coordPartial 1 X ![s, t])
          (PseudoEuclidean.secondPartial 0 0 X ![s, t]) =
        (lorentzInner (γ s) v + t * lorentzInner (w s) v) * (σ₀ * Q' * (1 + Q * t)) := by
      calc Q * lorentzInner (X ![s, t]) v * _
        _ = lorentzInner (X ![s, t]) v * (Q * det3 _ _ _) := by ring
        _ = (lorentzInner (γ s) v + t * lorentzInner (w s) v) * (σ₀ * Q' * (1 + Q * t)) := by
          rw [hdet00, hXv]
    rw [hL] at heq'
    have hR : Q * lorentzInner (X ![s, t]) v * (-1 * (2 * α) *
          ((1 + 2 * Q * t) / lorentzInner (X ![s, t]) v) *
          ((1 + Q * t) * det3 (deriv γ s) (w s) v + σ₀ * Q * t * lorentzInner (deriv γ s) v)) =
        Q * (-1 * (2 * α) * (1 + 2 * Q * t) * ((1 + Q * t) * det3 (deriv γ s) (w s) v +
          σ₀ * Q * t * lorentzInner (deriv γ s) v)) := by
      field_simp [hXv0]
    rw [hR] at heq'
    have hpoly_eq : (σ₀ * Q' / Q * lorentzInner (γ s) v + 2 * α * det3 (deriv γ s) (w s) v) +
        (σ₀ * Q' / Q * lorentzInner (w s) v + σ₀ * Q' * lorentzInner (γ s) v +
          2 * α * Q * (3 * det3 (deriv γ s) (w s) v + σ₀ * lorentzInner (deriv γ s) v)) * t +
        (σ₀ * Q' * lorentzInner (w s) v +
          4 * α * Q ^ 2 * (det3 (deriv γ s) (w s) v + σ₀ * lorentzInner (deriv γ s) v)) *
          t ^ 2 =
        ((lorentzInner (γ s) v + t * lorentzInner (w s) v) * (σ₀ * Q' * (1 + Q * t)) -
          Q * (-1 * (2 * α) * (1 + 2 * Q * t) * ((1 + Q * t) * det3 (deriv γ s) (w s) v +
            σ₀ * Q * t * lorentzInner (deriv γ s) v))) / Q := by
      have hQ0' : Q ≠ 0 := hQ0
      field_simp [hQ0']; ring
    rw [hpoly_eq, heq', sub_self, zero_div]
  have hγ'v : ∀ s ∈ I, lorentzInner (deriv γ s) v = 0 := fun s hs ↦ by
    obtain ⟨hA0, hA1, hA2⟩ := hcoeffs s hs
    let Q := nullDirectorQ γ w s
    have hQ0 : Q ≠ 0 := hQ_ne s hs
    have helim : -(2 * α * σ₀ * Q ^ 2 * lorentzInner (deriv γ s) v) = 0 := by
      have hid : Q * (σ₀ * deriv (nullDirectorQ γ w) s / Q * lorentzInner (w s) v +
            σ₀ * deriv (nullDirectorQ γ w) s * lorentzInner (γ s) v +
            2 * α * Q * (3 * det3 (deriv γ s) (w s) v + σ₀ * lorentzInner (deriv γ s) v)) -
          Q ^ 2 * (σ₀ * deriv (nullDirectorQ γ w) s / Q * lorentzInner (γ s) v +
            2 * α * det3 (deriv γ s) (w s) v) -
          (σ₀ * deriv (nullDirectorQ γ w) s * lorentzInner (w s) v +
            4 * α * Q ^ 2 * (det3 (deriv γ s) (w s) v + σ₀ * lorentzInner (deriv γ s) v)) =
          -(2 * α * σ₀ * Q ^ 2 * lorentzInner (deriv γ s) v) := by
        field_simp [hQ0]; ring
      rw [hA1, hA0, hA2] at hid
      linarith
    exact (mul_eq_zero.mp (neg_eq_zero.mp helim)).resolve_left
      (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hα) hσ₀_ne) (pow_ne_zero 2 hQ0))
  let a_v : ℝ → ℝ := fun s ↦ lorentzInner (w s) v
  let b_v : ℝ → ℝ := fun s ↦ det3 (deriv γ s) (w s) v
  let k_v : ℝ → ℝ := fun s ↦ lorentzInner (γ s) v
  let c₁ := lorentzInner a v
  have hc₁_ne : c₁ ≠ 0 := lorentzInner_ne_zero_of_isLightlike_of_isTimelike ha hv
  have ha_deriv : ∀ s ∈ I, HasDerivAt a_v c₁ s := fun s hs ↦ by
    have hw_dt := (hw_cd.contDiffAt (hI.mem_nhds hs)).differentiableAt (by norm_num)
    have hd := hasDerivAt_lorentzInner hw_dt.hasDerivAt (hasDerivAt_const s v)
    simpa [a_v, c₁, hdw s] using hd
  have hc₁_Q : ∀ s ∈ I, c₁ = σ₀ * nullDirectorQ γ w s * b_v s := fun s hs ↦ by
    have h1 : lorentzInner (deriv w s) v =
        nullDirectorQ γ w s * (lorentzInner (deriv γ s) v +
          σ₀ * lorentzInner (lorentzCross (deriv γ s) (w s)) v) := by
      rw [hQ_eq s hs, lorentzInner_smul_left, lorentzInner_add_left, lorentzInner_smul_left]
    rw [hdw s, hγ'v s hs, zero_add, lorentzInner_lorentzCross_eq_det3] at h1
    change c₁ = σ₀ * nullDirectorQ γ w s * b_v s; linarith
  have hb_v_ne : ∀ s ∈ I, b_v s ≠ 0 := fun s hs hb0 ↦ by
    have h1 := hc₁_Q s hs; rw [hb0, mul_zero] at h1; exact hc₁_ne h1
  have hab_sq : ∀ s ∈ I, a_v s ^ 2 - b_v s ^ 2 = lorentzInner v v := fun s hs ↦ by
    have hv_exp := expand_in_null_frame (hγγ s hs) (hww s hs) (hγw s hs) (v := v)
    rw [hγ'v s hs, zero_smul, zero_add] at hv_exp
    conv_rhs => rw [hv_exp]
    have h_wc : lorentzInner (w s) (lorentzCross (deriv γ s) (w s)) = 0 := by
      rw [lorentzInner_comm]; exact lorentzInner_lorentzCross_right _ _
    have h_cw : lorentzInner (lorentzCross (deriv γ s) (w s)) (w s) = 0 :=
      lorentzInner_lorentzCross_right _ _
    have h_cc : lorentzInner (lorentzCross (deriv γ s) (w s))
        (lorentzCross (deriv γ s) (w s)) = -1 := by
      rw [lorentzInner_lorentzCross_self, hγγ s hs, hww s hs, hγw s hs]; norm_num
    simp only [lorentzInner_sub_left, lorentzInner_sub_right, lorentzInner_smul_left,
      lorentzInner_smul_right, h_wc, h_cw, hww s hs, h_cc]
    change a_v s ^ 2 - b_v s ^ 2 = _; ring
  have hk_diff : DifferentiableOn ℝ k_v I := fun s hs ↦
    (hasDerivAt_lorentzInner ((hγ.contDiffAt (hI.mem_nhds hs)).differentiableAt
      (by norm_num)).hasDerivAt (hasDerivAt_const s v)).differentiableAt.differentiableWithinAt
  have hk_deriv : ∀ s ∈ I, deriv k_v s = 0 := fun s hs ↦ by
    have hd := hasDerivAt_lorentzInner ((hγ.contDiffAt (hI.mem_nhds hs)).differentiableAt
      (by norm_num)).hasDerivAt (hasDerivAt_const s v)
    rw [lorentzInner_zero_right, add_zero] at hd
    rw [hd.deriv, hγ'v s hs]
  obtain ⟨s₀, hs₀⟩ := hIne
  have hk_const : ∀ s ∈ I, k_v s = k_v s₀ :=
    fun s hs ↦ isConst_of_deriv_eq_zero hI hIp hk_diff hk_deriv hs₀ hs
  let d₀ := 2 * k_v s₀ * (σ₀ * c₁)
  have hab_prod : ∀ s ∈ I, a_v s * b_v s = d₀ := fun s hs ↦ by
    obtain ⟨hA0, _, hA2⟩ := hcoeffs s hs
    let Q := nullDirectorQ γ w s
    have hQ0 : Q ≠ 0 := hQ_ne s hs
    have hQ'ne : deriv (nullDirectorQ γ w) s ≠ 0 := fun hQ'0 ↦ by
      rw [hQ'0, mul_zero, zero_mul, zero_add, hγ'v s hs, mul_zero, add_zero] at hA2
      have h0 : 4 * α * Q ^ 2 * b_v s = 0 := hA2
      exact hb_v_ne s hs ((mul_eq_zero.mp h0).resolve_left
        (mul_ne_zero (mul_ne_zero (by norm_num) hα) (pow_ne_zero 2 hQ0)))
    have ha_eq : a_v s = 2 * Q * k_v s := by
      have hid : σ₀ * deriv (nullDirectorQ γ w) s * (a_v s - 2 * Q * k_v s) = 0 := by
        have hrel : σ₀ * deriv (nullDirectorQ γ w) s * (a_v s - 2 * Q * k_v s) =
            (σ₀ * deriv (nullDirectorQ γ w) s * a_v s + 4 * α * Q ^ 2 * b_v s) -
              2 * Q ^ 2 * (σ₀ * deriv (nullDirectorQ γ w) s / Q * k_v s + 2 * α * b_v s) := by
          field_simp [hQ0]; ring
        rw [hγ'v s hs, mul_zero, add_zero] at hA2
        change σ₀ * deriv (nullDirectorQ γ w) s * a_v s + 4 * α * Q ^ 2 * b_v s = 0 at hA2
        rw [hA2, show σ₀ * deriv (nullDirectorQ γ w) s / Q * k_v s + 2 * α * b_v s = 0 from hA0,
          mul_zero, sub_zero] at hrel
        exact hrel
      exact sub_eq_zero.mp ((mul_eq_zero.mp hid).resolve_left (mul_ne_zero hσ₀_ne hQ'ne))
    have hQb : Q * b_v s = σ₀ * c₁ := by
      have hsq' : σ₀ ^ 2 * (Q * b_v s) = Q * b_v s := by rw [hσ₀, one_mul]
      calc Q * b_v s = σ₀ * (σ₀ * Q * b_v s) := by linear_combination -hsq'
        _ = σ₀ * c₁ := by rw [← hc₁_Q s hs]
    calc a_v s * b_v s = 2 * k_v s * (Q * b_v s) := by rw [ha_eq]; ring
      _ = d₀ := by rw [hk_const s hs, hQb]
  have hpoly_a : ∀ s ∈ I, a_v s ^ 4 - lorentzInner v v * a_v s ^ 2 - d₀ ^ 2 = 0 := fun s hs ↦ by
    have h1 := congrArg (fun z ↦ a_v s ^ 2 * z) (hab_sq s hs)
    have h2 : a_v s ^ 2 * b_v s ^ 2 = d₀ ^ 2 := by rw [← mul_pow, hab_prod s hs]
    linear_combination h1 + h2
  have step_diff : ∀ (f df : ℝ → ℝ),
      (∀ s ∈ I, f s = 0) → (∀ s ∈ I, HasDerivAt f (c₁ * df s) s) →
      ∀ s ∈ I, df s = 0 := fun f df hf hdf s hs ↦ by
    have hev : f =ᶠ[nhds s] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hI.mem_nhds hs] with r hr using hf r hr
    have h0 : c₁ * df s = 0 := by rw [← (hdf s hs).deriv, hev.deriv_eq, deriv_const]
    exact (mul_eq_zero.mp h0).resolve_left hc₁_ne
  have hdiff1 : ∀ s ∈ I, 4 * a_v s ^ 3 - 2 * lorentzInner v v * a_v s = 0 :=
    step_diff _ _ hpoly_a fun s hs ↦ by
      have ha_s := ha_deriv s hs
      exact (((ha_s.pow 4).sub ((ha_s.pow 2).const_mul _)).sub_const _).congr_deriv
        (by push_cast; ring)
  have hdiff2 : ∀ s ∈ I, 12 * a_v s ^ 2 - 2 * lorentzInner v v = 0 :=
    step_diff _ _ hdiff1 fun s hs ↦ by
      have ha_s := ha_deriv s hs
      exact (((ha_s.pow 3).const_mul 4).sub (ha_s.const_mul _)).congr_deriv
        (by push_cast; ring)
  have hdiff3 : ∀ s ∈ I, 24 * a_v s = 0 :=
    step_diff _ _ hdiff2 fun s hs ↦ by
      have ha_s := ha_deriv s hs
      exact (((ha_s.pow 2).const_mul 12).sub_const _).congr_deriv (by push_cast; ring)
  have ha_ev : a_v =ᶠ[nhds s₀] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hI.mem_nhds hs₀] with r hr using by linarith [hdiff3 r hr]
  exact hc₁_ne (by rw [← (ha_deriv s₀ hs₀).deriv, ha_ev.deriv_eq, deriv_const])

end TheoremL2

end Papers.arxiv_2308_05499

end
