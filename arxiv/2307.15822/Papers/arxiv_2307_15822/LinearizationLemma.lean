module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doug Hardin, Nathaniel Tenpas, "Universally
   Optimal Periodic Configurations in the Plane", arXiv:2307.15822v4,
   https://arxiv.org/abs/2307.15822, DOI: https://doi.org/10.19086/da.144978. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_15822.A2Framework

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Order.Compact

/-!
# Linearization Lemma, 2D Hessian Test, and Grid-Partition Monotonicity

Formalizes the shared two-dimensional linearization and computer-assisted interval-partition
infrastructure from Section 4.1.2, Section 5.3, Appendix D.3, and Appendix D.5.3 of Hardin and
Tenpas, *Universally Optimal Periodic Configurations in the Plane* (`arXiv:2307.15822v4`), proved
under standard Lean axioms:

* Two-dimensional Hessian determinant `hessianDet`, absence of interior local minima under
  `hessianDet < 0` (`no_interior_localMin_of_hessianDet_neg`), and boundary attainment of minima on
  rectangles (`min_on_rect_attained_on_bdry`).
* Parameter-convexity criterion `nonneg_of_convexOn_Ici_hasDerivAt` (`\eqref{partialaCond}`) and
  Lemma `linearizationlemma` (`\label{linearizationlemma}`, both the full-boundary strict version
  and the partial-boundary `R'` version), together with compiling counterexamples documenting the
  printed typos in `\label{as3}` and `\label{as4}`.
* Universal negativity of `hessianDet` for `tildeFL a` minus any quadratic `c₀ + c₁ t₁ + c₂ t₂ +
  c₃ t₂²` with `0 ≤ c₃` on `[-1, 1]²` (`hessianDet_tildeFL_sub_quad_neg`).
* Monotone grid-partition lemmas (`\eqref{linecheck}`) and Lemma `partialatechnical`.
-/

@[expose] public section

namespace Papers.arxiv_2307_15822

noncomputable section

/-! ### 1. Rectangles, Boundaries, and the 2D Hessian Determinant -/

/-- Closed coordinate rectangle `[c, c'] × [d', d]` in `ℝ × ℝ`. -/
def rectSet (c c' d' d : ℝ) : Set (ℝ × ℝ) := Set.Icc c c' ×ˢ Set.Icc d' d

theorem rectSet_def (c c' d' d : ℝ) :
    rectSet c c' d' d = Set.Icc c c' ×ˢ Set.Icc d' d := rfl

@[simp] theorem mem_rectSet_iff {c c' d' d : ℝ} {p : ℝ × ℝ} :
    p ∈ rectSet c c' d' d ↔ p.1 ∈ Set.Icc c c' ∧ p.2 ∈ Set.Icc d' d := Iff.rfl

/-- Topological boundary of `[c, c'] × [d', d]` (union of the four edges). -/
def rectBdry (c c' d' d : ℝ) : Set (ℝ × ℝ) :=
  {p ∈ rectSet c c' d' d | p.1 = c ∨ p.1 = c' ∨ p.2 = d' ∨ p.2 = d}

theorem rectBdry_def (c c' d' d : ℝ) :
    rectBdry c c' d' d =
      {p ∈ rectSet c c' d' d | p.1 = c ∨ p.1 = c' ∨ p.2 = d' ∨ p.2 = d} := rfl

@[simp] theorem mem_rectBdry_iff {c c' d' d : ℝ} {p : ℝ × ℝ} :
    p ∈ rectBdry c c' d' d ↔
      p ∈ rectSet c c' d' d ∧ (p.1 = c ∨ p.1 = c' ∨ p.2 = d' ∨ p.2 = d) := Iff.rfl

theorem rectBdry_subset_rectSet (c c' d' d : ℝ) :
    rectBdry c c' d' d ⊆ rectSet c c' d' d := fun _ hp ↦ hp.1

theorem mem_rectBdry_or_mem_Ioo_prod {c c' d' d : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ rectSet c c' d' d) :
    p ∈ rectBdry c c' d' d ∨ p ∈ Set.Ioo c c' ×ˢ Set.Ioo d' d := by
  rcases eq_or_lt_of_le hp.1.1 with h1 | h1
  · exact Or.inl ⟨hp, Or.inl h1.symm⟩
  rcases eq_or_lt_of_le hp.1.2 with h2 | h2
  · exact Or.inl ⟨hp, Or.inr (Or.inl h2)⟩
  rcases eq_or_lt_of_le hp.2.1 with h3 | h3
  · exact Or.inl ⟨hp, Or.inr (Or.inr (Or.inl h3.symm))⟩
  rcases eq_or_lt_of_le hp.2.2 with h4 | h4
  · exact Or.inl ⟨hp, Or.inr (Or.inr (Or.inr h4))⟩
  exact Or.inr ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩

/-- Two-dimensional Hessian determinant `(∂²₁ h)(∂²₂ h) - (∂₂ ∂₁ h)²` at `p ∈ ℝ × ℝ`. -/
def hessianDet (h : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  iteratedDeriv 2 (fun s₁ ↦ h (s₁, p.2)) p.1 *
    iteratedDeriv 2 (fun s₂ ↦ h (p.1, s₂)) p.2 -
    (deriv (fun s₂ ↦ deriv (fun s₁ ↦ h (s₁, s₂)) p.1) p.2) ^ 2

theorem hessianDet_def (h : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    hessianDet h p =
      iteratedDeriv 2 (fun s₁ ↦ h (s₁, p.2)) p.1 *
        iteratedDeriv 2 (fun s₂ ↦ h (p.1, s₂)) p.2 -
        (deriv (fun s₂ ↦ deriv (fun s₁ ↦ h (s₁, s₂)) p.1) p.2) ^ 2 := rfl

private lemma deriv_fst_eq_fderiv {g : ℝ × ℝ → ℝ} (hg : Differentiable ℝ g) (p : ℝ × ℝ) :
    deriv (fun s₁ ↦ g (s₁, p.2)) p.1 = fderiv ℝ g p (1, 0) := by
  have hd : HasDerivAt (fun s₁ : ℝ ↦ (s₁, p.2)) (1, 0) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  exact ((hg p).hasFDerivAt.comp_hasDerivAt p.1 hd).deriv

private lemma deriv_snd_eq_fderiv {g : ℝ × ℝ → ℝ} (hg : Differentiable ℝ g) (p : ℝ × ℝ) :
    deriv (fun s₂ ↦ g (p.1, s₂)) p.2 = fderiv ℝ g p (0, 1) := by
  have hd : HasDerivAt (fun s₂ : ℝ ↦ (p.1, s₂)) (0, 1) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  exact ((hg p).hasFDerivAt.comp_hasDerivAt p.2 hd).deriv

private lemma exists_second_deriv_taylor_step {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (a δ : ℝ) :
    ∃ ξ, |ξ - a| ≤ |δ| ∧
      f (a + δ) - f a - δ * deriv f a = (1 / 2 : ℝ) * δ ^ 2 * iteratedDeriv 2 f ξ := by
  rcases eq_or_ne δ 0 with rfl | hδ
  · exact ⟨a, by simp, by simp⟩
  have hdf : Differentiable ℝ f := hf.differentiable (by decide)
  have hddf : Differentiable ℝ (deriv f) := by
    have h1 : ContDiff ℝ 1 (fun x ↦ fderiv ℝ f x 1) :=
      (hf.fderiv_right (le_rfl : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const
    rw [show deriv f = fun x ↦ fderiv ℝ f x 1 from
      funext fun x ↦ ((hdf x).hasFDerivAt.hasDerivAt).deriv]
    exact h1.differentiable (by decide)
  let φ : ℝ → ℝ := fun t ↦ f t - f a - (t - a) * deriv f a
  let ψ : ℝ → ℝ := fun t ↦ (t - a) ^ 2
  have hφ_deriv : ∀ t, HasDerivAt φ (deriv f t - deriv f a) t := fun t ↦ by
    have h1 := ((hdf t).hasDerivAt.sub (hasDerivAt_const t (f a))).sub
      (((hasDerivAt_id t).sub (hasDerivAt_const t a)).mul_const (deriv f a))
    exact h1.congr_deriv (by ring)
  have hψ_deriv : ∀ t, HasDerivAt ψ (2 * (t - a)) t := fun t ↦ by
    have h1 := ((hasDerivAt_id t).sub (hasDerivAt_const t a)).pow 2
    exact h1.congr_deriv (by dsimp; ring)
  rcases lt_or_gt_of_ne hδ with hneg | hpos
  · have hab : a + δ < a := by linarith
    obtain ⟨c, hc, hcmv⟩ := exists_ratio_hasDerivAt_eq_ratio_slope ψ (fun t ↦ 2 * (t - a)) hab
      (fun t _ ↦ (hψ_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ hψ_deriv t)
      φ (fun t ↦ deriv f t - deriv f a)
      (fun t _ ↦ (hφ_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ hφ_deriv t)
    have hca : c < a := hc.2
    obtain ⟨ξ, hξ, hmvt⟩ := exists_hasDerivAt_eq_slope (deriv f) (deriv (deriv f)) hca
      (fun t _ ↦ (hddf t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hddf t).hasDerivAt)
    refine ⟨ξ, ?_, ?_⟩
    · rw [abs_of_neg hneg]; rw [abs_le]; constructor <;> linarith [hc.1, hc.2, hξ.1, hξ.2]
    · have hψ_ne : 2 * (c - a) ≠ 0 := by linarith
      have hc_ne : c - a ≠ 0 := by linarith
      have h1 : (φ a - φ (a + δ)) * (2 * (c - a)) =
          (deriv f c - deriv f a) * (ψ a - ψ (a + δ)) := by
        simpa [mul_comm] using hcmv
      have h2 : deriv f a - deriv f c = deriv (deriv f) ξ * (a - c) := by
        rw [hmvt, div_mul_cancel₀ _ (sub_ne_zero.mpr hca.ne')]
      have hit : iteratedDeriv 2 f ξ = deriv (deriv f) ξ := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
      dsimp only [φ, ψ] at h1
      rw [hit]
      have h3 : (-(f (a + δ) - f a - δ * deriv f a)) * (2 * (c - a)) =
          (-deriv (deriv f) ξ * (a - c)) * (-δ ^ 2) := by
        calc (-(f (a + δ) - f a - δ * deriv f a)) * (2 * (c - a))
            = (f a - f a - (a - a) * deriv f a -
                (f (a + δ) - f a - (a + δ - a) * deriv f a)) * (2 * (c - a)) := by ring
          _ = (deriv f c - deriv f a) * ((a - a) ^ 2 - (a + δ - a) ^ 2) := h1
          _ = (-(deriv f a - deriv f c)) * (-δ ^ 2) := by ring
          _ = (-deriv (deriv f) ξ * (a - c)) * (-δ ^ 2) := by rw [h2]; ring
      have h4 : (f (a + δ) - f a - δ * deriv f a - (1 / 2 : ℝ) * δ ^ 2 * deriv (deriv f) ξ) *
          (2 * (c - a)) = 0 := by linear_combination -h3
      exact sub_eq_zero.mp ((mul_eq_zero.mp h4).resolve_right hψ_ne)
  · have hab : a < a + δ := by linarith
    obtain ⟨c, hc, hcmv⟩ := exists_ratio_hasDerivAt_eq_ratio_slope ψ (fun t ↦ 2 * (t - a)) hab
      (fun t _ ↦ (hψ_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ hψ_deriv t)
      φ (fun t ↦ deriv f t - deriv f a)
      (fun t _ ↦ (hφ_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ hφ_deriv t)
    have hac : a < c := hc.1
    obtain ⟨ξ, hξ, hmvt⟩ := exists_hasDerivAt_eq_slope (deriv f) (deriv (deriv f)) hac
      (fun t _ ↦ (hddf t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hddf t).hasDerivAt)
    refine ⟨ξ, ?_, ?_⟩
    · rw [abs_of_pos hpos]; rw [abs_le]; constructor <;> linarith [hc.1, hc.2, hξ.1, hξ.2]
    · have hψ_ne : 2 * (c - a) ≠ 0 := by linarith
      have h1 : (φ (a + δ) - φ a) * (2 * (c - a)) =
          (deriv f c - deriv f a) * (ψ (a + δ) - ψ a) := by
        simpa [mul_comm] using hcmv
      have h2 : deriv f c - deriv f a = deriv (deriv f) ξ * (c - a) := by
        rw [hmvt, div_mul_cancel₀ _ (sub_ne_zero.mpr hac.ne')]
      have hit : iteratedDeriv 2 f ξ = deriv (deriv f) ξ := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
      dsimp only [φ, ψ] at h1
      rw [hit]
      have h3 : (f (a + δ) - f a - δ * deriv f a) * (2 * (c - a)) =
          (deriv (deriv f) ξ * (c - a)) * δ ^ 2 := by
        calc (f (a + δ) - f a - δ * deriv f a) * (2 * (c - a))
            = (f (a + δ) - f a - (a + δ - a) * deriv f a -
                (f a - f a - (a - a) * deriv f a)) * (2 * (c - a)) := by ring
          _ = (deriv f c - deriv f a) * ((a + δ - a) ^ 2 - (a - a) ^ 2) := h1
          _ = (deriv (deriv f) ξ * (c - a)) * δ ^ 2 := by rw [h2]; ring
      have h4 : (f (a + δ) - f a - δ * deriv f a - (1 / 2 : ℝ) * δ ^ 2 * deriv (deriv f) ξ) *
          (2 * (c - a)) = 0 := by linear_combination h3
      exact sub_eq_zero.mp ((mul_eq_zero.mp h4).resolve_right hψ_ne)

private lemma exists_first_deriv_mvt_step {g : ℝ → ℝ} (hg : Differentiable ℝ g) (b δ : ℝ) :
    ∃ η, |η - b| ≤ |δ| ∧ g (b + δ) - g b = δ * deriv g η := by
  rcases eq_or_ne δ 0 with rfl | hδ
  · exact ⟨b, by simp, by simp⟩
  rcases lt_or_gt_of_ne hδ with hneg | hpos
  · have hab : b + δ < b := by linarith
    obtain ⟨η, hη, hmvt⟩ := exists_hasDerivAt_eq_slope g (deriv g) hab
      (fun t _ ↦ (hg t).continuousAt.continuousWithinAt) (fun t _ ↦ (hg t).hasDerivAt)
    refine ⟨η, ?_, ?_⟩
    · rw [abs_of_neg hneg, abs_le]; constructor <;> linarith [hη.1, hη.2]
    · have h1 : g b - g (b + δ) = deriv g η * (-δ) := by
        have := hmvt; rw [show b - (b + δ) = -δ by ring] at this
        rw [this, div_mul_cancel₀ _ (by linarith)]
      linarith
  · have hab : b < b + δ := by linarith
    obtain ⟨η, hη, hmvt⟩ := exists_hasDerivAt_eq_slope g (deriv g) hab
      (fun t _ ↦ (hg t).continuousAt.continuousWithinAt) (fun t _ ↦ (hg t).hasDerivAt)
    refine ⟨η, ?_, ?_⟩
    · rw [abs_of_pos hpos, abs_le]; constructor <;> linarith [hη.1, hη.2]
    · have h1 : g (b + δ) - g b = deriv g η * δ := by
        have := hmvt; rw [show b + δ - b = δ by ring] at this
        rw [this, div_mul_cancel₀ _ hpos.ne']
      linarith

private lemma quadratic_form_det_nonneg {A B C : ℝ}
    (hquad : ∀ u v : ℝ, 0 ≤ (1 / 2 : ℝ) * u ^ 2 * A + u * v * C + (1 / 2 : ℝ) * v ^ 2 * B) :
    0 ≤ A * B - C ^ 2 := by
  have hA : 0 ≤ A := by have := hquad 1 0; linarith
  rcases eq_or_lt_of_le hA with hA0 | hA_pos
  · have hC0 : C = 0 := by
      by_contra hC_ne
      have := hquad (-B - 1) (2 * C)
      rw [← hA0] at this
      have hid : (1 / 2 : ℝ) * (-B - 1) ^ 2 * 0 + (-B - 1) * (2 * C) * C +
          (1 / 2 : ℝ) * (2 * C) ^ 2 * B = -2 * C ^ 2 := by ring
      rw [hid] at this
      linarith [sq_pos_of_ne_zero hC_ne]
    rw [← hA0, hC0]; norm_num
  · have h := hquad (-C) A
    have hid : (1 / 2 : ℝ) * (-C) ^ 2 * A + (-C) * A * C + (1 / 2 : ℝ) * A ^ 2 * B =
        (1 / 2 : ℝ) * A * (A * B - C ^ 2) := by ring
    rw [hid] at h
    nlinarith

/-- **Second-Derivative Necessary Condition for Local Minima in `ℝ²`**:
at any local minimum `p` of a `C²` function `h : ℝ × ℝ → ℝ`, `0 ≤ hessianDet h p`. -/
theorem hessianDet_nonneg_of_isLocalMin {h : ℝ × ℝ → ℝ} (hC2 : ContDiff ℝ 2 h) {p : ℝ × ℝ}
    (hmin : IsLocalMin h p) : 0 ≤ hessianDet h p := by
  have hdf : Differentiable ℝ h := hC2.differentiable (by decide)
  let g₁ : ℝ × ℝ → ℝ := fun q ↦ fderiv ℝ h q (1, 0)
  have hg₁_C1 : ContDiff ℝ 1 g₁ :=
    (hC2.fderiv_right (le_rfl : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const
  have hg₁_diff : Differentiable ℝ g₁ := hg₁_C1.differentiable (by decide)
  have hg₁_eq : ∀ q : ℝ × ℝ, deriv (fun s₁ ↦ h (s₁, q.2)) q.1 = g₁ q := deriv_fst_eq_fderiv hdf
  have h11_eq : ∀ q : ℝ × ℝ,
      iteratedDeriv 2 (fun s₁ ↦ h (s₁, q.2)) q.1 = fderiv ℝ g₁ q (1, 0) := fun q ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hfun : deriv (fun u ↦ h (u, q.2)) = fun s₁ ↦ g₁ (s₁, q.2) :=
      funext fun s₁ ↦ hg₁_eq (s₁, q.2)
    rw [hfun]
    exact deriv_fst_eq_fderiv hg₁_diff q
  have h12_eq : ∀ s₂ : ℝ,
      deriv (fun u₂ ↦ deriv (fun s₁ ↦ h (s₁, u₂)) p.1) s₂ = fderiv ℝ g₁ (p.1, s₂) (0, 1) :=
    fun s₂ ↦ by
      rw [show (fun u₂ ↦ deriv (fun s₁ ↦ h (s₁, u₂)) p.1) = fun u₂ ↦ g₁ (p.1, u₂) from
        funext fun u₂ ↦ hg₁_eq (p.1, u₂)]
      exact deriv_snd_eq_fderiv hg₁_diff (p.1, s₂)
  have hcont_11 : Continuous fun q : ℝ × ℝ ↦ iteratedDeriv 2 (fun s₁ ↦ h (s₁, q.2)) q.1 := by
    simp_rw [h11_eq]
    exact (hg₁_C1.continuous_fderiv (by decide)).clm_apply continuous_const
  have hcont_12 : Continuous fun s₂ : ℝ ↦
      deriv (fun u₂ ↦ deriv (fun s₁ ↦ h (s₁, u₂)) p.1) s₂ := by
    simp_rw [h12_eq]
    exact ((hg₁_C1.continuous_fderiv (by decide)).comp
      (continuous_const.prodMk continuous_id)).clm_apply continuous_const
  have hslice2_C2 : ContDiff ℝ 2 (fun s₂ ↦ h (p.1, s₂)) :=
    hC2.comp (contDiff_const.prodMk contDiff_id)
  have hcont_22 : Continuous (iteratedDeriv 2 (fun s₂ ↦ h (p.1, s₂))) := by
    let φ₂ : ℝ → ℝ := fun s₂ ↦ h (p.1, s₂)
    have hφ₂_diff : Differentiable ℝ φ₂ := hslice2_C2.differentiable (by decide)
    have hd_φ₂ : ContDiff ℝ 1 (deriv φ₂) := by
      rw [show deriv φ₂ = fun x ↦ fderiv ℝ φ₂ x 1 from
        funext fun x ↦ ((hφ₂_diff x).hasFDerivAt.hasDerivAt).deriv]
      exact (hslice2_C2.fderiv_right (le_rfl : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const
    have hdd_φ₂ : Differentiable ℝ (deriv φ₂) := hd_φ₂.differentiable (by decide)
    have h2_eq : iteratedDeriv 2 φ₂ = fun x ↦ fderiv ℝ (deriv φ₂) x 1 := by
      ext x; rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact ((hdd_φ₂ x).hasFDerivAt.hasDerivAt).deriv
    change Continuous (iteratedDeriv 2 φ₂)
    rw [h2_eq]
    exact (hd_φ₂.continuous_fderiv (by decide)).clm_apply continuous_const
  have hd1_zero : deriv (fun s₁ ↦ h (s₁, p.2)) p.1 = 0 := by
    have hloc : IsLocalMin (fun s₁ ↦ h (s₁, p.2)) p.1 :=
      hmin.comp_continuous (continuous_id.prodMk continuous_const).continuousAt
    exact hloc.deriv_eq_zero
  have hd2_zero : deriv (fun s₂ ↦ h (p.1, s₂)) p.2 = 0 := by
    have hloc : IsLocalMin (fun s₂ ↦ h (p.1, s₂)) p.2 :=
      hmin.comp_continuous (continuous_const.prodMk continuous_id).continuousAt
    exact hloc.deriv_eq_zero
  rw [hessianDet_def]
  refine quadratic_form_det_nonneg fun u v ↦ ?_
  by_contra hlt
  push Not at hlt
  set Q0 := (1 / 2 : ℝ) * u ^ 2 * iteratedDeriv 2 (fun s₁ ↦ h (s₁, p.2)) p.1 +
    u * v * deriv (fun s₂ ↦ deriv (fun s₁ ↦ h (s₁, s₂)) p.1) p.2 +
    (1 / 2 : ℝ) * v ^ 2 * iteratedDeriv 2 (fun s₂ ↦ h (p.1, s₂)) p.2
  obtain ⟨V, hV_pos, hV_min⟩ := Metric.eventually_nhds_iff.mp hmin
  set m := -Q0 / 3
  have hm_pos : 0 < m := by dsimp [m]; linarith
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp (hcont_11.continuousAt (x := p))
    (m / (u ^ 2 + 1)) (by positivity)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp (hcont_12.continuousAt (x := p.2))
    (m / (|u * v| + 1)) (by positivity)
  obtain ⟨δ₃, hδ₃_pos, hδ₃⟩ := Metric.continuousAt_iff.mp (hcont_22.continuousAt (x := p.2))
    (m / (v ^ 2 + 1)) (by positivity)
  obtain ⟨ε, hε_pos, hεV, hε1, hε2, hε3⟩ :
      ∃ ε > 0, ε * (|u| + |v| + 1) < V ∧ ε * (|u| + |v| + 1) < δ₁ ∧
        ε * (|u| + |v| + 1) < δ₂ ∧ ε * (|u| + |v| + 1) < δ₃ := by
    let R := |u| + |v| + 1
    have hR_pos : 0 < R := by positivity
    let ε₀ := min (min (V / (2 * R)) (δ₁ / (2 * R))) (min (δ₂ / (2 * R)) (δ₃ / (2 * R)))
    have hbd : ∀ B > 0, ε₀ ≤ B / (2 * R) → ε₀ * R < B := fun B hB hle ↦ by
      have hm := mul_le_mul_of_nonneg_right hle hR_pos.le
      rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hR_pos.ne'] at hm
      linarith
    exact ⟨ε₀, by positivity,
      hbd V hV_pos (le_trans (min_le_left _ _) (min_le_left _ _)),
      hbd δ₁ hδ₁_pos (le_trans (min_le_left _ _) (min_le_right _ _)),
      hbd δ₂ hδ₂_pos (le_trans (min_le_right _ _) (min_le_left _ _)),
      hbd δ₃ hδ₃_pos (le_trans (min_le_right _ _) (min_le_right _ _))⟩
  have hu_le : ε * |u| ≤ ε * (|u| + |v| + 1) :=
    mul_le_mul_of_nonneg_left (by linarith [abs_nonneg v]) hε_pos.le
  have hv_le : ε * |v| ≤ ε * (|u| + |v| + 1) :=
    mul_le_mul_of_nonneg_left (by linarith [abs_nonneg u]) hε_pos.le
  have hslice1_C2 : ContDiff ℝ 2 (fun s₁ ↦ h (s₁, p.2 + ε * v)) :=
    hC2.comp (contDiff_id.prodMk contDiff_const)
  obtain ⟨ξ, hξ_bd, hstep1⟩ := exists_second_deriv_taylor_step hslice1_C2 p.1 (ε * u)
  have hg1_line_diff : Differentiable ℝ (fun s₂ ↦ deriv (fun s₁ ↦ h (s₁, s₂)) p.1) := by
    rw [show (fun s₂ ↦ deriv (fun s₁ ↦ h (s₁, s₂)) p.1) = fun s₂ ↦ g₁ (p.1, s₂) from
      funext fun s₂ ↦ hg₁_eq (p.1, s₂)]
    exact hg₁_diff.comp (differentiable_const _ |>.prodMk differentiable_id)
  obtain ⟨η, hη_bd, hstep12⟩ := exists_first_deriv_mvt_step hg1_line_diff p.2 (ε * v)
  obtain ⟨ζ, hζ_bd, hstep2⟩ := exists_second_deriv_taylor_step hslice2_C2 p.2 (ε * v)
  rw [hd1_zero, sub_zero] at hstep12
  rw [hd2_zero, mul_zero, sub_zero] at hstep2
  have hdist_q : dist (p.1 + ε * u, p.2 + ε * v) p < V := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    simp only [add_sub_cancel_left, abs_mul, abs_of_pos hε_pos]
    exact max_lt (lt_of_le_of_lt hu_le hεV) (lt_of_le_of_lt hv_le hεV)
  have hge : 0 ≤ h (p.1 + ε * u, p.2 + ε * v) - h p := sub_nonneg.mpr (hV_min hdist_q)
  have hdecomp : h (p.1 + ε * u, p.2 + ε * v) - h p =
      ε ^ 2 * ((1 / 2 : ℝ) * u ^ 2 * iteratedDeriv 2 (fun s₁ ↦ h (s₁, p.2 + ε * v)) ξ +
        u * v * deriv (fun s₂ ↦ deriv (fun s₁ ↦ h (s₁, s₂)) p.1) η +
        (1 / 2 : ℝ) * v ^ 2 * iteratedDeriv 2 (fun s₂ ↦ h (p.1, s₂)) ζ) := by
    have hsum : h (p.1 + ε * u, p.2 + ε * v) - h p =
        (h (p.1 + ε * u, p.2 + ε * v) - h (p.1, p.2 + ε * v) -
          (ε * u) * deriv (fun s₁ ↦ h (s₁, p.2 + ε * v)) p.1) +
        (ε * u) * deriv (fun s₁ ↦ h (s₁, p.2 + ε * v)) p.1 +
        (h (p.1, p.2 + ε * v) - h (p.1, p.2)) := by ring
    rw [hsum, hstep1, hstep12, hstep2]; ring
  have hb1 : (1 / 2 : ℝ) * u ^ 2 * iteratedDeriv 2 (fun s₁ ↦ h (s₁, p.2 + ε * v)) ξ <
      (1 / 2 : ℝ) * u ^ 2 * iteratedDeriv 2 (fun s₁ ↦ h (s₁, p.2)) p.1 + m := by
    have hd_ξ : dist (ξ, p.2 + ε * v) p < δ₁ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, add_sub_cancel_left]
      rw [abs_mul, abs_of_pos hε_pos] at hξ_bd ⊢
      exact max_lt (lt_of_le_of_lt (hξ_bd.trans hu_le) hε1) (lt_of_le_of_lt hv_le hε1)
    have hc1 := Real.dist_eq _ _ ▸ hδ₁ hd_ξ
    have habs := (le_abs_self _).trans hc1.le
    have hmul := mul_le_mul_of_nonneg_left habs (show 0 ≤ (1 / 2 : ℝ) * u ^ 2 by positivity)
    have hlt_m : (1 / 2 : ℝ) * u ^ 2 * (m / (u ^ 2 + 1)) < m := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      have h1 : (1 / 2 : ℝ) * u ^ 2 < u ^ 2 + 1 := by linarith [sq_nonneg u]
      exact mul_lt_mul_of_pos_left h1 hm_pos |> lt_of_eq_of_lt (by ring)
    linarith
  have hb2 : u * v * deriv (fun s₂ ↦ deriv (fun s₁ ↦ h (s₁, s₂)) p.1) η <
      u * v * deriv (fun s₂ ↦ deriv (fun s₁ ↦ h (s₁, s₂)) p.1) p.2 + m := by
    have hd_η : dist η p.2 < δ₂ := by
      rw [Real.dist_eq]; rw [abs_mul, abs_of_pos hε_pos] at hη_bd
      exact lt_of_le_of_lt (hη_bd.trans hv_le) hε2
    have hc2 := Real.dist_eq _ _ ▸ hδ₂ hd_η
    set d_diff := deriv (fun s₂ ↦ deriv (fun s₁ ↦ h (s₁, s₂)) p.1) η -
      deriv (fun s₂ ↦ deriv (fun s₁ ↦ h (s₁, s₂)) p.1) p.2
    have hprod_le : u * v * d_diff ≤ |u * v| * |d_diff| := by
      rw [← abs_mul]; exact le_abs_self _
    have hmul := mul_le_mul_of_nonneg_left hc2.le (abs_nonneg (u * v))
    have hlt_m : |u * v| * (m / (|u * v| + 1)) < m := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      have h1 : |u * v| < |u * v| + 1 := by linarith
      exact mul_lt_mul_of_pos_left h1 hm_pos |> lt_of_eq_of_lt (by ring)
    have hexp : u * v * deriv (fun s₂ ↦ deriv (fun s₁ ↦ h (s₁, s₂)) p.1) η =
        u * v * deriv (fun s₂ ↦ deriv (fun s₁ ↦ h (s₁, s₂)) p.1) p.2 + u * v * d_diff := by
      dsimp [d_diff]; ring
    linarith
  have hb3 : (1 / 2 : ℝ) * v ^ 2 * iteratedDeriv 2 (fun s₂ ↦ h (p.1, s₂)) ζ <
      (1 / 2 : ℝ) * v ^ 2 * iteratedDeriv 2 (fun s₂ ↦ h (p.1, s₂)) p.2 + m := by
    have hd_ζ : dist ζ p.2 < δ₃ := by
      rw [Real.dist_eq]; rw [abs_mul, abs_of_pos hε_pos] at hζ_bd
      exact lt_of_le_of_lt (hζ_bd.trans hv_le) hε3
    have hc3 := Real.dist_eq _ _ ▸ hδ₃ hd_ζ
    have habs := (le_abs_self _).trans hc3.le
    have hmul := mul_le_mul_of_nonneg_left habs (show 0 ≤ (1 / 2 : ℝ) * v ^ 2 by positivity)
    have hlt_m : (1 / 2 : ℝ) * v ^ 2 * (m / (v ^ 2 + 1)) < m := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      have h1 : (1 / 2 : ℝ) * v ^ 2 < v ^ 2 + 1 := by linarith [sq_nonneg v]
      exact mul_lt_mul_of_pos_left h1 hm_pos |> lt_of_eq_of_lt (by ring)
    linarith
  have hsum_neg : (1 / 2 : ℝ) * u ^ 2 * iteratedDeriv 2 (fun s₁ ↦ h (s₁, p.2 + ε * v)) ξ +
      u * v * deriv (fun s₂ ↦ deriv (fun s₁ ↦ h (s₁, s₂)) p.1) η +
      (1 / 2 : ℝ) * v ^ 2 * iteratedDeriv 2 (fun s₂ ↦ h (p.1, s₂)) ζ < 0 := by
    have hQ : Q0 + 3 * m = 0 := by dsimp [m]; ring
    dsimp only [Q0] at hQ
    linarith
  have hneg_val : h (p.1 + ε * u, p.2 + ε * v) - h p < 0 := by
    rw [hdecomp]; exact mul_neg_of_pos_of_neg (sq_pos_of_pos hε_pos) hsum_neg
  linarith

/-- If `hessianDet h p < 0` for a `C²` function `h`, then `p` cannot be a local minimum of `h`. -/
theorem no_interior_localMin_of_hessianDet_neg {h : ℝ × ℝ → ℝ} (hC2 : ContDiff ℝ 2 h)
    {p : ℝ × ℝ} (hneg : hessianDet h p < 0) : ¬ IsLocalMin h p :=
  fun hmin ↦ (hessianDet_nonneg_of_isLocalMin hC2 hmin).not_gt hneg

/-- **Boundary Minimum Principle on Rectangles under `hessianDet < 0`**:
for any `C²` function `h` on `ℝ × ℝ` whose Hessian determinant is strictly negative on the open
interior `(c, c') × (d', d)`, the minimum of `h` on `[c, c'] × [d', d]` is attained on the
boundary `rectBdry c c' d' d`, and every interior point strictly exceeds that boundary minimum. -/
theorem min_on_rect_attained_on_bdry {c c' d' d : ℝ} (hc : c ≤ c') (hd : d' ≤ d)
    {h : ℝ × ℝ → ℝ} (hC2 : ContDiff ℝ 2 h)
    (hH : ∀ p ∈ Set.Ioo c c' ×ˢ Set.Ioo d' d, hessianDet h p < 0) :
    (∃ q ∈ rectBdry c c' d' d, ∀ p ∈ rectSet c c' d' d, h q ≤ h p) ∧
      ∀ p ∈ Set.Ioo c c' ×ˢ Set.Ioo d' d, ∃ q ∈ rectBdry c c' d' d, h q < h p := by
  have hne : (rectSet c c' d' d).Nonempty := ⟨(c, d'), ⟨le_rfl, hc⟩, ⟨le_rfl, hd⟩⟩
  have hcomp : IsCompact (rectSet c c' d' d) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨q, hq_mem, hq_min⟩ := hcomp.exists_isMinOn hne hC2.continuous.continuousOn
  have hq_bdry : q ∈ rectBdry c c' d' d := by
    rcases mem_rectBdry_or_mem_Ioo_prod hq_mem with hbd | hint
    · exact hbd
    · exfalso
      have hopen : IsOpen (Set.Ioo c c' ×ˢ Set.Ioo d' d) := isOpen_Ioo.prod isOpen_Ioo
      have hsub : Set.Ioo c c' ×ˢ Set.Ioo d' d ⊆ rectSet c c' d' d :=
        Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self
      have hloc : IsLocalMin h q := hq_min.isLocalMin (Filter.mem_of_superset
        (hopen.mem_nhds hint) hsub)
      exact no_interior_localMin_of_hessianDet_neg hC2 (hH q hint) hloc
  refine ⟨⟨q, hq_bdry, fun p hp ↦ hq_min hp⟩, fun p hp_int ↦ ⟨q, hq_bdry, ?_⟩⟩
  have hp_mem : p ∈ rectSet c c' d' d :=
    ⟨Set.Ioo_subset_Icc_self hp_int.1, Set.Ioo_subset_Icc_self hp_int.2⟩
  rcases lt_or_eq_of_le (hq_min hp_mem) with hlt | heq
  · exact hlt
  · exfalso
    have hp_min : IsMinOn h (rectSet c c' d' d) p := fun x hx ↦ heq ▸ hq_min hx
    have hopen : IsOpen (Set.Ioo c c' ×ˢ Set.Ioo d' d) := isOpen_Ioo.prod isOpen_Ioo
    have hsub : Set.Ioo c c' ×ˢ Set.Ioo d' d ⊆ rectSet c c' d' d :=
      Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self
    have hloc : IsLocalMin h p := hp_min.isLocalMin (Filter.mem_of_superset
      (hopen.mem_nhds hp_int) hsub)
    exact no_interior_localMin_of_hessianDet_neg hC2 (hH p hp_int) hloc

/-! ### 2. Parameter Convexity (`\eqref{partialaCond}`) and Lemma `linearizationlemma` -/

/-- **Convex Initial-Value / Derivative Criterion (`\eqref{partialaCond}`)**:
if `φ` is convex on `[a', ∞)` with `0 ≤ φ a'` and `HasDerivAt φ d₀ a'` for some `0 ≤ d₀`, then
`0 ≤ φ a` for all `a ≥ a'` (and `0 < φ a` for `a > a'` whenever `0 < φ a'` or `0 < d₀`). -/
theorem nonneg_of_convexOn_Ici_hasDerivAt {φ : ℝ → ℝ} {a' d₀ : ℝ}
    (hconv : ConvexOn ℝ (Set.Ici a') φ) (hderiv : HasDerivAt φ d₀ a')
    (h0 : 0 ≤ φ a') (hd₀ : 0 ≤ d₀) {a : ℝ} (ha : a' ≤ a) : 0 ≤ φ a := by
  rcases eq_or_lt_of_le ha with rfl | hlt
  · exact h0
  have hd_le : d₀ ≤ (φ a - φ a') / (a - a') := by
    by_contra hlt_slope
    push Not at hlt_slope
    set ε₀ := (d₀ - (φ a - φ a') / (a - a')) / 2
    have hε₀_pos : 0 < ε₀ := by dsimp [ε₀]; linarith
    have h1 := hasDerivAt_iff_tendsto_slope.mp hderiv
    have hmem : {s | dist (slope φ a' s) d₀ < ε₀} ∈ nhdsWithin a' {a'}ᶜ :=
      h1 (Metric.ball_mem_nhds d₀ hε₀_pos)
    rw [Metric.mem_nhdsWithin_iff] at hmem
    obtain ⟨δ, hδ_pos, hδ⟩ := hmem
    set t := min ((a + a') / 2) (a' + δ / 2)
    have ht_gt : a' < t := lt_min (by linarith) (by linarith)
    have ht_lt : t < a := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have ht_ball : t ∈ Metric.ball a' δ ∩ {a'}ᶜ := by
      refine ⟨?_, ht_gt.ne'⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht_gt)]
      linarith [min_le_right ((a + a') / 2) (a' + δ / 2)]
    have hdist : dist (slope φ a' t) d₀ < ε₀ := hδ ht_ball
    rw [Real.dist_eq, slope_def_field] at hdist
    have hsec := hconv.secant_mono (a := a') (x := t) (y := a)
      (le_rfl : a' ∈ Set.Ici a') ht_gt.le ha ht_gt.ne' hlt.ne' ht_lt.le
    have hlow := neg_lt_of_abs_lt hdist
    dsimp only [ε₀] at hlow
    linarith [hsec, hlow]
  have hsub : 0 ≤ φ a - φ a' := by
    have hm := mul_le_mul_of_nonneg_right (hd₀.trans hd_le) (sub_pos.mpr hlt).le
    rwa [zero_mul, div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'] at hm
  linarith

/-- Convexity of `a ↦ c * exp (r * a)` on `[a', ∞)` for any `0 ≤ c` and any `r : ℝ`. -/
theorem convexOn_Ici_const_mul_exp {c : ℝ} (hc : 0 ≤ c) (r a' : ℝ) :
    ConvexOn ℝ (Set.Ici a') (fun a : ℝ ↦ c * Real.exp (r * a)) := by
  have hd1 : ∀ a : ℝ, HasDerivAt (fun s ↦ c * Real.exp (r * s))
      (c * r * Real.exp (r * a)) a := fun a ↦ by
    have h := ((Real.hasDerivAt_exp (r * a)).comp a ((hasDerivAt_id a).const_mul r)).const_mul c
    exact h.congr_deriv (by ring)
  have hmono : Monotone fun a : ℝ ↦ c * r * Real.exp (r * a) := by
    intro x y hxy
    dsimp only
    rcases le_or_gt 0 r with hr | hr
    · have hexp : Real.exp (r * x) ≤ Real.exp (r * y) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxy hr)
      exact mul_le_mul_of_nonneg_left hexp (mul_nonneg hc hr)
    · have hexp : Real.exp (r * y) ≤ Real.exp (r * x) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hxy hr.le)
      exact mul_le_mul_of_nonpos_left hexp (mul_nonpos_of_nonneg_of_nonpos hc hr.le)
  exact MonotoneOn.convexOn_of_deriv (convex_Ici a')
    (fun x _ ↦ (hd1 x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hd1 x).differentiableAt.differentiableWithinAt)
    fun x _ y _ hxy ↦ by rw [(hd1 x).deriv, (hd1 y).deriv]; exact hmono hxy

/-- **Linearization Lemma with Partial Upper-Left Boundary `R'`**
(Lemma `\label{linearizationlemma}`, `main.tex` lines 1365–1386, with the exact Hessian target
`F a - g_cd a` in `\label{as3}` and parameter-convexity target `e^{a/m₁}(FT a - g_cd_star a)` in
`\label{as4}` matching lines 1339 and 1353–1358):
given `[c, c'] × [d', d]` with upper-left corner `(c, d)`, if
1. `g ≤ g_cd ≤ g_cd_star` on `R` with `g = g_cd ↔ p.1 = c ∨ p.2 = d`,
2. `FT ≤ F` on `R`,
3. `F a - g_cd a` is `C²` with `hessianDet < 0` on the interior `(c, c') × (d', d)`,
4. `a ↦ e^{a/m₁}(FT a p - g_cd_star a p)` is convex on `[a', ∞)` and satisfies
   `\eqref{partialaCond}` at `a = a'` for every `p ∈ rectBdry c c' d' d \ R'`, and
5. `R' ⊆ {p ∈ rectBdry c c' d' d | p.1 = c ∨ p.2 = d}` satisfies `g ≤ F` on `R'`,
then `g a p ≤ F a p` for all `a ≥ a'` and `p ∈ rectSet c c' d' d`, with equality possible only on
`{p ∈ rectBdry c c' d' d | p.1 = c ∨ p.2 = d}` (and only on `R'` whenever `FT a p < F a p` on
`rectBdry c c' d' d \ R'`). -/
theorem linearizationlemma {c c' d' d a' m₁ : ℝ} (hc : c ≤ c') (hd : d' ≤ d)
    {g g_cd g_cd_star FT F : ℝ → ℝ × ℝ → ℝ} {R' : Set (ℝ × ℝ)}
    (hR' : R' ⊆ {p ∈ rectBdry c c' d' d | p.1 = c ∨ p.2 = d})
    (has1 : ∀ a ≥ a', ∀ p ∈ rectSet c c' d' d,
      g a p ≤ g_cd a p ∧ g_cd a p ≤ g_cd_star a p ∧ (g a p = g_cd a p ↔ p.1 = c ∨ p.2 = d))
    (has2 : ∀ a ≥ a', ∀ p ∈ rectSet c c' d' d, FT a p ≤ F a p)
    (has3_C2 : ∀ a ≥ a', ContDiff ℝ 2 (fun p ↦ F a p - g_cd a p))
    (has3_H : ∀ a ≥ a', ∀ p ∈ Set.Ioo c c' ×ˢ Set.Ioo d' d,
      hessianDet (fun q ↦ F a q - g_cd a q) p < 0)
    (has4 : ∀ p ∈ rectBdry c c' d' d \ R',
      ConvexOn ℝ (Set.Ici a') (fun a ↦ Real.exp (a / m₁) * (FT a p - g_cd_star a p)) ∧
        0 ≤ FT a' p - g_cd_star a' p ∧
        ∃ d₀ ≥ 0, HasDerivAt (fun a ↦ Real.exp (a / m₁) * (FT a p - g_cd_star a p)) d₀ a')
    (hR'_le : ∀ a ≥ a', ∀ p ∈ R', g a p ≤ F a p) :
    (∀ a ≥ a', ∀ p ∈ rectSet c c' d' d, g a p ≤ F a p) ∧
      (∀ a ≥ a', ∀ p ∈ rectSet c c' d' d, g a p = F a p →
        p ∈ rectBdry c c' d' d ∧ (p.1 = c ∨ p.2 = d)) ∧
      (∀ a ≥ a', (∀ p ∈ rectBdry c c' d' d \ R', FT a p < F a p) →
        ∀ p ∈ rectSet c c' d' d, g a p = F a p → p ∈ R') := by
  have hbdry_nonneg : ∀ a ≥ a', ∀ p ∈ rectBdry c c' d' d, 0 ≤ F a p - g_cd a p := by
    intro a ha p hp
    by_cases hpR' : p ∈ R'
    · have h1 := hR' hpR'
      have heq : g a p = g_cd a p := (has1 a ha p hp.1).2.2.mpr h1.2
      linarith [hR'_le a ha p hpR']
    · obtain ⟨hconv, hval0, d₀, hd₀_nn, hder⟩ := has4 p ⟨hp, hpR'⟩
      have hexp_nn : 0 ≤ Real.exp (a / m₁) * (FT a p - g_cd_star a p) :=
        nonneg_of_convexOn_Ici_hasDerivAt hconv hder
          (mul_nonneg (Real.exp_pos _).le hval0) hd₀_nn ha
      have hFT_ge : g_cd_star a p ≤ FT a p := by
        have := nonneg_of_mul_nonneg_right hexp_nn (Real.exp_pos (a / m₁))
        linarith
      linarith [(has1 a ha p hp.1).2.1, has2 a ha p hp.1]
  have hrect_nonneg : ∀ a ≥ a', ∀ p ∈ rectSet c c' d' d, 0 ≤ F a p - g_cd a p := by
    intro a ha p hp
    obtain ⟨⟨q, hq_bdry, hq_min⟩, -⟩ :=
      min_on_rect_attained_on_bdry hc hd (has3_C2 a ha) (has3_H a ha)
    exact le_trans (hbdry_nonneg a ha q hq_bdry) (hq_min p hp)
  refine ⟨fun a ha p hp ↦ ?_, fun a ha p hp heq ↦ ?_, fun a ha hstrict p hp heq ↦ ?_⟩
  · linarith [(has1 a ha p hp).1, hrect_nonneg a ha p hp]
  · have h1 := (has1 a ha p hp).1
    have h2 := hrect_nonneg a ha p hp
    have heq_cd : g a p = g_cd a p := by linarith
    have hcd : p.1 = c ∨ p.2 = d := (has1 a ha p hp).2.2.mp heq_cd
    refine ⟨⟨hp, ?_⟩, hcd⟩
    rcases hcd with h1' | h2'
    · exact Or.inl h1'
    · exact Or.inr (Or.inr (Or.inr h2'))
  · have h1 := (has1 a ha p hp).1
    have h2 := hrect_nonneg a ha p hp
    have heq_cd : g a p = g_cd a p := by linarith
    have hcd : p.1 = c ∨ p.2 = d := (has1 a ha p hp).2.2.mp heq_cd
    have hp_bdry : p ∈ rectBdry c c' d' d := by
      refine ⟨hp, ?_⟩
      rcases hcd with h1' | h2'
      · exact Or.inl h1'
      · exact Or.inr (Or.inr (Or.inr h2'))
    by_contra hp_not_R'
    obtain ⟨hconv, hval0, d₀, hd₀_nn, hder⟩ := has4 p ⟨hp_bdry, hp_not_R'⟩
    have hexp_nn : 0 ≤ Real.exp (a / m₁) * (FT a p - g_cd_star a p) :=
      nonneg_of_convexOn_Ici_hasDerivAt hconv hder
        (mul_nonneg (Real.exp_pos _).le hval0) hd₀_nn ha
    have hFT_ge : g_cd_star a p ≤ FT a p := by
      have := nonneg_of_mul_nonneg_right hexp_nn (Real.exp_pos (a / m₁))
      linarith
    have hlt : FT a p < F a p := hstrict p ⟨hp_bdry, hp_not_R'⟩
    linarith [(has1 a ha p hp).2.1]

/-- **Full-Boundary Strict Linearization Lemma** (`R' = ∅` specialization of `linearizationlemma`):
if `\eqref{partialaCond}` holds on all of `rectBdry c c' d' d` and `FT a p < F a p` on
`{p ∈ rectBdry c c' d' d | p.1 = c ∨ p.2 = d}`, then `g a p < F a p` strictly on all of
`rectSet c c' d' d`. -/
theorem linearizationlemma_strict {c c' d' d a' m₁ : ℝ} (hc : c ≤ c') (hd : d' ≤ d)
    {g g_cd g_cd_star FT F : ℝ → ℝ × ℝ → ℝ}
    (has1 : ∀ a ≥ a', ∀ p ∈ rectSet c c' d' d,
      g a p ≤ g_cd a p ∧ g_cd a p ≤ g_cd_star a p ∧ (g a p = g_cd a p ↔ p.1 = c ∨ p.2 = d))
    (has2 : ∀ a ≥ a', ∀ p ∈ rectSet c c' d' d, FT a p ≤ F a p)
    (has2_strict : ∀ a ≥ a', ∀ p ∈ rectBdry c c' d' d, FT a p < F a p)
    (has3_C2 : ∀ a ≥ a', ContDiff ℝ 2 (fun p ↦ F a p - g_cd a p))
    (has3_H : ∀ a ≥ a', ∀ p ∈ Set.Ioo c c' ×ˢ Set.Ioo d' d,
      hessianDet (fun q ↦ F a q - g_cd a q) p < 0)
    (has4 : ∀ p ∈ rectBdry c c' d' d,
      ConvexOn ℝ (Set.Ici a') (fun a ↦ Real.exp (a / m₁) * (FT a p - g_cd_star a p)) ∧
        0 ≤ FT a' p - g_cd_star a' p ∧
        ∃ d₀ ≥ 0, HasDerivAt (fun a ↦ Real.exp (a / m₁) * (FT a p - g_cd_star a p)) d₀ a') :
    ∀ a ≥ a', ∀ p ∈ rectSet c c' d' d, g a p < F a p := by
  have hmain := linearizationlemma hc hd (R' := ∅) (Set.empty_subset _) has1 has2 has3_C2 has3_H
    (fun p hp ↦ has4 p hp.1) (fun _ _ _ hp ↦ hp.elim)
  intro a ha p hp
  exact lt_of_le_of_ne (hmain.1 a ha p hp) fun heq ↦
    hmain.2.2 a ha (fun q hq ↦ has2_strict a ha q hq.1) p hp heq

/-! ### 3. Errata Counterexamples for Printed Typos in Lemma `linearizationlemma` -/

/-- **Errata Counterexample to Printed Assumption `\label{as3}` (`main.tex` line 1371)**:
concrete `C^∞` functions on `R = [-1, 1]²` with `R' = {p ∈ ∂R | p.1 = -1 ∨ p.2 = 1}` satisfying
every hypothesis of Lemma `\label{linearizationlemma}` with the *printed* Hessian condition
`hessianDet (F a - g_cd_star a) = -80 < 0` (in place of `hessianDet (F a - g_cd a) < 0`), yet
`F 1 (0, 0) < g 1 (0, 0)`. -/
theorem linearizationlemma_as3_printed_counterexample :
    let g : ℝ × ℝ → ℝ := fun p ↦ -(p.1 + 1) * (1 - p.2) / 4
    let g_cd : ℝ × ℝ → ℝ := fun _ ↦ 0
    let g_cd_star : ℝ × ℝ → ℝ := fun p ↦ 7 * (p.1 - 1 / 2) ^ 2
    let F : ℝ × ℝ → ℝ := fun p ↦ 6 * p.1 ^ 2 + 20 * p.2 ^ 2 - 1 / 2
    let R' : Set (ℝ × ℝ) := {p ∈ rectBdry (-1) 1 (-1) 1 | p.1 = -1 ∨ p.2 = 1}
    (∀ p ∈ rectSet (-1) 1 (-1) 1,
      g p ≤ g_cd p ∧ g_cd p ≤ g_cd_star p ∧ (g p = g_cd p ↔ p.1 = -1 ∨ p.2 = 1)) ∧
    (∀ p, hessianDet (fun q ↦ F q - g_cd_star q) p = -80) ∧
    (∀ p ∈ R', g p ≤ F p) ∧
    (∀ p ∈ rectBdry (-1) 1 (-1) 1 \ R', 0 ≤ F p - g_cd_star p) ∧
    F (0, 0) < g (0, 0) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, by norm_num⟩
  · intro p ⟨hp1, hp2⟩
    refine ⟨by nlinarith [hp1.1, hp2.2], by positivity, ?_⟩
    constructor
    · intro h
      have hmul : (p.1 + 1) * (1 - p.2) = 0 := by linarith
      rcases mul_eq_zero.mp hmul with h1 | h2
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    · rintro (h1 | h2) <;> [rw [h1]; rw [h2]] <;> ring
  · intro p
    rw [hessianDet_def]
    have h1 : iteratedDeriv 2 (fun s₁ : ℝ ↦ 6 * s₁ ^ 2 + 20 * p.2 ^ 2 - 1 / 2 -
        7 * (s₁ - 1 / 2) ^ 2) p.1 = -2 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      have hd1 : ∀ s₁ : ℝ, deriv (fun u : ℝ ↦ 6 * u ^ 2 + 20 * p.2 ^ 2 - 1 / 2 -
          7 * (u - 1 / 2) ^ 2) s₁ = -2 * s₁ + 7 := fun s₁ ↦ by
        have h : HasDerivAt (fun u : ℝ ↦ -u ^ 2 + 7 * u + (20 * p.2 ^ 2 - 9 / 4))
            (-2 * s₁ + 7) s₁ := by
          have := (((hasDerivAt_pow 2 s₁).neg).add ((hasDerivAt_id s₁).const_mul 7)).add
            (hasDerivAt_const s₁ (20 * p.2 ^ 2 - 9 / 4))
          exact this.congr_deriv (by ring)
        exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by ring)).deriv
      rw [funext hd1]
      exact (((hasDerivAt_id p.1).const_mul (-2)).add (hasDerivAt_const p.1 7)).congr_deriv
        (by ring) |>.deriv
    have h2 : iteratedDeriv 2 (fun s₂ : ℝ ↦ 6 * p.1 ^ 2 + 20 * s₂ ^ 2 - 1 / 2 -
        7 * (p.1 - 1 / 2) ^ 2) p.2 = 40 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      have hd1 : ∀ s₂ : ℝ, deriv (fun u : ℝ ↦ 6 * p.1 ^ 2 + 20 * u ^ 2 - 1 / 2 -
          7 * (p.1 - 1 / 2) ^ 2) s₂ = 40 * s₂ := fun s₂ ↦ by
        have h : HasDerivAt (fun u : ℝ ↦ 20 * u ^ 2 +
            (6 * p.1 ^ 2 - 1 / 2 - 7 * (p.1 - 1 / 2) ^ 2)) (40 * s₂) s₂ := by
          have := ((hasDerivAt_pow 2 s₂).const_mul 20).add
            (hasDerivAt_const s₂ (6 * p.1 ^ 2 - 1 / 2 - 7 * (p.1 - 1 / 2) ^ 2))
          exact this.congr_deriv (by ring)
        exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by ring)).deriv
      rw [funext hd1]
      exact ((hasDerivAt_id p.2).const_mul 40).congr_deriv (by ring) |>.deriv
    have h12 : deriv (fun s₂ : ℝ ↦ deriv (fun s₁ : ℝ ↦ 6 * s₁ ^ 2 + 20 * s₂ ^ 2 - 1 / 2 -
        7 * (s₁ - 1 / 2) ^ 2) p.1) p.2 = 0 := by
      have hd1 : ∀ s₂ : ℝ, deriv (fun s₁ : ℝ ↦ 6 * s₁ ^ 2 + 20 * s₂ ^ 2 - 1 / 2 -
          7 * (s₁ - 1 / 2) ^ 2) p.1 = -2 * p.1 + 7 := fun s₂ ↦ by
        have h : HasDerivAt (fun u : ℝ ↦ -u ^ 2 + 7 * u + (20 * s₂ ^ 2 - 9 / 4))
            (-2 * p.1 + 7) p.1 := by
          have := (((hasDerivAt_pow 2 p.1).neg).add ((hasDerivAt_id p.1).const_mul 7)).add
            (hasDerivAt_const p.1 (20 * s₂ ^ 2 - 9 / 4))
          exact this.congr_deriv (by ring)
        exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by ring)).deriv
      rw [funext hd1]; exact deriv_const p.2 _
    rw [h1, h2, h12]; norm_num
  · rintro p ⟨-, h1 | h2⟩
    · rw [h1]; nlinarith [sq_nonneg p.2]
    · rw [h2]; nlinarith [sq_nonneg p.1]
  · rintro p ⟨⟨⟨hp1, hp2⟩, hbd⟩, hnot⟩
    rcases hbd with h1 | h1 | h2 | h2
    · exact absurd ⟨⟨⟨hp1, hp2⟩, Or.inl h1⟩, Or.inl h1⟩ hnot
    · rw [h1]; nlinarith [sq_nonneg p.2]
    · rw [h2]
      have : (p.1 - 1 / 2) ^ 2 ≤ 9 / 4 := by nlinarith [hp1.1, hp1.2]
      nlinarith [sq_nonneg p.1]
    · exact absurd ⟨⟨⟨hp1, hp2⟩, Or.inr (Or.inr (Or.inr h2))⟩, Or.inr h2⟩ hnot

/-- **Errata Counterexample to Printed Strict Conclusion on `R` (`main.tex` line 1380)**:
even when `\eqref{partialaCond}` holds with `≥ 0` on all of `∂R` and all repaired conditions
(1)–(4) hold, equality `FT = F` at `(c, d)` allows `F = g` (not strict `F > g`) at `(c, d)`. -/
theorem linearizationlemma_strict_eq_at_corner_counterexample :
    let g : ℝ × ℝ → ℝ := fun p ↦ -(p.1 + 1) * (1 - p.2)
    let g_cd : ℝ × ℝ → ℝ := fun _ ↦ 0
    let F : ℝ × ℝ → ℝ := fun p ↦ (p.1 + 2) * (4 - p.2) - 3
    (∀ p ∈ rectSet (-1) 1 0 1,
      g p ≤ g_cd p ∧ 0 ≤ F p ∧ hessianDet (fun q ↦ F q - g_cd q) p = -1) ∧
    F (-1, 1) = g (-1, 1) := by
  dsimp only
  refine ⟨fun p ⟨hp1, hp2⟩ ↦ ⟨by nlinarith [hp1.1, hp2.2], by nlinarith [hp1.1, hp2.2], ?_⟩,
    by norm_num⟩
  rw [hessianDet_def]
  have h1 : iteratedDeriv 2 (fun s₁ : ℝ ↦ (s₁ + 2) * (4 - p.2) - 3 - 0) p.1 = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hd : ∀ s₁ : ℝ, deriv (fun u : ℝ ↦ (u + 2) * (4 - p.2) - 3 - 0) s₁ = 4 - p.2 :=
      fun s₁ ↦ by
        have h := (((hasDerivAt_id s₁).add (hasDerivAt_const s₁ 2)).mul_const (4 - p.2)).sub
          (hasDerivAt_const s₁ 3) |>.sub (hasDerivAt_const s₁ 0)
        exact (h.congr_deriv (by ring)).deriv
    rw [funext hd]; exact deriv_const p.1 _
  have h12 : deriv (fun s₂ : ℝ ↦ deriv (fun s₁ : ℝ ↦ (s₁ + 2) * (4 - s₂) - 3 - 0) p.1) p.2 =
      -1 := by
    have hd : ∀ s₂ : ℝ, deriv (fun u : ℝ ↦ (u + 2) * (4 - s₂) - 3 - 0) p.1 = 4 - s₂ :=
      fun s₂ ↦ by
        have h := (((hasDerivAt_id p.1).add (hasDerivAt_const p.1 2)).mul_const (4 - s₂)).sub
          (hasDerivAt_const p.1 3) |>.sub (hasDerivAt_const p.1 0)
        exact (h.congr_deriv (by ring)).deriv
    rw [funext hd]
    exact ((hasDerivAt_const p.2 4).sub (hasDerivAt_id p.2)).congr_deriv (by ring) |>.deriv
  rw [h1, h12]; ring

/-! ### 4. Universal Negativity of `hessianDet` for Six-Point Linearizations -/

/-- Smoothness (`ContDiff ℝ ⊤`) of `tildeFL a` minus any quadratic `c₀ + c₁ t₁ + c₂ t₂ + c₃ t₂²`. -/
theorem contDiff_tildeFL_sub_quad {a : ℝ} (ha : 0 < a) (c₀ c₁ c₂ c₃ : ℝ) :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ tildeFL a p - (c₀ + c₁ * p.1 + c₂ * p.2 + c₃ * p.2 ^ 2)) := by
  have heq : (fun p : ℝ × ℝ ↦ tildeFL a p - (c₀ + c₁ * p.1 + c₂ * p.2 + c₃ * p.2 ^ 2)) =
      fun p : ℝ × ℝ ↦ f1Large a p.1 * f2Large a p.2 -
        (c₀ + c₁ * p.1 + c₂ * p.2 + c₃ * p.2 ^ 2) :=
    funext fun p ↦ by rw [tildeFL_eq_f1Large_mul_f2Large ha]
  rw [heq]
  have hf1 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ f1Large a p.1) :=
    (contDiff_f1Large ha).comp contDiff_fst
  have hf2 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ f2Large a p.2) :=
    (contDiff_f2Large ha).comp contDiff_snd
  have hpoly : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ c₀ + c₁ * p.1 + c₂ * p.2 + c₃ * p.2 ^ 2) := by
    fun_prop
  exact (hf1.mul hf2).sub hpoly

/-- **Six-Point Hessian Negativity**:
for every `0 < a`, every `0 ≤ c₃`, and every `p ∈ [-1, 1]²`, the Hessian determinant of
`tildeFL a p - (c₀ + c₁ p.1 + c₂ p.2 + c₃ p.2²)` is strictly negative. -/
theorem hessianDet_tildeFL_sub_quad_neg {a : ℝ} (ha : 0 < a) {c₀ c₁ c₂ c₃ : ℝ} (hc₃ : 0 ≤ c₃)
    {p : ℝ × ℝ} (hp1 : p.1 ∈ Set.Icc (-1 : ℝ) 1) (hp2 : p.2 ∈ Set.Icc (-1 : ℝ) 1) :
    hessianDet (fun q ↦ tildeFL a q - (c₀ + c₁ * q.1 + c₂ * q.2 + c₃ * q.2 ^ 2)) p < 0 := by
  rw [hessianDet_def]
  have heq : ∀ q : ℝ × ℝ, tildeFL a q - (c₀ + c₁ * q.1 + c₂ * q.2 + c₃ * q.2 ^ 2) =
      f1Large a q.1 * f2Large a q.2 - (c₀ + c₁ * q.1 + c₂ * q.2 + c₃ * q.2 ^ 2) :=
    fun q ↦ by rw [tildeFL_eq_f1Large_mul_f2Large ha]
  simp_rw [heq]
  have hdf1 : Differentiable ℝ (f1Large a) := (contDiff_f1Large ha).differentiable (by simp)
  have hddf1 : Differentiable ℝ (deriv (f1Large a)) :=
    (((contDiff_f1Large ha).of_le (le_top : ((⊤ : ℕ∞) : WithTop ℕ∞) ≤ ⊤)).iterate_deriv 1)
      |>.differentiable (by simp)
  have hdf2 : Differentiable ℝ (f2Large a) := (contDiff_f2Large ha).differentiable (by simp)
  have hddf2 : Differentiable ℝ (deriv (f2Large a)) :=
    (((contDiff_f2Large ha).of_le (le_top : ((⊤ : ℕ∞) : WithTop ℕ∞) ≤ ⊤)).iterate_deriv 1)
      |>.differentiable (by simp)
  have hd1_formula : ∀ s₁ s₂ : ℝ,
      deriv (fun u₁ ↦ f1Large a u₁ * f2Large a s₂ -
        (c₀ + c₁ * u₁ + c₂ * s₂ + c₃ * s₂ ^ 2)) s₁ =
        deriv (f1Large a) s₁ * f2Large a s₂ - c₁ := fun s₁ s₂ ↦ by
    have h1 := (hdf1 s₁).hasDerivAt.mul_const (f2Large a s₂)
    have h2 : HasDerivAt (fun u₁ : ℝ ↦ c₀ + c₁ * u₁ + c₂ * s₂ + c₃ * s₂ ^ 2) c₁ s₁ := by
      have := (((hasDerivAt_const s₁ c₀).add ((hasDerivAt_id s₁).const_mul c₁)).add
        (hasDerivAt_const s₁ (c₂ * s₂))).add (hasDerivAt_const s₁ (c₃ * s₂ ^ 2))
      exact this.congr_deriv (by ring)
    exact (h1.sub h2).deriv
  have h11 : iteratedDeriv 2 (fun s₁ ↦ f1Large a s₁ * f2Large a p.2 -
      (c₀ + c₁ * s₁ + c₂ * p.2 + c₃ * p.2 ^ 2)) p.1 =
      iteratedDeriv 2 (f1Large a) p.1 * f2Large a p.2 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext fun s₁ ↦ hd1_formula s₁ p.2,
      iteratedDeriv_succ, iteratedDeriv_one]
    exact (((hddf1 p.1).hasDerivAt.mul_const (f2Large a p.2)).sub
      (hasDerivAt_const p.1 c₁)).congr_deriv (by ring) |>.deriv
  have h22 : iteratedDeriv 2 (fun s₂ ↦ f1Large a p.1 * f2Large a s₂ -
      (c₀ + c₁ * p.1 + c₂ * s₂ + c₃ * s₂ ^ 2)) p.2 =
      f1Large a p.1 * iteratedDeriv 2 (f2Large a) p.2 - 2 * c₃ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hd2_1 : ∀ s₂ : ℝ, deriv (fun u₂ ↦ f1Large a p.1 * f2Large a u₂ -
        (c₀ + c₁ * p.1 + c₂ * u₂ + c₃ * u₂ ^ 2)) s₂ =
        f1Large a p.1 * deriv (f2Large a) s₂ - c₂ - 2 * c₃ * s₂ := fun s₂ ↦ by
      have h1 := (hdf2 s₂).hasDerivAt.const_mul (f1Large a p.1)
      have h2 : HasDerivAt (fun u₂ : ℝ ↦ c₀ + c₁ * p.1 + c₂ * u₂ + c₃ * u₂ ^ 2)
          (c₂ + 2 * c₃ * s₂) s₂ := by
        have := (((hasDerivAt_const s₂ c₀).add (hasDerivAt_const s₂ (c₁ * p.1))).add
          ((hasDerivAt_id s₂).const_mul c₂)).add ((hasDerivAt_pow 2 s₂).const_mul c₃)
        exact this.congr_deriv (by ring)
      exact (h1.sub h2).congr_deriv (by ring) |>.deriv
    rw [funext hd2_1, iteratedDeriv_succ, iteratedDeriv_one]
    exact ((((hddf2 p.2).hasDerivAt.const_mul (f1Large a p.1)).sub
      (hasDerivAt_const p.2 c₂)).sub ((hasDerivAt_id p.2).const_mul (2 * c₃))).congr_deriv
      (by ring) |>.deriv
  have h12 : deriv (fun s₂ ↦ deriv (fun s₁ ↦ f1Large a s₁ * f2Large a s₂ -
      (c₀ + c₁ * s₁ + c₂ * s₂ + c₃ * s₂ ^ 2)) p.1) p.2 =
      deriv (f1Large a) p.1 * deriv (f2Large a) p.2 := by
    rw [funext fun s₂ ↦ hd1_formula p.1 s₂]
    exact (((hdf2 p.2).hasDerivAt.const_mul (deriv (f1Large a) p.1)).sub
      (hasDerivAt_const p.2 c₁)).congr_deriv (by ring) |>.deriv
  rw [h11, h22, h12]
  have hlog1 : f1Large a p.1 * iteratedDeriv 2 (f1Large a) p.1 < deriv (f1Large a) p.1 ^ 2 := by
    rw [f1Large_def, deriv_f1Large, iteratedDeriv_f1Large]
    have hlt := thetaTilde_mul_second_deriv_lt_sq_deriv (div_pos Real.pi_pos ha) hp1
    have hs_pos : 0 < Real.sqrt (Real.pi / a) ^ 2 := sq_pos_of_pos (Real.sqrt_pos.mpr
      (div_pos Real.pi_pos ha))
    nlinarith
  have hlog2 : f2Large a p.2 * iteratedDeriv 2 (f2Large a) p.2 < deriv (f2Large a) p.2 ^ 2 := by
    have hlt := thetaTilde_mul_second_deriv_lt_sq_deriv
      (div_pos Real.pi_pos (by positivity : 0 < 3 * a)) hp2
    have hf2_eq : f2Large a = f1Large (3 * a) := funext fun t ↦ by
      rw [f2Large_def, f1Large_def]
    rw [hf2_eq, f1Large_def, deriv_f1Large, iteratedDeriv_f1Large]
    have hs_pos : 0 < Real.sqrt (Real.pi / (3 * a)) ^ 2 := sq_pos_of_pos (Real.sqrt_pos.mpr
      (div_pos Real.pi_pos (by positivity)))
    nlinarith
  have hp1_pos : 0 < f1Large a p.1 * iteratedDeriv 2 (f1Large a) p.1 :=
    mul_pos (f1Large_pos ha hp1.1) (iteratedDeriv_f1Large_pos ha 2 hp1)
  have hp2_pos : 0 < f2Large a p.2 * iteratedDeriv 2 (f2Large a) p.2 := by
    have hf2_eq : f2Large a = f1Large (3 * a) := funext fun t ↦ by
      rw [f2Large_def, f1Large_def]
    rw [hf2_eq]
    exact mul_pos (f1Large_pos (by positivity) hp2.1)
      (iteratedDeriv_f1Large_pos (by positivity) 2 hp2)
  have hprod_lt : (f1Large a p.1 * iteratedDeriv 2 (f1Large a) p.1) *
      (f2Large a p.2 * iteratedDeriv 2 (f2Large a) p.2) <
      deriv (f1Large a) p.1 ^ 2 * deriv (f2Large a) p.2 ^ 2 :=
    lt_trans (mul_lt_mul_of_pos_right hlog1 hp2_pos)
      (mul_lt_mul_of_pos_left hlog2 (lt_trans hp1_pos hlog1))
  have hpen_nn : 0 ≤ 2 * c₃ * (iteratedDeriv 2 (f1Large a) p.1 * f2Large a p.2) :=
    mul_nonneg (by positivity) (mul_pos (iteratedDeriv_f1Large_pos ha 2 hp1)
      (f2Large_pos ha hp2.1)).le
  linarith

/-! ### 5. Grid-Partition Monotonicity (`\eqref{linecheck}`) and Lemma `partialatechnical` -/

/-- **Monotone Arbitrary-Mesh Check**:
if `h₁` and `h₂` are monotone on `[pts 0, pts n]` for an increasing mesh `pts : Fin (n + 1) → ℝ`
and `h₁ (pts (k + 1)) < h₂ (pts k)` for every `k : Fin n`, then `h₁ t < h₂ t` on `[pts 0, pts n]`.
-/
theorem lt_on_Icc_of_monotoneOn_pts {n : ℕ} (hn : 0 < n) {pts : Fin (n + 1) → ℝ}
    (hpts : Monotone pts) {h₁ h₂ : ℝ → ℝ}
    (hh₁ : MonotoneOn h₁ (Set.Icc (pts 0) (pts (Fin.last n))))
    (hh₂ : MonotoneOn h₂ (Set.Icc (pts 0) (pts (Fin.last n))))
    (hgrid : ∀ k : Fin n, h₁ (pts k.succ) < h₂ (pts k.castSucc)) :
    ∀ t ∈ Set.Icc (pts 0) (pts (Fin.last n)), h₁ t < h₂ t := by
  have hcover : ∀ m : ℕ, (hm : m ≤ n) → 0 < m →
      ∀ t ∈ Set.Icc (pts 0) (pts ⟨m, Nat.lt_succ_of_le hm⟩), h₁ t < h₂ t := by
    intro m hm hm_pos
    induction m with
    | zero => omega
    | succ j ih =>
      intro t ht
      have hj_lt : j < n := hm
      let k : Fin n := ⟨j, hj_lt⟩
      by_cases hleft : pts k.castSucc ≤ t
      · have hk0 : pts 0 ≤ pts k.castSucc := hpts (Fin.zero_le _)
        have hkn : pts k.succ ≤ pts (Fin.last n) := hpts (Fin.le_last _)
        have h1 : h₁ t ≤ h₁ (pts k.succ) := hh₁ ⟨ht.1, le_trans ht.2 hkn⟩
          ⟨le_trans hk0 (hpts k.castSucc_le_succ), hkn⟩ ht.2
        have h2 : h₂ (pts k.castSucc) ≤ h₂ t := hh₂ ⟨hk0, le_trans (hpts k.castSucc_le_succ)
          (le_trans (hpts (Fin.le_last _)) le_rfl)⟩ ⟨ht.1, le_trans ht.2 hkn⟩ hleft
        exact lt_of_le_of_lt h1 (lt_of_lt_of_le (hgrid k) h2)
      · push Not at hleft
        rcases Nat.eq_zero_or_pos j with rfl | hj_pos
        · exact absurd ht.1 hleft.not_ge
        · exact ih hj_lt.le hj_pos t ⟨ht.1, hleft.le⟩
  exact hcover n le_rfl hn

/-- **Uniform-Grid Monotone Check (`\eqref{linecheck}`, `main.tex` line 1409)**:
if `h₁` and `h₂` are monotone on `[α, β]` and `h₁ (α + (k + 1) δ) < h₂ (α + k δ)` for `k = 0, …,
n - 1` where `δ = (β - α) / n`, then `h₁ t < h₂ t` for every `t ∈ [α, β]`. -/
theorem lt_on_Icc_of_monotoneOn_grid {α β : ℝ} (hαβ : α ≤ β) {n : ℕ} (hn : 0 < n)
    {h₁ h₂ : ℝ → ℝ} (hh₁ : MonotoneOn h₁ (Set.Icc α β)) (hh₂ : MonotoneOn h₂ (Set.Icc α β))
    (hgrid : ∀ k : Fin n,
      h₁ (α + ((k : ℝ) + 1) * ((β - α) / n)) < h₂ (α + (k : ℝ) * ((β - α) / n))) :
    ∀ t ∈ Set.Icc α β, h₁ t < h₂ t := by
  let pts : Fin (n + 1) → ℝ := fun i ↦ α + (i : ℝ) * ((β - α) / n)
  have hp0 : pts 0 = α := by simp [pts]
  have hpn : pts (Fin.last n) = β := by
    dsimp [pts]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [mul_div_cancel₀ _ hn0]; ring
  have hmono_pts : Monotone pts := fun i j hij ↦ by
    dsimp [pts]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij)
      (div_nonneg (sub_nonneg.mpr hαβ) (Nat.cast_nonneg n))) α
  rw [← hp0, ← hpn] at hh₁ hh₂ ⊢
  refine lt_on_Icc_of_monotoneOn_pts hn hmono_pts hh₁ hh₂ fun k ↦ ?_
  simpa [pts, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one] using hgrid k

/-- Non-strict mesh check `h₁ t ≤ h₂ t` on `[pts 0, pts n]` from `h₁ (pts (k + 1)) ≤ h₂ (pts k)`. -/
theorem le_on_Icc_of_monotoneOn_pts {n : ℕ} (hn : 0 < n) {pts : Fin (n + 1) → ℝ}
    (hpts : Monotone pts) {h₁ h₂ : ℝ → ℝ}
    (hh₁ : MonotoneOn h₁ (Set.Icc (pts 0) (pts (Fin.last n))))
    (hh₂ : MonotoneOn h₂ (Set.Icc (pts 0) (pts (Fin.last n))))
    (hgrid : ∀ k : Fin n, h₁ (pts k.succ) ≤ h₂ (pts k.castSucc)) :
    ∀ t ∈ Set.Icc (pts 0) (pts (Fin.last n)), h₁ t ≤ h₂ t := by
  have hcover : ∀ m : ℕ, (hm : m ≤ n) → 0 < m →
      ∀ t ∈ Set.Icc (pts 0) (pts ⟨m, Nat.lt_succ_of_le hm⟩), h₁ t ≤ h₂ t := by
    intro m hm hm_pos
    induction m with
    | zero => omega
    | succ j ih =>
      intro t ht
      let k : Fin n := ⟨j, hm⟩
      by_cases hleft : pts k.castSucc ≤ t
      · have hk0 : pts 0 ≤ pts k.castSucc := hpts (Fin.zero_le _)
        have hkn : pts k.succ ≤ pts (Fin.last n) := hpts (Fin.le_last _)
        have h1 : h₁ t ≤ h₁ (pts k.succ) := hh₁ ⟨ht.1, le_trans ht.2 hkn⟩
          ⟨le_trans hk0 (hpts k.castSucc_le_succ), hkn⟩ ht.2
        have h2 : h₂ (pts k.castSucc) ≤ h₂ t := hh₂ ⟨hk0, le_trans (hpts k.castSucc_le_succ) hkn⟩
          ⟨ht.1, le_trans ht.2 hkn⟩ hleft
        exact le_trans h1 (le_trans (hgrid k) h2)
      · push Not at hleft
        rcases Nat.eq_zero_or_pos j with rfl | hj_pos
        · exact absurd ht.1 hleft.not_ge
        · exact ih (Nat.le_of_lt hm) hj_pos t ⟨ht.1, hleft.le⟩
  exact hcover n le_rfl hn

/-- General parameter version of Lemma `partialatechnical`: for any `0 < a₀`,
`γ ↦ (n₁ + γ) exp (-a₀ (n₂ + γ))` is increasing for `γ ≤ (1 - a₀ n₁) / a₀`. -/
theorem partialatechnical_gen {a₀ : ℝ} (ha₀ : 0 < a₀) (n₁ n₂ : ℝ) :
    MonotoneOn (fun γ : ℝ ↦ (n₁ + γ) * Real.exp (-a₀ * (n₂ + γ)))
      (Set.Iic ((1 - a₀ * n₁) / a₀)) := by
  have hd : ∀ γ : ℝ, HasDerivAt (fun s : ℝ ↦ (n₁ + s) * Real.exp (-a₀ * (n₂ + s)))
      ((1 - a₀ * (n₁ + γ)) * Real.exp (-a₀ * (n₂ + γ))) γ := fun γ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ n₁ + s) 1 γ :=
      ((hasDerivAt_const γ n₁).add (hasDerivAt_id γ)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-a₀ * (n₂ + s)))
        (Real.exp (-a₀ * (n₂ + γ)) * (-a₀)) γ := by
      have hlin : HasDerivAt (fun s : ℝ ↦ -a₀ * (n₂ + s)) (-a₀) γ :=
        (((hasDerivAt_const γ n₂).add (hasDerivAt_id γ)).const_mul (-a₀)).congr_deriv (by ring)
      exact (Real.hasDerivAt_exp (-a₀ * (n₂ + γ))).comp γ hlin
    exact (h1.mul h2).congr_deriv (by ring)
  exact monotoneOn_of_deriv_nonneg (convex_Iic _)
    (fun γ _ ↦ (hd γ).continuousAt.continuousWithinAt)
    (fun γ _ ↦ (hd γ).differentiableAt.differentiableWithinAt)
    fun γ hγ ↦ by
      rw [(hd γ).deriv]
      have hγ_le : γ ≤ (1 - a₀ * n₁) / a₀ := interior_subset hγ
      have hpos : 0 ≤ 1 - a₀ * (n₁ + γ) := by
        have := (le_div_iff₀ ha₀).mp hγ_le; linarith
      exact mul_nonneg hpos (Real.exp_pos _).le

/-- **Lemma `partialatechnical`** (`\label{partialatechnical}`, `main.tex` lines 2960–2968):
`ϕ(γ) = (n₁ + γ) exp (-21 (n₂ + γ))` is increasing for `γ ≤ (1 - 21 n₁) / 21`. -/
theorem partialatechnical (n₁ n₂ : ℝ) :
    MonotoneOn (fun γ : ℝ ↦ (n₁ + γ) * Real.exp (-21 * (n₂ + γ)))
      (Set.Iic ((1 - 21 * n₁) / 21)) :=
  partialatechnical_gen (by norm_num) n₁ n₂

end

end Papers.arxiv_2307_15822
