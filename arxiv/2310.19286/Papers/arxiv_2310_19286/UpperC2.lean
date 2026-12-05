module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingyi Wang, Cosmin G. Petra, "Local
   convergence of a sequential quadratic programming method for a class of nonsmooth nonconvex
   objectives", arXiv:2310.19286, https://arxiv.org/abs/2310.19286. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import PaperLib.Optimization.NonlinearProgramming.MeritFunction
public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
public import PaperLib.Optimization.VariationalAnalysis.StrongConvexityDuality

import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Upper-`C²` Functions and Quadratic Convexification (`arXiv:2310.19286`)

Formalizes the representation and quadratic-convexity forms of upper-`C²` functions
(`IsUpperC2RepOn`, `IsUpperC2On`), their local equivalence (`isUpperC2On_of_isUpperC2RepOn`),
uniform quadratic regularization on compact convex domains (`exists_uniform_rho_of_isUpperC2On`),
the quadratic subgradient bound (`upperC2_subgradient_bound`), and the regularized convex function
`F(x) = -f(x) + (σ / 2)‖x‖²` (`upperC2ConvReg`) with its Fenchel–Young relation.
-/

namespace Papers.arxiv_2310_19286

@[expose] public section

open Filter Set Optimization VariationalAnalysis
open scoped Topology BigOperators Gradient InnerProductSpace NNReal

section UpperC2

variable {E : Type*} [NormedAddCommGroup E]

private lemma convexOn_smul_norm_sq [NormedSpace ℝ E] {V : Set E} (hV : Convex ℝ V) {c : ℝ}
    (hc : 0 ≤ c) : ConvexOn ℝ V (fun x : E ↦ c * ‖x‖ ^ 2) := by
  refine ⟨hV, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hnorm : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
    calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = a * ‖x‖ + b * ‖y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hsq : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (a • x + b • y)]) hnorm
  have hquad : (a * ‖x‖ + b * ‖y‖) ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
    have hdiff : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 =
        a * b * (‖x‖ - ‖y‖) ^ 2 := by
      calc a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2
          = a * (a + b) * ‖x‖ ^ 2 + b * (a + b) * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 := by
            rw [hab, mul_one, mul_one]
        _ = a * b * (‖x‖ - ‖y‖) ^ 2 := by ring
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖x‖ - ‖y‖))]
  calc c * ‖a • x + b • y‖ ^ 2 ≤ c * (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hsq.trans hquad) hc
    _ = a * (c * ‖x‖ ^ 2) + b * (c * ‖y‖ ^ 2) := by ring

section UpperC2Inner

variable [InnerProductSpace ℝ E]

/-- Representation form of upper-`C²` on `O` (`eqn:uppc2-def-1`): near every `xBar ∈ O`, `f` is a
pointwise minimum over a nonempty compact `T ⊆ ℝ^m` of functions `p t : E → ℝ` whose values and
first/second Fréchet derivatives in `x` are jointly continuous on `T ×ˢ V`. -/
def IsUpperC2RepOn (f : E → ℝ) (O : Set E) : Prop :=
  ∀ xBar ∈ O, ∃ V ∈ 𝓝 xBar, ∃ (m : ℕ) (T : Set (Fin m → ℝ)),
    T.Nonempty ∧ IsCompact T ∧
      ∃ p : (Fin m → ℝ) → E → ℝ,
        ContinuousOn (fun q : (Fin m → ℝ) × E ↦ p q.1 q.2) (T ×ˢ V) ∧
        (∀ t ∈ T, ∀ x ∈ V, ContDiffAt ℝ 2 (p t) x) ∧
        ContinuousOn (fun q : (Fin m → ℝ) × E ↦ fderiv ℝ (p q.1) q.2) (T ×ˢ V) ∧
        ContinuousOn (fun q : (Fin m → ℝ) × E ↦ fderiv ℝ (fderiv ℝ (p q.1)) q.2) (T ×ˢ V) ∧
        (∀ x ∈ V, IsGLB ((fun t ↦ p t x) '' T) (f x))

lemma isUpperC2RepOn_def (f : E → ℝ) (O : Set E) :
    IsUpperC2RepOn f O =
      (∀ xBar ∈ O, ∃ V ∈ 𝓝 xBar, ∃ (m : ℕ) (T : Set (Fin m → ℝ)),
        T.Nonempty ∧ IsCompact T ∧
          ∃ p : (Fin m → ℝ) → E → ℝ,
            ContinuousOn (fun q : (Fin m → ℝ) × E ↦ p q.1 q.2) (T ×ˢ V) ∧
            (∀ t ∈ T, ∀ x ∈ V, ContDiffAt ℝ 2 (p t) x) ∧
            ContinuousOn (fun q : (Fin m → ℝ) × E ↦ fderiv ℝ (p q.1) q.2) (T ×ˢ V) ∧
            ContinuousOn (fun q : (Fin m → ℝ) × E ↦
              fderiv ℝ (fderiv ℝ (p q.1)) q.2) (T ×ˢ V) ∧
            (∀ x ∈ V, IsGLB ((fun t ↦ p t x) '' T) (f x))) := rfl

@[simp, grind =]
theorem isUpperC2RepOn_iff {f : E → ℝ} {O : Set E} :
    IsUpperC2RepOn f O ↔
      ∀ xBar ∈ O, ∃ V ∈ 𝓝 xBar, ∃ (m : ℕ) (T : Set (Fin m → ℝ)),
        T.Nonempty ∧ IsCompact T ∧
          ∃ p : (Fin m → ℝ) → E → ℝ,
            ContinuousOn (fun q : (Fin m → ℝ) × E ↦ p q.1 q.2) (T ×ˢ V) ∧
            (∀ t ∈ T, ∀ x ∈ V, ContDiffAt ℝ 2 (p t) x) ∧
            ContinuousOn (fun q : (Fin m → ℝ) × E ↦ fderiv ℝ (p q.1) q.2) (T ×ˢ V) ∧
            ContinuousOn (fun q : (Fin m → ℝ) × E ↦
              fderiv ℝ (fderiv ℝ (p q.1)) q.2) (T ×ˢ V) ∧
            (∀ x ∈ V, IsGLB ((fun t ↦ p t x) '' T) (f x)) := Iff.rfl

/-- Local quadratic-convexity form of upper-`C²` on `O` (`eqn:uppc2-convex`): near each
`xBar ∈ O`, `-f(·) + (ρ / 2)‖·‖²` is convex on a convex neighborhood `V` for some `ρ > 0`. -/
def IsUpperC2On (f : E → ℝ) (O : Set E) : Prop :=
  ∀ xBar ∈ O, ∃ V ∈ 𝓝 xBar, Convex ℝ V ∧ ∃ ρ > (0 : ℝ),
    ConvexOn ℝ V (fun x ↦ -f x + (ρ / 2) * ‖x‖ ^ 2)

lemma isUpperC2On_def (f : E → ℝ) (O : Set E) :
    IsUpperC2On f O =
      (∀ xBar ∈ O, ∃ V ∈ 𝓝 xBar, Convex ℝ V ∧ ∃ ρ > (0 : ℝ),
        ConvexOn ℝ V (fun x ↦ -f x + (ρ / 2) * ‖x‖ ^ 2)) := rfl

@[simp, grind =]
theorem isUpperC2On_iff {f : E → ℝ} {O : Set E} :
    IsUpperC2On f O ↔
      ∀ xBar ∈ O, ∃ V ∈ 𝓝 xBar, Convex ℝ V ∧ ∃ ρ > (0 : ℝ),
        ConvexOn ℝ V (fun x ↦ -f x + (ρ / 2) * ‖x‖ ^ 2) := Iff.rfl

private lemma convexOn_neg_add_sq_of_norm_second_fderiv_le {g : E → ℝ} {V : Set E} {ρ : ℝ}
    (hV : Convex ℝ V) (hc2 : ∀ z ∈ V, ContDiffAt ℝ 2 g z)
    (hM : ∀ z ∈ V, ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ ρ) :
    ConvexOn ℝ V (fun x ↦ -g x + (ρ / 2) * ‖x‖ ^ 2) := by
  refine ⟨hV, fun x hx y hy a b ha hb hab ↦ ?_⟩
  set z : E := a • x + b • y
  have hz : z ∈ V := hV hx hy ha hb hab
  have hxz : x - z = b • (x - y) := by
    calc x - z = (a + b) • x - (a • x + b • y) := by rw [hab, one_smul]
      _ = b • (x - y) := by module
  have hyz : y - z = (-a) • (x - y) := by
    calc y - z = (a + b) • y - (a • x + b • y) := by rw [hab, one_smul]
      _ = (-a) • (x - y) := by module
  have hx_add : z + (1 : ℝ) • (x - z) ∈ V := by simpa [one_smul] using hx
  have hy_add : z + (1 : ℝ) • (y - z) ∈ V := by simpa [one_smul] using hy
  have hrem_x := abs_sub_fderiv_le_of_contDiffAt hV zero_le_one hz hx_add hc2 hM
  have hrem_y := abs_sub_fderiv_le_of_contDiffAt hV zero_le_one hz hy_add hc2 hM
  simp only [one_smul, one_pow, one_mul, mul_one, add_sub_cancel] at hrem_x hrem_y
  have hx_bound : g x - g z - fderiv ℝ g z (x - z) ≤ (ρ / 2) * ‖x - z‖ ^ 2 :=
    (abs_le.1 hrem_x).2
  have hy_bound : g y - g z - fderiv ℝ g z (y - z) ≤ (ρ / 2) * ‖y - z‖ ^ 2 :=
    (abs_le.1 hrem_y).2
  have hlin : a * fderiv ℝ g z (x - z) + b * fderiv ℝ g z (y - z) = 0 := by
    rw [hxz, hyz, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  have hnorm_id : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - ‖z‖ ^ 2 =
      a * ‖x - z‖ ^ 2 + b * ‖y - z‖ ^ 2 := by
    have hnx : ‖x‖ ^ 2 = ‖x - z‖ ^ 2 + 2 * ⟪x - z, z⟫_ℝ + ‖z‖ ^ 2 := by
      simpa [sub_add_cancel] using norm_add_sq_real (x - z) z
    have hny : ‖y‖ ^ 2 = ‖y - z‖ ^ 2 + 2 * ⟪y - z, z⟫_ℝ + ‖z‖ ^ 2 := by
      simpa [sub_add_cancel] using norm_add_sq_real (y - z) z
    have hmix : a * ⟪x - z, z⟫_ℝ + b * ⟪y - z, z⟫_ℝ = 0 := by
      rw [hxz, hyz, real_inner_smul_left, real_inner_smul_left]; ring
    rw [hnx, hny]
    calc a * (‖x - z‖ ^ 2 + 2 * ⟪x - z, z⟫_ℝ + ‖z‖ ^ 2) +
          b * (‖y - z‖ ^ 2 + 2 * ⟪y - z, z⟫_ℝ + ‖z‖ ^ 2) - ‖z‖ ^ 2
        = a * ‖x - z‖ ^ 2 + b * ‖y - z‖ ^ 2 +
            2 * (a * ⟪x - z, z⟫_ℝ + b * ⟪y - z, z⟫_ℝ) + ((a + b) - 1) * ‖z‖ ^ 2 := by ring
      _ = a * ‖x - z‖ ^ 2 + b * ‖y - z‖ ^ 2 := by rw [hmix, hab]; ring
  have hcomb : a * (g x - g z) + b * (g y - g z) ≤
      (ρ / 2) * (a * ‖x - z‖ ^ 2 + b * ‖y - z‖ ^ 2) := by
    have hsum := add_le_add (mul_le_mul_of_nonneg_left hx_bound ha)
      (mul_le_mul_of_nonneg_left hy_bound hb)
    linarith
  have hsum_g : a * g x + b * g y - g z = a * (g x - g z) + b * (g y - g z) := by
    calc a * g x + b * g y - g z = a * g x + b * g y - (a + b) * g z := by rw [hab, one_mul]
      _ = a * (g x - g z) + b * (g y - g z) := by ring
  have hρ_id : (ρ / 2) * (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - ‖z‖ ^ 2) =
      (ρ / 2) * (a * ‖x - z‖ ^ 2 + b * ‖y - z‖ ^ 2) := by rw [hnorm_id]
  simp only [smul_eq_mul]
  linarith [hcomb, hsum_g, hρ_id]

/-- Every upper-`C²` representation on `O` implies local quadratic convexity (`IsUpperC2On`) on
`O` (Rockafellar–Wets Theorem 10.33). -/
theorem isUpperC2On_of_isUpperC2RepOn {f : E → ℝ} {O : Set E} (hf : IsUpperC2RepOn f O) :
    IsUpperC2On f O := by
  intro xBar hxBar
  obtain ⟨V, hV, m, T, hT_ne, hT_comp, p, _, hp_c2, _, hp_d2_cont, hp_glb⟩ := hf xBar hxBar
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.1 hV
  have hpt : ∀ t ∈ T, ∃ d > (0 : ℝ), ∃ M : ℝ,
      ∀ s ∈ T, dist s t < d → ∀ y ∈ Metric.ball xBar (min d r),
        ‖fderiv ℝ (fderiv ℝ (p s)) y‖ ≤ M := by
    intro t ht
    have hcont_t : ContinuousWithinAt
        (fun q : (Fin m → ℝ) × E ↦ ‖fderiv ℝ (fderiv ℝ (p q.1)) q.2‖) (T ×ˢ V) (t, xBar) :=
      continuous_norm.continuousAt.comp_continuousWithinAt
        (hp_d2_cont (t, xBar) ⟨ht, mem_of_mem_nhds hV⟩)
    obtain ⟨d, hd_pos, hd⟩ := Metric.continuousWithinAt_iff.1 hcont_t 1 zero_lt_one
    refine ⟨d, hd_pos, ‖fderiv ℝ (fderiv ℝ (p t)) xBar‖ + 1, fun s hs hst y hy ↦ ?_⟩
    have hyV : y ∈ V := hr_ball (Metric.ball_subset_ball (min_le_right d r) hy)
    have hdist : dist (s, y) (t, xBar) < d :=
      max_lt hst (lt_of_lt_of_le (Metric.mem_ball.1 hy) (min_le_left d r))
    have h1 := hd ⟨hs, hyV⟩ hdist
    rw [Real.dist_eq] at h1
    linarith [(abs_lt.1 h1).2]
  choose d hd_pos M hM using fun t : T ↦ hpt t.1 t.2
  have hcover : T ⊆ ⋃ t : T, Metric.ball t.1 (d t) := fun t ht ↦
    Set.mem_iUnion.2 ⟨⟨t, ht⟩, Metric.mem_ball_self (hd_pos ⟨t, ht⟩)⟩
  obtain ⟨S, hS_cov⟩ := hT_comp.elim_finite_subcover
    (fun t : T ↦ Metric.ball t.1 (d t)) (fun _ ↦ Metric.isOpen_ball) hcover
  have hS_ne : S.Nonempty := by
    obtain ⟨t₀, ht₀⟩ := hT_ne
    obtain ⟨u, hu, _⟩ := Set.mem_iUnion₂.1 (hS_cov ht₀)
    exact ⟨u, hu⟩
  let η₀ : ℝ := S.inf' hS_ne (fun u ↦ min (d u) r)
  have hη₀_pos : 0 < η₀ := (Finset.lt_inf'_iff hS_ne).2 fun u _ ↦ lt_min (hd_pos u) hr_pos
  let ρ : ℝ := max 1 (S.sup' hS_ne M)
  have hρ_pos : 0 < ρ := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  let W : Set E := Metric.ball xBar η₀
  have hWV : W ⊆ V := fun y hy ↦ by
    obtain ⟨u₀, hu₀⟩ := hS_ne
    exact hr_ball (Metric.ball_subset_ball
      ((Finset.inf'_le (f := fun u ↦ min (d u) r) hu₀).trans (min_le_right _ _)) hy)
  have hM_all : ∀ s ∈ T, ∀ y ∈ W, ‖fderiv ℝ (fderiv ℝ (p s)) y‖ ≤ ρ := by
    intro s hs y hy
    obtain ⟨u, huS, hsu⟩ := Set.mem_iUnion₂.1 (hS_cov hs)
    have hyu : y ∈ Metric.ball xBar (min (d u) r) :=
      Metric.ball_subset_ball (Finset.inf'_le (f := fun v ↦ min (d v) r) huS) hy
    exact (hM u s hs (Metric.mem_ball.1 hsu) y hyu).trans
      ((Finset.le_sup' M huS).trans (le_max_right 1 _))
  refine ⟨W, Metric.ball_mem_nhds xBar hη₀_pos, convex_ball xBar η₀, ρ, hρ_pos,
    convex_ball xBar η₀, fun x hx y hy a b ha hb hab ↦ ?_⟩
  set z : E := a • x + b • y
  have hz : z ∈ W := (convex_ball xBar η₀) hx hy ha hb hab
  have hfx : ∀ s ∈ T, f x ≤ p s x := fun s hs ↦ (hp_glb x (hWV hx)).1 ⟨s, hs, rfl⟩
  have hfy : ∀ s ∈ T, f y ≤ p s y := fun s hs ↦ (hp_glb y (hWV hy)).1 ⟨s, hs, rfl⟩
  simp only [smul_eq_mul]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hf_lt : ∃ s ∈ T, p s z < f z + ε := by
    have hnot : ¬ (f z + ε ≤ f z) := by linarith
    by_contra! hall
    have hle : f z + ε ≤ f z := (hp_glb z (hWV hz)).2 (by rintro _ ⟨s, hs, rfl⟩; exact hall s hs)
    exact hnot hle
  obtain ⟨s, hsT, hps⟩ := hf_lt
  have hconv_s := convexOn_neg_add_sq_of_norm_second_fderiv_le (convex_ball xBar η₀)
    (fun w hw ↦ hp_c2 s hsT w (hWV hw)) (hM_all s hsT)
  have hcs := hconv_s.2 hx hy ha hb hab
  simp only [smul_eq_mul] at hcs
  have h1 : -f z + (ρ / 2) * ‖z‖ ^ 2 ≤ -p s z + (ρ / 2) * ‖z‖ ^ 2 + ε := by linarith
  have h2 : a * (-p s x + (ρ / 2) * ‖x‖ ^ 2) + b * (-p s y + (ρ / 2) * ‖y‖ ^ 2) ≤
      a * (-f x + (ρ / 2) * ‖x‖ ^ 2) + b * (-f y + (ρ / 2) * ‖y‖ ^ 2) := by
    have ha_le := mul_le_mul_of_nonneg_left (neg_le_neg (hfx s hsT)) ha
    have hb_le := mul_le_mul_of_nonneg_left (neg_le_neg (hfy s hsT)) hb
    linarith
  linarith

private lemma convexOn_Icc_aux {φ : ℝ → ℝ} (hcont : ContinuousOn φ (Icc 0 1))
    (hloc : ∀ t ∈ Ioo 0 1, ∃ δ > (0 : ℝ),
      Ioo (t - δ) (t + δ) ⊆ Ioo 0 1 ∧ ∀ h ∈ Ioo 0 δ, 2 * φ t ≤ φ (t - h) + φ (t + h))
    {a b s t : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) (hab : a < b)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    φ (s * a + t * b) ≤ s * φ a + t * φ b := by
  rcases eq_or_lt_of_le hs with rfl | _
  · rw [zero_add] at hst; subst hst; simp
  rcases eq_or_lt_of_le ht with rfl | _
  · rw [add_zero] at hst; subst hst; simp
  let ψ : ℝ → ℝ := fun u ↦ φ u - (((b - u) / (b - a)) * φ a + ((u - a) / (b - a)) * φ b)
  have hψ_cont : ContinuousOn ψ (Icc a b) :=
    (hcont.mono (Icc_subset_Icc ha.1 hb.2)).sub
      (by fun_prop : Continuous fun u : ℝ ↦
        ((b - u) / (b - a)) * φ a + ((u - a) / (b - a)) * φ b).continuousOn
  have hba_ne : b - a ≠ 0 := sub_ne_zero.2 hab.ne'
  have hψ_a : ψ a = 0 := by
    dsimp [ψ]; rw [sub_self, zero_div, zero_mul, add_zero, div_self hba_ne, one_mul, sub_self]
  have hψ_b : ψ b = 0 := by
    dsimp [ψ]; rw [sub_self, zero_div, zero_mul, zero_add, div_self hba_ne, one_mul, sub_self]
  have hψ_c : ψ (s * a + t * b) = φ (s * a + t * b) - (s * φ a + t * φ b) := by
    dsimp [ψ]
    have h1 : (b - (s * a + t * b)) / (b - a) = s := by
      calc (b - (s * a + t * b)) / (b - a)
          = ((s + t) * b - (s * a + t * b)) / (b - a) := by rw [hst, one_mul]
        _ = (s * (b - a)) / (b - a) := by ring
        _ = s := mul_div_cancel_right₀ s hba_ne
    have h2 : (s * a + t * b - a) / (b - a) = t := by
      calc (s * a + t * b - a) / (b - a)
          = (s * a + t * b - (s + t) * a) / (b - a) := by rw [hst, one_mul]
        _ = (t * (b - a)) / (b - a) := by ring
        _ = t := mul_div_cancel_right₀ t hba_ne
    rw [h1, h2]
  suffices hle : ψ (s * a + t * b) ≤ 0 by linarith
  by_contra! hpos
  obtain ⟨m, hm, hm_max⟩ := isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.2 hab.le⟩ hψ_cont
  set M : ℝ := ψ m
  have hc_mem : s * a + t * b ∈ Icc a b :=
    ⟨by have hdiff : s * a + t * b - a = t * (b - a) := by linear_combination a * hst
        nlinarith [mul_nonneg ht (sub_nonneg.2 hab.le)],
     by have hdiff : b - (s * a + t * b) = s * (b - a) := by linear_combination -b * hst
        nlinarith [mul_nonneg hs (sub_nonneg.2 hab.le)]⟩
  have hM_pos : 0 < M := hpos.trans_le (hm_max hc_mem)
  let K : Set ℝ := {u ∈ Icc a b | M ≤ ψ u}
  have hK_closed : IsClosed K := by
    have hsub : K = Icc a b ∩ (Icc a b ∩ ψ ⁻¹' Ici M) := by ext u; simp [K]
    rw [hsub]
    exact isClosed_Icc.inter (hψ_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
  have hK_comp : IsCompact K := isCompact_Icc.of_isClosed_subset hK_closed fun _ hx ↦ hx.1
  have hK_ne : K.Nonempty := ⟨m, hm, le_rfl⟩
  let u₀ : ℝ := sSup K
  have hu₀_mem : u₀ ∈ K := hK_comp.sSup_mem hK_ne
  have hu₀_Icc : u₀ ∈ Icc a b := hu₀_mem.1
  have hu₀_eq : ψ u₀ = M := le_antisymm (hm_max hu₀_Icc) hu₀_mem.2
  have hu₀_Ioo : u₀ ∈ Ioo a b := by
    refine ⟨lt_of_le_of_ne hu₀_Icc.1 ?_, lt_of_le_of_ne hu₀_Icc.2 ?_⟩
    · intro h_eq; rw [← h_eq, hψ_a] at hu₀_eq; linarith [hu₀_eq, hM_pos]
    · intro h_eq; rw [h_eq, hψ_b] at hu₀_eq; linarith [hu₀_eq, hM_pos]
  have hu₀_01 : u₀ ∈ Ioo 0 1 := ⟨lt_of_le_of_lt ha.1 hu₀_Ioo.1, lt_of_lt_of_le hu₀_Ioo.2 hb.2⟩
  obtain ⟨δ, hδ_pos, _, hδ_mid⟩ := hloc u₀ hu₀_01
  let h : ℝ := min (δ / 2) (min ((u₀ - a) / 2) ((b - u₀) / 2))
  have hh_pos : 0 < h := lt_min (half_pos hδ_pos)
    (lt_min (half_pos (sub_pos.2 hu₀_Ioo.1)) (half_pos (sub_pos.2 hu₀_Ioo.2)))
  have hh_lt : h < δ := (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  have hh_ua : h ≤ (u₀ - a) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hh_bu : h ≤ (b - u₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hleft_Icc : u₀ - h ∈ Icc a b := ⟨by linarith, by linarith [hu₀_Ioo.2]⟩
  have hright_Icc : u₀ + h ∈ Icc a b := ⟨by linarith [hu₀_Ioo.1], by linarith⟩
  have hmid_ψ : 2 * ψ u₀ ≤ ψ (u₀ - h) + ψ (u₀ + h) := by
    have hmid_φ := hδ_mid h ⟨hh_pos, hh_lt⟩
    dsimp [ψ]
    have hlin_id : (((b - (u₀ - h)) / (b - a)) * φ a + ((u₀ - h - a) / (b - a)) * φ b) +
        (((b - (u₀ + h)) / (b - a)) * φ a + ((u₀ + h - a) / (b - a)) * φ b) =
        2 * (((b - u₀) / (b - a)) * φ a + ((u₀ - a) / (b - a)) * φ b) := by ring
    linarith
  have hleft_le : ψ (u₀ - h) ≤ M := hm_max hleft_Icc
  have hright_lt : ψ (u₀ + h) < M := by
    by_contra! hge
    have hmemK : u₀ + h ∈ K := ⟨hright_Icc, hge⟩
    have hle_sup : u₀ + h ≤ u₀ := le_csSup hK_comp.bddAbove hmemK
    linarith
  linarith

private lemma convexOn_Icc_of_local_midpoint {φ : ℝ → ℝ} (hcont : ContinuousOn φ (Icc 0 1))
    (hloc : ∀ t ∈ Ioo 0 1, ∃ δ > (0 : ℝ),
      Ioo (t - δ) (t + δ) ⊆ Ioo 0 1 ∧ ∀ h ∈ Ioo 0 δ, 2 * φ t ≤ φ (t - h) + φ (t + h)) :
    ConvexOn ℝ (Icc 0 1) φ := by
  refine ⟨convex_Icc 0 1, fun a ha b hb s t hs ht hst ↦ ?_⟩
  simp only [smul_eq_mul]
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact convexOn_Icc_aux hcont hloc ha hb hab hs ht hst
  · rw [← add_mul, hst, one_mul, ← add_mul, hst, one_mul]
  · rw [add_comm (s * a), add_comm (s * φ a)]
    exact convexOn_Icc_aux hcont hloc hb ha hba ht hs (by linarith)

private lemma convexOn_of_locally_convexOn {S : Set E} (hS : Convex ℝ S) {h : E → ℝ}
    (hcont : ContinuousOn h S)
    (hloc : ∀ x ∈ S, ∃ V ∈ 𝓝 x, ConvexOn ℝ V h) : ConvexOn ℝ S h := by
  refine ⟨hS, fun x hx y hy a b ha hb hab ↦ ?_⟩
  rcases eq_or_ne x y with rfl | _
  · rw [← add_smul, hab, one_smul]; simp only [smul_eq_mul]; rw [← add_mul, hab, one_mul]
  let γ : ℝ → E := fun t ↦ (1 - t) • x + t • y
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add (continuous_id.smul
      continuous_const)
  have hγ_mem : ∀ t ∈ Icc 0 1, γ t ∈ S := fun t ht ↦ hS hx hy (sub_nonneg.2 ht.2) ht.1 (by ring)
  have hφ_cont : ContinuousOn (h ∘ γ) (Icc 0 1) :=
    hcont.comp hγ_cont.continuousOn fun t ht ↦ hγ_mem t ht
  have hφ_conv : ConvexOn ℝ (Icc 0 1) (h ∘ γ) := by
    refine convexOn_Icc_of_local_midpoint hφ_cont fun t ht ↦ ?_
    obtain ⟨V, hV, hV_conv⟩ := hloc (γ t) (hγ_mem t (Ioo_subset_Icc_self ht))
    have hpre : γ ⁻¹' V ∈ 𝓝 t := hγ_cont.continuousAt.preimage_mem_nhds hV
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.1 hpre
    let δ : ℝ := min (r / 2) (min t (1 - t))
    have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (lt_min ht.1 (sub_pos.2 ht.2))
    have hδ_t : δ ≤ t := (min_le_right _ _).trans (min_le_left _ _)
    have hδ_1t : δ ≤ 1 - t := (min_le_right _ _).trans (min_le_right _ _)
    have hsub : Ioo (t - δ) (t + δ) ⊆ Ioo 0 1 := fun u hu ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩
    refine ⟨δ, hδ_pos, hsub, fun k hk ↦ ?_⟩
    have hk_lt : k < r := hk.2.trans_le ((min_le_left _ _).trans (half_le_self hr_pos.le))
    have hleft_V : γ (t - k) ∈ V := hr_ball (by
      rw [Metric.mem_ball, Real.dist_eq, show t - k - t = -k by ring, abs_neg, abs_of_pos hk.1]
      exact hk_lt)
    have hright_V : γ (t + k) ∈ V := hr_ball (by
      rw [Metric.mem_ball, Real.dist_eq, show t + k - t = k by ring, abs_of_pos hk.1]
      exact hk_lt)
    have hmid_eq : (1 / 2 : ℝ) • γ (t - k) + (1 / 2 : ℝ) • γ (t + k) = γ t := by
      dsimp [γ]; module
    have hcomb := hV_conv.2 hleft_V hright_V
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [hmid_eq] at hcomb
    simp only [Function.comp_apply, smul_eq_mul] at hcomb ⊢
    linarith
  have h01 := hφ_conv.2 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) ha hb hab
  have hγ0 : γ 0 = x := by simp [γ]
  have hγ1 : γ 1 = y := by simp [γ]
  have hγb : γ (a * 0 + b * 1) = a • x + b • y := by
    have ha_eq : 1 - b = a := by linarith
    simp only [mul_zero, mul_one, zero_add, γ, ha_eq]
  simp only [Function.comp_apply, smul_eq_mul, hγ0, hγ1, hγb] at h01 ⊢
  exact h01

/-- On any compact convex set `D ⊆ O` (where `O` is open and `f` is continuous and upper-`C²`),
there exist an open convex neighborhood `U` with `D ⊆ U ⊆ O` and a uniform constant `ρ > 0` such
that `-f + (ρ / 2)‖·‖²` is convex on `U` (`Twostage.tex:133`). -/
theorem exists_uniform_rho_of_isUpperC2On {f : E → ℝ} {O D : Set E}
    (hO : IsOpen O) (hD_ne : D.Nonempty) (hD_conv : Convex ℝ D) (hD_comp : IsCompact D)
    (hDO : D ⊆ O) (hf_cont : ∀ x ∈ O, ContinuousAt f x) (hf_c2 : IsUpperC2On f O) :
    ∃ U : Set E, IsOpen U ∧ Convex ℝ U ∧ D ⊆ U ∧ U ⊆ O ∧
      ∃ ρ > (0 : ℝ), ConvexOn ℝ U (fun x ↦ -f x + (ρ / 2) * ‖x‖ ^ 2) := by
  have hex : ∀ x : D, ∃ (r ρ : ℝ), 0 < r ∧ 0 < ρ ∧ Metric.ball x.1 (2 * r) ⊆ O ∧
      ConvexOn ℝ (Metric.ball x.1 (2 * r)) (fun z ↦ -f z + (ρ / 2) * ‖z‖ ^ 2) := by
    intro x
    obtain ⟨V, hV, _, ρ, hρ, hconv⟩ := hf_c2 x.1 (hDO x.2)
    obtain ⟨s, hs, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hV (hO.mem_nhds (hDO x.2)))
    refine ⟨s / 2, ρ, half_pos hs, hρ, ?_, ?_⟩
    · rw [show 2 * (s / 2) = s by ring]
      exact fun y hy ↦ (hball hy).2
    · rw [show 2 * (s / 2) = s by ring]
      exact hconv.subset (fun y hy ↦ (hball hy).1) (convex_ball x.1 s)
  choose r ρ hr_pos hρ_pos hball_O hball_conv using hex
  have hcover : D ⊆ ⋃ x : D, Metric.ball x.1 (r x) := fun x hx ↦
    Set.mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self (hr_pos ⟨x, hx⟩)⟩
  obtain ⟨S, hS_cov⟩ := hD_comp.elim_finite_subcover
    (fun x : D ↦ Metric.ball x.1 (r x)) (fun _ ↦ Metric.isOpen_ball) hcover
  have hS_ne : S.Nonempty := by
    obtain ⟨d₀, hd₀⟩ := hD_ne
    obtain ⟨u, hu, _⟩ := Set.mem_iUnion₂.1 (hS_cov hd₀)
    exact ⟨u, hu⟩
  let r₀ : ℝ := S.inf' hS_ne r
  have hr₀_pos : 0 < r₀ := (Finset.lt_inf'_iff hS_ne).2 fun u _ ↦ hr_pos u
  let ρ₀ : ℝ := S.sup' hS_ne ρ
  have hρ₀_pos : 0 < ρ₀ := lt_of_lt_of_le (hρ_pos hS_ne.choose) (Finset.le_sup' ρ hS_ne.choose_spec)
  let U : Set E := {y : E | Metric.infDist y D < r₀}
  have hU_open : IsOpen U := isOpen_lt (Metric.continuous_infDist_pt D) continuous_const
  have hU_conv : Convex ℝ U := by
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    obtain ⟨d₁, hd₁, hdist₁⟩ := (Metric.infDist_lt_iff hD_ne).1 hy₁
    obtain ⟨d₂, hd₂, hdist₂⟩ := (Metric.infDist_lt_iff hD_ne).1 hy₂
    have hd_mem : a • d₁ + b • d₂ ∈ D := hD_conv hd₁ hd₂ ha hb hab
    have htri : dist (a • y₁ + b • y₂) (a • d₁ + b • d₂) < r₀ := by
      rw [dist_eq_norm, show (a • y₁ + b • y₂) - (a • d₁ + b • d₂) =
        a • (y₁ - d₁) + b • (y₂ - d₂) by module]
      calc ‖a • (y₁ - d₁) + b • (y₂ - d₂)‖
          ≤ ‖a • (y₁ - d₁)‖ + ‖b • (y₂ - d₂)‖ := norm_add_le _ _
        _ = a * dist y₁ d₁ + b * dist y₂ d₂ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, dist_eq_norm,
              dist_eq_norm]
        _ < a * r₀ + b * r₀ := by
            rcases eq_or_lt_of_le ha with rfl | ha_pos
            · rw [zero_add] at hab; subst hab; linarith
            · rcases eq_or_lt_of_le hb with rfl | hb_pos
              · rw [add_zero] at hab; subst hab; linarith
              · exact add_lt_add (mul_lt_mul_of_pos_left hdist₁ ha_pos)
                  (mul_lt_mul_of_pos_left hdist₂ hb_pos)
        _ = r₀ := by rw [← add_mul, hab, one_mul]
    exact (Metric.infDist_lt_iff hD_ne).2 ⟨_, hd_mem, htri⟩
  have hDU : D ⊆ U := fun y hy ↦ by
    change Metric.infDist y D < r₀
    rw [Metric.infDist_zero_of_mem hy]
    exact hr₀_pos
  have hU_sub_ball : ∀ y ∈ U, ∃ u ∈ S, y ∈ Metric.ball u.1 (2 * r u) := by
    intro y hy
    obtain ⟨d, hd, hdist⟩ := (Metric.infDist_lt_iff hD_ne).1 hy
    obtain ⟨u, huS, hdu⟩ := Set.mem_iUnion₂.1 (hS_cov hd)
    refine ⟨u, huS, Metric.mem_ball.2 ?_⟩
    have hr₀_le : r₀ ≤ r u := Finset.inf'_le r huS
    have hdu' : dist d u.1 < r u := Metric.mem_ball.1 hdu
    linarith [dist_triangle y d u.1]
  have hUO : U ⊆ O := fun y hy ↦ by
    obtain ⟨u, _, hyu⟩ := hU_sub_ball y hy
    exact hball_O u hyu
  have hcont_U : ContinuousOn (fun x ↦ -f x + (ρ₀ / 2) * ‖x‖ ^ 2) U := fun y hy ↦
    ((hf_cont y (hUO hy)).neg.add (continuous_const.mul
      (continuous_norm.pow 2)).continuousAt).continuousWithinAt
  have hloc_U : ∀ y ∈ U, ∃ V ∈ 𝓝 y, ConvexOn ℝ V (fun x ↦ -f x + (ρ₀ / 2) * ‖x‖ ^ 2) := by
    intro y hy
    obtain ⟨u, huS, hyu⟩ := hU_sub_ball y hy
    refine ⟨Metric.ball u.1 (2 * r u), Metric.isOpen_ball.mem_nhds hyu, ?_⟩
    have hρ_le : ρ u ≤ ρ₀ := Finset.le_sup' ρ huS
    have hadd : (fun z ↦ -f z + (ρ₀ / 2) * ‖z‖ ^ 2) =
        (fun z ↦ (-f z + (ρ u / 2) * ‖z‖ ^ 2) + ((ρ₀ - ρ u) / 2) * ‖z‖ ^ 2) := by
      ext z; ring
    rw [hadd]
    exact (hball_conv u).add (convexOn_smul_norm_sq (convex_ball u.1 (2 * r u)) (by linarith))
  exact ⟨U, hU_open, hU_conv, hDU, hUO, ρ₀, hρ₀_pos, convexOn_of_locally_convexOn hU_conv hcont_U
    hloc_U⟩

/-- On an open convex set `U` where `f` is locally Lipschitz and `-f + (ρ / 2)‖·‖²` is convex,
`f` satisfies the upper-`C²` quadratic subgradient bound (`eqn:uppc2-def`). -/
theorem upperC2_subgradient_bound [CompleteSpace E] {f : E → ℝ} {U : Set E} {ρ : ℝ}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (hlip : ∀ x ∈ U, IsLocallyLipschitzAt f x)
    (hconv : ConvexOn ℝ U (fun x ↦ -f x + (ρ / 2) * ‖x‖ ^ 2)) :
    ∀ x ∈ U, ∀ y ∈ U, ∀ g ∈ clarkeGradSubdiff f x,
      f y - f x - ⟪g, y - x⟫_ℝ ≤ (ρ / 2) * ‖y - x‖ ^ 2 := by
  have hsub : (fun x : E ↦ (-f) x - ((-ρ) / 2) * ‖x‖ ^ 2) =
      fun x ↦ -f x + (ρ / 2) * ‖x‖ ^ 2 := by ext x; dsimp; ring
  have hsc : IsClarkeStronglyConcaveOn U (-ρ) f := by
    rw [isClarkeStronglyConcaveOn_iff,
      isClarkeStronglyConvexOn_iff_convexOn_sub_sq hU_open hU_conv
        (fun x hx ↦ (hlip x hx).neg), hsub]
    exact hconv
  intro x hx y hy g hg
  have hle := (isClarkeStronglyConcaveOn_iff_forall.1 hsc) x hx y hy g hg
  linarith

end UpperC2Inner

section UpperC2ConvRegBasic

/-- Quadratic convexification `F(x) = -f(x) + (σ / 2)‖x‖²` on `D`, extended by `+∞` outside `D`
(`def:F`, `Algorithm_local.tex:10-15`). -/
noncomputable def upperC2ConvReg (f : E → ℝ) (D : Set E) (σ : ℝ) (x : E) : EReal := by
  classical exact if x ∈ D then ((-f x + (σ / 2) * ‖x‖ ^ 2 : ℝ) : EReal) else ⊤

lemma upperC2ConvReg_def (f : E → ℝ) (D : Set E) (σ : ℝ) (x : E) :
    upperC2ConvReg f D σ x =
      (by classical exact if x ∈ D then ((-f x + (σ / 2) * ‖x‖ ^ 2 : ℝ) : EReal) else ⊤) := rfl

@[simp, grind =]
theorem upperC2ConvReg_of_mem {f : E → ℝ} {D : Set E} {σ : ℝ} {x : E} (hx : x ∈ D) :
    upperC2ConvReg f D σ x = ((-f x + (σ / 2) * ‖x‖ ^ 2 : ℝ) : EReal) := by
  classical simp [upperC2ConvReg, hx]

@[simp, grind =]
theorem upperC2ConvReg_of_notMem {f : E → ℝ} {D : Set E} {σ : ℝ} {x : E} (hx : x ∉ D) :
    upperC2ConvReg f D σ x = ⊤ := by
  classical simp [upperC2ConvReg, hx]

@[simp]
theorem upperC2ConvReg_ne_bot (f : E → ℝ) (D : Set E) (σ : ℝ) (x : E) :
    upperC2ConvReg f D σ x ≠ ⊥ := by
  by_cases hx : x ∈ D
  · rw [upperC2ConvReg_of_mem hx]; exact EReal.coe_ne_bot _
  · simp [hx]

theorem isProperPotential_upperC2ConvReg (f : E → ℝ) {D : Set E} (hD : D.Nonempty) (σ : ℝ) :
    IsProperPotential (upperC2ConvReg f D σ) := by
  refine ⟨upperC2ConvReg_ne_bot f D σ, ?_⟩
  obtain ⟨x₀, hx₀⟩ := hD
  refine ⟨x₀, ?_⟩
  rw [upperC2ConvReg_of_mem hx₀]
  exact EReal.coe_ne_top _

theorem lowerSemicontinuous_upperC2ConvReg {f : E → ℝ} {D : Set E} {σ : ℝ}
    (hD_closed : IsClosed D) (hf_cont : ContinuousOn f D) :
    LowerSemicontinuous (upperC2ConvReg f D σ) := by
  let g : E → ℝ := fun x ↦ -f x + (σ / 2) * ‖x‖ ^ 2
  have hg_cont : ContinuousOn g D :=
    hf_cont.neg.add (continuous_const.mul (continuous_norm.pow 2)).continuousOn
  have heq : upperC2ConvReg f D σ =
      fun x ↦ ((g x : ℝ) : EReal) + charIndicator D x := by
    ext x; by_cases hx : x ∈ D
    · simp [hx, g]
    · simp [hx, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
  rw [heq, lowerSemicontinuous_iff_isClosed_preimage]
  intro r
  induction r with
  | bot =>
    have hbot : (fun x ↦ ((g x : ℝ) : EReal) + charIndicator D x) ⁻¹' Iic ⊥ = ∅ := by
      ext x; by_cases hx : x ∈ D <;> simp [hx, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
    rw [hbot]; exact isClosed_empty
  | top =>
    have htop : (fun x ↦ ((g x : ℝ) : EReal) + charIndicator D x) ⁻¹' Iic ⊤ = Set.univ := by
      ext x; simp
    rw [htop]; exact isClosed_univ
  | coe c =>
    have hset : (fun x ↦ ((g x : ℝ) : EReal) + charIndicator D x) ⁻¹' Iic (c : EReal) =
        D ∩ (D ∩ g ⁻¹' Iic c) := by
      ext x; by_cases hx : x ∈ D
      · simp [hx]
      · simp [hx, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
    rw [hset]
    exact hD_closed.inter (hg_cont.preimage_isClosed_of_isClosed hD_closed isClosed_Iic)

end UpperC2ConvRegBasic

section UpperC2ConvRegConvex

variable [NormedSpace ℝ E]

theorem convex_epigraph_upperC2ConvReg {f : E → ℝ} {D : Set E} {σ : ℝ}
    (hconv : ConvexOn ℝ D (fun x ↦ -f x + (σ / 2) * ‖x‖ ^ 2)) :
    Convex ℝ {p : E × ℝ | upperC2ConvReg f D σ p.1 ≤ (p.2 : EReal)} := by
  classical
  rw [show {p : E × ℝ | upperC2ConvReg f D σ p.1 ≤ (p.2 : EReal)} =
      {p : E × ℝ | (if p.1 ∈ D then ((-f p.1 + (σ / 2) * ‖p.1‖ ^ 2 : ℝ) : EReal) else ⊤) ≤
        (p.2 : EReal)} from by ext p; simp [upperC2ConvReg]]
  exact TauCeti.convexOn_iff_convex_epigraph_ite.1 hconv

end UpperC2ConvRegConvex

section UpperC2ConvRegDuality

variable [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem isStronglyConvexWith_upperC2ConvReg {f : E → ℝ} {D : Set E} {ρ σ : ℝ}
    (hconv : ConvexOn ℝ D (fun x ↦ -f x + (ρ / 2) * ‖x‖ ^ 2)) :
    IsStronglyConvexWith (σ - ρ) (upperC2ConvReg f D σ) := by
  rw [isStronglyConvexWith_iff_strongConvexOn (upperC2ConvReg_ne_bot f D σ)]
  have hdom : {x : E | upperC2ConvReg f D σ x ≠ ⊤} = D := by
    ext x; by_cases hx : x ∈ D
    · simp only [Set.mem_ofPred_eq, upperC2ConvReg_of_mem hx, ne_eq, EReal.coe_ne_top,
        not_false_eq_true, hx]
    · simp [hx]
  rw [hdom, strongConvexOn_iff_convex]
  refine hconv.congr fun x hx ↦ ?_
  rw [upperC2ConvReg_of_mem hx, EReal.toReal_coe]
  ring

/-- Subdifferential inclusion `-g + σ • x ∈ ∂F(x)` (`Algorithm_local.tex:16`). -/
theorem neg_add_smul_mem_subdifferential_upperC2ConvReg
    {f : E → ℝ} {U D : Set E} {ρ σ : ℝ} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (hDU : D ⊆ U) (hlip : ∀ x ∈ U, IsLocallyLipschitzAt f x)
    (hconv : ConvexOn ℝ U (fun x ↦ -f x + (ρ / 2) * ‖x‖ ^ 2)) (hρσ : ρ ≤ σ)
    {x g : E} (hx : x ∈ D) (hg : g ∈ clarkeGradSubdiff f x) :
    -g + σ • x ∈ TauCeti.subdifferential (innerₗ E) (upperC2ConvReg f D σ) x := by
  classical
  have heq : upperC2ConvReg f D σ =
      fun z ↦ if z ∈ D then ((-f z + (σ / 2) * ‖z‖ ^ 2 : ℝ) : EReal) else ⊤ := rfl
  rw [heq, TauCeti.mem_subdifferential_ite_iff (innerₗ E) hx]
  intro y hy
  have hbound := upperC2_subgradient_bound hU_open hU_conv hlip hconv x (hDU hx) y (hDU hy) g hg
  have hle_σ : f y - f x - ⟪g, y - x⟫_ℝ ≤ (σ / 2) * ‖y - x‖ ^ 2 :=
    hbound.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  have hnorm_id : ‖y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, y - x⟫_ℝ + ‖y - x‖ ^ 2 := by
    simpa [add_sub_cancel] using norm_add_sq_real x (y - x)
  have hσ_norm : (σ / 2) * ‖y‖ ^ 2 =
      (σ / 2) * ‖x‖ ^ 2 + σ * ⟪x, y - x⟫_ℝ + (σ / 2) * ‖y - x‖ ^ 2 := by
    calc (σ / 2) * ‖y‖ ^ 2 = (σ / 2) * (‖x‖ ^ 2 + 2 * ⟪x, y - x⟫_ℝ + ‖y - x‖ ^ 2) := by
          rw [hnorm_id]
      _ = (σ / 2) * ‖x‖ ^ 2 + σ * ⟪x, y - x⟫_ℝ + (σ / 2) * ‖y - x‖ ^ 2 := by ring
  have hinner : innerₗ E (y - x) (-g + σ • x) = -⟪g, y - x⟫_ℝ + σ * ⟪x, y - x⟫_ℝ := by
    rw [innerₗ_apply_apply, inner_add_right, inner_neg_right, real_inner_smul_right,
      real_inner_comm (y - x) g, real_inner_comm (y - x) x]
  rw [hinner]
  linarith [hle_σ, hσ_norm]

theorem upperC2ConvReg_fenchelConjugate_ne_top {f : E → ℝ} {D : Set E} {ρ σ : ℝ}
    (hD_ne : D.Nonempty) (hD_closed : IsClosed D) (hf_cont : ContinuousOn f D)
    (hconv : ConvexOn ℝ D (fun x ↦ -f x + (ρ / 2) * ‖x‖ ^ 2)) (hρσ : ρ < σ) (y : E) :
    TauCeti.fenchelConjugate (innerₗ E) (upperC2ConvReg f D σ) y ≠ ⊤ := by
  have hσ_conv : ConvexOn ℝ D (fun x ↦ -f x + (σ / 2) * ‖x‖ ^ 2) := by
    have heq : (fun x : E ↦ -f x + (σ / 2) * ‖x‖ ^ 2) =
        fun x ↦ (-f x + (ρ / 2) * ‖x‖ ^ 2) + ((σ - ρ) / 2) * ‖x‖ ^ 2 := by ext x; ring
    rw [heq]
    exact hconv.add (convexOn_smul_norm_sq hconv.1 (by linarith))
  exact (isStronglyConvexWith_fenchelConjugate_gradient_spec
    (isProperPotential_upperC2ConvReg f hD_ne σ)
    (convex_epigraph_upperC2ConvReg hσ_conv)
    (lowerSemicontinuous_upperC2ConvReg hD_closed hf_cont)
    (sub_pos.2 hρσ) (isStronglyConvexWith_upperC2ConvReg hconv)).1 y

/-- Fenchel–Young equality for `F = upperC2ConvReg f D σ` at `-g + σ • x`. -/
theorem upperC2ConvReg_fenchelConjugate_add_eq
    {f : E → ℝ} {U D : Set E} {ρ σ : ℝ} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (hDU : D ⊆ U) (hlip : ∀ x ∈ U, IsLocallyLipschitzAt f x)
    (hconv : ConvexOn ℝ U (fun x ↦ -f x + (ρ / 2) * ‖x‖ ^ 2)) (hρσ : ρ ≤ σ)
    {x g : E} (hx : x ∈ D) (hg : g ∈ clarkeGradSubdiff f x) :
    upperC2ConvReg f D σ x +
      TauCeti.fenchelConjugate (innerₗ E) (upperC2ConvReg f D σ) (-g + σ • x) =
        ((⟪x, -g + σ • x⟫_ℝ : ℝ) : EReal) :=
  (TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq (innerₗ E)).1
    (neg_add_smul_mem_subdifferential_upperC2ConvReg hU_open hU_conv hDU hlip hconv hρσ hx hg)

end UpperC2ConvRegDuality

end UpperC2

end

end Papers.arxiv_2310_19286
