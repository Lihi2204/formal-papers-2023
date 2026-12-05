module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hassan Abdelraouf, Eric Feron, and Jeff Shamma,
"Algebraic Lyapunov Functions for Homogeneous Dynamic Systems", arXiv:2303.02185 (v1),
https://arxiv.org/abs/2303.02185. Original paper copyright (c) 2023 Hassan Abdelraouf, Eric Feron,
and Jeff Shamma, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors or copyright holders is implied. See
Papers/arxiv-2303.02185/README.md. -/

public import PaperLib.Geometry.Convex.StarBody
public import Papers.arxiv_2303_02185.InvariantPolySet

/-!
# Star-Convex Radial Root Unicity and Algebraic Lyapunov Function Construction

This module formalizes the unicity condition, star-convex / star-body equivalence, norm sandwich
bounds, and global continuity of the algebraic Lyapunov function $\tau(x)$ from Section 4
(*Contribution: Algebraic Lyapunov functions*) of Hassan Abdelraouf, Eric Feron, and Jeff Shamma,
*"Algebraic Lyapunov Functions for Homogeneous Dynamic Systems"*, `arXiv:2303.02185v1` (`main.tex`,
lines 95–101):

1. **Unicity condition and star-convex / star-body geometry (`IsStarRadialRoot`)**:
   - `IsStarRadialRoot p P` states that $P(0) < 0$, for every nonzero $x \in \mathbb{R}^\sigma$
     there is a unique $c > 0$ solving $\tilde{P}(x, c) = 0$, and the sublevel set
     $\{x \mid P(x) \le 0\}$ is characterized by $c \le 1$.
   - `inner_euclideanGrad_self_pos_of_starConvex`, `isStarRadialRoot_of_starConvex`, and
     `isStarRadialRoot_iff_starConvex` establish the equivalence between `IsStarRadialRoot` and
     star-convexity of `polySublevelSet P` about the origin together with $P(0) < 0$, boundedness,
     and radial transversality $\langle \nabla P(y), y \rangle \ne 0$ on $\{P = 0\}$.
   - `isStarBody_polySublevelSet` and `algebraicLyapunovFun_eq_inv_radialFun` prove that
     `polySublevelSet P` is a star body (`Convex.IsStarBody`) whose radial function satisfies
     $\tau(x) = \rho_{\{P \le 0\}}(x)^{-1}$ for $x \ne 0$.
2. **Definition and basic properties of `algebraicLyapunovFun`**:
   - `algebraicLyapunovFun p P` defines $\tau(x) = \inf \{c > 0 \mid \tilde{P}(x, c) = 0\}$ for
     $x \ne 0$ and $\tau(0) = 0$, satisfying strict positivity off $0$, degree-$1$ positive
     homogeneity (`IsStarRadialRoot.algebraicLyapunovFun_smul`), sublevel and level-set
     equivalences (`algebraicLyapunovFun_le_one_iff`, `algebraicLyapunovFun_eq_one_iff`,
     `algebraicLyapunovFun_lt_one_iff`, `algebraicLyapunovFun_le_iff`), linear norm sandwich
     bounds (`exists_norm_bounds_algebraicLyapunovFun`), and global continuity
     (`continuous_algebraicLyapunovFun`).

## Main declarations

* `IsStarRadialRoot`, `isStarRadialRoot_def`, `isStarRadialRoot_iff`,
  `IsStarRadialRoot.starConvex_polySublevelSet`,
  `inner_euclideanGrad_self_pos_of_starConvex`, `isStarRadialRoot_of_starConvex`,
  `isStarRadialRoot_iff_starConvex`.
* `algebraicLyapunovFun`, `algebraicLyapunovFun_def`, `algebraicLyapunovFun_zero`,
  `IsStarRadialRoot.evalHomogenize_algebraicLyapunovFun_eq_zero`,
  `IsStarRadialRoot.algebraicLyapunovFun_pos`, `IsStarRadialRoot.algebraicLyapunovFun_smul`,
  `IsStarRadialRoot.algebraicLyapunovFun_le_one_iff`,
  `IsStarRadialRoot.algebraicLyapunovFun_eq_one_iff`,
  `IsStarRadialRoot.algebraicLyapunovFun_lt_one_iff`,
  `exists_norm_bounds_algebraicLyapunovFun`, `continuous_algebraicLyapunovFun`,
  `algebraicLyapunovFun_eq_inv_radialFun`, `isStarBody_polySublevelSet`.

## Source correspondence

* Section 4 (*Unicity condition and star-convexity*, `main.tex` lines 95–98):
  `IsStarRadialRoot`, `IsStarRadialRoot.starConvex_polySublevelSet`,
  `inner_euclideanGrad_self_pos_of_starConvex`, `isStarRadialRoot_of_starConvex`,
  `isStarRadialRoot_iff_starConvex`, `isStarBody_polySublevelSet`,
  `algebraicLyapunovFun_eq_inv_radialFun`.
* Section 4 (*Definition and homogeneity of $\tau(x)$*, `main.tex` lines 95–101):
  `algebraicLyapunovFun`, `IsStarRadialRoot.algebraicLyapunovFun_smul`,
  `IsStarRadialRoot.algebraicLyapunovFun_le_one_iff`,
  `IsStarRadialRoot.algebraicLyapunovFun_eq_one_iff`,
  `IsStarRadialRoot.algebraicLyapunovFun_lt_one_iff`,
  `exists_norm_bounds_algebraicLyapunovFun`, `continuous_algebraicLyapunovFun`.
-/

public section

namespace Papers.arxiv_2303_02185

open Filter Metric Set Topology
open scoped RealInnerProductSpace

/-! ### Private 1D calculus helpers -/

private lemma exists_pos_sign_around_root {g : ℝ → ℝ} {c₀ d : ℝ}
    (hg : HasDerivAt g d c₀) (hg0 : g c₀ = 0) (hd : d < 0) :
    ∃ δ > 0, (∀ s ∈ Ioo (c₀ - δ) c₀, 0 < g s) ∧ (∀ s ∈ Ioo c₀ (c₀ + δ), g s < 0) := by
  have htend : Tendsto (slope g c₀) (𝓝[≠] c₀) (𝓝 d) := hasDerivAt_iff_tendsto_slope.mp hg
  have hev : ∀ᶠ s in 𝓝[≠] c₀, slope g c₀ s < 0 := htend.eventually (Iio_mem_nhds hd)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  refine ⟨δ, hδ, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · have hdist : dist s c₀ < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs.2)]; linarith [hs.1]
    have hsl : g s / (s - c₀) < 0 := by
      simpa only [slope_def_field, hg0, sub_zero] using hball hdist (ne_of_lt hs.2)
    have hpos : 0 * (s - c₀) < g s := (div_lt_iff_of_neg (sub_neg.mpr hs.2)).mp hsl
    linarith
  · have hdist : dist s c₀ < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]; linarith [hs.2]
    have hsl : g s / (s - c₀) < 0 := by
      simpa only [slope_def_field, hg0, sub_zero] using hball hdist (ne_of_gt hs.1)
    have hneg : g s < 0 * (s - c₀) := (div_lt_iff₀ (sub_pos.mpr hs.1)).mp hsl
    linarith

private lemma hasDerivAt_eval_inv_smul {σ : Type*} [Fintype σ]
    (P : MvPolynomial σ ℝ) (x : EuclideanSpace ℝ σ) {c : ℝ} (hc : c ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ MvPolynomial.eval (s⁻¹ • x) P)
      (-c⁻¹ * ⟪P.euclideanGrad (c⁻¹ • x), c⁻¹ • x⟫) c := by
  have hcurve : HasDerivAt (fun s : ℝ ↦ s⁻¹ • x) (-(c ^ 2)⁻¹ • x) c :=
    (hasDerivAt_inv hc).smul_const x
  have hcomp := hasDerivAt_eval_euclidean_comp P hcurve
  refine hcomp.congr_deriv ?_
  have hvec : -(c ^ 2)⁻¹ • x = (-c⁻¹) • (c⁻¹ • x) := by
    rw [smul_smul]; congr 1; field_simp [hc]
  rw [hvec, real_inner_smul_right]

/-! ### 1. Unicity Condition (`IsStarRadialRoot`) and Star-Convex / Star-Body Geometry -/

section UnicityCondition

variable {σ : Type*}

/-- **Radial root unicity condition**: $P(0) < 0$, every nonzero ray $x \ne 0$ admits a unique
positive root $c > 0$ of $\tilde{P}(x, c) = 0$, and the sublevel set $\{x \mid P(x) \le 0\}$ is
characterized by $c \le 1$. -/
def IsStarRadialRoot (p : ℕ) (P : MvPolynomial σ ℝ) : Prop :=
  MvPolynomial.eval (0 : EuclideanSpace ℝ σ) P < 0 ∧
    (∀ x : EuclideanSpace ℝ σ, x ≠ 0 → ∃! c : ℝ, 0 < c ∧ evalHomogenize p P x c = 0) ∧
    polySublevelSet P =
      {x : EuclideanSpace ℝ σ | ∀ c : ℝ, 0 < c → evalHomogenize p P x c = 0 → c ≤ 1}

/-- Definitional formula for `IsStarRadialRoot`. -/
theorem isStarRadialRoot_def (p : ℕ) (P : MvPolynomial σ ℝ) :
    IsStarRadialRoot p P =
      (MvPolynomial.eval (0 : EuclideanSpace ℝ σ) P < 0 ∧
        (∀ x : EuclideanSpace ℝ σ, x ≠ 0 → ∃! c : ℝ, 0 < c ∧ evalHomogenize p P x c = 0) ∧
        polySublevelSet P =
          {x : EuclideanSpace ℝ σ | ∀ c : ℝ, 0 < c → evalHomogenize p P x c = 0 → c ≤ 1}) := by
  unfold IsStarRadialRoot; rfl

@[simp, grind =]
theorem isStarRadialRoot_iff {p : ℕ} {P : MvPolynomial σ ℝ} :
    IsStarRadialRoot p P ↔
      MvPolynomial.eval (0 : EuclideanSpace ℝ σ) P < 0 ∧
        (∀ x : EuclideanSpace ℝ σ, x ≠ 0 → ∃! c : ℝ, 0 < c ∧ evalHomogenize p P x c = 0) ∧
        polySublevelSet P =
          {x : EuclideanSpace ℝ σ | ∀ c : ℝ, 0 < c → evalHomogenize p P x c = 0 → c ≤ 1} := by
  unfold IsStarRadialRoot; rfl

theorem IsStarRadialRoot.eval_zero_lt {p : ℕ} {P : MvPolynomial σ ℝ} (h : IsStarRadialRoot p P) :
    MvPolynomial.eval (0 : EuclideanSpace ℝ σ) P < 0 := h.1

theorem IsStarRadialRoot.zero_mem_polySublevelSet {p : ℕ} {P : MvPolynomial σ ℝ}
    (h : IsStarRadialRoot p P) : (0 : EuclideanSpace ℝ σ) ∈ polySublevelSet P :=
  mem_polySublevelSet_iff.mpr h.1.le

theorem IsStarRadialRoot.existsUnique_pos_root {p : ℕ} {P : MvPolynomial σ ℝ}
    (h : IsStarRadialRoot p P) {x : EuclideanSpace ℝ σ} (hx : x ≠ 0) :
    ∃! c : ℝ, 0 < c ∧ evalHomogenize p P x c = 0 := h.2.1 x hx

theorem IsStarRadialRoot.polySublevelSet_eq {p : ℕ} {P : MvPolynomial σ ℝ}
    (h : IsStarRadialRoot p P) :
    polySublevelSet P =
      {x : EuclideanSpace ℝ σ | ∀ c : ℝ, 0 < c → evalHomogenize p P x c = 0 → c ≤ 1} := h.2.2

theorem IsStarRadialRoot.mem_polySublevelSet_iff {p : ℕ} {P : MvPolynomial σ ℝ}
    (h : IsStarRadialRoot p P) {x : EuclideanSpace ℝ σ} :
    x ∈ polySublevelSet P ↔ ∀ c : ℝ, 0 < c → evalHomogenize p P x c = 0 → c ≤ 1 := by
  rw [h.polySublevelSet_eq]; rfl

/-- Any polynomial satisfying `IsStarRadialRoot p P` has a sublevel set `polySublevelSet P` that
is star-convex about the origin `0`. -/
theorem IsStarRadialRoot.starConvex_polySublevelSet {p : ℕ} {P : MvPolynomial σ ℝ}
    (h : IsStarRadialRoot p P) :
    StarConvex ℝ (0 : EuclideanSpace ℝ σ) (polySublevelSet P) := by
  rw [starConvex_zero_iff]
  intro x hx a ha0 ha1
  rcases eq_or_lt_of_le ha0 with rfl | ha_pos
  · simpa only [zero_smul] using h.zero_mem_polySublevelSet
  · by_cases hx0 : x = 0
    · subst hx0; simpa only [smul_zero] using h.zero_mem_polySublevelSet
    · rw [h.mem_polySublevelSet_iff] at hx ⊢
      intro c hc hroot
      have hscaled : evalHomogenize p P x (a⁻¹ * c) = 0 := by
        have h1 : evalHomogenize p P (a • x) (a * (a⁻¹ * c)) = 0 := by
          rwa [mul_inv_cancel_left₀ ha_pos.ne']
        rw [evalHomogenize_smul, mul_eq_zero] at h1
        exact h1.resolve_left (pow_ne_zero p ha_pos.ne')
      have hle : a⁻¹ * c ≤ 1 := hx (a⁻¹ * c) (mul_pos (inv_pos.mpr ha_pos) hc) hscaled
      have hc_le_a : c ≤ a := by simpa only [mul_one] using (inv_mul_le_iff₀ ha_pos).mp hle
      exact hc_le_a.trans ha1

/-- If `polySublevelSet P` is star-convex about `0` and `y ∈ polyZeroSet P` satisfies radial
transversality `⟪P.euclideanGrad y, y⟫ ≠ 0`, then `0 < ⟪P.euclideanGrad y, y⟫`. -/
theorem inner_euclideanGrad_self_pos_of_starConvex [Fintype σ] {P : MvPolynomial σ ℝ}
    (hstar : StarConvex ℝ (0 : EuclideanSpace ℝ σ) (polySublevelSet P))
    {y : EuclideanSpace ℝ σ} (hy : y ∈ polyZeroSet P)
    (hrad : ⟪P.euclideanGrad y, y⟫ ≠ 0) :
    0 < ⟪P.euclideanGrad y, y⟫ := by
  have hy_sub : y ∈ polySublevelSet P := polyZeroSet_subset_polySublevelSet P hy
  have hy0 : MvPolynomial.eval y P = 0 := mem_polyZeroSet_iff.mp hy
  let g : ℝ → ℝ := fun t ↦ MvPolynomial.eval (t • y) P
  have hg_le : ∀ t ∈ Icc (0 : ℝ) 1, g t ≤ 0 := fun t ht ↦
    mem_polySublevelSet_iff.mp (hstar.smul_mem hy_sub ht.1 ht.2)
  have hd : HasDerivWithinAt g ⟪P.euclideanGrad y, y⟫ (Icc 0 1) 1 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t • y) ((1 : ℝ) • y) 1 :=
      (hasDerivAt_id (1 : ℝ)).smul_const y
    rw [one_smul] at h1
    simpa only [g, one_smul] using (hasDerivAt_eval_euclidean_comp P h1).hasDerivWithinAt
  have hdiff : Icc (0 : ℝ) 1 \ {1} = Ico (0 : ℝ) 1 := by
    ext t; simp only [Set.mem_sdiff, mem_Icc, mem_singleton_iff, mem_Ico]
    exact ⟨fun ⟨⟨h0, h1⟩, hne⟩ ↦ ⟨h0, lt_of_le_of_ne h1 hne⟩, fun ⟨h0, h1⟩ ↦ ⟨⟨h0, h1.le⟩, h1.ne⟩⟩
  have hne : (𝓝[Icc (0 : ℝ) 1 \ {1}] 1).NeBot := by
    rw [hdiff, nhdsWithin_Ico_eq_nhdsLT zero_lt_one]; infer_instance
  have htend : Tendsto (slope g 1) (𝓝[Icc (0 : ℝ) 1 \ {1}] 1) (𝓝 ⟪P.euclideanGrad y, y⟫) :=
    hasDerivWithinAt_iff_tendsto_slope.mp hd
  have hnonneg : 0 ≤ ⟪P.euclideanGrad y, y⟫ :=
    ge_of_tendsto htend <| eventually_nhdsWithin_of_forall fun t ht ↦ by
      rw [hdiff] at ht
      rw [slope_def_field]
      have hg1 : g 1 = 0 := by simp [g, hy0]
      exact div_nonneg_of_nonpos (by linarith [hg_le t ⟨ht.1, ht.2.le⟩]) (sub_nonpos.mpr ht.2.le)
  exact lt_of_le_of_ne hnonneg hrad.symm

/-- **Star-convexity implies unique radial roots**: if `P.totalDegree ≤ p`, `P(0) < 0`,
`polySublevelSet P` is star-convex about `0` and bounded, and `⟪∇P(y), y⟫ ≠ 0` on `{P = 0}`, then
`IsStarRadialRoot p P` holds. -/
theorem isStarRadialRoot_of_starConvex [Fintype σ] {p : ℕ} {P : MvPolynomial σ ℝ}
    (hP : P.totalDegree ≤ p) (h0 : MvPolynomial.eval (0 : EuclideanSpace ℝ σ) P < 0)
    (hstar : StarConvex ℝ (0 : EuclideanSpace ℝ σ) (polySublevelSet P))
    (hbdd : Bornology.IsBounded (polySublevelSet P))
    (hrad : ∀ y ∈ polyZeroSet P, ⟪P.euclideanGrad y, y⟫ ≠ 0) :
    IsStarRadialRoot p P := by
  have hray : ∀ x : EuclideanSpace ℝ σ, x ≠ 0 →
      ∃ c₀ > 0, (∀ c : ℝ, 0 < c →
        (c < c₀ → 0 < MvPolynomial.eval (c⁻¹ • x) P) ∧
        (c = c₀ → MvPolynomial.eval (c⁻¹ • x) P = 0) ∧
        (c₀ < c → MvPolynomial.eval (c⁻¹ • x) P < 0)) := by
    intro x hx
    let φ : ℝ → ℝ := fun c ↦ MvPolynomial.eval (c⁻¹ • x) P
    have hφ_cont : ContinuousOn φ (Ioi 0) :=
      (continuous_eval_euclidean P).comp_continuousOn
        ((continuousOn_id.inv₀ fun _ hc ↦ ne_of_gt hc).smul continuousOn_const)
    obtain ⟨R, hR_pos, hR⟩ := hbdd.exists_pos_norm_le
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let c₁ : ℝ := ‖x‖ / (R + 1)
    have hc₁_pos : 0 < c₁ := div_pos hx_pos (by linarith)
    have hφ_c₁ : 0 < φ c₁ := by
      by_contra hle
      have hmem : c₁⁻¹ • x ∈ polySublevelSet P := mem_polySublevelSet_iff.mpr (not_lt.mp hle)
      have hnorm : ‖c₁⁻¹ • x‖ ≤ R := hR _ hmem
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc₁_pos.le)] at hnorm
      have heq : c₁⁻¹ * ‖x‖ = R + 1 := by
        dsimp only [c₁]; field_simp [hx_pos.ne', (show R + 1 ≠ 0 by linarith)]
      linarith
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
      ((continuous_eval_euclidean P).continuousAt (x := 0))
      (|MvPolynomial.eval (0 : EuclideanSpace ℝ σ) P| / 2)
      (half_pos (abs_pos.mpr h0.ne))
    let c₂ : ℝ := max (c₁ + 1) (‖x‖ / δ + 1)
    have hc₁_lt_c₂ : c₁ < c₂ := lt_of_lt_of_le (lt_add_one c₁) (le_max_left _ _)
    have hc₂_pos : 0 < c₂ := hc₁_pos.trans hc₁_lt_c₂
    have hφ_c₂ : φ c₂ < 0 := by
      have hdist : dist (c₂⁻¹ • x) 0 < δ := by
        rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc₂_pos.le)]
        have hlt_c₂ : ‖x‖ / δ < c₂ := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
        have hmul : ‖x‖ < c₂ * δ := (div_lt_iff₀ hδ_pos).mp hlt_c₂
        exact (inv_mul_lt_iff₀ hc₂_pos).mpr (by linarith)
      have hsub := abs_lt.mp (hδ hdist)
      rw [abs_of_neg h0] at hsub
      linarith [hsub.2]
    obtain ⟨c₀, hc₀_mem, hc₀_eq⟩ := intermediate_value_Icc' hc₁_lt_c₂.le
      (hφ_cont.mono fun _ hc ↦ hc₁_pos.trans_le hc.1) ⟨hφ_c₂.le, hφ_c₁.le⟩
    have hc₀_pos : 0 < c₀ := hc₁_pos.trans_le hc₀_mem.1
    have huniq : ∀ c : ℝ, 0 < c → φ c = 0 → c = c₀ := by
      suffices hmono : ∀ a b : ℝ, 0 < a → a < b → φ a = 0 → φ b = 0 → False by
        intro c hc hφc
        rcases lt_trichotomy c c₀ with hlt | rfl | hgt
        · exact (hmono c c₀ hc hlt hφc hc₀_eq).elim
        · rfl
        · exact (hmono c₀ c hc₀_pos hgt hc₀_eq hφc).elim
      intro a b ha hab hφa hφb
      have hgrad_a : 0 < ⟪P.euclideanGrad (a⁻¹ • x), a⁻¹ • x⟫ :=
        inner_euclideanGrad_self_pos_of_starConvex hstar (mem_polyZeroSet_iff.mpr hφa)
          (hrad _ (mem_polyZeroSet_iff.mpr hφa))
      have hd_a : -a⁻¹ * ⟪P.euclideanGrad (a⁻¹ • x), a⁻¹ • x⟫ < 0 :=
        mul_neg_of_neg_of_pos (neg_lt_zero.mpr (inv_pos.mpr ha)) hgrad_a
      obtain ⟨δa, hδa, _, hright_a⟩ :=
        exists_pos_sign_around_root (hasDerivAt_eval_inv_smul P x ha.ne') hφa hd_a
      have ha_add_lt : a + δa ≤ b := by
        by_contra hlt
        exact (hright_a b ⟨hab, not_le.mp hlt⟩).ne hφb
      let m : ℝ := a + δa / 2
      have ham : a < m := by dsimp only [m]; linarith [hδa]
      have hmb : m < b := by dsimp only [m]; linarith [hδa]
      have hφm : φ m < 0 := hright_a m ⟨ham, by dsimp only [m]; linarith [hδa]⟩
      let S : Set ℝ := {s ∈ Icc m b | φ s = 0}
      have hS_closed : IsClosed S :=
        ((hφ_cont.mono fun _ hs ↦
          (ha.trans ham).trans_le (Set.mem_Icc.mp hs).1).preimage_isClosed_of_isClosed
          isClosed_Icc isClosed_singleton)
      have hS_ne : S.Nonempty := ⟨b, ⟨hmb.le, le_rfl⟩, hφb⟩
      have hS_bdd : BddBelow S := ⟨m, fun _ hs ↦ hs.1.1⟩
      let cstar : ℝ := sInf S
      have hcstar_mem : cstar ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
      have hm_lt_cstar : m < cstar :=
        lt_of_le_of_ne hcstar_mem.1.1 fun heq ↦ hφm.ne (heq ▸ hcstar_mem.2)
      have ha_lt_cstar : a < cstar := ham.trans hm_lt_cstar
      have hcstar_pos : 0 < cstar := ha.trans ha_lt_cstar
      have hgrad_star : 0 < ⟪P.euclideanGrad (cstar⁻¹ • x), cstar⁻¹ • x⟫ :=
        inner_euclideanGrad_self_pos_of_starConvex hstar (mem_polyZeroSet_iff.mpr hcstar_mem.2)
          (hrad _ (mem_polyZeroSet_iff.mpr hcstar_mem.2))
      have hd_star : -cstar⁻¹ * ⟪P.euclideanGrad (cstar⁻¹ • x), cstar⁻¹ • x⟫ < 0 :=
        mul_neg_of_neg_of_pos (neg_lt_zero.mpr (inv_pos.mpr hcstar_pos)) hgrad_star
      obtain ⟨δs, hδs, hleft_star, _⟩ := exists_pos_sign_around_root
        (hasDerivAt_eval_inv_smul P x hcstar_pos.ne') hcstar_mem.2 hd_star
      let s₀ : ℝ := max ((a + cstar) / 2) (cstar - δs / 2)
      have hs₀_gt_a : a < s₀ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have hs₀_lt_cstar : s₀ < cstar := max_lt (by linarith) (by linarith [hδs])
      have hs₀_gt_left : cstar - δs < s₀ := lt_of_lt_of_le (by linarith [hδs]) (le_max_right _ _)
      have hφs₀_pos : 0 < φ s₀ := hleft_star s₀ ⟨hs₀_gt_left, hs₀_lt_cstar⟩
      have hφs₀_neg : φ s₀ < 0 := by
        by_cases hle_m : s₀ ≤ m
        · dsimp only [m] at hle_m
          exact hright_a s₀ ⟨hs₀_gt_a, by linarith [hδa, hle_m]⟩
        · have hm_lt : m < s₀ := not_le.mp hle_m
          have hne0 : φ s₀ ≠ 0 := fun h0s ↦
            not_le_of_gt hs₀_lt_cstar
              (csInf_le hS_bdd ⟨⟨hm_lt.le, hs₀_lt_cstar.le.trans hcstar_mem.1.2⟩, h0s⟩)
          by_contra hnot
          have hge0 : 0 ≤ φ s₀ := not_lt.mp hnot
          obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc hm_lt.le
            (hφ_cont.mono fun _ hr ↦ (ha.trans ham).trans_le hr.1) ⟨hφm.le, hge0⟩
          have hr_lt : r < cstar := hr_mem.2.trans_lt hs₀_lt_cstar
          exact not_le_of_gt hr_lt
            (csInf_le hS_bdd
              ⟨⟨hr_mem.1, hr_mem.2.trans (hs₀_lt_cstar.le.trans hcstar_mem.1.2)⟩, hr_eq⟩)
      linarith
    refine ⟨c₀, hc₀_pos, fun c hc ↦ ⟨fun hlt ↦ ?_, fun heq ↦ heq ▸ hc₀_eq, fun hgt ↦ ?_⟩⟩
    · by_contra hnot
      have hle0 : φ c ≤ 0 := not_lt.mp hnot
      rcases eq_or_lt_of_le hle0 with h0c | hlt0
      · exact hlt.ne (huniq c hc h0c)
      · have hc₁_lt_c : c₁ < c := by
          by_contra hle_c₁
          have hc_le : c ≤ c₁ := not_lt.mp hle_c₁
          obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc hc_le
            (hφ_cont.mono fun _ hr ↦ hc.trans_le hr.1) ⟨hlt0.le, hφ_c₁.le⟩
          have hc₁_lt_c₀ : c₁ < c₀ :=
            lt_of_le_of_ne hc₀_mem.1 fun heq ↦ hφ_c₁.ne' (heq ▸ hc₀_eq)
          have hr_lt_c₀ : r < c₀ := hr_mem.2.trans_lt hc₁_lt_c₀
          exact hr_lt_c₀.ne (huniq r (hc.trans_le hr_mem.1) hr_eq)
        obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc' hc₁_lt_c.le
          (hφ_cont.mono fun _ hr ↦ hc₁_pos.trans_le hr.1) ⟨hlt0.le, hφ_c₁.le⟩
        have hr_lt_c₀ : r < c₀ := hr_mem.2.trans_lt hlt
        exact hr_lt_c₀.ne (huniq r (hc₁_pos.trans_le hr_mem.1) hr_eq)
    · by_contra hnot
      have hge0 : 0 ≤ φ c := not_lt.mp hnot
      rcases eq_or_lt_of_le hge0 with h0c | hgt0
      · exact hgt.ne' (huniq c hc h0c.symm)
      · have hc_lt_c₂ : c < c₂ := by
          by_contra hle_c₂
          have hc₂_le : c₂ ≤ c := not_lt.mp hle_c₂
          obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc hc₂_le
            (hφ_cont.mono fun _ hr ↦ hc₂_pos.trans_le hr.1) ⟨hφ_c₂.le, hgt0.le⟩
          have hc₀_lt_c₂ : c₀ < c₂ :=
            lt_of_le_of_ne hc₀_mem.2 fun heq ↦ hφ_c₂.ne (heq ▸ hc₀_eq)
          have hc₀_lt_r : c₀ < r := hc₀_lt_c₂.trans_le hr_mem.1
          exact hc₀_lt_r.ne' (huniq r (hc₂_pos.trans_le hr_mem.1) hr_eq)
        obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc' hc_lt_c₂.le
          (hφ_cont.mono fun _ hr ↦ hc.trans_le hr.1) ⟨hφ_c₂.le, hgt0.le⟩
        have hc₀_lt_r : c₀ < r := hgt.trans_le hr_mem.1
        exact hc₀_lt_r.ne' (huniq r (hc.trans_le hr_mem.1) hr_eq)
  refine ⟨h0, fun x hx ↦ ?_, ?_⟩
  · obtain ⟨c₀, hc₀, hsign⟩ := hray x hx
    refine ⟨c₀, ⟨hc₀, (evalHomogenize_eq_zero_iff hP hc₀ x).mpr ((hsign c₀ hc₀).2.1 rfl)⟩, ?_⟩
    rintro c ⟨hc, hroot⟩
    have hev0 : MvPolynomial.eval (c⁻¹ • x) P = 0 :=
      (evalHomogenize_eq_zero_iff hP hc x).mp hroot
    rcases lt_trichotomy c c₀ with hlt | rfl | hgt
    · exact False.elim (((hsign c hc).1 hlt).ne' hev0)
    · rfl
    · exact False.elim (((hsign c hc).2.2 hgt).ne hev0)
  · ext x
    simp only [mem_polySublevelSet_iff, mem_ofPred_eq]
    by_cases hx : x = 0
    · subst hx
      refine ⟨fun _ c hc hroot ↦ ?_, fun _ ↦ h0.le⟩
      rw [evalHomogenize_zero_left] at hroot
      exact ((mul_ne_zero h0.ne (pow_ne_zero p hc.ne')) hroot).elim
    · obtain ⟨c₀, hc₀, hsign⟩ := hray x hx
      have hroot₀ : evalHomogenize p P x c₀ = 0 :=
        (evalHomogenize_eq_zero_iff hP hc₀ x).mpr ((hsign c₀ hc₀).2.1 rfl)
      constructor
      · intro hle c hc hroot
        have hc_eq : c = c₀ := by
          have hev0 : MvPolynomial.eval (c⁻¹ • x) P = 0 :=
            (evalHomogenize_eq_zero_iff hP hc x).mp hroot
          rcases lt_trichotomy c c₀ with hlt | rfl | hgt
          · exact False.elim (((hsign c hc).1 hlt).ne' hev0)
          · rfl
          · exact False.elim (((hsign c hc).2.2 hgt).ne hev0)
        subst hc_eq
        by_contra hgt1
        have h1_lt : 1 < c := not_le.mp hgt1
        have hpos1 : 0 < MvPolynomial.eval ((1 : ℝ)⁻¹ • x) P := (hsign 1 zero_lt_one).1 h1_lt
        simp only [inv_one, one_smul] at hpos1
        linarith
      · intro hall
        have hc₀_le : c₀ ≤ 1 := hall c₀ hc₀ hroot₀
        rcases eq_or_lt_of_le hc₀_le with rfl | hlt1
        · simpa only [inv_one, one_smul] using ((hsign 1 zero_lt_one).2.1 rfl).le
        · have hneg1 : MvPolynomial.eval ((1 : ℝ)⁻¹ • x) P < 0 := (hsign 1 zero_lt_one).2.2 hlt1
          simpa only [inv_one, one_smul] using hneg1.le

/-- **Equivalence between `IsStarRadialRoot p P` and star-convexity of `polySublevelSet P`**:
under `P.totalDegree ≤ p`, boundedness of `polySublevelSet P`, and radial transversality
`⟪∇P(y), y⟫ ≠ 0` on `{P = 0}`, `IsStarRadialRoot p P` holds if and only if `P(0) < 0` and
`polySublevelSet P` is star-convex about the origin. -/
theorem isStarRadialRoot_iff_starConvex [Fintype σ] {p : ℕ} {P : MvPolynomial σ ℝ}
    (hP : P.totalDegree ≤ p) (hbdd : Bornology.IsBounded (polySublevelSet P))
    (hrad : ∀ y ∈ polyZeroSet P, ⟪P.euclideanGrad y, y⟫ ≠ 0) :
    IsStarRadialRoot p P ↔
      MvPolynomial.eval (0 : EuclideanSpace ℝ σ) P < 0 ∧
        StarConvex ℝ (0 : EuclideanSpace ℝ σ) (polySublevelSet P) :=
  ⟨fun h ↦ ⟨h.eval_zero_lt, h.starConvex_polySublevelSet⟩,
    fun ⟨h0, hstar⟩ ↦ isStarRadialRoot_of_starConvex hP h0 hstar hbdd hrad⟩

end UnicityCondition

/-! ### 2. Definition & Basic Properties of `algebraicLyapunovFun` -/

section AlgebraicLyapunovDef

variable {σ : Type*}

/-- The algebraic Lyapunov function $\tau(x) = \{c > 0 : \tilde{P}(x, c) = 0\}$ induced by the
degree-`p` homogenization of `P`, extended by `0` at the origin `x = 0`. -/
noncomputable def algebraicLyapunovFun (p : ℕ) (P : MvPolynomial σ ℝ)
    (x : EuclideanSpace ℝ σ) : ℝ := by
  classical
  exact if x = 0 then 0 else sInf {c : ℝ | 0 < c ∧ evalHomogenize p P x c = 0}

/-- Definitional formula for `algebraicLyapunovFun`. -/
theorem algebraicLyapunovFun_def (p : ℕ) (P : MvPolynomial σ ℝ) (x : EuclideanSpace ℝ σ)
    [Decidable (x = 0)] :
    algebraicLyapunovFun p P x =
      if x = 0 then 0 else sInf {c : ℝ | 0 < c ∧ evalHomogenize p P x c = 0} := by
  classical
  unfold algebraicLyapunovFun
  split_ifs <;> rfl

@[simp, grind =]
theorem algebraicLyapunovFun_zero (p : ℕ) (P : MvPolynomial σ ℝ) :
    algebraicLyapunovFun p P 0 = 0 := by
  classical simp [algebraicLyapunovFun]

theorem algebraicLyapunovFun_of_ne_zero (p : ℕ) (P : MvPolynomial σ ℝ)
    {x : EuclideanSpace ℝ σ} (hx : x ≠ 0) :
    algebraicLyapunovFun p P x = sInf {c : ℝ | 0 < c ∧ evalHomogenize p P x c = 0} := by
  classical simp [algebraicLyapunovFun, hx]

/-- If `c > 0` is the unique positive root of `evalHomogenize p P x c = 0` for `x ≠ 0`, then
`algebraicLyapunovFun p P x = c`. -/
theorem eq_algebraicLyapunovFun_of_unique_root {p : ℕ} {P : MvPolynomial σ ℝ}
    {x : EuclideanSpace ℝ σ} (hx : x ≠ 0) {c : ℝ} (hc : 0 < c)
    (hroot : evalHomogenize p P x c = 0)
    (huniq : ∀ c' : ℝ, 0 < c' → evalHomogenize p P x c' = 0 → c' = c) :
    algebraicLyapunovFun p P x = c := by
  rw [algebraicLyapunovFun_of_ne_zero p P hx]
  have hset : {c' : ℝ | 0 < c' ∧ evalHomogenize p P x c' = 0} = {c} := by
    ext c'; simp only [mem_ofPred_eq, mem_singleton_iff]
    exact ⟨fun ⟨hc', hr'⟩ ↦ huniq c' hc' hr', fun heq ↦ heq ▸ ⟨hc, hroot⟩⟩
  rw [hset, csInf_singleton]

namespace IsStarRadialRoot

/-- For `x ≠ 0`, `c = algebraicLyapunovFun p P x` satisfies `0 < c` and
`evalHomogenize p P x c = 0`. -/
theorem pos_and_evalHomogenize_eq_zero {p : ℕ} {P : MvPolynomial σ ℝ}
    (h : IsStarRadialRoot p P) {x : EuclideanSpace ℝ σ} (hx : x ≠ 0) :
    0 < algebraicLyapunovFun p P x ∧
      evalHomogenize p P x (algebraicLyapunovFun p P x) = 0 := by
  obtain ⟨c, ⟨hc, hroot⟩, huniq⟩ := h.existsUnique_pos_root hx
  have heq : algebraicLyapunovFun p P x = c :=
    eq_algebraicLyapunovFun_of_unique_root hx hc hroot fun c' hc' hr' ↦ huniq c' ⟨hc', hr'⟩
  rw [heq]
  exact ⟨hc, hroot⟩

/-- For `x ≠ 0`, `evalHomogenize p P x (algebraicLyapunovFun p P x) = 0`. -/
theorem evalHomogenize_algebraicLyapunovFun_eq_zero {p : ℕ} {P : MvPolynomial σ ℝ}
    (h : IsStarRadialRoot p P) {x : EuclideanSpace ℝ σ} (hx : x ≠ 0) :
    evalHomogenize p P x (algebraicLyapunovFun p P x) = 0 :=
  (h.pos_and_evalHomogenize_eq_zero hx).2

/-- For `x ≠ 0`, `0 < algebraicLyapunovFun p P x`. -/
theorem algebraicLyapunovFun_pos {p : ℕ} {P : MvPolynomial σ ℝ}
    (h : IsStarRadialRoot p P) {x : EuclideanSpace ℝ σ} (hx : x ≠ 0) :
    0 < algebraicLyapunovFun p P x :=
  (h.pos_and_evalHomogenize_eq_zero hx).1

/-- For all `x`, `0 ≤ algebraicLyapunovFun p P x`. -/
theorem algebraicLyapunovFun_nonneg {p : ℕ} {P : MvPolynomial σ ℝ}
    (h : IsStarRadialRoot p P) (x : EuclideanSpace ℝ σ) :
    0 ≤ algebraicLyapunovFun p P x := by
  by_cases hx : x = 0
  · subst hx; simp
  · exact (h.algebraicLyapunovFun_pos hx).le

/-- `algebraicLyapunovFun p P x = 0` if and only if `x = 0`. -/
theorem algebraicLyapunovFun_eq_zero_iff {p : ℕ} {P : MvPolynomial σ ℝ}
    (h : IsStarRadialRoot p P) (x : EuclideanSpace ℝ σ) :
    algebraicLyapunovFun p P x = 0 ↔ x = 0 := by
  by_cases hx : x = 0
  · subst hx; simp
  · exact ⟨fun h0 ↦ (ne_of_gt (h.algebraicLyapunovFun_pos hx) h0).elim, fun h0 ↦ (hx h0).elim⟩

/-- Uniqueness characterization: for `x ≠ 0` and `0 < c`, `evalHomogenize p P x c = 0` implies
`algebraicLyapunovFun p P x = c`. -/
theorem eq_algebraicLyapunovFun_of_evalHomogenize_eq_zero {p : ℕ} {P : MvPolynomial σ ℝ}
    (h : IsStarRadialRoot p P) {x : EuclideanSpace ℝ σ} (hx : x ≠ 0) {c : ℝ} (hc : 0 < c)
    (hroot : evalHomogenize p P x c = 0) :
    algebraicLyapunovFun p P x = c := by
  obtain ⟨c₀, ⟨hc₀, hroot₀⟩, huniq⟩ := h.existsUnique_pos_root hx
  have heq1 : algebraicLyapunovFun p P x = c₀ :=
    eq_algebraicLyapunovFun_of_unique_root hx hc₀ hroot₀ fun c' hc' hr' ↦ huniq c' ⟨hc', hr'⟩
  have heq2 : c = c₀ := huniq c ⟨hc, hroot⟩
  rw [heq1, heq2]

/-- Affine-chart zero-level property: for `P.totalDegree ≤ p` and `x ≠ 0`,
`eval ((algebraicLyapunovFun p P x)⁻¹ • x) P = 0`. -/
theorem eval_inv_smul_algebraicLyapunovFun_eq_zero {p : ℕ} {P : MvPolynomial σ ℝ}
    (h : IsStarRadialRoot p P) (hP : P.totalDegree ≤ p) {x : EuclideanSpace ℝ σ} (hx : x ≠ 0) :
    MvPolynomial.eval ((algebraicLyapunovFun p P x)⁻¹ • x) P = 0 :=
  (evalHomogenize_eq_zero_iff hP (h.algebraicLyapunovFun_pos hx) x).mp
    (h.evalHomogenize_algebraicLyapunovFun_eq_zero hx)

/-- Membership in `polyZeroSet P` of the normalized state `(algebraicLyapunovFun p P x)⁻¹ • x`
for `x ≠ 0`. -/
theorem mem_polyZeroSet_inv_smul_algebraicLyapunovFun {p : ℕ} {P : MvPolynomial σ ℝ}
    (h : IsStarRadialRoot p P) (hP : P.totalDegree ≤ p) {x : EuclideanSpace ℝ σ} (hx : x ≠ 0) :
    (algebraicLyapunovFun p P x)⁻¹ • x ∈ polyZeroSet P :=
  mem_polyZeroSet_iff.mpr (h.eval_inv_smul_algebraicLyapunovFun_eq_zero hP hx)

/-- Affine-chart uniqueness: for `P.totalDegree ≤ p`, `x ≠ 0`, and `0 < c`,
`eval (c⁻¹ • x) P = 0` implies `algebraicLyapunovFun p P x = c`. -/
theorem eq_algebraicLyapunovFun_of_eval_inv_smul_eq_zero {p : ℕ} {P : MvPolynomial σ ℝ}
    (h : IsStarRadialRoot p P) (hP : P.totalDegree ≤ p) {x : EuclideanSpace ℝ σ} (hx : x ≠ 0)
    {c : ℝ} (hc : 0 < c) (heval : MvPolynomial.eval (c⁻¹ • x) P = 0) :
    algebraicLyapunovFun p P x = c :=
  h.eq_algebraicLyapunovFun_of_evalHomogenize_eq_zero hx hc
    ((evalHomogenize_eq_zero_iff hP hc x).mpr heval)

/-- **Degree-1 positive homogeneity**: $\tau(\lambda x) = \lambda \tau(x)$ for every $\lambda > 0$
and $x \in \mathbb{R}^\sigma$. -/
theorem algebraicLyapunovFun_smul {p : ℕ} {P : MvPolynomial σ ℝ}
    (h : IsStarRadialRoot p P) {r : ℝ} (hr : 0 < r) (x : EuclideanSpace ℝ σ) :
    algebraicLyapunovFun p P (r • x) = r * algebraicLyapunovFun p P x := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hrx : r • x ≠ 0 := smul_ne_zero hr.ne' hx
    have hc : 0 < r * algebraicLyapunovFun p P x := mul_pos hr (h.algebraicLyapunovFun_pos hx)
    refine h.eq_algebraicLyapunovFun_of_evalHomogenize_eq_zero hrx hc ?_
    rw [evalHomogenize_smul, h.evalHomogenize_algebraicLyapunovFun_eq_zero hx, mul_zero]

/-- **Degree-1 nonnegative homogeneity**: $\tau(\lambda x) = \lambda \tau(x)$ for every
$\lambda \ge 0$ and $x \in \mathbb{R}^\sigma$. -/
theorem algebraicLyapunovFun_nonneg_smul {p : ℕ} {P : MvPolynomial σ ℝ}
    (h : IsStarRadialRoot p P) {r : ℝ} (hr : 0 ≤ r) (x : EuclideanSpace ℝ σ) :
    algebraicLyapunovFun p P (r • x) = r * algebraicLyapunovFun p P x := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp
  · exact h.algebraicLyapunovFun_smul hr_pos x

/-- **Sublevel set equivalence**: $\tau(x) \le 1 \iff x \in \{P \le 0\}$. -/
theorem algebraicLyapunovFun_le_one_iff {p : ℕ} {P : MvPolynomial σ ℝ}
    (h : IsStarRadialRoot p P) (x : EuclideanSpace ℝ σ) :
    algebraicLyapunovFun p P x ≤ 1 ↔ x ∈ polySublevelSet P := by
  rw [h.mem_polySublevelSet_iff]
  by_cases hx : x = 0
  · subst hx
    simp only [algebraicLyapunovFun_zero, zero_le_one, true_iff]
    intro c hc hroot
    rw [evalHomogenize_zero_left] at hroot
    exact ((mul_ne_zero h.eval_zero_lt.ne (pow_ne_zero p hc.ne')) hroot).elim
  · refine ⟨fun hle c hc hroot ↦ ?_, fun hall ↦ ?_⟩
    · rwa [← h.eq_algebraicLyapunovFun_of_evalHomogenize_eq_zero hx hc hroot]
    · exact hall (algebraicLyapunovFun p P x) (h.algebraicLyapunovFun_pos hx)
        (h.evalHomogenize_algebraicLyapunovFun_eq_zero hx)

/-- **Zero-level set equivalence**: $\tau(x) = 1 \iff x \in \{P = 0\}$. -/
theorem algebraicLyapunovFun_eq_one_iff {p : ℕ} {P : MvPolynomial σ ℝ}
    (h : IsStarRadialRoot p P) (hP : P.totalDegree ≤ p) (x : EuclideanSpace ℝ σ) :
    algebraicLyapunovFun p P x = 1 ↔ x ∈ polyZeroSet P := by
  rw [mem_polyZeroSet_iff]
  by_cases hx : x = 0
  · subst hx
    simp only [algebraicLyapunovFun_zero, zero_ne_one, false_iff]
    exact h.eval_zero_lt.ne
  · refine ⟨fun heq ↦ ?_, fun heval ↦ ?_⟩
    · have h0 := h.eval_inv_smul_algebraicLyapunovFun_eq_zero hP hx
      rwa [heq, inv_one, one_smul] at h0
    · exact h.eq_algebraicLyapunovFun_of_eval_inv_smul_eq_zero hP hx zero_lt_one
        (by simpa only [inv_one, one_smul] using heval)

/-- **Strict interior sublevel equivalence**: $\tau(x) < 1 \iff x \in \{P < 0\}$. -/
theorem algebraicLyapunovFun_lt_one_iff {p : ℕ} {P : MvPolynomial σ ℝ}
    (h : IsStarRadialRoot p P) (hP : P.totalDegree ≤ p) (x : EuclideanSpace ℝ σ) :
    algebraicLyapunovFun p P x < 1 ↔ x ∈ polyInteriorSublevelSet P := by
  have hle_iff := h.algebraicLyapunovFun_le_one_iff x
  have heq_iff := h.algebraicLyapunovFun_eq_one_iff hP x
  rw [mem_polyInteriorSublevelSet_iff, lt_iff_le_and_ne, hle_iff, ne_eq, heq_iff,
    Papers.arxiv_2303_02185.mem_polySublevelSet_iff, mem_polyZeroSet_iff]
  exact ⟨fun ⟨hle, hne⟩ ↦ lt_of_le_of_ne hle hne, fun hlt ↦ ⟨hlt.le, hlt.ne⟩⟩

/-- **General sublevel scaling equivalence**: for $r > 0$,
$\tau(x) \le r \iff r^{-1} x \in \{P \le 0\}$. -/
theorem algebraicLyapunovFun_le_iff {p : ℕ} {P : MvPolynomial σ ℝ}
    (h : IsStarRadialRoot p P) {r : ℝ} (hr : 0 < r) (x : EuclideanSpace ℝ σ) :
    algebraicLyapunovFun p P x ≤ r ↔ r⁻¹ • x ∈ polySublevelSet P := by
  rw [← h.algebraicLyapunovFun_le_one_iff, h.algebraicLyapunovFun_smul (inv_pos.mpr hr),
    inv_mul_le_iff₀ hr, mul_one]

end IsStarRadialRoot

end AlgebraicLyapunovDef

/-! ### 3. Norm Sandwich, Continuity, and Star-Body Radial Identification -/

section NormBoundsAndContinuity

variable {σ : Type*} [Fintype σ]

/-- **Linear norm sandwich bounds**: under `P.totalDegree ≤ p`, `P(0) < 0`, star-convexity and
boundedness of `polySublevelSet P`, and radial transversality `⟪∇P(y), y⟫ ≠ 0` on `{P = 0}`,
there exist constants $0 < c_1 \le c_2$ with $c_1 \|x\| \le \tau(x) \le c_2 \|x\|$ for all
$x \in \mathbb{R}^\sigma$. -/
theorem exists_norm_bounds_algebraicLyapunovFun {p : ℕ} {P : MvPolynomial σ ℝ}
    (hP : P.totalDegree ≤ p) (h0 : MvPolynomial.eval (0 : EuclideanSpace ℝ σ) P < 0)
    (hstar : StarConvex ℝ (0 : EuclideanSpace ℝ σ) (polySublevelSet P))
    (hbdd : Bornology.IsBounded (polySublevelSet P))
    (hrad : ∀ y ∈ polyZeroSet P, ⟪P.euclideanGrad y, y⟫ ≠ 0) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ x : EuclideanSpace ℝ σ,
      c₁ * ‖x‖ ≤ algebraicLyapunovFun p P x ∧ algebraicLyapunovFun p P x ≤ c₂ * ‖x‖ := by
  have hroot : IsStarRadialRoot p P := isStarRadialRoot_of_starConvex hP h0 hstar hbdd hrad
  obtain ⟨R₂, hR₂_pos, hR₂⟩ := hbdd.exists_pos_norm_le
  have h0_int : (0 : EuclideanSpace ℝ σ) ∈ interior (polySublevelSet P) :=
    mem_interior.mpr ⟨polyInteriorSublevelSet P, polyInteriorSublevelSet_subset_polySublevelSet P,
      isOpen_polyInteriorSublevelSet P, mem_polyInteriorSublevelSet_iff.mpr h0⟩
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp h0_int)
  refine ⟨R₂⁻¹, inv_pos.mpr hR₂_pos, r₁⁻¹, inv_pos.mpr hr₁_pos, fun x ↦ ?_⟩
  by_cases hx : x = 0
  · subst hx; simp
  · have hc_pos : 0 < algebraicLyapunovFun p P x := hroot.algebraicLyapunovFun_pos hx
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hy_mem : (algebraicLyapunovFun p P x)⁻¹ • x ∈ polySublevelSet P :=
      polyZeroSet_subset_polySublevelSet P
        (hroot.mem_polyZeroSet_inv_smul_algebraicLyapunovFun hP hx)
    have hnorm_y : ‖(algebraicLyapunovFun p P x)⁻¹ • x‖ ≤ R₂ := hR₂ _ hy_mem
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le)] at hnorm_y
    have hlow : R₂⁻¹ * ‖x‖ ≤ algebraicLyapunovFun p P x := by
      have hmul : ‖x‖ ≤ algebraicLyapunovFun p P x * R₂ := (inv_mul_le_iff₀ hc_pos).mp hnorm_y
      exact (inv_mul_le_iff₀ hR₂_pos).mpr (by linarith)
    have hball_mem : (r₁ / ‖x‖) • x ∈ polySublevelSet P := hr₁_sub (by
      rw [mem_closedBall_zero_iff, norm_smul,
        Real.norm_of_nonneg (div_nonneg hr₁_pos.le hx_pos.le), div_mul_cancel₀ _ hx_pos.ne'])
    have hle1 : algebraicLyapunovFun p P ((r₁ / ‖x‖) • x) ≤ 1 :=
      (hroot.algebraicLyapunovFun_le_one_iff _).mpr hball_mem
    rw [hroot.algebraicLyapunovFun_smul (div_pos hr₁_pos hx_pos)] at hle1
    have hhigh : algebraicLyapunovFun p P x ≤ r₁⁻¹ * ‖x‖ := by
      have hdiv : (r₁ * algebraicLyapunovFun p P x) / ‖x‖ ≤ 1 := by
        simpa only [div_mul_eq_mul_div] using hle1
      have h1 : r₁ * algebraicLyapunovFun p P x ≤ ‖x‖ := (div_le_one hx_pos).mp hdiv
      exact (le_inv_mul_iff₀ hr₁_pos).mpr h1
    exact ⟨hlow, hhigh⟩

/-- **Global continuity**: `algebraicLyapunovFun p P` is continuous on `EuclideanSpace ℝ σ`. -/
theorem continuous_algebraicLyapunovFun {p : ℕ} {P : MvPolynomial σ ℝ}
    (hP : P.totalDegree ≤ p) (h0 : MvPolynomial.eval (0 : EuclideanSpace ℝ σ) P < 0)
    (hstar : StarConvex ℝ (0 : EuclideanSpace ℝ σ) (polySublevelSet P))
    (hbdd : Bornology.IsBounded (polySublevelSet P))
    (hrad : ∀ y ∈ polyZeroSet P, ⟪P.euclideanGrad y, y⟫ ≠ 0) :
    Continuous (algebraicLyapunovFun p P) := by
  have hroot : IsStarRadialRoot p P := isStarRadialRoot_of_starConvex hP h0 hstar hbdd hrad
  obtain ⟨_, _, c₂, hc₂_pos, hbounds⟩ :=
    exists_norm_bounds_algebraicLyapunovFun hP h0 hstar hbdd hrad
  rw [continuous_iff_continuousAt]
  intro x₀
  by_cases hx₀ : x₀ = 0
  · subst hx₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε / c₂, div_pos hε hc₂_pos, fun y hy ↦ ?_⟩
    rw [dist_zero_right] at hy
    rw [algebraicLyapunovFun_zero, dist_zero_right,
      Real.norm_of_nonneg (hroot.algebraicLyapunovFun_nonneg y)]
    calc algebraicLyapunovFun p P y ≤ c₂ * ‖y‖ := (hbounds y).2
      _ < c₂ * (ε / c₂) := mul_lt_mul_of_pos_left hy hc₂_pos
      _ = ε := mul_div_cancel₀ ε hc₂_pos.ne'
  · let c₀ : ℝ := algebraicLyapunovFun p P x₀
    have hc₀_pos : 0 < c₀ := hroot.algebraicLyapunovFun_pos hx₀
    have hy₀_mem : c₀⁻¹ • x₀ ∈ polyZeroSet P :=
      hroot.mem_polyZeroSet_inv_smul_algebraicLyapunovFun hP hx₀
    have hgrad_pos : 0 < ⟪P.euclideanGrad (c₀⁻¹ • x₀), c₀⁻¹ • x₀⟫ :=
      inner_euclideanGrad_self_pos_of_starConvex hstar hy₀_mem (hrad _ hy₀_mem)
    have hderiv_c : HasDerivAt (fun τ : ℝ ↦ evalHomogenize p P x₀ τ)
        (-(c₀ ^ (p - 1) * ⟪P.euclideanGrad (c₀⁻¹ • x₀), c₀⁻¹ • x₀⟫)) c₀ :=
      hasDerivAt_evalHomogenize_of_eq_zero hP hc₀_pos.ne'
        (hroot.evalHomogenize_algebraicLyapunovFun_eq_zero hx₀)
    have hderiv_neg : -(c₀ ^ (p - 1) * ⟪P.euclideanGrad (c₀⁻¹ • x₀), c₀⁻¹ • x₀⟫) < 0 :=
      neg_lt_zero.mpr (mul_pos (pow_pos hc₀_pos _) hgrad_pos)
    obtain ⟨δc, hδc_pos, hleft, hright⟩ := exists_pos_sign_around_root hderiv_c
      (hroot.evalHomogenize_algebraicLyapunovFun_eq_zero hx₀) hderiv_neg
    rw [Metric.continuousAt_iff]
    intro ε hε
    let η : ℝ := min (ε / 2) (min (c₀ / 2) (δc / 2))
    have hη_pos : 0 < η := lt_min (half_pos hε) (lt_min (half_pos hc₀_pos) (half_pos hδc_pos))
    have hη_lt_c₀ : η < c₀ :=
      (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hc₀_pos))
    have hη_lt_δc : η < δc :=
      (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδc_pos))
    have hη_lt_ε : η < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    have hpos_low : 0 < evalHomogenize p P x₀ (c₀ - η) :=
      hleft (c₀ - η) ⟨by linarith, by linarith⟩
    have hneg_high : evalHomogenize p P x₀ (c₀ + η) < 0 :=
      hright (c₀ + η) ⟨by linarith, by linarith⟩
    have hcont_low : ContinuousAt (fun x ↦ evalHomogenize p P x (c₀ - η)) x₀ :=
      ((continuous_evalHomogenize p P).comp (continuous_id.prodMk continuous_const)).continuousAt
    have hcont_high : ContinuousAt (fun x ↦ evalHomogenize p P x (c₀ + η)) x₀ :=
      ((continuous_evalHomogenize p P).comp (continuous_id.prodMk continuous_const)).continuousAt
    have hev : ∀ᶠ x in 𝓝 x₀,
        x ≠ 0 ∧ 0 < evalHomogenize p P x (c₀ - η) ∧ evalHomogenize p P x (c₀ + η) < 0 :=
      Filter.Eventually.and
        (IsOpen.mem_nhds (isOpen_ne (x := (0 : EuclideanSpace ℝ σ))) hx₀)
        (Filter.Eventually.and
          (hcont_low.eventually (Ioi_mem_nhds hpos_low))
          (hcont_high.eventually (Iio_mem_nhds hneg_high)))
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.mp hev
    refine ⟨δ, hδ_pos, fun x hx ↦ ?_⟩
    obtain ⟨hx_ne, hx_low, hx_high⟩ := hball hx
    obtain ⟨c, hc_mem, hc_root⟩ := intermediate_value_Icc' (by linarith : c₀ - η ≤ c₀ + η)
      (continuous_evalHomogenize_right p P x).continuousOn ⟨hx_high.le, hx_low.le⟩
    have hc_pos : 0 < c := (by linarith : 0 < c₀ - η).trans_le hc_mem.1
    have hτ_eq : algebraicLyapunovFun p P x = c :=
      hroot.eq_algebraicLyapunovFun_of_evalHomogenize_eq_zero hx_ne hc_pos hc_root
    rw [hτ_eq, Real.dist_eq, abs_lt]
    constructor <;> linarith [hc_mem.1, hc_mem.2]

/-- **Radial function identity**: for every $x \ne 0$, the radial function of `polySublevelSet P`
equals $\tau(x)^{-1}$. -/
theorem radialFun_polySublevelSet_eq_inv {p : ℕ} {P : MvPolynomial σ ℝ}
    (h : IsStarRadialRoot p P) {x : EuclideanSpace ℝ σ} (hx : x ≠ 0) :
    Convex.radialFun (polySublevelSet P) x = (algebraicLyapunovFun p P x)⁻¹ := by
  have hc_pos : 0 < algebraicLyapunovFun p P x := h.algebraicLyapunovFun_pos hx
  have hset : {r : ℝ | 0 ≤ r ∧ r • x ∈ polySublevelSet P} =
      Icc 0 (algebraicLyapunovFun p P x)⁻¹ := by
    ext r
    simp only [mem_ofPred_eq, mem_Icc, ← h.algebraicLyapunovFun_le_one_iff]
    refine and_congr_right fun hr ↦ ?_
    rw [h.algebraicLyapunovFun_nonneg_smul hr x, ← one_div, le_div_iff₀ hc_pos, mul_comm]
  rw [Convex.radialFun_def, hset, csSup_Icc (inv_nonneg.mpr hc_pos.le)]

/-- **Inverse radial function identity**: for every $x \ne 0$,
$\tau(x) = \rho_{\{P \le 0\}}(x)^{-1}$. -/
theorem algebraicLyapunovFun_eq_inv_radialFun {p : ℕ} {P : MvPolynomial σ ℝ}
    (h : IsStarRadialRoot p P) {x : EuclideanSpace ℝ σ} (hx : x ≠ 0) :
    algebraicLyapunovFun p P x = (Convex.radialFun (polySublevelSet P) x)⁻¹ := by
  rw [radialFun_polySublevelSet_eq_inv h hx, inv_inv]

/-- **Star body certification**: under `P.totalDegree ≤ p`, `P(0) < 0`, star-convexity and
boundedness of `polySublevelSet P`, and radial transversality `⟪∇P(y), y⟫ ≠ 0` on `{P = 0}`,
`polySublevelSet P` is a star body (`Convex.IsStarBody`). -/
theorem isStarBody_polySublevelSet {p : ℕ} {P : MvPolynomial σ ℝ}
    (hP : P.totalDegree ≤ p) (h0 : MvPolynomial.eval (0 : EuclideanSpace ℝ σ) P < 0)
    (hstar : StarConvex ℝ (0 : EuclideanSpace ℝ σ) (polySublevelSet P))
    (hbdd : Bornology.IsBounded (polySublevelSet P))
    (hrad : ∀ y ∈ polyZeroSet P, ⟪P.euclideanGrad y, y⟫ ≠ 0) :
    Convex.IsStarBody (polySublevelSet P) := by
  have hroot : IsStarRadialRoot p P := isStarRadialRoot_of_starConvex hP h0 hstar hbdd hrad
  have hcont : Continuous (algebraicLyapunovFun p P) :=
    continuous_algebraicLyapunovFun hP h0 hstar hbdd hrad
  refine
    { isCompact := isCompact_polySublevelSet hbdd
      starConvex := hstar
      zero_mem_interior := mem_interior.mpr
        ⟨polyInteriorSublevelSet P, polyInteriorSublevelSet_subset_polySublevelSet P,
          isOpen_polyInteriorSublevelSet P, mem_polyInteriorSublevelSet_iff.mpr h0⟩
      continuous_radialFun := ?_ }
  have hfun : (fun u : sphere (0 : EuclideanSpace ℝ σ) 1 ↦
      Convex.radialFun (polySublevelSet P) u.1) =
      fun u : sphere (0 : EuclideanSpace ℝ σ) 1 ↦ (algebraicLyapunovFun p P u.1)⁻¹ := by
    funext u
    have hu_ne : u.1 ≠ 0 := fun h0u ↦ by
      have h1 : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
      simp [h0u] at h1
    exact radialFun_polySublevelSet_eq_inv hroot hu_ne
  rw [hfun]
  refine (hcont.comp continuous_subtype_val).inv₀ fun u ↦ ?_
  have hu_ne : u.1 ≠ 0 := fun h0u ↦ by
    have h1 : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    simp [h0u] at h1
  exact (hroot.algebraicLyapunovFun_pos hu_ne).ne'

end NormBoundsAndContinuity

end Papers.arxiv_2303_02185
