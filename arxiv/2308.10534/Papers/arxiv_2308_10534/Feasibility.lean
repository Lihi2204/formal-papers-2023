module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyunglip Bae, Jang Ho Kim, Woo Chang Kim,
   "Universal Approximation of Parametric Optimization via Neural Networks with Piecewise Linear
   Policy Approximation", arXiv:2308.10534v1, https://arxiv.org/abs/2308.10534v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_10534.Defs
public import Papers.arxiv_2308_10534.Convergence

/-!
# Improving Feasibility and Training with Suboptimal Solutions

This module formalizes Section 5 of `arXiv:2308.10534v1`,
including:
- Lemma 5.1: preservation of upper hemicontinuity under intersection of a
  compact-valued upper hemicontinuous correspondence `C_1` with a closed correspondence `C_2`.
- Proposition 5.1: nonemptiness, compactness, and upper hemicontinuity of the
  `\gamma`-suboptimal policy correspondence
  `C^\gamma(\theta) = \{x \in C(\theta) \mid |f(x, \theta) - f^\ast(\theta)| \le \gamma\}`.
- Theorem 5.1: `\varepsilon`-infeasibility and `(\varepsilon + \gamma)`-
  suboptimality of the piecewise linear policy approximation constructed from `\gamma`-suboptimal
  training data.
- Equations (2) and (3): convexity of `C^\ast(\theta)` and
  `C^\gamma(\theta)` for convex parametric optimization problems, and strict feasibility at `t = 0`
  recovered from `\varepsilon`-infeasible approximations to the right-hand-side tightened linear and
  quadratic programming problems `A x \le \theta - t \mathbf{1}`.

## Main declarations

- `Papers.arxiv_2308_10534.IsClosedCorrespondence`,
  `Papers.arxiv_2308_10534.IsRelClosedCorrespondence`: closed-graph correspondence predicates.
- `Papers.arxiv_2308_10534.lem_sub_rel_at`, `Papers.arxiv_2308_10534.lem_sub_at`,
  `Papers.arxiv_2308_10534.lem_sub`: Lemma 5.1.
- `Papers.arxiv_2308_10534.pro_sub_at`, `Papers.arxiv_2308_10534.pro_sub`: Proposition 5.1.
- `Papers.arxiv_2308_10534.thm_sub_infeasible`, `Papers.arxiv_2308_10534.thm_sub_suboptimal`,
  `Papers.arxiv_2308_10534.thm_sub`, `Papers.arxiv_2308_10534.thm_sub_piecewiseLinear`:
  Theorem 5.1.
- `Papers.arxiv_2308_10534.convex_optimalPolicy_of_convexOn`,
  `Papers.arxiv_2308_10534.convex_suboptimalPolicy_of_convexOn`: convexity of optimal and
  `\gamma`-suboptimal policy sets for convex optimization problems.
- `Papers.arxiv_2308_10534.lpObjective`, `Papers.arxiv_2308_10534.qpObjective`,
  `Papers.arxiv_2308_10534.perturbedLinearFeasible`,
  `Papers.arxiv_2308_10534.lp_feasible_of_tightened_eps_infeasible`: tightened LP/QP formulations
  and strict feasibility guarantee.

## Source correspondence

- `\label{lem_sub}` (`UAPO.tex`, lines 682–688):
  `IsClosedCorrespondence`, `IsRelClosedCorrespondence`, `lem_sub_rel_at`, `lem_sub_at`, `lem_sub`.
- `\label{pro_sub}` (`UAPO.tex`, lines 675–680, 689–690):
  `isCompact_suboptimalPolicy`, `suboptimalPolicy_nonempty`, `pro_sub_at`, `pro_sub`.
- `\label{thm_sub}` (`UAPO.tex`, lines 692–725):
  `thm_sub_infeasible`, `convexHull_suboptimalPolicy_eq_of_subset`, `thm_sub_suboptimal`,
  `thm_sub`, `thm_sub_piecewiseLinear`.
- `\label{eq:2}`, `\label{eq:3}` (`UAPO.tex`, lines 727–745):
  `convex_optimalPolicy_of_convexOn`, `convex_suboptimalPolicy_of_convexOn`, `lpObjective`,
  `qpObjective`, `perturbedLinearFeasible`, `convex_perturbedLinearFeasible`,
  `lp_feasible_of_tightened_eps_infeasible`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_10534

open Set Metric Filter Topology

/-! ## Section 5: Improving Feasibility -/

/-- A correspondence `C_2 : \mathbb{R}^k \rightrightarrows \mathbb{R}^n` is closed on `\Theta` if
its graph over `\Theta` is cut out by a closed set
`F \subseteq \mathbb{R}^k \times \mathbb{R}^n` (`\label{lem_sub}`, line 683). -/
def IsClosedCorrespondence {n k : ℕ}
    (C₂ : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n)))
    (Θ : Set (EuclideanSpace ℝ (Fin k))) : Prop :=
  ∃ F : Set (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)),
    IsClosed F ∧ ∀ θ ∈ Θ, ∀ x, x ∈ C₂ θ ↔ (θ, x) ∈ F

theorem isClosedCorrespondence_def {n k : ℕ}
    (C₂ : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n)))
    (Θ : Set (EuclideanSpace ℝ (Fin k))) :
    IsClosedCorrespondence C₂ Θ =
      (∃ F : Set (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)),
        IsClosed F ∧ ∀ θ ∈ Θ, ∀ x, x ∈ C₂ θ ↔ (θ, x) ∈ F) := by rfl

@[simp]
theorem isClosedCorrespondence_iff {n k : ℕ}
    (C₂ : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n)))
    (Θ : Set (EuclideanSpace ℝ (Fin k))) :
    IsClosedCorrespondence C₂ Θ ↔
      ∃ F : Set (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)),
        IsClosed F ∧ ∀ θ ∈ Θ, ∀ x, x ∈ C₂ θ ↔ (θ, x) ∈ F := by rfl

/-- Relative closedness of the graph of a correspondence `C_2 : \Theta \rightrightarrows X` inside
`\Theta \times X` (`\label{lem_sub}`, line 683). -/
def IsRelClosedCorrespondence {n k : ℕ}
    (C₂ : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n)))
    (X : Set (EuclideanSpace ℝ (Fin n))) (Θ : Set (EuclideanSpace ℝ (Fin k))) : Prop :=
  ∀ θ₀ ∈ Θ, ∀ x₀ ∈ X, x₀ ∉ C₂ θ₀ →
    ∃ r > 0, ∀ θ ∈ Θ, ∀ x ∈ X, ‖θ - θ₀‖ < r → ‖x - x₀‖ < r → x ∉ C₂ θ

theorem isRelClosedCorrespondence_def {n k : ℕ}
    (C₂ : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n)))
    (X : Set (EuclideanSpace ℝ (Fin n))) (Θ : Set (EuclideanSpace ℝ (Fin k))) :
    IsRelClosedCorrespondence C₂ X Θ =
      (∀ θ₀ ∈ Θ, ∀ x₀ ∈ X, x₀ ∉ C₂ θ₀ →
        ∃ r > 0, ∀ θ ∈ Θ, ∀ x ∈ X, ‖θ - θ₀‖ < r → ‖x - x₀‖ < r → x ∉ C₂ θ) := by rfl

theorem IsClosedCorrespondence.isRelClosedCorrespondence {n k : ℕ}
    {C₂ : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n))}
    {Θ : Set (EuclideanSpace ℝ (Fin k))}
    (hC₂ : IsClosedCorrespondence C₂ Θ) (X : Set (EuclideanSpace ℝ (Fin n))) :
    IsRelClosedCorrespondence C₂ X Θ := by
  rcases (isClosedCorrespondence_iff C₂ Θ).mp hC₂ with ⟨F, hF_closed, hF_iff⟩
  intro θ₀ hθ₀ x₀ _ hx₀_not
  have h_not_F : (θ₀, x₀) ∈ Fᶜ := fun h_in ↦ hx₀_not ((hF_iff θ₀ hθ₀ x₀).mpr h_in)
  rcases Metric.isOpen_iff.mp hF_closed.isOpen_compl (θ₀, x₀) h_not_F with ⟨r, hr, h_ball⟩
  refine ⟨r, hr, fun θ hθ x _ hθ_lt hx_lt hx_in ↦ ?_⟩
  have h_dist : dist (θ, x) (θ₀, x₀) < r := by
    rw [Prod.dist_eq, max_lt_iff]; simp only [dist_eq_norm]; exact ⟨hθ_lt, hx_lt⟩
  exact h_ball h_dist ((hF_iff θ hθ x).mp hx_in)

private lemma exists_finite_subcover_radius {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hK_ne : K.Nonempty)
    (r : EuclideanSpace ℝ (Fin n) → ℝ) (hr_pos : ∀ y, 0 < r y) :
    ∃ δ > 0, ∀ x₀ ∈ K, ∃ y ∈ K, δ ≤ r y ∧ ‖x₀ - y‖ < r y := by
  classical
  have h_cover : K ⊆ ⋃ x₀ ∈ K, Metric.ball x₀ (r x₀) :=
    fun x₀ hx₀ ↦ mem_iUnion₂.mpr ⟨x₀, hx₀, Metric.mem_ball_self (hr_pos x₀)⟩
  rcases hK.elim_finite_subcover_image (fun x₀ _ ↦ Metric.isOpen_ball) h_cover with
    ⟨F, hFK, hF_fin, hF_cov⟩
  lift F to Finset (EuclideanSpace ℝ (Fin n)) using hF_fin
  have hF_ne : F.Nonempty := by
    rcases hK_ne with ⟨x₀, hx₀⟩; rcases mem_iUnion₂.mp (hF_cov hx₀) with ⟨y, hyF, _⟩; exact ⟨y, hyF⟩
  refine ⟨F.inf' hF_ne r, (Finset.lt_inf'_iff _).mpr (fun y _ ↦ hr_pos y), fun x₀ hx₀ ↦ ?_⟩
  rcases mem_iUnion₂.mp (hF_cov hx₀) with ⟨y, hyF, hx₀_ball⟩
  exact ⟨y, hFK hyF, Finset.inf'_le r hyF, by simpa [Metric.mem_ball, dist_eq_norm] using hx₀_ball⟩

/-- Pointwise relative version of **Lemma 5.1** (`\label{lem_sub}`, lines 682–688):
if `C_1 : \Theta \rightrightarrows X` is upper hemicontinuous at `\theta_0 \in \Theta` with
`C_1(\theta_0)` compact and `C_1(\theta) \subseteq X` for all `\theta \in \Theta`, and
`C_2 : \Theta \rightrightarrows X` has relatively closed graph in `\Theta \times X`, then
`\theta \mapsto C_1(\theta) \cap C_2(\theta)` is upper hemicontinuous at `\theta_0` within
`\Theta`. -/
theorem lem_sub_rel_at {n k : ℕ}
    {C₁ C₂ : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n))}
    {X : Set (EuclideanSpace ℝ (Fin n))} {Θ : Set (EuclideanSpace ℝ (Fin k))}
    {θ₀ : EuclideanSpace ℝ (Fin k)}
    (hθ₀ : θ₀ ∈ Θ) (hC₁X : ∀ θ ∈ Θ, C₁ θ ⊆ X) (hC₁_comp : IsCompact (C₁ θ₀))
    (hC₁_uhc : IsUpperHemicontinuousAt C₁ Θ θ₀)
    (hC₂_closed : IsRelClosedCorrespondence C₂ X Θ) :
    IsUpperHemicontinuousAt (fun θ ↦ C₁ θ ∩ C₂ θ) Θ θ₀ := by
  classical
  rw [isUpperHemicontinuousAt_iff] at hC₁_uhc ⊢
  intro ε hε
  let K : Set (EuclideanSpace ℝ (Fin n)) := C₁ θ₀ \ Metric.thickening (ε / 2) (C₁ θ₀ ∩ C₂ θ₀)
  have hK_comp : IsCompact K := hC₁_comp.diff Metric.isOpen_thickening
  have h_sep : ∃ η > 0, η ≤ ε / 2 ∧
      ∀ x₀ ∈ K, ∀ θ ∈ Θ, ∀ x ∈ X, ‖θ - θ₀‖ < η → ‖x - x₀‖ < η → x ∉ C₂ θ := by
    rcases K.eq_empty_or_nonempty with h_emp | hK_ne
    · refine ⟨ε / 2, half_pos hε, le_rfl, fun x₀ hx₀ ↦ ?_⟩
      rw [h_emp] at hx₀; exact False.elim (notMem_empty x₀ hx₀)
    have h_pt : ∀ x₀ : EuclideanSpace ℝ (Fin n), ∃ r > 0,
        x₀ ∈ K → ∀ θ ∈ Θ, ∀ x ∈ X, ‖θ - θ₀‖ < 2 * r → ‖x - x₀‖ < 2 * r → x ∉ C₂ θ := fun x₀ ↦ by
      by_cases hx₀ : x₀ ∈ K
      · have hx₀_not_C₂ : x₀ ∉ C₂ θ₀ := fun hx₀_C₂ ↦
          hx₀.2 (Metric.self_subset_thickening (half_pos hε) _ ⟨hx₀.1, hx₀_C₂⟩)
        rcases hC₂_closed θ₀ hθ₀ x₀ (hC₁X θ₀ hθ₀ hx₀.1) hx₀_not_C₂ with ⟨d, hd, h_ball⟩
        exact ⟨d / 2, half_pos hd,
          fun _ θ hθ x hx hθ_lt hx_lt ↦ h_ball θ hθ x hx (by linarith) (by linarith)⟩
      · exact ⟨1, zero_lt_one, fun h_in ↦ False.elim (hx₀ h_in)⟩
    choose r hr_pos hr_spec using h_pt
    rcases exists_finite_subcover_radius hK_comp hK_ne r hr_pos with ⟨δ₀, hδ₀_pos, h_cov⟩
    refine ⟨min (ε / 2) δ₀, lt_min (half_pos hε) hδ₀_pos, min_le_left _ _,
      fun x₀ hx₀ θ hθ x hx hθ_lt hx_lt ↦ ?_⟩
    rcases h_cov x₀ hx₀ with ⟨y, hyK, hδ₀_le, hx₀y⟩
    have hη_le : min (ε / 2) δ₀ ≤ r y := le_trans (min_le_right _ _) hδ₀_le
    have hxy : ‖x - y‖ < 2 * r y := by
      calc
        ‖x - y‖ = ‖(x - x₀) + (x₀ - y)‖ := by congr 1; abel
        _ ≤ ‖x - x₀‖ + ‖x₀ - y‖ := norm_add_le _ _
        _ < min (ε / 2) δ₀ + r y := add_lt_add hx_lt hx₀y
        _ ≤ 2 * r y := by linarith
    exact hr_spec y hyK θ hθ x hx (by linarith) hxy
  rcases h_sep with ⟨η, hη_pos, hη_le, h_sep_spec⟩
  rcases hC₁_uhc η hη_pos with ⟨δ₁, hδ₁, h_uhc⟩
  refine ⟨min η δ₁, lt_min hη_pos hδ₁, fun θ hθ hθ_dist x hx_inter ↦ ?_⟩
  have hθ_η : ‖θ - θ₀‖ < η := lt_of_lt_of_le hθ_dist (min_le_left _ _)
  have hθ_δ₁ : ‖θ - θ₀‖ < δ₁ := lt_of_lt_of_le hθ_dist (min_le_right _ _)
  rcases mem_thickening_iff_exists_norm_sub_lt.mp (h_uhc θ hθ hθ_δ₁ hx_inter.1) with
    ⟨x₀, hx₀_C₁, hxx₀⟩
  have hx₀_in_th : x₀ ∈ Metric.thickening (ε / 2) (C₁ θ₀ ∩ C₂ θ₀) := by
    by_contra h_not
    exact h_sep_spec x₀ ⟨hx₀_C₁, h_not⟩ θ hθ x (hC₁X θ hθ hx_inter.1) hθ_η
      (by rwa [norm_sub_rev]) hx_inter.2
  rcases mem_thickening_iff_exists_norm_sub_lt.mp hx₀_in_th with ⟨y, hy_inter, hyx₀⟩
  rw [mem_thickening_iff_exists_norm_sub_lt]
  refine ⟨y, hy_inter, ?_⟩
  calc
    ‖y - x‖ = ‖(y - x₀) + (x₀ - x)‖ := by congr 1; abel
    _ ≤ ‖y - x₀‖ + ‖x₀ - x‖ := norm_add_le _ _
    _ < ε / 2 + η := add_lt_add hyx₀ hxx₀
    _ ≤ ε := by linarith

/-- **Lemma 5.1 at a point** (`\label{lem_sub}`, lines 682–688):
If `C_1, C_2 : \Theta \rightrightarrows \mathbb{R}^n` are correspondences, `C_1` is upper
hemicontinuous at `\theta_0 \in \Theta` with `C_1(\theta_0)` compact, and `C_2` is closed on
`\Theta`, then `C_1 \cap C_2` is upper hemicontinuous at `\theta_0` within `\Theta`. -/
theorem lem_sub_at {n k : ℕ}
    {C₁ C₂ : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n))}
    {Θ : Set (EuclideanSpace ℝ (Fin k))} {θ₀ : EuclideanSpace ℝ (Fin k)}
    (hθ₀ : θ₀ ∈ Θ) (hC₁_comp : IsCompact (C₁ θ₀)) (hC₁_uhc : IsUpperHemicontinuousAt C₁ Θ θ₀)
    (hC₂_closed : IsClosedCorrespondence C₂ Θ) :
    IsUpperHemicontinuousAt (fun θ ↦ C₁ θ ∩ C₂ θ) Θ θ₀ :=
  lem_sub_rel_at hθ₀ (fun _ _ ↦ subset_univ _) hC₁_comp hC₁_uhc
    (hC₂_closed.isRelClosedCorrespondence Set.univ)

/-- **Lemma 5.1** (`\label{lem_sub}`, lines 682–688):
If `C_1, C_2 : \Theta \rightrightarrows \mathbb{R}^n` are correspondences on `\Theta`, `C_1` is
upper hemicontinuous and compact-valued on `\Theta`, and `C_2` is closed on `\Theta`, then
`C_1 \cap C_2 : \theta \mapsto C_1(\theta) \cap C_2(\theta)` is upper hemicontinuous on `\Theta`. -/
theorem lem_sub {n k : ℕ}
    {C₁ C₂ : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n))}
    {Θ : Set (EuclideanSpace ℝ (Fin k))}
    (hC₁_comp : ∀ θ ∈ Θ, IsCompact (C₁ θ)) (hC₁_uhc : IsUpperHemicontinuousOn C₁ Θ)
    (hC₂_closed : IsClosedCorrespondence C₂ Θ) :
    IsUpperHemicontinuousOn (fun θ ↦ C₁ θ ∩ C₂ θ) Θ := by
  rw [isUpperHemicontinuousOn_def] at hC₁_uhc ⊢
  exact fun θ₀ hθ₀ ↦ lem_sub_at hθ₀ (hC₁_comp θ₀ hθ₀) (hC₁_uhc θ₀ hθ₀) hC₂_closed

/-- Compactness of the `\gamma`-suboptimal policy set `C^\gamma(\theta)` when `C(\theta)` is compact
and `x \mapsto f(x, \theta)` is continuous on `C(\theta)` (`\label{pro_sub}`, line 689). -/
theorem isCompact_suboptimalPolicy {n k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ}
    {C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n))}
    {γ : ℝ} {θ : EuclideanSpace ℝ (Fin k)}
    (hC_comp : IsCompact (C θ)) (hf : ContinuousOn (fun x ↦ f x θ) (C θ)) :
    IsCompact (suboptimalPolicy f C γ θ) := by
  have h_eq : suboptimalPolicy f C γ θ = (Subtype.val : C θ → EuclideanSpace ℝ (Fin n)) ''
      ((fun x : C θ ↦ |f x.1 θ - optimalValue f C θ|) ⁻¹' Set.Iic γ) := by
    ext x; rw [mem_suboptimalPolicy_iff]
    exact ⟨fun ⟨hx, hfx⟩ ↦ ⟨⟨x, hx⟩, hfx, rfl⟩, fun ⟨⟨_, hy⟩, hfy, rfl⟩ ↦ ⟨hy, hfy⟩⟩
  rw [h_eq]
  have : CompactSpace (C θ) := isCompact_iff_compactSpace.mp hC_comp
  have h_cont : Continuous (fun x : C θ ↦ |f x.1 θ - optimalValue f C θ|) :=
    ((continuousOn_iff_continuous_domRestrict.mp hf).sub continuous_const).abs
  exact (isClosed_Iic.preimage h_cont).isCompact.image continuous_subtype_val

/-- Nonemptiness of the `\gamma`-suboptimal policy set `C^\gamma(\theta)` for `\gamma \ge 0` when
`C(\theta)` is nonempty and compact and `x \mapsto f(x, \theta)` is continuous on `C(\theta)`. -/
theorem suboptimalPolicy_nonempty {n k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ}
    {C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n))}
    {γ : ℝ} {θ : EuclideanSpace ℝ (Fin k)}
    (hC_comp : IsCompact (C θ)) (hC_ne : (C θ).Nonempty)
    (hf : ContinuousOn (fun x ↦ f x θ) (C θ)) (hγ : 0 ≤ γ) :
    (suboptimalPolicy f C γ θ).Nonempty :=
  (optimalPolicy_nonempty hC_comp hC_ne hf).mono (optimalPolicy_subset_suboptimalPolicy f C hγ θ)

/-- **Proposition 5.1 at a point** (`\label{pro_sub}`, lines 675–680, 689–690):
Under the standing assumptions (`SatisfiesStandingAssumptions f X Θ C`), for any
`\theta_0 \in \Theta` and `\gamma \in \mathbb{R}`, the `\gamma`-suboptimal policy correspondence
`C^\gamma(\theta) = \{x \in C(\theta) \mid |f(x, \theta) - f^\ast(\theta)| \le \gamma\}` is compact
at `\theta_0` and upper hemicontinuous at `\theta_0` within `\Theta` (and nonempty when
`\gamma \ge 0`). -/
theorem pro_sub_at {n k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {Θ : Set (EuclideanSpace ℝ (Fin k))}
    {C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n))}
    (γ : ℝ) {θ₀ : EuclideanSpace ℝ (Fin k)}
    (h_assum : SatisfiesStandingAssumptions f X Θ C) (hθ₀ : θ₀ ∈ Θ) :
    IsCompact (suboptimalPolicy f C γ θ₀) ∧
      IsUpperHemicontinuousAt (suboptimalPolicy f C γ) Θ θ₀ ∧
      (0 ≤ γ → (suboptimalPolicy f C γ θ₀).Nonempty) := by
  rcases (satisfiesStandingAssumptions_iff f X Θ C).mp h_assum with
    ⟨hf_cont, hCX, hC_comp, hC_ne, hC_cont⟩
  have h_comp : IsCompact (suboptimalPolicy f C γ θ₀) :=
    isCompact_suboptimalPolicy (hC_comp θ₀ hθ₀) (h_assum.continuousOn_slice hθ₀)
  have h_ne : 0 ≤ γ → (suboptimalPolicy f C γ θ₀).Nonempty := fun hγ ↦
    suboptimalPolicy_nonempty (hC_comp θ₀ hθ₀) (hC_ne θ₀ hθ₀) (h_assum.continuousOn_slice hθ₀) hγ
  let C₂ : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n)) :=
    fun θ ↦ {x | |f x θ - optimalValue f C θ| ≤ γ}
  have h_inter : suboptimalPolicy f C γ = fun θ ↦ C θ ∩ C₂ θ := by
    ext θ x; simp [mem_suboptimalPolicy_iff, C₂]
  have hC₂_rel : IsRelClosedCorrespondence C₂ X Θ := by
    intro θ₁ hθ₁ x₁ hx₁ hx₁_not
    have h_gt : γ < |f x₁ θ₁ - optimalValue f C θ₁| := not_le.mp hx₁_not
    let η : ℝ := (|f x₁ θ₁ - optimalValue f C θ₁| - γ) / 2
    have hη_pos : 0 < η := by dsimp [η]; linarith
    have hx₁θ₁ : (x₁, θ₁) ∈ X ×ˢ Θ := ⟨hx₁, hθ₁⟩
    rcases Metric.continuousWithinAt_iff.mp (hf_cont (x₁, θ₁) hx₁θ₁) η hη_pos with ⟨r₁, hr₁, hf_b⟩
    rcases Metric.continuousWithinAt_iff.mp
        (h_assum.continuousOn_optimalValue θ₁ hθ₁) η hη_pos with ⟨r₂, hr₂, hfstar_b⟩
    refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun θ hθ x hx hθ_lt hx_lt hx_in ↦ ?_⟩
    have hxθ : (x, θ) ∈ X ×ˢ Θ := ⟨hx, hθ⟩
    have h_dist_f : dist (x, θ) (x₁, θ₁) < r₁ := by
      rw [Prod.dist_eq, max_lt_iff]; simp only [dist_eq_norm]
      exact ⟨lt_of_lt_of_le hx_lt (min_le_left _ _), lt_of_lt_of_le hθ_lt (min_le_left _ _)⟩
    have h_dist_fstar : dist θ θ₁ < r₂ := by
      rw [dist_eq_norm]; exact lt_of_lt_of_le hθ_lt (min_le_right _ _)
    have h1 : |f x θ - f x₁ θ₁| < η := by simpa [Real.dist_eq] using hf_b hxθ h_dist_f
    have h2 : |optimalValue f C θ - optimalValue f C θ₁| < η := by
      simpa [Real.dist_eq] using hfstar_b hθ h_dist_fstar
    have h_tri1 := abs_add_le (f x θ - optimalValue f C θ) (f x₁ θ₁ - f x θ)
    have h_tri2 := abs_add_le ((f x θ - optimalValue f C θ) + (f x₁ θ₁ - f x θ))
      (optimalValue f C θ - optimalValue f C θ₁)
    have h_alg : ((f x θ - optimalValue f C θ) + (f x₁ θ₁ - f x θ)) +
        (optimalValue f C θ - optimalValue f C θ₁) = f x₁ θ₁ - optimalValue f C θ₁ := by ring
    rw [h_alg] at h_tri2
    have h1' : |f x₁ θ₁ - f x θ| < η := by rwa [abs_sub_comm]
    have hx_le : |f x θ - optimalValue f C θ| ≤ γ := hx_in
    dsimp [η] at h1' h2; linarith
  have hC_uhc : IsUpperHemicontinuousAt C Θ θ₀ := by
    rw [isContinuousCorrespondenceOn_def] at hC_cont
    exact ((isContinuousCorrespondenceAt_iff C Θ θ₀).mp (hC_cont θ₀ hθ₀)).1
  have h_uhc : IsUpperHemicontinuousAt (suboptimalPolicy f C γ) Θ θ₀ := by
    rw [h_inter]; exact lem_sub_rel_at hθ₀ hCX (hC_comp θ₀ hθ₀) hC_uhc hC₂_rel
  exact ⟨h_comp, h_uhc, h_ne⟩

/-- **Proposition 5.1** (`\label{pro_sub}`, lines 675–680, 689–690):
Under the standing assumptions (`SatisfiesStandingAssumptions f X Θ C`), for any `\gamma \ge 0`,
the `\gamma`-suboptimal policy correspondence `C^\gamma(\theta)` is nonempty-valued, compact-valued,
and upper hemicontinuous on `\Theta`. -/
theorem pro_sub {n k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {Θ : Set (EuclideanSpace ℝ (Fin k))}
    {C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n))}
    {γ : ℝ} (h_assum : SatisfiesStandingAssumptions f X Θ C) (hγ : 0 ≤ γ) :
    (∀ θ ∈ Θ, (suboptimalPolicy f C γ θ).Nonempty) ∧
      (∀ θ ∈ Θ, IsCompact (suboptimalPolicy f C γ θ)) ∧
      IsUpperHemicontinuousOn (suboptimalPolicy f C γ) Θ := by
  rw [isUpperHemicontinuousOn_def]
  exact ⟨fun θ hθ ↦ (pro_sub_at γ h_assum hθ).2.2 hγ, fun θ hθ ↦ (pro_sub_at γ h_assum hθ).1,
    fun θ hθ ↦ (pro_sub_at γ h_assum hθ).2.1⟩

/-! ### Theorem 5.1 (`\label{thm_sub}`, lines 692–725) -/

/-- General simplex convex-combination neighborhood lemma: if a correspondence
`F : \mathbb{R}^k \rightrightarrows \mathbb{R}^n` is upper hemicontinuous at `\theta \in \Theta`,
then for every `r > 0` there exists `\delta > 0` such that for any simplex `v` containing `\theta`
in its convex hull with diameter `d(v) < \delta` and vertex values
`x_{\mathrm{val}}(v_l) \in F(v_l)` (`v_l \in \Theta`), the local linear approximation
`\hat{x}_v(\theta)` lies in `\mathcal{B}_r(\mathrm{Conv}(F(\theta)))`. -/
private lemma simplexPolicyApprox_mem_thickening_convexHull {n k : ℕ}
    {F : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n))}
    {Θ : Set (EuclideanSpace ℝ (Fin k))} {θ : EuclideanSpace ℝ (Fin k)}
    (hF_uhc : IsUpperHemicontinuousAt F Θ θ) {r : ℝ} (hr : 0 < r) :
    ∃ δ > 0, ∀ (v : Fin (k + 1) → EuclideanSpace ℝ (Fin k))
      (x_val : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)),
      θ ∈ convexHull ℝ (Set.range v) →
      (∀ l : Fin (k + 1), v l ∈ Θ ∧ x_val (v l) ∈ F (v l)) →
      simplexDiam v < δ →
      simplexPolicyApprox v x_val θ ∈ Metric.thickening r (convexHull ℝ (F θ)) := by
  rw [isUpperHemicontinuousAt_iff] at hF_uhc
  rcases hF_uhc r hr with ⟨δ, hδ, h_uhc⟩
  refine ⟨δ, hδ, fun v x_val hθ_conv hv_mem h_diam ↦ ?_⟩
  have h_vertex_th : ∀ l : Fin (k + 1), ∃ y ∈ F θ, ‖y - x_val (v l)‖ < r := fun l ↦ by
    have h_dist : ‖v l - θ‖ < δ :=
      lt_of_le_of_lt (norm_sub_le_simplexDiam v (vertex_mem_convexHull_range v l) hθ_conv) h_diam
    exact mem_thickening_iff_exists_norm_sub_lt.mp (h_uhc (v l) (hv_mem l).1 h_dist (hv_mem l).2)
  choose y hy_mem hy_dist using h_vertex_th
  have hw := (isBarycentricWeights_iff v θ (barycentricWeights v θ)).mp
    (barycentricWeights_spec hθ_conv)
  let w := barycentricWeights v θ
  let y_comb : EuclideanSpace ℝ (Fin n) := ∑ l : Fin (k + 1), w l • y l
  have hy_comb_mem : y_comb ∈ convexHull ℝ (F θ) :=
    (convex_convexHull ℝ (F θ)).sum_mem (fun l _ ↦ hw.1 l) hw.2.1
      (fun l _ ↦ subset_convexHull ℝ (F θ) (hy_mem l))
  rw [mem_thickening_iff_exists_norm_sub_lt]
  refine ⟨y_comb, hy_comb_mem, ?_⟩
  have h_sub_eq : y_comb - simplexPolicyApprox v x_val θ =
      ∑ l : Fin (k + 1), w l • (y l - x_val (v l)) := by
    dsimp [y_comb, w]; rw [simplexPolicyApprox_def, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun l _ ↦ (smul_sub (w l) (y l) (x_val (v l))).symm)
  rw [h_sub_eq]
  have h_sum_ne : ∑ l ∈ (Finset.univ : Finset (Fin (k + 1))), w l ≠ 0 := by
    rw [hw.2.1]; exact one_ne_zero
  rcases Finset.exists_ne_zero_of_sum_ne_zero h_sum_ne with ⟨l₀, hl₀_univ, hl₀_ne⟩
  have hl₀_pos : 0 < w l₀ := lt_of_le_of_ne (hw.1 l₀) (Ne.symm hl₀_ne)
  calc
    ‖∑ l : Fin (k + 1), w l • (y l - x_val (v l))‖ ≤
        ∑ l : Fin (k + 1), ‖w l • (y l - x_val (v l))‖ := norm_sum_le _ _
    _ = ∑ l : Fin (k + 1), w l * ‖y l - x_val (v l)‖ := by
      refine Finset.sum_congr rfl (fun l _ ↦ ?_); rw [norm_smul, Real.norm_of_nonneg (hw.1 l)]
    _ < ∑ l : Fin (k + 1), w l * r :=
      Finset.sum_lt_sum (fun l _ ↦ mul_le_mul_of_nonneg_left (le_of_lt (hy_dist l)) (hw.1 l))
        ⟨l₀, hl₀_univ, mul_lt_mul_of_pos_left (hy_dist l₀) hl₀_pos⟩
    _ = (∑ l : Fin (k + 1), w l) * r := by rw [← Finset.sum_mul]
    _ = r := by rw [hw.2.1, one_mul]

/-- **Theorem 5.1(a)** (`\label{thm_sub}`(a), lines 698, 704–708):
Under the standing assumptions (`SatisfiesStandingAssumptions f X Θ C`), let `\theta \in \Theta`
satisfy `\mathrm{Conv}(C^\gamma(\theta)) \subseteq C(\theta)`. Then for every `\varepsilon > 0`,
there exists `\delta > 0` such that for any simplex `v` containing `\theta` in its convex hull
with vertex samples `v_l \in \Theta`, `x^\gamma(v_l) \in C^\gamma(v_l)`, and diameter
`d(v) < \delta`, the local linear policy approximation `\hat{x}_v(\theta)` is an
`\varepsilon`-infeasible solution (`\hat{x}_v(\theta) \in \mathcal{B}_\varepsilon(C(\theta))`). -/
theorem thm_sub_infeasible {n k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {Θ : Set (EuclideanSpace ℝ (Fin k))}
    {C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n))}
    {γ : ℝ} {θ : EuclideanSpace ℝ (Fin k)}
    (h_assum : SatisfiesStandingAssumptions f X Θ C) (hθ : θ ∈ Θ)
    (h_conv_sub : convexHull ℝ (suboptimalPolicy f C γ θ) ⊆ C θ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (v : Fin (k + 1) → EuclideanSpace ℝ (Fin k))
      (x_gamma : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)),
      θ ∈ convexHull ℝ (Set.range v) →
      (∀ l : Fin (k + 1), v l ∈ Θ ∧ x_gamma (v l) ∈ suboptimalPolicy f C γ (v l)) →
      simplexDiam v < δ →
      IsEpsInfeasible C ε θ (simplexPolicyApprox v x_gamma θ) := by
  rcases simplexPolicyApprox_mem_thickening_convexHull (pro_sub_at γ h_assum hθ).2.1 hε with
    ⟨δ, hδ, h_approx⟩
  refine ⟨δ, hδ, fun v x_gamma hθ_conv hv_mem h_diam ↦ ?_⟩
  rw [isEpsInfeasible_iff]
  exact Metric.thickening_subset_of_subset ε h_conv_sub
    (h_approx v x_gamma hθ_conv hv_mem h_diam)

/-- If `\mathrm{Conv}(C^\gamma(\theta)) \subseteq C(\theta)` and
`|f(x, \theta) - f^\ast(\theta)| \le \gamma` for all `x \in \mathrm{Conv}(C^\gamma(\theta))`,
then `\mathrm{Conv}(C^\gamma(\theta)) = C^\gamma(\theta)` (line 723). -/
theorem convexHull_suboptimalPolicy_eq_of_subset {n k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ}
    {C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n))}
    {γ : ℝ} {θ : EuclideanSpace ℝ (Fin k)}
    (h_conv_sub : convexHull ℝ (suboptimalPolicy f C γ θ) ⊆ C θ)
    (h_sub_conv : ∀ x ∈ convexHull ℝ (suboptimalPolicy f C γ θ),
      |f x θ - optimalValue f C θ| ≤ γ) :
    convexHull ℝ (suboptimalPolicy f C γ θ) = suboptimalPolicy f C γ θ := by
  apply Subset.antisymm
  · intro x hx; rw [mem_suboptimalPolicy_iff]; exact ⟨h_conv_sub hx, h_sub_conv x hx⟩
  · exact subset_convexHull ℝ _

private lemma continuousAt_slice_of_satisfiesStandingAssumptions_univ {n k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ}
    {Θ : Set (EuclideanSpace ℝ (Fin k))}
    {C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n))}
    (h : SatisfiesStandingAssumptions f Set.univ Θ C)
    {θ : EuclideanSpace ℝ (Fin k)} (hθ : θ ∈ Θ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ContinuousAt (fun x ↦ f x θ) x₀ := by
  have hf_joint := ((satisfiesStandingAssumptions_iff f Set.univ Θ C).mp h).1
  have h_on : ContinuousOn (fun x ↦ f x θ) Set.univ := by
    have h_emb : ContinuousOn (fun x : EuclideanSpace ℝ (Fin n) ↦ (x, θ)) Set.univ :=
      Continuous.continuousOn (continuous_id.prodMk continuous_const)
    exact hf_joint.comp h_emb (fun x _ ↦ ⟨trivial, hθ⟩)
  exact (continuousOn_univ.mp h_on).continuousAt

/-- **Theorem 5.1(b)** (`\label{thm_sub}`(b), lines 699, 710–724):
Under the standing assumptions (`SatisfiesStandingAssumptions f Set.univ Θ C`), let
`\theta \in \Theta` satisfy
`|f(x, \theta) - f^\ast(\theta)| \le \gamma` for all `x \in \mathrm{Conv}(C^\gamma(\theta))`.
Then for every `\varepsilon > 0`, there exists `\delta > 0` such that for any simplex `v`
containing `\theta` in its convex hull with vertex samples `v_l \in \Theta`,
`x^\gamma(v_l) \in C^\gamma(v_l)`, and diameter `d(v) < \delta`, the local linear policy
approximation `\hat{x}_v(\theta)` is an `(\varepsilon + \gamma)`-suboptimal solution. -/
theorem thm_sub_suboptimal {n k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ}
    {Θ : Set (EuclideanSpace ℝ (Fin k))}
    {C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n))}
    {γ : ℝ} {θ : EuclideanSpace ℝ (Fin k)}
    (h_assum : SatisfiesStandingAssumptions f Set.univ Θ C) (hθ : θ ∈ Θ)
    (h_sub_conv : ∀ x ∈ convexHull ℝ (suboptimalPolicy f C γ θ),
      |f x θ - optimalValue f C θ| ≤ γ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (v : Fin (k + 1) → EuclideanSpace ℝ (Fin k))
      (x_gamma : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)),
      θ ∈ convexHull ℝ (Set.range v) →
      (∀ l : Fin (k + 1), v l ∈ Θ ∧ x_gamma (v l) ∈ suboptimalPolicy f C γ (v l)) →
      simplexDiam v < δ →
      IsEpsSuboptimal f C (ε + γ) θ (simplexPolicyApprox v x_gamma θ) := by
  classical
  have hf_cont : ∀ x₀ ∈ convexHull ℝ (suboptimalPolicy f C γ θ),
      ContinuousAt (fun x ↦ f x θ) x₀ :=
    fun x₀ _ ↦ continuousAt_slice_of_satisfiesStandingAssumptions_univ h_assum hθ x₀
  let K : Set (EuclideanSpace ℝ (Fin n)) := convexHull ℝ (suboptimalPolicy f C γ θ)
  have hK_comp : IsCompact K := lem_main (pro_sub_at γ h_assum hθ).1
  have h_unif : ∃ δ' > 0, ∀ x₀ ∈ K, ∀ x' : EuclideanSpace ℝ (Fin n),
      ‖x₀ - x'‖ < δ' → |f x' θ - f x₀ θ| < ε := by
    rcases K.eq_empty_or_nonempty with h_emp | hK_ne
    · refine ⟨1, zero_lt_one, fun x₀ hx₀ ↦ ?_⟩
      rw [h_emp] at hx₀; exact False.elim (notMem_empty x₀ hx₀)
    have h_pt : ∀ x₀ : EuclideanSpace ℝ (Fin n), ∃ r > 0,
        x₀ ∈ K → ∀ x' : EuclideanSpace ℝ (Fin n), ‖x₀ - x'‖ < 2 * r →
          |f x' θ - f x₀ θ| < ε / 2 := fun x₀ ↦ by
      by_cases hx₀ : x₀ ∈ K
      · rcases Metric.continuousAt_iff.mp (hf_cont x₀ hx₀) (ε / 2) (half_pos hε) with ⟨d, hd, h_b⟩
        refine ⟨d / 2, half_pos hd, fun _ x' hx' ↦ ?_⟩
        have h_dist : dist x' x₀ < d := by rw [dist_eq_norm, norm_sub_rev]; linarith
        simpa [Real.dist_eq] using h_b h_dist
      · exact ⟨1, zero_lt_one, fun h_in ↦ False.elim (hx₀ h_in)⟩
    choose r hr_pos hr_spec using h_pt
    rcases exists_finite_subcover_radius hK_comp hK_ne r hr_pos with ⟨δ', hδ'_pos, h_cov⟩
    refine ⟨δ', hδ'_pos, fun x₀ hx₀ x' hx' ↦ ?_⟩
    rcases h_cov x₀ hx₀ with ⟨y, hyK, hδ'_le, hx₀y⟩
    have hyx' : ‖y - x'‖ < 2 * r y := by
      calc
        ‖y - x'‖ = ‖(y - x₀) + (x₀ - x')‖ := by congr 1; abel
        _ ≤ ‖y - x₀‖ + ‖x₀ - x'‖ := norm_add_le _ _
        _ = ‖x₀ - y‖ + ‖x₀ - x'‖ := by rw [norm_sub_rev y x₀]
        _ < r y + δ' := add_lt_add hx₀y hx'
        _ ≤ 2 * r y := by linarith
    have h1 := hr_spec y hyK x' hyx'
    have h2 := hr_spec y hyK x₀ (by rw [norm_sub_rev]; linarith [hr_pos y])
    calc
      |f x' θ - f x₀ θ| = |(f x' θ - f y θ) - (f x₀ θ - f y θ)| := by ring_nf
      _ ≤ |f x' θ - f y θ| + |f x₀ θ - f y θ| := abs_sub _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε
  rcases h_unif with ⟨δ', hδ'_pos, h_unif_spec⟩
  rcases simplexPolicyApprox_mem_thickening_convexHull (pro_sub_at γ h_assum hθ).2.1 hδ'_pos with
    ⟨δ, hδ, h_approx⟩
  refine ⟨δ, hδ, fun v x_gamma hθ_conv hv_mem h_diam ↦ ?_⟩
  rw [isEpsSuboptimal_iff]
  rcases mem_thickening_iff_exists_norm_sub_lt.mp (h_approx v x_gamma hθ_conv hv_mem h_diam) with
    ⟨x₀, hx₀_K, hx₀_dist⟩
  have h_fdiff : |f (simplexPolicyApprox v x_gamma θ) θ - f x₀ θ| < ε :=
    h_unif_spec x₀ hx₀_K (simplexPolicyApprox v x_gamma θ) hx₀_dist
  have h_x₀_sub : |f x₀ θ - optimalValue f C θ| ≤ γ := h_sub_conv x₀ hx₀_K
  calc
    |f (simplexPolicyApprox v x_gamma θ) θ - optimalValue f C θ| =
        |(f (simplexPolicyApprox v x_gamma θ) θ - f x₀ θ) +
          (f x₀ θ - optimalValue f C θ)| := by ring_nf
    _ ≤ |f (simplexPolicyApprox v x_gamma θ) θ - f x₀ θ| +
          |f x₀ θ - optimalValue f C θ| := abs_add_le _ _
    _ < ε + γ := add_lt_add_of_lt_of_le h_fdiff h_x₀_sub

/-- **Theorem 5.1** (`\label{thm_sub}`, lines 692–725):
Independent `\varepsilon`-infeasibility (part (a)) and `(\varepsilon + \gamma)`-suboptimality
(part (b)) of the local linear policy approximation constructed from `\gamma`-suboptimal training
samples. -/
theorem thm_sub {n k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ}
    {Θ : Set (EuclideanSpace ℝ (Fin k))}
    {C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n))}
    {γ : ℝ} {θ : EuclideanSpace ℝ (Fin k)}
    (h_assum : SatisfiesStandingAssumptions f Set.univ Θ C) (hθ : θ ∈ Θ)
    {ε : ℝ} (hε : 0 < ε) :
    (convexHull ℝ (suboptimalPolicy f C γ θ) ⊆ C θ →
      ∃ δ > 0, ∀ (v : Fin (k + 1) → EuclideanSpace ℝ (Fin k))
        (x_gamma : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)),
        θ ∈ convexHull ℝ (Set.range v) →
        (∀ l : Fin (k + 1), v l ∈ Θ ∧ x_gamma (v l) ∈ suboptimalPolicy f C γ (v l)) →
        simplexDiam v < δ →
        IsEpsInfeasible C ε θ (simplexPolicyApprox v x_gamma θ)) ∧
    ((∀ x ∈ convexHull ℝ (suboptimalPolicy f C γ θ),
        |f x θ - optimalValue f C θ| ≤ γ) →
      ∃ δ > 0, ∀ (v : Fin (k + 1) → EuclideanSpace ℝ (Fin k))
        (x_gamma : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)),
        θ ∈ convexHull ℝ (Set.range v) →
        (∀ l : Fin (k + 1), v l ∈ Θ ∧ x_gamma (v l) ∈ suboptimalPolicy f C γ (v l)) →
        simplexDiam v < δ →
        IsEpsSuboptimal f C (ε + γ) θ (simplexPolicyApprox v x_gamma θ)) :=
  ⟨fun h_conv_sub ↦ thm_sub_infeasible h_assum hθ h_conv_sub hε,
   fun h_sub_conv ↦ thm_sub_suboptimal h_assum hθ h_sub_conv hε⟩

/-- **Theorem 5.1 for the global piecewise linear policy approximation**
`piecewiseLinearPolicyApprox S x_gamma θ` on any simplicial triangulation `S`
(`\label{thm_sub}`, lines 692–725), decoupling parts (a) and (b) and quantifying `d` inside
`\exists \delta > 0`. -/
theorem thm_sub_piecewiseLinear {n k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ}
    {Θ : Set (EuclideanSpace ℝ (Fin k))}
    {C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n))}
    {γ : ℝ} {θ : EuclideanSpace ℝ (Fin k)}
    (h_assum : SatisfiesStandingAssumptions f Set.univ Θ C) (hθ : θ ∈ Θ)
    {ε : ℝ} (hε : 0 < ε) :
    (convexHull ℝ (suboptimalPolicy f C γ θ) ⊆ C θ →
      ∃ δ > 0, ∀ (d : ℕ) (S : Fin d → Fin (k + 1) → EuclideanSpace ℝ (Fin k))
        (x_gamma : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)),
        (∃ j : Fin d, θ ∈ convexHull ℝ (Set.range (S j))) →
        (∀ j : Fin d, ∀ l : Fin (k + 1),
          S j l ∈ Θ ∧ x_gamma (S j l) ∈ suboptimalPolicy f C γ (S j l)) →
        (∀ j : Fin d, θ ∈ convexHull ℝ (Set.range (S j)) → simplexDiam (S j) < δ) →
        IsEpsInfeasible C ε θ (piecewiseLinearPolicyApprox S x_gamma θ)) ∧
    ((∀ x ∈ convexHull ℝ (suboptimalPolicy f C γ θ),
        |f x θ - optimalValue f C θ| ≤ γ) →
      ∃ δ > 0, ∀ (d : ℕ) (S : Fin d → Fin (k + 1) → EuclideanSpace ℝ (Fin k))
        (x_gamma : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)),
        (∃ j : Fin d, θ ∈ convexHull ℝ (Set.range (S j))) →
        (∀ j : Fin d, ∀ l : Fin (k + 1),
          S j l ∈ Θ ∧ x_gamma (S j l) ∈ suboptimalPolicy f C γ (S j l)) →
        (∀ j : Fin d, θ ∈ convexHull ℝ (Set.range (S j)) → simplexDiam (S j) < δ) →
        IsEpsSuboptimal f C (ε + γ) θ (piecewiseLinearPolicyApprox S x_gamma θ)) := by
  classical
  constructor
  · intro h_conv_sub
    rcases thm_sub_infeasible h_assum hθ h_conv_sub hε with ⟨δ, hδ, h_inf⟩
    refine ⟨δ, hδ, fun d S x_gamma hex hv_mem h_diam ↦ ?_⟩
    rw [piecewiseLinearPolicyApprox_def, dite_eq_left_of_eq_true (eq_true hex)]
    let j₀ := Classical.choose hex
    have hj₀ : θ ∈ convexHull ℝ (Set.range (S j₀)) := Classical.choose_spec hex
    exact h_inf (S j₀) x_gamma hj₀ (hv_mem j₀) (h_diam j₀ hj₀)
  · intro h_sub_conv
    rcases thm_sub_suboptimal h_assum hθ h_sub_conv hε with ⟨δ, hδ, h_sub⟩
    refine ⟨δ, hδ, fun d S x_gamma hex hv_mem h_diam ↦ ?_⟩
    rw [piecewiseLinearPolicyApprox_def, dite_eq_left_of_eq_true (eq_true hex)]
    let j₀ := Classical.choose hex
    have hj₀ : θ ∈ convexHull ℝ (Set.range (S j₀)) := Classical.choose_spec hex
    exact h_sub (S j₀) x_gamma hj₀ (hv_mem j₀) (h_diam j₀ hj₀)

/-! ### Convex Parametric Optimization and Perturbed LP/QP Feasibility Tightening
(`\label{eq:2}`, lines 727–745) -/

/-- For a convex optimization problem at parameter `\theta` (where `C(\theta)` is convex and compact
and `x \mapsto f(x, \theta)` is continuous and convex on `C(\theta)`), the optimal policy set
`C^\ast(\theta)` is convex, and `\mathrm{Conv}(C^\ast(\theta)) \subseteq C(\theta)` (line 727). -/
theorem convex_optimalPolicy_of_convexOn {n k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ}
    {C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n))} {θ : EuclideanSpace ℝ (Fin k)}
    (hC_comp : IsCompact (C θ)) (hf_cont : ContinuousOn (fun x ↦ f x θ) (C θ))
    (hf_conv : ConvexOn ℝ (C θ) (fun x ↦ f x θ)) :
    Convex ℝ (optimalPolicy f C θ) ∧ convexHull ℝ (optimalPolicy f C θ) ⊆ C θ := by
  have h_conv : Convex ℝ (optimalPolicy f C θ) := by
    intro x₁ hx₁ x₂ hx₂ a b ha hb hab
    rw [mem_optimalPolicy_iff] at hx₁ hx₂ ⊢
    rcases hx₁ with ⟨hx₁C, hfx₁⟩; rcases hx₂ with ⟨hx₂C, hfx₂⟩
    have hx_mem : a • x₁ + b • x₂ ∈ C θ := hf_conv.1 hx₁C hx₂C ha hb hab
    refine ⟨hx_mem, le_antisymm ?_ (optimalValue_le_of_mem hC_comp hf_cont hx_mem)⟩
    calc
      f (a • x₁ + b • x₂) θ ≤ a * f x₁ θ + b * f x₂ θ := hf_conv.2 hx₁C hx₂C ha hb hab
      _ = (a + b) * optimalValue f C θ := by rw [hfx₁, hfx₂]; ring
      _ = optimalValue f C θ := by rw [hab, one_mul]
  exact ⟨h_conv, convexHull_min (optimalPolicy_subset f C θ) hf_conv.1⟩

/-- For a convex optimization problem at parameter `\theta` with `\gamma \ge 0`, the
`\gamma`-suboptimal policy set `C^\gamma(\theta)` is also convex, satisfies
`\mathrm{Conv}(C^\gamma(\theta)) \subseteq C(\theta)`, and every
`x \in \mathrm{Conv}(C^\gamma(\theta))` satisfies `|f(x, \theta) - f^\ast(\theta)| \le \gamma`
(verifying hypotheses (a) and (b) of Theorem 5.1, line 727). -/
theorem convex_suboptimalPolicy_of_convexOn {n k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ}
    {C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n))}
    {γ : ℝ} {θ : EuclideanSpace ℝ (Fin k)}
    (hC_comp : IsCompact (C θ)) (hf_cont : ContinuousOn (fun x ↦ f x θ) (C θ))
    (hf_conv : ConvexOn ℝ (C θ) (fun x ↦ f x θ)) :
    Convex ℝ (suboptimalPolicy f C γ θ) ∧ convexHull ℝ (suboptimalPolicy f C γ θ) ⊆ C θ ∧
      ∀ x ∈ convexHull ℝ (suboptimalPolicy f C γ θ), |f x θ - optimalValue f C θ| ≤ γ := by
  have h_conv : Convex ℝ (suboptimalPolicy f C γ θ) := by
    intro x₁ hx₁ x₂ hx₂ a b ha hb hab
    rw [mem_suboptimalPolicy_iff] at hx₁ hx₂ ⊢
    rcases hx₁ with ⟨hx₁C, hfx₁⟩; rcases hx₂ with ⟨hx₂C, hfx₂⟩
    have hx_mem : a • x₁ + b • x₂ ∈ C θ := hf_conv.1 hx₁C hx₂C ha hb hab
    refine ⟨hx_mem, ?_⟩
    have h_low : optimalValue f C θ ≤ f (a • x₁ + b • x₂) θ :=
      optimalValue_le_of_mem hC_comp hf_cont hx_mem
    have h1 : f x₁ θ - optimalValue f C θ ≤ γ := le_trans (le_abs_self _) hfx₁
    have h2 : f x₂ θ - optimalValue f C θ ≤ γ := le_trans (le_abs_self _) hfx₂
    rw [abs_of_nonneg (sub_nonneg.mpr h_low)]
    have h_ineq := hf_conv.2 hx₁C hx₂C ha hb hab
    have ha1 : a * (f x₁ θ - optimalValue f C θ) ≤ a * γ := mul_le_mul_of_nonneg_left h1 ha
    have hb2 : b * (f x₂ θ - optimalValue f C θ) ≤ b * γ := mul_le_mul_of_nonneg_left h2 hb
    calc
      f (a • x₁ + b • x₂) θ - optimalValue f C θ ≤
          (a * f x₁ θ + b * f x₂ θ) - (a + b) * optimalValue f C θ := by
        rw [hab, one_mul]; exact sub_le_sub_right h_ineq _
      _ = a * (f x₁ θ - optimalValue f C θ) + b * (f x₂ θ - optimalValue f C θ) := by ring
      _ ≤ a * γ + b * γ := add_le_add ha1 hb2
      _ = γ := by linear_combination γ * hab
  have h_sub_C : convexHull ℝ (suboptimalPolicy f C γ θ) ⊆ C θ :=
    convexHull_min (fun _ hx ↦ ((mem_suboptimalPolicy_iff).mp hx).1) hf_conv.1
  have h_sub_val : ∀ x ∈ convexHull ℝ (suboptimalPolicy f C γ θ),
      |f x θ - optimalValue f C θ| ≤ γ := by
    rw [h_conv.convexHull_eq]; exact fun _ hx ↦ ((mem_suboptimalPolicy_iff).mp hx).2
  exact ⟨h_conv, h_sub_C, h_sub_val⟩

/-- The linear programming objective `c^T x = \sum_{i=1}^n c_i x_i` (`\label{eq:2}`, line 731). -/
noncomputable def lpObjective {n : ℕ} (c x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, c.ofLp i * x.ofLp i

theorem lpObjective_def {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) :
    lpObjective c = fun x ↦ ∑ i : Fin n, c.ofLp i * x.ofLp i := by rfl

@[simp]
theorem lpObjective_apply {n : ℕ} (c x : EuclideanSpace ℝ (Fin n)) :
    lpObjective c x = ∑ i : Fin n, c.ofLp i * x.ofLp i := by rfl

/-- The quadratic programming objective `\frac{1}{2} x^T P x + q^T x` (`\label{eq:3}`, line 735). -/
noncomputable def qpObjective {n : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (q x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * (∑ i : Fin n, x.ofLp i * (P.mulVec x.ofLp) i) + ∑ i : Fin n, q.ofLp i * x.ofLp i

theorem qpObjective_def {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (q : EuclideanSpace ℝ (Fin n)) :
    qpObjective P q = fun x ↦ (1 / 2 : ℝ) * (∑ i : Fin n, x.ofLp i * (P.mulVec x.ofLp) i) +
      ∑ i : Fin n, q.ofLp i * x.ofLp i := by rfl

@[simp]
theorem qpObjective_apply {n : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (q x : EuclideanSpace ℝ (Fin n)) :
    qpObjective P q x = (1 / 2 : ℝ) * (∑ i : Fin n, x.ofLp i * (P.mulVec x.ofLp) i) +
      ∑ i : Fin n, q.ofLp i * x.ofLp i := by rfl

/-- The perturbed linear constraint feasible region
`C_t(\theta) = \{x \in \mathbb{R}^n \mid A x \le \theta - t \mathbf{1}\}` for problems (2) and (3)
(`\label{eq:2}`, lines 730–743). -/
def perturbedLinearFeasible {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, (A.mulVec x.ofLp) i ≤ θ.ofLp i - t}

theorem perturbedLinearFeasible_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) :
    perturbedLinearFeasible A t θ =
      {x | ∀ i : Fin n, (A.mulVec x.ofLp) i ≤ θ.ofLp i - t} := by rfl

@[simp]
theorem mem_perturbedLinearFeasible_iff {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {t : ℝ} {θ x : EuclideanSpace ℝ (Fin n)} :
    x ∈ perturbedLinearFeasible A t θ ↔ ∀ i : Fin n, (A.mulVec x.ofLp) i ≤ θ.ofLp i - t := by rfl

/-- The perturbed linear constraint feasible set `perturbedLinearFeasible A t θ` is convex
(`\label{eq:2}`, line 727). -/
theorem convex_perturbedLinearFeasible {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (θ : EuclideanSpace ℝ (Fin n)) :
    Convex ℝ (perturbedLinearFeasible A t θ) := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  rw [mem_perturbedLinearFeasible_iff] at hx₁ hx₂ ⊢
  intro i
  have h_lin : (A.mulVec (a • x₁ + b • x₂).ofLp) i =
      a * (A.mulVec x₁.ofLp) i + b * (A.mulVec x₂.ofLp) i := by
    change (A.mulVec (a • x₁.ofLp + b • x₂.ofLp)) i = _
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]; rfl
  rw [h_lin]
  have ha1 := mul_le_mul_of_nonneg_left (hx₁ i) ha
  have hb2 := mul_le_mul_of_nonneg_left (hx₂ i) hb
  calc
    a * (A.mulVec x₁.ofLp) i + b * (A.mulVec x₂.ofLp) i ≤
        a * (θ.ofLp i - t) + b * (θ.ofLp i - t) := add_le_add ha1 hb2
    _ = θ.ofLp i - t := by linear_combination (θ.ofLp i - t) * hab

/-- **Feasibility Tightening Guarantee for LP and QP** (`\label{eq:2}`,
lines 670, 727–745):
If a neural network prediction `\hat{x}` is `\varepsilon`-infeasible for the tightened constraint
correspondence `C_t(\theta) = \{x \mid A x \le \theta - t \mathbf{1}\}` where the tightening margin
`t` dominates the `\varepsilon`-ball perturbation `(∑_j |A_{i,j}|) \varepsilon \le t` for every row
`i`, then `\hat{x}` is **strictly feasible** (`A \hat{x} \le \theta`) for the original `t = 0`
problem `C_0(\theta)`. -/
theorem lp_feasible_of_tightened_eps_infeasible {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {t ε : ℝ} {θ x_hat : EuclideanSpace ℝ (Fin n)}
    (h_inf : IsEpsInfeasible (perturbedLinearFeasible A t) ε θ x_hat)
    (ht : ∀ i : Fin n, (∑ j : Fin n, |A i j|) * ε ≤ t) :
    x_hat ∈ perturbedLinearFeasible A 0 θ := by
  rw [isEpsInfeasible_iff, mem_thickening_iff_exists_norm_sub_lt] at h_inf
  rcases h_inf with ⟨x, hx_feas, h_dist⟩
  rw [mem_perturbedLinearFeasible_iff] at hx_feas ⊢
  intro i
  have h_decomp : (A.mulVec x_hat.ofLp) i =
      (A.mulVec x.ofLp) i + (A.mulVec (x_hat - x).ofLp) i := by
    have h_eq : x_hat.ofLp = x.ofLp + (x_hat - x).ofLp := by ext j; simp
    rw [h_eq, Matrix.mulVec_add]; rfl
  have h_err : (A.mulVec (x_hat - x).ofLp) i ≤ t := by
    have h_norm_lt : ‖x_hat - x‖ < ε := by rwa [norm_sub_rev]
    calc
      (A.mulVec (x_hat - x).ofLp) i = ∑ j : Fin n, A i j * (x_hat - x).ofLp j := rfl
      _ ≤ ∑ j : Fin n, |A i j * (x_hat - x).ofLp j| := Finset.sum_le_sum (fun j _ ↦ le_abs_self _)
      _ = ∑ j : Fin n, |A i j| * |(x_hat - x).ofLp j| :=
        Finset.sum_congr rfl (fun j _ ↦ abs_mul _ _)
      _ ≤ ∑ j : Fin n, |A i j| * ‖x_hat - x‖ := by
        refine Finset.sum_le_sum (fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x_hat - x) j
      _ = (∑ j : Fin n, |A i j|) * ‖x_hat - x‖ := by rw [← Finset.sum_mul]
      _ ≤ (∑ j : Fin n, |A i j|) * ε :=
        mul_le_mul_of_nonneg_left (le_of_lt h_norm_lt) (Finset.sum_nonneg (fun j _ ↦ abs_nonneg _))
      _ ≤ t := ht i
  linarith [hx_feas i]

end Papers.arxiv_2308_10534
