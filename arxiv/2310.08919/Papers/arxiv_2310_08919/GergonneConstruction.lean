module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ákos G. Horváth, "Elementary Constructions
   of conic sections", arXiv:2310.08919 (v1), https://arxiv.org/abs/2310.08919v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_08919.InversionConstructions
public import Mathlib.Geometry.Euclidean.Sphere.Power
public import Mathlib.Geometry.Euclidean.Sphere.PolePolar
import Mathlib.Geometry.Euclidean.Projection

/-!
# Gergonne's Construction for Apollonius's Problem

This module formalizes the Remark in Subsection 3.1 (`fig:gergonne`, lines 141–151) of
Ákos G. Horváth, *Elementary Constructions of conic sections*, `arXiv:2310.08919v1`,
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2310_08919.inversion_leaves_circle_invariant_of_orthogonal`,
  `Papers.arxiv_2310_08919.gergonne_inversion_exchanges_solutions`,
  `Papers.arxiv_2310_08919.gergonne_similitude_inversion`,
  `Papers.arxiv_2310_08919.gergonne_pole_collinearity`: Gergonne's radical-center,
  similitude-axis, and pole-polar construction for Apollonius's problem.

## Source correspondence

* Remark (`hardconicconstructions_basic.tex`, lines 141–151, `fig:gergonne`):
  `inversion_leaves_circle_invariant_of_orthogonal`, `gergonne_inversion_exchanges_solutions`,
  `gergonne_similitude_inversion`, `gergonne_pole_collinearity`.

## Formalization notes

None.
-/

namespace Papers.arxiv_2310_08919

open scoped RealInnerProductSpace

public section

private theorem dist_sq_ne_radius_sq {F : Plane} {c : EuclideanGeometry.Sphere Plane}
    (hc : 0 ≤ c.radius) (hF : dist c.center F ≠ c.radius) :
    dist c.center F ^ 2 - c.radius ^ 2 ≠ 0 := by
  intro h0
  exact hF ((sq_eq_sq₀ dist_nonneg hc).mp (sub_eq_zero.mp h0))


private lemma dist_mkPlane_eq {x₁ y₁ x₂ y₂ r : ℝ} (hr : 0 ≤ r)
    (h : (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 = r ^ 2) :
    dist (mkPlane x₁ y₁) (mkPlane x₂ y₂) = r := by
  refine (sq_eq_sq₀ dist_nonneg hr).mp ?_; rw [dist_sq_plane_eq]; simpa using h

private lemma vertLine_isLine (a : ℝ) : IsLine (lineThrough (mkPlane a 0) (mkPlane a 1)) :=
  lineThrough_isLine (fun h ↦ by have := congrArg (fun p : Plane ↦ p 1) h; norm_num at this)

private lemma mem_vertLine_iff (a : ℝ) (X : Plane) :
    X ∈ lineThrough (mkPlane a 0) (mkPlane a 1) ↔ X 0 = a := by
  rw [mem_lineThrough_iff]
  exact ⟨fun ⟨_, h⟩ ↦ by rw [h]; simp [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add],
    fun h0 ↦ ⟨X 1, by ext <;> simp [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, h0]⟩⟩


private lemma mkExtTan {c₁ c₂ : EuclideanGeometry.Sphere Plane} {Q : Plane}
    (h1 : dist Q c₁.center = c₁.radius) (h2 : dist Q c₂.center = c₂.radius)
    (h3 : dist c₁.center c₂.center = c₁.radius + c₂.radius) : c₁.IsExtTangentAt c₂ Q :=
  ⟨h1, h2, by rw [← dist_add_dist_eq_iff, dist_comm c₁.center Q, h1, h2, h3]⟩


/-! ### 3. Remark: Gergonne's Construction for Apollonius's Problem -/

/-- Inversion centered at `P` of radius `ρ = √(c.power P)` leaves `c` invariant whenever `P`
has positive power with respect to `c`. -/
theorem inversion_leaves_circle_invariant_of_orthogonal {P : Plane}
    {c : EuclideanGeometry.Sphere Plane} (hc : 0 < c.radius) (hpow : 0 < c.power P) :
    invertCircle P (Real.sqrt (c.power P)) c = c ∧
      EuclideanGeometry.inversion P (Real.sqrt (c.power P)) '' (c : Set Plane) =
        (c : Set Plane) := by
  have hsq : Real.sqrt (c.power P) ^ 2 = c.power P := Real.sq_sqrt hpow.le
  have hρ : Real.sqrt (c.power P) ≠ 0 := (Real.sqrt_pos.mpr hpow).ne'
  have hden : dist c.center P ^ 2 - c.radius ^ 2 = c.power P := by
    rw [EuclideanGeometry.Sphere.power, dist_comm]
  have hF : dist c.center P ≠ c.radius := by
    intro h
    rw [EuclideanGeometry.Sphere.power, dist_comm, h, sub_self] at hpow
    exact lt_irrefl 0 hpow
  have hinv : invertCircle P (Real.sqrt (c.power P)) c = c := by
    set s₁ := invertCircle P (Real.sqrt (c.power P)) c
    have hcen : s₁.center = c.center := by
      dsimp [s₁]
      rw [invertCircle_center, hsq, hden, div_self hpow.ne', one_smul, add_sub_cancel]
    have hrad : s₁.radius = c.radius := by
      dsimp [s₁]
      rw [invertCircle_radius, hsq, hden, abs_of_pos hpow, mul_div_assoc,
        mul_div_cancel₀ _ hpow.ne']
    rcases s₁ with ⟨c1, r1⟩
    rcases c with ⟨c0, r0⟩
    simp only [EuclideanGeometry.Sphere.mk.injEq] at hcen hrad ⊢
    exact ⟨hcen, hrad⟩
  refine ⟨hinv, ?_⟩
  rw [inversion_circle_not_through_center hρ hc.le hF, hinv]

/-- **Gergonne's radical-center inversion**: Given three circles `c₁, c₂, c₃` with common
positive radical power `ρ² = cᵢ.power P`, inversion at `P` of radius `ρ` fixes each `cᵢ`,
sends an externally tangent circle `c'` (`P` strictly inside `c'`) to an internally enveloping
circle `c'' = invertCircle P ρ c'`, and sends each tangency point `Q_{i,j} ∈ cᵢ ∩ c'` to a
tangency point `Q_{i,k} ∈ cᵢ ∩ c''` collinear with `P`. -/
theorem gergonne_inversion_exchanges_solutions {P : Plane}
    {c₁ c₂ c₃ c' : EuclideanGeometry.Sphere Plane}
    (hc₁ : 0 < c₁.radius) (hc₂ : 0 < c₂.radius) (hc₃ : 0 < c₃.radius) (hc' : 0 < c'.radius)
    (hpow₁ : 0 < c₁.power P) (hpow₁₂ : c₁.power P = c₂.power P) (hpow₂₃ : c₂.power P = c₃.power P)
    (hPin : dist P c'.center < c'.radius)
    {Q₁ Q₂ Q₃ : Plane}
    (ht₁ : c'.IsExtTangentAt c₁ Q₁) (ht₂ : c'.IsExtTangentAt c₂ Q₂)
    (ht₃ : c'.IsExtTangentAt c₃ Q₃) :
    let ρ := Real.sqrt (c₁.power P)
    let c'' := invertCircle P ρ c'
    invertCircle P ρ c₁ = c₁ ∧ invertCircle P ρ c₂ = c₂ ∧ invertCircle P ρ c₃ = c₃ ∧
      c₁.IsIntTangentAt c'' (EuclideanGeometry.inversion P ρ Q₁) ∧
      c₂.IsIntTangentAt c'' (EuclideanGeometry.inversion P ρ Q₂) ∧
      c₃.IsIntTangentAt c'' (EuclideanGeometry.inversion P ρ Q₃) ∧
      Collinear ℝ ({P, Q₁, EuclideanGeometry.inversion P ρ Q₁} : Set Plane) ∧
      Collinear ℝ ({P, Q₂, EuclideanGeometry.inversion P ρ Q₂} : Set Plane) ∧
      Collinear ℝ ({P, Q₃, EuclideanGeometry.inversion P ρ Q₃} : Set Plane) := by
  intro ρ c''
  have hρ : ρ ≠ 0 := (Real.sqrt_pos.mpr hpow₁).ne'
  have hpow₂ : 0 < c₂.power P := hpow₁₂ ▸ hpow₁
  have hpow₃ : 0 < c₃.power P := hpow₂₃ ▸ hpow₂
  have hfix₁ := (inversion_leaves_circle_invariant_of_orthogonal hc₁ hpow₁).1
  have hfix₂ : invertCircle P ρ c₂ = c₂ := by
    simpa [ρ, hpow₁₂] using (inversion_leaves_circle_invariant_of_orthogonal hc₂ hpow₂).1
  have hfix₃ : invertCircle P ρ c₃ = c₃ := by
    simpa [ρ, hpow₁₂, hpow₂₃] using (inversion_leaves_circle_invariant_of_orthogonal hc₃ hpow₃).1
  have hPc' : dist c'.center P ≠ c'.radius := by
    rw [dist_comm]; exact hPin.ne
  have hden' : dist c'.center P ^ 2 - c'.radius ^ 2 < 0 := by
    rw [dist_comm]
    nlinarith [dist_nonneg (x := P) (y := c'.center)]
  have hc''_pos : 0 < c''.radius := by
    dsimp [c'']
    rw [invertCircle_radius]
    exact div_pos (mul_pos (sq_pos_of_ne_zero hρ) hc') (abs_pos.mpr hden'.ne)
  have step_tangency : ∀ {ci : EuclideanGeometry.Sphere Plane} {Qi : Plane},
      0 < ci.radius → 0 < ci.power P → invertCircle P ρ ci = ci → c'.IsExtTangentAt ci Qi →
      ci.IsIntTangentAt c'' (EuclideanGeometry.inversion P ρ Qi) ∧
        Collinear ℝ ({P, Qi, EuclideanGeometry.inversion P ρ Qi} : Set Plane) := by
    intro ci Qi hci hpowi hfixi hti
    have hQi_ne : Qi ≠ P := by
      intro hQiP
      have hmem := hti.mem_left
      rw [hQiP, EuclideanGeometry.mem_sphere, dist_comm] at hmem
      exact hPc' hmem
    have hmem_ci : EuclideanGeometry.inversion P ρ Qi ∈ ci := by
      rw [← hfixi]
      have hFi : dist ci.center P ≠ ci.radius := by
        intro h
        rw [EuclideanGeometry.Sphere.power, dist_comm, h, sub_self] at hpowi
        exact lt_irrefl 0 hpowi
      exact (mem_invertCircle_iff hρ hci.le hFi hQi_ne).mpr hti.mem_right
    have hmem_c'' : EuclideanGeometry.inversion P ρ Qi ∈ c'' :=
      (mem_invertCircle_iff hρ hc'.le hPc' hQi_ne).mpr hti.mem_left
    have hcol : Collinear ℝ ({P, Qi, EuclideanGeometry.inversion P ρ Qi} : Set Plane) := by
      rw [collinear_iff_of_mem (Set.mem_insert P _)]
      refine ⟨Qi - P, ?_⟩
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · refine ⟨(ρ / dist Qi P) ^ 2, ?_⟩
        rw [EuclideanGeometry.inversion_def]
        rfl
    have hwbtw : Wbtw ℝ c''.center ci.center (EuclideanGeometry.inversion P ρ Qi) := by
      rw [← dist_add_dist_eq_iff, EuclideanGeometry.mem_sphere'.mp hmem_ci,
        EuclideanGeometry.mem_sphere'.mp hmem_c'']
      have hint_tang : ci.IsIntTangent c'' := by
        rw [EuclideanGeometry.Sphere.isIntTangent_iff_dist_center]
        refine ⟨?_, hci.le, hc''_pos.le⟩
        have hβ : ρ ^ 2 / (dist c'.center P ^ 2 - c'.radius ^ 2) < 0 :=
          div_neg_of_pos_of_neg (sq_pos_of_ne_zero hρ) hden'
        have hcen_eq : c''.center - ci.center =
            (ρ ^ 2 / (dist c'.center P ^ 2 - c'.radius ^ 2)) • (c'.center - P) -
              (ci.center - P) := by
          dsimp [c'']
          rw [invertCircle_center]
          abel
        have hdist_ext := hti.isExtTangent.dist_center
        have hpow_eq : ci.power P = ρ ^ 2 := by
          have := congrArg EuclideanGeometry.Sphere.radius hfixi
          rw [invertCircle_radius] at this
          have hFi : dist ci.center P ≠ ci.radius := by
            intro h
            rw [EuclideanGeometry.Sphere.power, dist_comm, h, sub_self] at hpowi
            exact lt_irrefl 0 hpowi
          have habs_pos : 0 < |dist ci.center P ^ 2 - ci.radius ^ 2| :=
            abs_pos.mpr (dist_sq_ne_radius_sq hci.le hFi)
          have hmul := (div_eq_iff habs_pos.ne').mp this
          have hcancel : ρ ^ 2 = |dist ci.center P ^ 2 - ci.radius ^ 2| :=
            mul_right_cancel₀ hci.ne' (by linarith)
          have hpos_sub : 0 < dist ci.center P ^ 2 - ci.radius ^ 2 := by
            rw [dist_comm]; exact hpowi
          rw [abs_of_pos hpos_sub] at hcancel
          rw [EuclideanGeometry.Sphere.power, dist_comm]
          exact hcancel.symm
        have h2in : 2 * ⟪c'.center - P, ci.center - P⟫ =
            dist c'.center P ^ 2 + dist ci.center P ^ 2 - (c'.radius + ci.radius) ^ 2 := by
          have hsub : (c'.center - P) - (ci.center - P) = c'.center - ci.center := by abel
          have hsq := norm_sub_sq_real (c'.center - P) (ci.center - P)
          rw [hsub, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, hdist_ext] at hsq
          linarith
        have hsq_dist :
            dist ci.center c''.center ^ 2 = (c''.radius - ci.radius) ^ 2 := by
          rw [dist_comm, dist_eq_norm, hcen_eq, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
            real_inner_smul_left, ← dist_eq_norm, ← dist_eq_norm]
          set β := ρ ^ 2 / (dist c'.center P ^ 2 - c'.radius ^ 2)
          have hβ_abs : |β| = -β := abs_of_neg hβ
          have hc''_r : c''.radius = -β * c'.radius := by
            dsimp [c'']
            rw [invertCircle_radius, abs_of_neg hden']
            dsimp [β]
            rw [div_neg]
            ring
          have hci_sq : dist ci.center P ^ 2 = ρ ^ 2 + ci.radius ^ 2 := by
            rw [EuclideanGeometry.Sphere.power, dist_comm] at hpow_eq
            linarith
          have hβ_den : β * (dist c'.center P ^ 2 - c'.radius ^ 2) = ρ ^ 2 :=
            div_mul_cancel₀ _ hden'.ne
          rw [hβ_abs, hc''_r, hci_sq]
          calc
            (-β * dist c'.center P) ^ 2 -
                2 * (β * ⟪c'.center - P, ci.center - P⟫) +
                (ρ ^ 2 + ci.radius ^ 2)
                = (-β * dist c'.center P) ^ 2 -
                    β * (2 * ⟪c'.center - P, ci.center - P⟫) +
                    (ρ ^ 2 + ci.radius ^ 2) := by ring
            _ = (-β * dist c'.center P) ^ 2 -
                    β * (dist c'.center P ^ 2 + (ρ ^ 2 + ci.radius ^ 2) -
                      (c'.radius + ci.radius) ^ 2) +
                    (ρ ^ 2 + ci.radius ^ 2) := by rw [h2in, hci_sq]
            _ = β ^ 2 * dist c'.center P ^ 2 -
                  β * (dist c'.center P ^ 2 - c'.radius ^ 2) -
                  β * (ρ ^ 2 - 2 * c'.radius * ci.radius) + ρ ^ 2 + ci.radius ^ 2 := by ring
            _ = β ^ 2 * dist c'.center P ^ 2 - ρ ^ 2 -
                  β * ρ ^ 2 + 2 * β * c'.radius * ci.radius + ρ ^ 2 + ci.radius ^ 2 := by
                rw [hβ_den]; ring
            _ = β * (β * (dist c'.center P ^ 2 - c'.radius ^ 2) - ρ ^ 2) +
                  (-β * c'.radius - ci.radius) ^ 2 := by ring
            _ = (-β * c'.radius - ci.radius) ^ 2 := by rw [hβ_den, sub_self, mul_zero, zero_add]
        have hdiff_nonneg : 0 ≤ c''.radius - ci.radius := by
          have hc''_r : c''.radius =
              (ρ ^ 2 / (c'.radius ^ 2 - dist P c'.center ^ 2)) * c'.radius := by
            dsimp [c'']
            rw [invertCircle_radius, abs_of_neg hden', dist_comm c'.center P]
            ring
          have htri : c'.radius + ci.radius ≤ dist c'.center P + dist ci.center P := by
            rw [← hdist_ext, dist_comm c'.center P, dist_comm ci.center P]
            exact dist_triangle_left c'.center ci.center P
          have hci_sq : dist ci.center P ^ 2 = ρ ^ 2 + ci.radius ^ 2 := by
            rw [EuclideanGeometry.Sphere.power, dist_comm] at hpow_eq
            linarith
          have hgap_pos : 0 < c'.radius - dist P c'.center := by linarith
          have hprod_pos : 0 < c'.radius ^ 2 - dist P c'.center ^ 2 := by
            nlinarith [dist_nonneg (x := P) (y := c'.center)]
          have hrho_ge :
              (c'.radius - dist P c'.center) ^ 2 +
                2 * (c'.radius - dist P c'.center) * ci.radius ≤ ρ ^ 2 := by
            rw [dist_comm c'.center P] at htri
            nlinarith [dist_nonneg (x := ci.center) (y := P)]
          have hmul_gt :
              (c'.radius ^ 2 - dist P c'.center ^ 2) * ci.radius < ρ ^ 2 * c'.radius := by
            nlinarith [dist_nonneg (x := P) (y := c'.center)]
          have hdiv_gt :
              ci.radius < (ρ ^ 2 / (c'.radius ^ 2 - dist P c'.center ^ 2)) * c'.radius := by
            rw [div_mul_eq_mul_div, lt_div_iff₀ hprod_pos]
            linarith
          linarith
        exact (sq_eq_sq₀ dist_nonneg hdiff_nonneg).mp hsq_dist
      have hcc := hint_tang.dist_center
      rw [dist_comm] at hcc
      linarith
    exact ⟨⟨hmem_ci, hmem_c'', hwbtw⟩, hcol⟩
  obtain ⟨h1a, h1b⟩ := step_tangency hc₁ hpow₁ hfix₁ ht₁
  obtain ⟨h2a, h2b⟩ := step_tangency hc₂ hpow₂ hfix₂ ht₂
  obtain ⟨h3a, h3b⟩ := step_tangency hc₃ hpow₃ hfix₃ ht₃
  exact ⟨hfix₁, hfix₂, hfix₃, h1a, h2a, h3a, h1b, h2b, h3b⟩

private lemma dist_sq_similitude_point (O₁ O₂ X : Plane) (α : ℝ) :
    dist X (O₁ + α • (O₂ - O₁)) ^ 2 =
      α * dist X O₂ ^ 2 + (1 - α) * dist X O₁ ^ 2 - α * (1 - α) * dist O₁ O₂ ^ 2 := by
  have h1 : X - (O₁ + α • (O₂ - O₁)) = (X - O₁) - α • (O₂ - O₁) := by abel
  have h2 : X - O₂ = (X - O₁) - (O₂ - O₁) := by abel
  have hsq1 := norm_sub_sq_real (X - O₁) (α • (O₂ - O₁))
  have hsq2 := norm_sub_sq_real (X - O₁) (O₂ - O₁)
  rw [← h1, ← dist_eq_norm, ← dist_eq_norm, norm_smul, Real.norm_eq_abs, real_inner_smul_right,
    ← dist_eq_norm, dist_comm O₂ O₁, mul_pow, sq_abs] at hsq1
  rw [← h2, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, dist_comm O₂ O₁] at hsq2
  have h2in : 2 * ⟪X - O₁, O₂ - O₁⟫ = dist X O₁ ^ 2 + dist O₁ O₂ ^ 2 - dist X O₂ ^ 2 := by
    linarith
  calc
    dist X (O₁ + α • (O₂ - O₁)) ^ 2
        = dist X O₁ ^ 2 - α * (2 * ⟪X - O₁, O₂ - O₁⟫) + α ^ 2 * dist O₁ O₂ ^ 2 := by
          linarith
    _ = dist X O₁ ^ 2 - α * (dist X O₁ ^ 2 + dist O₁ O₂ ^ 2 - dist X O₂ ^ 2) +
          α ^ 2 * dist O₁ O₂ ^ 2 := by rw [h2in]
    _ = α * dist X O₂ ^ 2 + (1 - α) * dist X O₁ ^ 2 - α * (1 - α) * dist O₁ O₂ ^ 2 := by ring

/-- **Gergonne's antisimilitude inversion**: For two non-congruent circles `c₁, c₂` satisfying
`(c₁.radius - c₂.radius)² < dist c₁.center c₂.center²` (in particular, any two mutually exterior
non-congruent circles), inversion centered at the external center of similitude `S₁₂` with
antisimilitude radius `r_sim > 0` swaps `c₁` and `c₂`, fixes every circle `c'` externally tangent
to both `c₁` and `c₂` as well as every circle `c''` internally enveloping both `c₁` and `c₂`, and
implies `c'.power S₁₂ = r_sim² = c''.power S₁₂`. -/
theorem gergonne_similitude_inversion {c₁ c₂ c' c'' : EuclideanGeometry.Sphere Plane}
    (hc₁ : 0 < c₁.radius) (hc₂ : 0 < c₂.radius) (hne : c₁.radius ≠ c₂.radius)
    (hsep : (c₁.radius - c₂.radius) ^ 2 < dist c₁.center c₂.center ^ 2)
    (hc' : 0 < c'.radius) (hc'' : 0 < c''.radius)
    (hext₁ : c'.IsExtTangent c₁) (hext₂ : c'.IsExtTangent c₂)
    (hint₁ : c₁.IsIntTangent c'') (hint₂ : c₂.IsIntTangent c'') :
    let S₁₂ := c₁.center + (c₁.radius / (c₁.radius - c₂.radius)) • (c₂.center - c₁.center)
    let r_sim := Real.sqrt
      ((dist c₁.center c₂.center ^ 2 - (c₁.radius - c₂.radius) ^ 2) * c₁.radius * c₂.radius /
        (c₁.radius - c₂.radius) ^ 2)
    0 < r_sim ∧
      invertCircle S₁₂ r_sim c₁ = c₂ ∧ invertCircle S₁₂ r_sim c₂ = c₁ ∧
      c'.power S₁₂ = r_sim ^ 2 ∧ invertCircle S₁₂ r_sim c' = c' ∧
      c''.power S₁₂ = r_sim ^ 2 ∧ invertCircle S₁₂ r_sim c'' = c'' ∧
      c'.power S₁₂ = c''.power S₁₂ := by
  intro S₁₂ r_sim
  set δ := c₁.radius - c₂.radius
  set α := c₁.radius / δ
  set d := dist c₁.center c₂.center
  have hδ : δ ≠ 0 := sub_ne_zero.mpr hne
  have hsep' : 0 < d ^ 2 - δ ^ 2 := sub_pos.mpr hsep
  have hrad_pos : 0 < (d ^ 2 - δ ^ 2) * c₁.radius * c₂.radius / δ ^ 2 := by positivity
  have hr_pos : 0 < r_sim := Real.sqrt_pos.mpr hrad_pos
  have hr_sq : r_sim ^ 2 = (d ^ 2 - δ ^ 2) * c₁.radius * c₂.radius / δ ^ 2 :=
    Real.sq_sqrt hrad_pos.le
  have hsub₁ : c₁.center - S₁₂ = (-α) • (c₂.center - c₁.center) := by
    dsimp [S₁₂, α, δ]; module
  have hsub₂ : c₂.center - S₁₂ = (1 - α) • (c₂.center - c₁.center) := by
    dsimp [S₁₂, α, δ]; module
  have h1mα : 1 - α = -(c₂.radius / δ) := by
    dsimp [α, δ]; field_simp [hδ]; ring
  have hden₁ : dist c₁.center S₁₂ ^ 2 - c₁.radius ^ 2 =
    (d ^ 2 - δ ^ 2) * c₁.radius ^ 2 / δ ^ 2 := by
    rw [dist_eq_norm, hsub₁, norm_smul, Real.norm_eq_abs, ← dist_eq_norm, dist_comm c₂.center,
      mul_pow, sq_abs]
    dsimp [α, δ, d]; field_simp [hδ]
  have hden₂ : dist c₂.center S₁₂ ^ 2 - c₂.radius ^ 2 =
    (d ^ 2 - δ ^ 2) * c₂.radius ^ 2 / δ ^ 2 := by
    rw [dist_eq_norm, hsub₂, norm_smul, Real.norm_eq_abs, ← dist_eq_norm, dist_comm c₂.center,
      mul_pow, sq_abs, h1mα]
    dsimp [δ, d]; field_simp [hδ]
  have hden₁_pos : 0 < dist c₁.center S₁₂ ^ 2 - c₁.radius ^ 2 := by
    rw [hden₁]; positivity
  have hden₂_pos : 0 < dist c₂.center S₁₂ ^ 2 - c₂.radius ^ 2 := by
    rw [hden₂]; positivity
  have hratio₁ : r_sim ^ 2 / (dist c₁.center S₁₂ ^ 2 - c₁.radius ^ 2) = c₂.radius / c₁.radius := by
    rw [hr_sq, hden₁]; field_simp [hδ, hc₁.ne', hsep'.ne']
  have hratio₂ : r_sim ^ 2 / (dist c₂.center S₁₂ ^ 2 - c₂.radius ^ 2) = c₁.radius / c₂.radius := by
    rw [hr_sq, hden₂]; field_simp [hδ, hc₂.ne', hsep'.ne']
  have hinv₁ : invertCircle S₁₂ r_sim c₁ = c₂ := by
    set s₁ := invertCircle S₁₂ r_sim c₁
    have hcen : s₁.center = c₂.center := by
      dsimp [s₁]
      rw [invertCircle_center, hratio₁, hsub₁, smul_smul]
      have hcoeff : c₂.radius / c₁.radius * -α = 1 - α := by
        dsimp [α, δ]; field_simp [hδ, hc₁.ne']; ring
      rw [hcoeff, ← hsub₂, add_sub_cancel]
    have hrad : s₁.radius = c₂.radius := by
      dsimp [s₁]
      rw [invertCircle_radius, abs_of_pos hden₁_pos, mul_div_right_comm, hratio₁,
        div_mul_cancel₀ _ hc₁.ne']
    rcases s₁ with ⟨o, r⟩
    rcases c₂ with ⟨o₂, r₂⟩
    simp only [EuclideanGeometry.Sphere.mk.injEq] at hcen hrad ⊢
    exact ⟨hcen, hrad⟩
  have hinv₂ : invertCircle S₁₂ r_sim c₂ = c₁ := by
    set s₂ := invertCircle S₁₂ r_sim c₂
    have hcen : s₂.center = c₁.center := by
      dsimp [s₂]
      rw [invertCircle_center, hratio₂, hsub₂, smul_smul]
      have hcoeff : c₁.radius / c₂.radius * (1 - α) = -α := by
        dsimp [α, δ]; field_simp [hδ, hc₂.ne']; ring
      rw [hcoeff, ← hsub₁, add_sub_cancel]
    have hrad : s₂.radius = c₁.radius := by
      dsimp [s₂]
      rw [invertCircle_radius, abs_of_pos hden₂_pos, mul_div_right_comm, hratio₂,
        div_mul_cancel₀ _ hc₂.ne']
    rcases s₂ with ⟨o, r⟩
    rcases c₁ with ⟨o₁, r₁⟩
    simp only [EuclideanGeometry.Sphere.mk.injEq] at hcen hrad ⊢
    exact ⟨hcen, hrad⟩
  have hpow' : c'.power S₁₂ = r_sim ^ 2 := by
    rw [EuclideanGeometry.Sphere.power, dist_comm,
      dist_sq_similitude_point c₁.center c₂.center c'.center α,
      hext₁.dist_center, hext₂.dist_center, hr_sq]
    dsimp [α, δ, d]; field_simp [hδ]; ring
  have hfix' : invertCircle S₁₂ r_sim c' = c' := by
    have hpow'_pos : 0 < c'.power S₁₂ := by rw [hpow']; exact sq_pos_of_pos hr_pos
    have h := (inversion_leaves_circle_invariant_of_orthogonal hc' hpow'_pos).1
    rwa [hpow', Real.sqrt_sq hr_pos.le] at h
  have hpow'' : c''.power S₁₂ = r_sim ^ 2 := by
    rw [EuclideanGeometry.Sphere.power, dist_comm,
      dist_sq_similitude_point c₁.center c₂.center c''.center α,
      dist_comm c''.center c₁.center, dist_comm c''.center c₂.center,
      hint₁.dist_center, hint₂.dist_center, hr_sq]
    dsimp [α, δ, d]; field_simp [hδ]; ring
  have hfix'' : invertCircle S₁₂ r_sim c'' = c'' := by
    have hpow''_pos : 0 < c''.power S₁₂ := by rw [hpow'']; exact sq_pos_of_pos hr_pos
    have h := (inversion_leaves_circle_invariant_of_orthogonal hc'' hpow''_pos).1
    rwa [hpow'', Real.sqrt_sq hr_pos.le] at h
  exact ⟨hr_pos, hinv₁, hinv₂, hpow', hfix', hpow'', hfix'', hpow'.trans hpow''.symm⟩

private theorem polar_pole_eq_of_isLine {s : EuclideanGeometry.Sphere Plane} (hs : s.radius ≠ 0)
    {l : AffineSubspace ℝ Plane} [Nonempty l] (hl : IsLine l) (hc : s.center ∉ l) :
    s.polar (s.pole l) = l := by
  set q := affineProj l s.center
  have hq : q ∈ l := affineProj_mem l s.center
  have hqc : q ≠ s.center := fun h ↦ hc (h ▸ hq)
  set Q := EuclideanGeometry.inversion s.center s.radius q
  have hQc : Q ≠ s.center := by
    rwa [ne_eq, EuclideanGeometry.inversion_eq_center hs]
  have hQsub : Q - s.center = (s.radius / dist q s.center) ^ 2 • (q - s.center) :=
    EuclideanGeometry.inversion_vsub_center s.center s.radius q
  have hle : l ≤ s.polar Q := by
    intro x hx
    rw [EuclideanGeometry.Sphere.mem_polar_iff_inner]
    right; right
    have hxdir : x - q ∈ l.direction := AffineSubspace.vsub_mem_direction hx hq
    have horth : s.center - q ∈ l.directionᗮ := sub_affineProj_mem_orthogonal l s.center
    have h0 : ⟪x - q, q - s.center⟫ = 0 := by
      have h1 := (Submodule.mem_orthogonal l.direction (s.center - q)).mp horth (x - q) hxdir
      have hneg : q - s.center = -(s.center - q) := by abel
      rw [hneg, inner_neg_right, h1, neg_zero]
    have hdecomp : x - s.center = (x - q) + (q - s.center) := by abel
    change ⟪x - s.center, Q - s.center⟫ = s.radius ^ 2
    rw [hQsub, hdecomp, inner_add_left, real_inner_smul_right, real_inner_smul_right, h0, mul_zero,
      zero_add, real_inner_self_eq_norm_sq, ← dist_eq_norm]
    field_simp [dist_ne_zero.mpr hqc]
  have heq : l = s.polar Q := by
    refine AffineSubspace.eq_of_direction_eq_of_nonempty_of_le ?_ hl.nonempty hle
    apply Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle)
    rw [EuclideanGeometry.Sphere.direction_polar hs Q]
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (Q -ᵥ s.center))
    have hdim : Module.finrank ℝ Plane = 2 := finrank_euclideanSpace_fin
    have hspan : Module.finrank ℝ (ℝ ∙ (Q -ᵥ s.center)) = 1 :=
      finrank_span_singleton (vsub_ne_zero.mpr hQc)
    rw [isLine_iff] at hl
    rw [hdim] at hsum
    omega
  have hpole : s.pole l = Q := by
    rw [EuclideanGeometry.Sphere.pole,
      EuclideanGeometry.orthogonalProjection_congr heq rfl,
      ← EuclideanGeometry.Sphere.pole, EuclideanGeometry.Sphere.pole_polar hs Q]
  rw [hpole, ← heq]

/-- **Gergonne's pole-polar theorem**: For a circle `ci` (`0 < ci.radius`), if `Qij ∈ ci` is an
external tangency point with `c'` and `Qik ∈ ci` (`Qik ≠ Qij`) is an internal tangency point
with `c''`, `Q_l = ci.pole (lineThrough Qij Qik)` lies on the radical axis `s` of `c'` and `c''`,
and the pole `Pi = ci.pole s` is collinear with `P, Qij, Qik` whenever `P ∈ lineThrough Qij Qik`.
-/
theorem gergonne_pole_collinearity {P : Plane}
    {ci c' c'' : EuclideanGeometry.Sphere Plane}
    {s : AffineSubspace ℝ Plane} (hs : IsLine s) (hci : 0 < ci.radius)
    (hc' : 0 < c'.radius) (hc'' : 0 < c''.radius)
    (hcs : ci.center ∉ s) (hc'c'' : c'.center ≠ c''.center)
    {S₁₂ S₁₃ : Plane} (hSne : S₁₂ ≠ S₁₃)
    (hS₁₂_s : S₁₂ ∈ s) (hS₁₃_s : S₁₃ ∈ s)
    (hpow₁₂ : c'.power S₁₂ = c''.power S₁₂) (hpow₁₃ : c'.power S₁₃ = c''.power S₁₃)
    {Qij Qik : Plane} (hQne : Qij ≠ Qik)
    (ht_ext : ci.IsExtTangentAt c' Qij) (ht_int : ci.IsIntTangentAt c'' Qik)
    (hP_chord : P ∈ lineThrough Qij Qik)
    (hc_chord : ci.center ∉ lineThrough Qij Qik) :
    have : Nonempty s := hs.nonempty.to_subtype
    have : Nonempty (lineThrough Qij Qik) := (lineThrough_isLine hQne).nonempty.to_subtype
    let Q_l := ci.pole (lineThrough Qij Qik)
    let Pi := ci.pole s
    Q_l ∈ s ∧ Pi ∈ lineThrough Qij Qik ∧ Collinear ℝ ({P, Pi, Qij, Qik} : Set Plane) := by
  dsimp only
  have : Nonempty s := hs.nonempty.to_subtype
  have hchord_line : IsLine (lineThrough Qij Qik) := lineThrough_isLine hQne
  have : Nonempty (lineThrough Qij Qik) := hchord_line.nonempty.to_subtype
  set Q_l := ci.pole (lineThrough Qij Qik)
  set Pi := ci.pole s
  have hpolar_Ql : ci.polar Q_l = lineThrough Qij Qik :=
    polar_pole_eq_of_isLine hci.ne' hchord_line hc_chord
  have hpolar_Pi : ci.polar Pi = s :=
    polar_pole_eq_of_isLine hci.ne' hs hcs
  have hQl_ne : Q_l ≠ ci.center := by
    intro h
    rw [h, EuclideanGeometry.Sphere.polar_center] at hpolar_Ql
    have : ci.center ∈ lineThrough Qij Qik := by rw [← hpolar_Ql]; exact trivial
    exact hc_chord this
  have hPi_ne : Pi ≠ ci.center := by
    intro h
    rw [h, EuclideanGeometry.Sphere.polar_center] at hpolar_Pi
    have : ci.center ∈ s := by rw [← hpolar_Pi]; exact trivial
    exact hcs this
  have hQij_polar : Qij ∈ ci.polar Q_l := by
    rw [hpolar_Ql]; exact left_mem_lineThrough Qij Qik
  have hQik_polar : Qik ∈ ci.polar Q_l := by
    rw [hpolar_Ql]; exact right_mem_lineThrough Qij Qik
  have hin_Qij : ⟪Q_l - ci.center, Qij - ci.center⟫ = ci.radius ^ 2 := by
    rcases EuclideanGeometry.Sphere.mem_polar_iff_inner.mp hQij_polar with h0 | h0 | h
    · exact absurd h0 hci.ne'
    · exact absurd h0 hQl_ne
    · rw [real_inner_comm]; exact h
  have hin_Qik : ⟪Q_l - ci.center, Qik - ci.center⟫ = ci.radius ^ 2 := by
    rcases EuclideanGeometry.Sphere.mem_polar_iff_inner.mp hQik_polar with h0 | h0 | h
    · exact absurd h0 hci.ne'
    · exact absurd h0 hQl_ne
    · rw [real_inner_comm]; exact h
  have hrad_Ql : c'.power Q_l = c''.power Q_l := by
    have hpow_ext : c'.power Q_l = ci.power Q_l := by
      have hd1 : ‖Qij - ci.center‖ = ci.radius := by
        rw [← dist_eq_norm]; exact EuclideanGeometry.mem_sphere.mp ht_ext.mem_left
      have hd2 : ‖Qij - c'.center‖ = c'.radius := by
        rw [← dist_eq_norm]; exact EuclideanGeometry.mem_sphere.mp ht_ext.mem_right
      have hdist_cc : ‖c'.center - ci.center‖ = ci.radius + c'.radius := by
        rw [← dist_eq_norm, dist_comm]; exact ht_ext.isExtTangent.dist_center
      have hinner_q : ⟪Qij - ci.center, Qij - c'.center⟫ = -(ci.radius * c'.radius) := by
        have hsub : (Qij - ci.center) - (Qij - c'.center) = c'.center - ci.center := by abel
        have hsq := norm_sub_sq_real (Qij - ci.center) (Qij - c'.center)
        rw [hsub, hdist_cc, hd1, hd2] at hsq
        linarith
      have hcomb_zero : c'.radius • (Qij - ci.center) + ci.radius • (Qij - c'.center) = 0 := by
        rw [← norm_eq_zero, ← sq_eq_zero_iff, norm_add_sq_real, norm_smul, norm_smul,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hc', abs_of_pos hci, hd1, hd2,
          real_inner_smul_left, real_inner_smul_right, hinner_q]
        ring
      have hvec : Qij - c'.center = -(c'.radius / ci.radius) • (Qij - ci.center) := by
        have h1 : ci.radius • (Qij - c'.center) = -(c'.radius • (Qij - ci.center)) :=
          eq_neg_of_add_eq_zero_right hcomb_zero
        calc
          Qij - c'.center = ci.radius⁻¹ • (ci.radius • (Qij - c'.center)) := by
            rw [smul_smul, inv_mul_cancel₀ hci.ne', one_smul]
          _ = ci.radius⁻¹ • (-(c'.radius • (Qij - ci.center))) := by rw [h1]
          _ = -(c'.radius / ci.radius) • (Qij - ci.center) := by
            rw [smul_neg, smul_smul, div_eq_inv_mul, neg_smul]
      have horth' : ⟪Q_l - Qij, Qij - c'.center⟫ = 0 := by
        have hsub : Q_l - Qij = (Q_l - ci.center) - (Qij - ci.center) := by abel
        rw [hvec, hsub, inner_sub_left, real_inner_smul_right, real_inner_smul_right, hin_Qij,
          real_inner_self_eq_norm_sq, hd1, sub_self]
      have horth2 : ⟪Q_l - Qij, Qij - ci.center⟫ = 0 := by
        have hsub : Q_l - Qij = (Q_l - ci.center) - (Qij - ci.center) := by abel
        rw [hsub, inner_sub_left, hin_Qij, real_inner_self_eq_norm_sq, hd1, sub_self]
      have hdecomp : Q_l - c'.center = (Q_l - Qij) + (Qij - c'.center) := by abel
      have hdecomp2 : Q_l - ci.center = (Q_l - Qij) + (Qij - ci.center) := by abel
      rw [EuclideanGeometry.Sphere.power, EuclideanGeometry.Sphere.power, dist_eq_norm,
        dist_eq_norm, hdecomp, norm_add_sq_real, horth', hd2]
      have hnorm2 : ‖Q_l - ci.center‖ ^ 2 = ‖Q_l - Qij‖ ^ 2 + ci.radius ^ 2 := by
        rw [hdecomp2, norm_add_sq_real, horth2, hd1]
        ring
      linarith
    have hpow_int : c''.power Q_l = ci.power Q_l := by
      have hd1 : ‖Qik - ci.center‖ = ci.radius := by
        rw [← dist_eq_norm]; exact EuclideanGeometry.mem_sphere.mp ht_int.mem_left
      have hd2 : ‖Qik - c''.center‖ = c''.radius := by
        rw [← dist_eq_norm]; exact EuclideanGeometry.mem_sphere.mp ht_int.mem_right
      have hdist_cc : ‖c''.center - ci.center‖ = c''.radius - ci.radius := by
        rw [← dist_eq_norm, dist_comm]; exact ht_int.isIntTangent.dist_center
      have hinner_q : ⟪Qik - ci.center, Qik - c''.center⟫ = ci.radius * c''.radius := by
        have hsub : (Qik - ci.center) - (Qik - c''.center) = c''.center - ci.center := by abel
        have hsq := norm_sub_sq_real (Qik - ci.center) (Qik - c''.center)
        rw [hsub, hdist_cc, hd1, hd2] at hsq
        linarith
      have hcomb_zero : c''.radius • (Qik - ci.center) - ci.radius • (Qik - c''.center) = 0 := by
        rw [← norm_eq_zero, ← sq_eq_zero_iff, norm_sub_sq_real, norm_smul, norm_smul,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hc'', abs_of_pos hci, hd1, hd2,
          real_inner_smul_left, real_inner_smul_right, hinner_q]
        ring
      have hvec : Qik - c''.center = (c''.radius / ci.radius) • (Qik - ci.center) := by
        have h1 : ci.radius • (Qik - c''.center) = c''.radius • (Qik - ci.center) :=
          (sub_eq_zero.mp hcomb_zero).symm
        calc
          Qik - c''.center = ci.radius⁻¹ • (ci.radius • (Qik - c''.center)) := by
            rw [smul_smul, inv_mul_cancel₀ hci.ne', one_smul]
          _ = ci.radius⁻¹ • (c''.radius • (Qik - ci.center)) := by rw [h1]
          _ = (c''.radius / ci.radius) • (Qik - ci.center) := by
            rw [smul_smul, div_eq_inv_mul]
      have horth' : ⟪Q_l - Qik, Qik - c''.center⟫ = 0 := by
        have hsub : Q_l - Qik = (Q_l - ci.center) - (Qik - ci.center) := by abel
        rw [hvec, hsub, inner_sub_left, real_inner_smul_right, real_inner_smul_right, hin_Qik,
          real_inner_self_eq_norm_sq, hd1, sub_self]
      have horth2 : ⟪Q_l - Qik, Qik - ci.center⟫ = 0 := by
        have hsub : Q_l - Qik = (Q_l - ci.center) - (Qik - ci.center) := by abel
        rw [hsub, inner_sub_left, hin_Qik, real_inner_self_eq_norm_sq, hd1, sub_self]
      have hdecomp : Q_l - c''.center = (Q_l - Qik) + (Qik - c''.center) := by abel
      have hdecomp2 : Q_l - ci.center = (Q_l - Qik) + (Qik - ci.center) := by abel
      rw [EuclideanGeometry.Sphere.power, EuclideanGeometry.Sphere.power, dist_eq_norm,
        dist_eq_norm, hdecomp, norm_add_sq_real, horth', hd2]
      have hnorm2 : ‖Q_l - ci.center‖ ^ 2 = ‖Q_l - Qik‖ ^ 2 + ci.radius ^ 2 := by
        rw [hdecomp2, norm_add_sq_real, horth2, hd1]
        ring
      linarith
    exact hpow_ext.trans hpow_int.symm
  have hQl_mem_s : Q_l ∈ s := by
    have hs_eq : lineThrough S₁₂ S₁₃ = s := by
      refine AffineSubspace.eq_of_direction_eq_of_nonempty_of_le ?_
        (lineThrough_isLine hSne).nonempty ?_
      · apply Submodule.eq_of_le_of_finrank_eq
        · rw [lineThrough_def, direction_affineSpan, vectorSpan_pair]
          exact (Submodule.span_singleton_le_iff_mem _ _).mpr
            (AffineSubspace.vsub_mem_direction hS₁₂_s hS₁₃_s)
        · have hl1 := lineThrough_isLine hSne
          rw [isLine_iff] at hl1 hs
          exact hl1.trans hs.symm
      · rw [lineThrough_def, affineSpan_le]
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with hx | hx <;> rw [hx] <;> assumption
    rw [← hs_eq, mem_lineThrough_iff]
    have hpow_lin : ∀ X : Plane,
        c'.power X - c''.power X =
          2 * ⟪X - S₁₂, c''.center - c'.center⟫ + (c'.power S₁₂ - c''.power S₁₂) := by
      intro X
      rw [EuclideanGeometry.Sphere.power, EuclideanGeometry.Sphere.power,
        EuclideanGeometry.Sphere.power, EuclideanGeometry.Sphere.power,
        dist_eq_norm, dist_eq_norm, dist_eq_norm, dist_eq_norm]
      have h1 : X - c'.center = (X - S₁₂) + (S₁₂ - c'.center) := by abel
      have h2 : X - c''.center = (X - S₁₂) + (S₁₂ - c''.center) := by abel
      rw [h1, h2, norm_add_sq_real, norm_add_sq_real]
      have hin_diff :
          ⟪X - S₁₂, S₁₂ - c'.center⟫ - ⟪X - S₁₂, S₁₂ - c''.center⟫ =
            ⟪X - S₁₂, c''.center - c'.center⟫ := by
        rw [← inner_sub_right]
        congr 1
        abel
      linarith
    have horth_S : ⟪S₁₃ - S₁₂, c''.center - c'.center⟫ = 0 := by
      have h := hpow_lin S₁₃
      rw [sub_eq_zero.mpr hpow₁₃, sub_eq_zero.mpr hpow₁₂, add_zero, zero_eq_mul] at h
      rcases h with h0 | h0
      · exact absurd h0 (by norm_num)
      · exact h0
    have horth_Q : ⟪Q_l - S₁₂, c''.center - c'.center⟫ = 0 := by
      have h := hpow_lin Q_l
      rw [sub_eq_zero.mpr hrad_Ql, sub_eq_zero.mpr hpow₁₂, add_zero, zero_eq_mul] at h
      rcases h with h0 | h0
      · exact absurd h0 (by norm_num)
      · exact h0
    have hdim_orth : Module.finrank ℝ (ℝ ∙ (c''.center - c'.center))ᗮ = 1 := by
      have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (c''.center - c'.center))
      have hdim : Module.finrank ℝ Plane = 2 := finrank_euclideanSpace_fin
      have hspan : Module.finrank ℝ (ℝ ∙ (c''.center - c'.center)) = 1 :=
        finrank_span_singleton (sub_ne_zero.mpr hc'c''.symm)
      omega
    have hmem_orth_S : S₁₃ - S₁₂ ∈ (ℝ ∙ (c''.center - c'.center))ᗮ :=
      (Submodule.mem_orthogonal_singleton_iff_inner_left).mpr horth_S
    have hmem_orth_Q : Q_l - S₁₂ ∈ (ℝ ∙ (c''.center - c'.center))ᗮ :=
      (Submodule.mem_orthogonal_singleton_iff_inner_left).mpr horth_Q
    have hspan_eq : ℝ ∙ (S₁₃ - S₁₂) = (ℝ ∙ (c''.center - c'.center))ᗮ := by
      apply Submodule.eq_of_le_of_finrank_eq
      · exact (Submodule.span_singleton_le_iff_mem _ _).mpr hmem_orth_S
      · rw [finrank_span_singleton (sub_ne_zero.mpr hSne.symm), hdim_orth]
    rw [← hspan_eq, Submodule.mem_span_singleton] at hmem_orth_Q
    rcases hmem_orth_Q with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rw [AffineMap.lineMap_apply]
    change Q_l = t • (S₁₃ - S₁₂) + S₁₂
    rw [ht]
    abel
  have hPi_chord : Pi ∈ lineThrough Qij Qik := by
    rw [← hpolar_Ql, EuclideanGeometry.Sphere.mem_polar_iff_mem_polar hPi_ne hQl_ne, hpolar_Pi]
    exact hQl_mem_s
  have hcol : Collinear ℝ ({P, Pi, Qij, Qik} : Set Plane) := by
    rw [collinear_iff_of_mem (Set.mem_insert P _)]
    refine ⟨Qik - Qij, ?_⟩
    intro x hx
    have hx_mem : x ∈ lineThrough Qij Qik := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with hx | hx | hx | hx <;> rw [hx]
      · exact hP_chord
      · exact hPi_chord
      · exact left_mem_lineThrough Qij Qik
      · exact right_mem_lineThrough Qij Qik
    rw [mem_lineThrough_iff] at hx_mem
    rcases hx_mem with ⟨t, rfl⟩
    rw [mem_lineThrough_iff] at hP_chord
    rcases hP_chord with ⟨tP, hP_eq⟩
    refine ⟨t - tP, ?_⟩
    rw [hP_eq, AffineMap.lineMap_apply, AffineMap.lineMap_apply]
    change t • (Qik - Qij) + Qij = (t - tP) • (Qik - Qij) + (tP • (Qik - Qij) + Qij)
    module
  exact ⟨hQl_mem_s, hPi_chord, hcol⟩


/-! ### 4. Non-vacuity Witnesses -/

/-- Concrete rational non-vacuity witness for `gergonne_inversion_exchanges_solutions` with
radical center `P = (0, 0)` (radical power `9`), `c₁ = ⟨(-5, 0), 4⟩`, `c₂ = ⟨(1, 3), 1⟩`,
`c₃ = ⟨(1, -3), 1⟩`, and `c' = ⟨(1, 0), 2⟩`. -/
theorem gergonne_inversion_exchanges_solutions_nonvacuous :
    let P := mkPlane 0 0
    let c₁ : EuclideanGeometry.Sphere Plane := ⟨mkPlane (-5) 0, 4⟩
    let c₂ : EuclideanGeometry.Sphere Plane := ⟨mkPlane 1 3, 1⟩
    let c₃ : EuclideanGeometry.Sphere Plane := ⟨mkPlane 1 (-3), 1⟩
    let c' : EuclideanGeometry.Sphere Plane := ⟨mkPlane 1 0, 2⟩
    let Q₁ := mkPlane (-1) 0; let Q₂ := mkPlane 1 2; let Q₃ := mkPlane 1 (-2)
    0 < c₁.radius ∧ 0 < c₂.radius ∧ 0 < c₃.radius ∧ 0 < c'.radius ∧
      0 < c₁.power P ∧ c₁.power P = c₂.power P ∧ c₂.power P = c₃.power P ∧
      dist P c'.center < c'.radius ∧
      c'.IsExtTangentAt c₁ Q₁ ∧ c'.IsExtTangentAt c₂ Q₂ ∧ c'.IsExtTangentAt c₃ Q₃ ∧
      c₁.IsIntTangentAt (invertCircle P (Real.sqrt (c₁.power P)) c')
        (EuclideanGeometry.inversion P (Real.sqrt (c₁.power P)) Q₁) := by
  intro P c₁ c₂ c₃ c' Q₁ Q₂ Q₃
  have hc₁ : 0 < c₁.radius := by norm_num [c₁]
  have hc₂ : 0 < c₂.radius := by norm_num [c₂]
  have hc₃ : 0 < c₃.radius := by norm_num [c₃]
  have hc' : 0 < c'.radius := by norm_num [c']
  have hp₁ : c₁.power P = 9 := by
    rw [EuclideanGeometry.Sphere.power, dist_sq_plane_eq]; simp [c₁, P]; norm_num
  have hp₂ : c₂.power P = 9 := by
    rw [EuclideanGeometry.Sphere.power, dist_sq_plane_eq]; simp [c₂, P]; norm_num
  have hp₃ : c₃.power P = 9 := by
    rw [EuclideanGeometry.Sphere.power, dist_sq_plane_eq]; simp [c₃, P]; norm_num
  have hPin : dist P c'.center < c'.radius := by
    rw [dist_mkPlane_eq (r := 1) (by norm_num) (by norm_num)]; norm_num [c']
  have ht₁ : c'.IsExtTangentAt c₁ Q₁ := mkExtTan (dist_mkPlane_eq (by norm_num) (by norm_num))
    (dist_mkPlane_eq (by norm_num) (by norm_num)) (dist_mkPlane_eq (by norm_num) (by norm_num))
  have ht₂ : c'.IsExtTangentAt c₂ Q₂ := mkExtTan (dist_mkPlane_eq (by norm_num) (by norm_num))
    (dist_mkPlane_eq (by norm_num) (by norm_num)) (dist_mkPlane_eq (by norm_num) (by norm_num))
  have ht₃ : c'.IsExtTangentAt c₃ Q₃ := mkExtTan (dist_mkPlane_eq (by norm_num) (by norm_num))
    (dist_mkPlane_eq (by norm_num) (by norm_num)) (dist_mkPlane_eq (by norm_num) (by norm_num))
  have hres := gergonne_inversion_exchanges_solutions hc₁ hc₂ hc₃ hc' (by linarith)
    (by linarith) (by linarith) hPin ht₁ ht₂ ht₃
  exact ⟨hc₁, hc₂, hc₃, hc', by linarith, by linarith, by linarith, hPin, ht₁, ht₂, ht₃,
    hres.2.2.2.1⟩

/-- Concrete rational non-vacuity witness for `gergonne_pole_collinearity` with
`ci = ⟨(1, 3), 1⟩`, `c' = ⟨(1, 0), 2⟩`, `c'' = ⟨(-3, 0), 6⟩`, radical axis `x = 3`,
`P = (0, 0)`, `Qij = (1, 2)`, and `Qik = (9/5, 18/5)`. -/
theorem gergonne_pole_collinearity_nonvacuous :
    let P := mkPlane 0 0
    let ci : EuclideanGeometry.Sphere Plane := ⟨mkPlane 1 3, 1⟩
    let c' : EuclideanGeometry.Sphere Plane := ⟨mkPlane 1 0, 2⟩
    let c'' : EuclideanGeometry.Sphere Plane := ⟨mkPlane (-3) 0, 6⟩
    let s := lineThrough (mkPlane 3 0) (mkPlane 3 1)
    let S₁₂ := mkPlane 3 0; let S₁₃ := mkPlane 3 1
    let Qij := mkPlane 1 2; let Qik := mkPlane (9 / 5) (18 / 5)
    ∃ (hs : IsLine s) (hQne : Qij ≠ Qik),
      have : Nonempty s := hs.nonempty.to_subtype
      have : Nonempty (lineThrough Qij Qik) := (lineThrough_isLine hQne).nonempty.to_subtype
      0 < ci.radius ∧ 0 < c'.radius ∧ 0 < c''.radius ∧ ci.center ∉ s ∧ c'.center ≠ c''.center ∧
        S₁₂ ≠ S₁₃ ∧ S₁₂ ∈ s ∧ S₁₃ ∈ s ∧
        c'.power S₁₂ = c''.power S₁₂ ∧ c'.power S₁₃ = c''.power S₁₃ ∧
        ci.IsExtTangentAt c' Qij ∧ ci.IsIntTangentAt c'' Qik ∧
        P ∈ lineThrough Qij Qik ∧ ci.center ∉ lineThrough Qij Qik ∧
        ci.pole (lineThrough Qij Qik) ∈ s ∧
        Collinear ℝ ({P, ci.pole s, Qij, Qik} : Set Plane) := by
  intro P ci c' c'' s S₁₂ S₁₃ Qij Qik
  have hQne : Qij ≠ Qik := fun h ↦ by
    have := congrArg (fun p : Plane ↦ p 0) h; norm_num [Qij, Qik] at this
  refine ⟨vertLine_isLine 3, hQne, ?_⟩
  have hci : 0 < ci.radius := by norm_num [ci]
  have hc' : 0 < c'.radius := by norm_num [c']
  have hc'' : 0 < c''.radius := by norm_num [c'']
  have hcs : ci.center ∉ s := by rw [mem_vertLine_iff]; norm_num [ci]
  have hc'c'' : c'.center ≠ c''.center := fun h ↦ by
    have := congrArg (fun p : Plane ↦ p 0) h; norm_num [c', c''] at this
  have hSne : S₁₂ ≠ S₁₃ := fun h ↦ by
    have := congrArg (fun p : Plane ↦ p 1) h; norm_num [S₁₂, S₁₃] at this
  have hpow₁₂ : c'.power S₁₂ = c''.power S₁₂ := by
    rw [EuclideanGeometry.Sphere.power, EuclideanGeometry.Sphere.power,
      dist_sq_plane_eq, dist_sq_plane_eq]; simp [c', c'', S₁₂]; norm_num
  have hpow₁₃ : c'.power S₁₃ = c''.power S₁₃ := by
    rw [EuclideanGeometry.Sphere.power, EuclideanGeometry.Sphere.power,
      dist_sq_plane_eq, dist_sq_plane_eq]; simp [c', c'', S₁₃]; norm_num
  have ht_ext : ci.IsExtTangentAt c' Qij := mkExtTan (dist_mkPlane_eq (by norm_num) (by norm_num))
    (dist_mkPlane_eq (by norm_num) (by norm_num)) (dist_mkPlane_eq (by norm_num) (by norm_num))
  have ht_int : ci.IsIntTangentAt c'' Qik :=
    ⟨dist_mkPlane_eq (by norm_num) (by norm_num), dist_mkPlane_eq (by norm_num) (by norm_num),
      by rw [← dist_add_dist_eq_iff, dist_mkPlane_eq (r := 5) (by norm_num) (by norm_num),
        dist_mkPlane_eq (r := 1) (by norm_num) (by norm_num),
        dist_mkPlane_eq (r := 6) (by norm_num) (by norm_num)]; norm_num⟩
  have hP_chord : P ∈ lineThrough Qij Qik := by
    rw [mem_lineThrough_iff]; refine ⟨-5 / 4, ?_⟩
    ext <;> simp [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, P, Qij, Qik] <;> norm_num
  have hc_chord : ci.center ∉ lineThrough Qij Qik := by
    rw [mem_lineThrough_iff]; rintro ⟨t, ht⟩
    have h0 := congrArg (fun p : Plane ↦ p 0) ht; have h1 := congrArg (fun p : Plane ↦ p 1) ht
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
      PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, mkPlane_apply_zero, mkPlane_apply_one,
      ci, Qij, Qik] at h0 h1
    linarith
  have hres := gergonne_pole_collinearity (vertLine_isLine 3) hci hc' hc'' hcs hc'c'' hSne
    (left_mem_lineThrough _ _) (right_mem_lineThrough _ _) hpow₁₂ hpow₁₃ hQne ht_ext ht_int
    hP_chord hc_chord
  exact ⟨hci, hc', hc'', hcs, hc'c'', hSne, left_mem_lineThrough _ _, right_mem_lineThrough _ _,
    hpow₁₂, hpow₁₃, ht_ext, ht_int, hP_chord, hc_chord, hres.1, hres.2.2⟩

/-- Concrete rational non-vacuity witness for `gergonne_similitude_inversion` with
`c₁ = ⟨(-5, 0), 4⟩`, `c₂ = ⟨(1, 3), 1⟩`, `c' = ⟨(1, 0), 2⟩`, and `c'' = ⟨(-3, 0), 6⟩`,
giving external similitude center `S₁₂ = (3, 4)`, antisimilitude radius `r_sim = 4`, and
common power `c'.power S₁₂ = c''.power S₁₂ = 16`. -/
theorem gergonne_similitude_inversion_nonvacuous :
    let c₁ : EuclideanGeometry.Sphere Plane := ⟨mkPlane (-5) 0, 4⟩
    let c₂ : EuclideanGeometry.Sphere Plane := ⟨mkPlane 1 3, 1⟩
    let c' : EuclideanGeometry.Sphere Plane := ⟨mkPlane 1 0, 2⟩
    let c'' : EuclideanGeometry.Sphere Plane := ⟨mkPlane (-3) 0, 6⟩
    let S₁₂ := c₁.center + (c₁.radius / (c₁.radius - c₂.radius)) • (c₂.center - c₁.center)
    let r_sim := Real.sqrt
      ((dist c₁.center c₂.center ^ 2 - (c₁.radius - c₂.radius) ^ 2) * c₁.radius * c₂.radius /
        (c₁.radius - c₂.radius) ^ 2)
    0 < c₁.radius ∧ 0 < c₂.radius ∧ c₁.radius ≠ c₂.radius ∧
      (c₁.radius - c₂.radius) ^ 2 < dist c₁.center c₂.center ^ 2 ∧
      0 < c'.radius ∧ 0 < c''.radius ∧
      c'.IsExtTangent c₁ ∧ c'.IsExtTangent c₂ ∧
      c₁.IsIntTangent c'' ∧ c₂.IsIntTangent c'' ∧
      S₁₂ = mkPlane 3 4 ∧ r_sim = 4 ∧
      invertCircle S₁₂ r_sim c₁ = c₂ ∧ invertCircle S₁₂ r_sim c₂ = c₁ ∧
      invertCircle S₁₂ r_sim c' = c' ∧ invertCircle S₁₂ r_sim c'' = c'' ∧
      c'.power S₁₂ = 16 ∧ c''.power S₁₂ = 16 := by
  intro c₁ c₂ c' c'' S₁₂ r_sim
  have hc₁ : 0 < c₁.radius := by norm_num [c₁]
  have hc₂ : 0 < c₂.radius := by norm_num [c₂]
  have hne : c₁.radius ≠ c₂.radius := by norm_num [c₁, c₂]
  have hc' : 0 < c'.radius := by norm_num [c']
  have hc'' : 0 < c''.radius := by norm_num [c'']
  have hd12 : dist c₁.center c₂.center ^ 2 = 45 := by
    rw [dist_sq_plane_eq]; simp [c₁, c₂]; norm_num
  have hsep : (c₁.radius - c₂.radius) ^ 2 < dist c₁.center c₂.center ^ 2 := by
    rw [hd12]; norm_num [c₁, c₂]
  have hext₁ : c'.IsExtTangent c₁ := by
    rw [EuclideanGeometry.Sphere.isExtTangent_iff_dist_center]
    refine ⟨?_, hc'.le, hc₁.le⟩
    dsimp [c', c₁]; rw [dist_mkPlane_eq (r := 6) (by norm_num) (by norm_num)]; norm_num
  have hext₂ : c'.IsExtTangent c₂ := by
    rw [EuclideanGeometry.Sphere.isExtTangent_iff_dist_center]
    refine ⟨?_, hc'.le, hc₂.le⟩
    dsimp [c', c₂]; rw [dist_mkPlane_eq (r := 3) (by norm_num) (by norm_num)]; norm_num
  have hint₁ : c₁.IsIntTangent c'' := by
    rw [EuclideanGeometry.Sphere.isIntTangent_iff_dist_center]
    refine ⟨?_, hc₁.le, hc''.le⟩
    dsimp [c₁, c'']; rw [dist_mkPlane_eq (r := 2) (by norm_num) (by norm_num)]; norm_num
  have hint₂ : c₂.IsIntTangent c'' := by
    rw [EuclideanGeometry.Sphere.isIntTangent_iff_dist_center]
    refine ⟨?_, hc₂.le, hc''.le⟩
    dsimp [c₂, c'']; rw [dist_mkPlane_eq (r := 5) (by norm_num) (by norm_num)]; norm_num
  have hS₁₂ : S₁₂ = mkPlane 3 4 := by
    ext <;> simp [S₁₂, c₁, c₂] <;> norm_num
  have hr_sim : r_sim = 4 := by
    dsimp [r_sim]
    rw [hd12]
    have hval : ((45 - (c₁.radius - c₂.radius) ^ 2) * c₁.radius * c₂.radius /
        (c₁.radius - c₂.radius) ^ 2 : ℝ) = 4 ^ 2 := by
      norm_num [c₁, c₂]
    rw [hval, Real.sqrt_sq (by norm_num)]
  have hres := gergonne_similitude_inversion hc₁ hc₂ hne hsep hc' hc'' hext₁ hext₂ hint₁ hint₂
  have hp' : c'.power S₁₂ = 16 := by
    rw [hres.2.2.2.1]; change r_sim ^ 2 = 16; rw [hr_sim]; norm_num
  have hp'' : c''.power S₁₂ = 16 := by
    rw [hres.2.2.2.2.2.1]; change r_sim ^ 2 = 16; rw [hr_sim]; norm_num
  exact ⟨hc₁, hc₂, hne, hsep, hc', hc'', hext₁, hext₂, hint₁, hint₂, hS₁₂, hr_sim,
    hres.2.1, hres.2.2.1, hres.2.2.2.2.1, hres.2.2.2.2.2.2.1, hp', hp''⟩

end

end Papers.arxiv_2310_08919
