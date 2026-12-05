module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alon Agin, "Constructing Displacement
   Vectors", arXiv:2308.03049, https://arxiv.org/abs/2308.03049, DOI:
   https://doi.org/10.2140/cnt.2024.13.239. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_03049.BestEllipsoid
public import Papers.arxiv_2308_03049.ShearDomain

import Mathlib.Data.Nat.Nth
import TauCeti.NumberTheory.DiophantineApproximation.Kronecker

/-!
# Rectangles in $B_2$, Parabola-Branch Asymptotics, and Kronecker Selection

Formalizes the shrinking-rectangle parameterization in the open star-shaped domain $B_2$,
the geometry and Lebesgue/coordinate asymptotics of its parabolic image under $f_2$,
the inhomogeneous Kronecker selection of $m$ consecutive congruence candidates in $G(\Gamma')$,
and the irrationality/interval parameter choice $t_0 \in (0, 1)$.

## Main declarations

- **Rectangle parameterization**: `rectY`, `rectY_def`, `rectY_pos`, `rectX`, `rectX_def`,
  `rectX_zero`, `rectX_eq_shear`, `rectX_pos`, `rectX_succ_sub`, `tendsto_rectX_atTop`,
  `rectDelta`, `rectDelta_def`, `rectDelta_pos`, `rectDelta_lt_rectY`, `rectY_sub_rectDelta_pos`,
  `tendsto_rectDelta_zero`, `rectK`, `rectK_def`, `mem_rectK_iff`.
- **Domain containment (`\label{Lemma7}`)**: `rectK_subset_b2Set`, `exists_pos_rectK_subset_b2Set`.
- **Image under $f_2$ and branch asymptotics (`\label{Lemma8}`)**:
  `mem_f2Map_image_rectK_iff`, `f2Rect_slice_width_ge`, `tendsto_f2Rect_branch_gap_left`,
  `tendsto_f2Rect_branch_gap_right`, `tendsto_f2Rect_min_width_atTop`,
  `f2Rect_vertical_height`, `f2Rect_vertical_shift`.
- **Kronecker selection (`\label{Lemma9}`)**: `exists_kronecker_rectK_points`.
- **Parameter selection (`\label{Lemma10}`)**: `exists_t0_irrational_rectK`.
- **Concrete witness**: `rectK_concrete_witness`.

## Source correspondence

- `main.tex`, lines 1140–1165 (`\label{Lemma7}`):
  `rectX`, `rectY`, `rectDelta`, `rectK`, `exists_pos_rectK_subset_b2Set`.
- `main.tex`, lines 1188–1226 (`\label{Lemma8}`):
  `tendsto_f2Rect_branch_gap_left`, `tendsto_f2Rect_branch_gap_right`,
  `f2Rect_vertical_height`, `f2Rect_vertical_shift`.
- `main.tex`, lines 1230–1257 (`\label{Lemma9}`):
  `exists_kronecker_rectK_points`.
- `main.tex`, lines 1259–1274 (`\label{Lemma10}`):
  `exists_t0_irrational_rectK`.

-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_2308_03049

/-! ### Section 1: Shrinking Rectangles `rectK` in $G(V)$ -/

section Rectangles

/-- Scaled vertical coordinate $Y_2(t_0) := t_0 \sqrt{\frac{4c}{4D^2 - 1}}\,L$. -/
noncomputable def rectY (c D L t₀ : ℝ) : ℝ :=
  t₀ * (Real.sqrt (4 * c / (4 * D ^ 2 - 1)) * L)

/-- Definitional unfolding of `rectY`. -/
theorem rectY_def (c D L t₀ : ℝ) :
    rectY c D L t₀ = t₀ * (Real.sqrt (4 * c / (4 * D ^ 2 - 1)) * L) := rfl

/-- Positivity of `rectY` for `0 < c`, `1 ≤ D`, `0 < L`, `0 < t₀`. -/
theorem rectY_pos {c D L t₀ : ℝ} (hc : 0 < c) (hD : 1 ≤ D) (hL : 0 < L) (ht₀ : 0 < t₀) :
    0 < rectY c D L t₀ := by
  have hden : 0 < 4 * D ^ 2 - 1 := by nlinarith
  rw [rectY_def]
  exact mul_pos ht₀ (mul_pos (Real.sqrt_pos.mpr (div_pos (by positivity) hden)) hL)

/-- Shifted horizontal coordinate $X_2[k](t_0) := t_0 x_0 + \frac{k q}{L} Y_2(t_0)$. -/
noncomputable def rectX (c D q q₂ L t₀ : ℝ) (k : ℕ) : ℝ :=
  t₀ * (frontierPointB2 c D q q₂ L).1 + (k : ℝ) * q * rectY c D L t₀ / L

/-- Definitional unfolding of `rectX`. -/
theorem rectX_def (c D q q₂ L t₀ : ℝ) (k : ℕ) :
    rectX c D q q₂ L t₀ k =
      t₀ * (frontierPointB2 c D q q₂ L).1 + (k : ℝ) * q * rectY c D L t₀ / L := rfl

/-- At `k = 0`, `rectX` reduces to `t₀ * (frontierPointB2 c D q q₂ L).1`. -/
@[simp]
theorem rectX_zero (c D q q₂ L t₀ : ℝ) :
    rectX c D q q₂ L t₀ 0 = t₀ * (frontierPointB2 c D q q₂ L).1 := by
  simp [rectX_def]

/-- Shear formula `rectX ... k = rectX ... 0 + k * q * rectY ... / L`. -/
theorem rectX_eq_shear (c D q q₂ L t₀ : ℝ) (k : ℕ) :
    rectX c D q q₂ L t₀ k = rectX c D q q₂ L t₀ 0 + (k : ℝ) * q * rectY c D L t₀ / L := by
  simp [rectX_def]

/-- `(rectX c D q q₂ L t₀ 0, rectY c D L t₀) = t₀ • frontierPointB2 c D q q₂ L`. -/
theorem rectX_zero_rectY_eq_smul (c D q q₂ L t₀ : ℝ) :
    (rectX c D q q₂ L t₀ 0, rectY c D L t₀) = t₀ • frontierPointB2 c D q q₂ L := by
  ext <;> simp [rectX_def, rectY_def, frontierPointB2_def]

/-- Consecutive shift `rectX ... (k + 1) - rectX ... k = q * rectY ... / L` for `L ≠ 0`. -/
theorem rectX_succ_sub (c D q q₂ L t₀ : ℝ) (hL : L ≠ 0) (k : ℕ) :
    rectX c D q q₂ L t₀ (k + 1) - rectX c D q q₂ L t₀ k = q * rectY c D L t₀ / L := by
  simp only [rectX_def, Nat.cast_add, Nat.cast_one]
  field_simp [hL]
  ring

/-- Positivity of `rectX` for `0 < c`, `1 ≤ D`, `0 < q`, `0 ≤ q₂`, `0 < L`, `0 < t₀`. -/
theorem rectX_pos {c D q q₂ L t₀ : ℝ} (hc : 0 < c) (hD : 1 ≤ D) (hq : 0 < q) (hq₂ : 0 ≤ q₂)
    (hL : 0 < L) (ht₀ : 0 < t₀) (k : ℕ) : 0 < rectX c D q q₂ L t₀ k := by
  have hden : 0 < 4 * D ^ 2 - 1 := by nlinarith
  have hsq_pos : 0 < Real.sqrt (4 * c / (4 * D ^ 2 - 1)) :=
    Real.sqrt_pos.mpr (div_pos (by positivity) hden)
  have hfr0 : 0 < (frontierPointB2 c D q q₂ L).1 := by
    rw [frontierPointB2_def]
    exact mul_pos hsq_pos (by linarith)
  have hY : 0 ≤ (k : ℝ) * q * rectY c D L t₀ / L :=
    div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg k) hq.le)
      (rectY_pos hc hD hL ht₀).le) hL.le
  rw [rectX_def]
  linarith [mul_pos ht₀ hfr0]

/-- Monotonicity of `rectX` in `k`. -/
theorem rectX_mono {c D q q₂ L t₀ : ℝ} (hc : 0 < c) (hD : 1 ≤ D) (hq : 0 < q) (hL : 0 < L)
    (ht₀ : 0 < t₀) : Monotone (rectX c D q q₂ L t₀) := by
  intro j k hjk
  have hY := (rectY_pos hc hD hL ht₀).le
  have hjkR : (j : ℝ) ≤ k := Nat.cast_le.mpr hjk
  rw [rectX_def, rectX_def]
  gcongr

/-- As `k → ∞`, `rectX c D q q₂ L t₀ k → +∞`. -/
theorem tendsto_rectX_atTop {c D q q₂ L t₀ : ℝ} (hc : 0 < c) (hD : 1 ≤ D) (hq : 0 < q)
    (hL : 0 < L) (ht₀ : 0 < t₀) :
    Tendsto (rectX c D q q₂ L t₀) atTop atTop := by
  have hslope : 0 < q * rectY c D L t₀ / L :=
    div_pos (mul_pos hq (rectY_pos hc hD hL ht₀)) hL
  have hfun : rectX c D q q₂ L t₀ =
      fun k : ℕ ↦ rectX c D q q₂ L t₀ 0 + (k : ℝ) * (q * rectY c D L t₀ / L) := by
    ext k; rw [rectX_eq_shear]; ring
  rw [hfun]
  exact tendsto_const_nhds.add_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const hslope)

/-- Height parameter $\Delta_k(t_0, \varepsilon) := \frac{Y_2 \varepsilon}{X_2[k] + \varepsilon}$.
-/
noncomputable def rectDelta (c D q q₂ L t₀ ε : ℝ) (k : ℕ) : ℝ :=
  rectY c D L t₀ * ε / (rectX c D q q₂ L t₀ k + ε)

/-- Definitional unfolding of `rectDelta`. -/
theorem rectDelta_def (c D q q₂ L t₀ ε : ℝ) (k : ℕ) :
    rectDelta c D q q₂ L t₀ ε k = rectY c D L t₀ * ε / (rectX c D q q₂ L t₀ k + ε) := rfl

/-- Positivity of `rectDelta`. -/
theorem rectDelta_pos {c D q q₂ L t₀ ε : ℝ} (hc : 0 < c) (hD : 1 ≤ D) (hq : 0 < q) (hq₂ : 0 ≤ q₂)
    (hL : 0 < L) (ht₀ : 0 < t₀) (hε : 0 < ε) (k : ℕ) :
    0 < rectDelta c D q q₂ L t₀ ε k := by
  rw [rectDelta_def]
  exact div_pos (mul_pos (rectY_pos hc hD hL ht₀) hε)
    (add_pos (rectX_pos hc hD hq hq₂ hL ht₀ k) hε)

/-- Strict upper bound `rectDelta < rectY`. -/
theorem rectDelta_lt_rectY {c D q q₂ L t₀ ε : ℝ} (hc : 0 < c) (hD : 1 ≤ D) (hq : 0 < q)
    (hq₂ : 0 ≤ q₂) (hL : 0 < L) (ht₀ : 0 < t₀) (hε : 0 < ε) (k : ℕ) :
    rectDelta c D q q₂ L t₀ ε k < rectY c D L t₀ := by
  have hX := rectX_pos hc hD hq hq₂ hL ht₀ k
  have hY := rectY_pos hc hD hL ht₀
  rw [rectDelta_def, div_lt_iff₀ (add_pos hX hε)]
  nlinarith

/-- Strict positivity of `rectY - rectDelta`. -/
theorem rectY_sub_rectDelta_pos {c D q q₂ L t₀ ε : ℝ} (hc : 0 < c) (hD : 1 ≤ D) (hq : 0 < q)
    (hq₂ : 0 ≤ q₂) (hL : 0 < L) (ht₀ : 0 < t₀) (hε : 0 < ε) (k : ℕ) :
    0 < rectY c D L t₀ - rectDelta c D q q₂ L t₀ ε k :=
  sub_pos.mpr (rectDelta_lt_rectY hc hD hq hq₂ hL ht₀ hε k)

/-- Explicit formula `rectY - rectDelta = rectY * rectX / (rectX + ε)`. -/
theorem rectY_sub_rectDelta_eq {c D q q₂ L t₀ ε : ℝ} {k : ℕ}
    (hne : rectX c D q q₂ L t₀ k + ε ≠ 0) :
    rectY c D L t₀ - rectDelta c D q q₂ L t₀ ε k =
      rectY c D L t₀ * rectX c D q q₂ L t₀ k / (rectX c D q q₂ L t₀ k + ε) := by
  rw [rectDelta_def]
  field_simp [hne]
  ring

/-- As `k → ∞`, `rectDelta c D q q₂ L t₀ ε k → 0`. -/
theorem tendsto_rectDelta_zero {c D q q₂ L t₀ : ℝ} (hc : 0 < c) (hD : 1 ≤ D) (hq : 0 < q)
    (hL : 0 < L) (ht₀ : 0 < t₀) (ε : ℝ) :
    Tendsto (rectDelta c D q q₂ L t₀ ε) atTop (𝓝 0) := by
  rw [funext (rectDelta_def c D q q₂ L t₀ ε)]
  exact tendsto_const_nhds.div_atTop
    ((tendsto_rectX_atTop hc hD hq hL ht₀).atTop_add tendsto_const_nhds)

/-- Shrinking rectangle $\rectangle_k = [X_2[k] - \varepsilon, X_2[k]] \times
[Y_2 - \Delta_k, Y_2]$ in $G(V) \simeq \mathbb{R}^2$. -/
noncomputable def rectK (c D q q₂ L t₀ ε : ℝ) (k : ℕ) : Set (ℝ × ℝ) :=
  Set.Icc (rectX c D q q₂ L t₀ k - ε) (rectX c D q q₂ L t₀ k) ×ˢ
    Set.Icc (rectY c D L t₀ - rectDelta c D q q₂ L t₀ ε k) (rectY c D L t₀)

/-- Definitional unfolding of `rectK`. -/
theorem rectK_def (c D q q₂ L t₀ ε : ℝ) (k : ℕ) :
    rectK c D q q₂ L t₀ ε k =
      Set.Icc (rectX c D q q₂ L t₀ k - ε) (rectX c D q q₂ L t₀ k) ×ˢ
        Set.Icc (rectY c D L t₀ - rectDelta c D q q₂ L t₀ ε k) (rectY c D L t₀) := rfl

/-- Membership characterization of `rectK`. -/
@[simp, grind =]
theorem mem_rectK_iff (c D q q₂ L t₀ ε : ℝ) (k : ℕ) (p : ℝ × ℝ) :
    p ∈ rectK c D q q₂ L t₀ ε k ↔
      rectX c D q q₂ L t₀ k - ε ≤ p.1 ∧ p.1 ≤ rectX c D q q₂ L t₀ k ∧
        rectY c D L t₀ - rectDelta c D q q₂ L t₀ ε k ≤ p.2 ∧ p.2 ≤ rectY c D L t₀ := by
  rw [rectK_def, Set.mem_prod, Set.mem_Icc, Set.mem_Icc, and_assoc]

end Rectangles

/-! ### Section 2: Domain Containment $\rectangle_k \subset B_2$ (`\label{Lemma7}`) -/

section DomainContainment

/-- If `0 < ε < rectX c D q q₂ L t₀ 0` and `(rectX c D q q₂ L t₀ 0 + ψ, rectY c D L t₀) ∈ b2Set`
for all `|ψ| ≤ ε`, then `rectK c D q q₂ L t₀ ε k ⊆ b2Set` for every `k : ℕ`. -/
theorem rectK_subset_b2Set {c D q q₂ L t₀ ε : ℝ} (hc : 0 < c) (hD : 1 ≤ D) (hq : 0 < q)
    (hq₂ : 0 ≤ q₂) (hL : 0 < L) (ht₀ : 0 < t₀) (hε : 0 < ε)
    (hεX : ε < rectX c D q q₂ L t₀ 0)
    (hseg : ∀ ψ : ℝ, |ψ| ≤ ε →
      (rectX c D q q₂ L t₀ 0 + ψ, rectY c D L t₀) ∈ b2Set c D q q₂ L hc.le)
    (k : ℕ) :
    rectK c D q q₂ L t₀ ε k ⊆ b2Set c D q q₂ L hc.le := by
  rintro ⟨x, y⟩ hxy
  rw [mem_rectK_iff] at hxy
  rcases hxy with ⟨hx_lo, hx_hi, hy_lo, hy_hi⟩
  have hY : 0 < rectY c D L t₀ := rectY_pos hc hD hL ht₀
  have hXk_ge : rectX c D q q₂ L t₀ 0 ≤ rectX c D q q₂ L t₀ k :=
    rectX_mono hc hD hq hL ht₀ (Nat.zero_le k)
  have hXk_pos : 0 < rectX c D q q₂ L t₀ k := rectX_pos hc hD hq hq₂ hL ht₀ k
  have hε_lt_Xk : ε < rectX c D q q₂ L t₀ k := hεX.trans_le hXk_ge
  have hx_pos : 0 < x := lt_of_lt_of_le (sub_pos.mpr hε_lt_Xk) hx_lo
  have hXkε_pos : 0 < rectX c D q q₂ L t₀ k + ε := add_pos hXk_pos hε
  have hs_lo : rectX c D q q₂ L t₀ k / (rectX c D q q₂ L t₀ k + ε) ≤ y / rectY c D L t₀ := by
    rw [le_div_iff₀ hY]
    have hmul : rectY c D L t₀ * rectX c D q q₂ L t₀ k / (rectX c D q q₂ L t₀ k + ε) ≤ y := by
      rwa [← rectY_sub_rectDelta_eq hXkε_pos.ne']
    linarith [show rectX c D q q₂ L t₀ k / (rectX c D q q₂ L t₀ k + ε) * rectY c D L t₀ =
      rectY c D L t₀ * rectX c D q q₂ L t₀ k / (rectX c D q q₂ L t₀ k + ε) by ring]
  have hs_pos : 0 < y / rectY c D L t₀ :=
    lt_of_lt_of_le (div_pos hXk_pos hXkε_pos) hs_lo
  have hs_le : y / rectY c D L t₀ ≤ 1 := (div_le_one hY).mpr hy_hi
  have hshift (ψ : ℝ) (hψ : |ψ| ≤ ε) :
      (rectX c D q q₂ L t₀ k + ψ, rectY c D L t₀) ∈ b2Set c D q q₂ L hc.le := by
    have hshear := shear_mem_b2Set hc hq hL (by linarith) (hseg ψ hψ) (k : ℤ)
    have hEq : rectX c D q q₂ L t₀ 0 + ψ + ((k : ℤ) : ℝ) * q * rectY c D L t₀ / L =
        rectX c D q q₂ L t₀ k + ψ := by
      rw [Int.cast_natCast, rectX_eq_shear c D q q₂ L t₀ k]; ring
    rwa [hEq] at hshear
  let s : ℝ := y / rectY c D L t₀
  rcases eq_or_lt_of_le hs_le with hs1 | hs_lt1
  · have hy_eq : y = rectY c D L t₀ := (div_eq_one_iff_eq hY.ne').mp hs1
    have hψ : |x - rectX c D q q₂ L t₀ k| ≤ ε := abs_le.mpr ⟨by linarith, by linarith⟩
    simpa [hy_eq, add_sub_cancel] using hshift (x - rectX c D q q₂ L t₀ k) hψ
  · have hxs_lo : rectX c D q q₂ L t₀ k - ε ≤ x / s := by
      have hxs : x ≤ x / s := le_div_self hx_pos.le hs_pos hs_lt1.le
      exact hx_lo.trans hxs
    have hxs_hi : x / s ≤ rectX c D q q₂ L t₀ k + ε := by
      rw [div_le_iff₀ hs_pos]
      calc x ≤ rectX c D q q₂ L t₀ k := hx_hi
        _ = (rectX c D q q₂ L t₀ k + ε) *
              (rectX c D q q₂ L t₀ k / (rectX c D q q₂ L t₀ k + ε)) := by
            field_simp [hXkε_pos.ne']
        _ ≤ (rectX c D q q₂ L t₀ k + ε) * s := mul_le_mul_of_nonneg_left hs_lo hXkε_pos.le
    have hψ : |x / s - rectX c D q q₂ L t₀ k| ≤ ε := abs_le.mpr ⟨by linarith, by linarith⟩
    have htop : (x / s, rectY c D L t₀) ∈ b2Set c D q q₂ L hc.le := by
      simpa [add_sub_cancel] using hshift (x / s - rectX c D q q₂ L t₀ k) hψ
    have hsmul := smul_mem_b2Set_of_mem_closure hc hq hL (by linarith)
      (subset_closure htop) (t := s) ⟨by linarith, hs_lt1⟩
    have hxy_eq : s • (x / s, rectY c D L t₀) = (x, y) := by
      ext <;> simp [s, mul_div_cancel₀ _ hs_pos.ne', div_mul_cancel₀ _ hY.ne']
    rwa [hxy_eq] at hsmul

/-- Existence of shrinking rectangles contained in `b2Set`: for any `t₀ ∈ (0, 1)`, there exists
`ε > 0` (`ε < rectX ... 0`) such that `rectK c D q q₂ L t₀ ε k ⊆ b2Set` for all `k : ℕ`. -/
theorem exists_pos_rectK_subset_b2Set {c D q q₂ L t₀ : ℝ} (hc : 0 < c) (hD : 1 ≤ D)
    (hq : 0 < q) (hq₂ : 0 ≤ q₂) (hL : 0 < L) (ht₀ : t₀ ∈ Set.Ioo 0 1) :
    ∃ ε : ℝ, 0 < ε ∧ ε < rectX c D q q₂ L t₀ 0 ∧
      ∀ k : ℕ, rectK c D q q₂ L t₀ ε k ⊆ b2Set c D q q₂ L hc.le := by
  have hfr : frontierPointB2 c D q q₂ L ∈ closure (b2Set c D q q₂ L hc.le) :=
    frontier_subset_closure (frontierPointB2_mem_frontier_b2Set hc hD hq hL)
  have hmem0 : (rectX c D q q₂ L t₀ 0, rectY c D L t₀) ∈ b2Set c D q q₂ L hc.le := by
    rw [rectX_zero_rectY_eq_smul]
    exact smul_mem_b2Set_of_mem_closure hc hq hL (by linarith) hfr ⟨by linarith [ht₀.1], ht₀.2⟩
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp
    (isOpen_b2Set hc hq hL (by linarith)) _ hmem0
  have hX0 : 0 < rectX c D q q₂ L t₀ 0 := rectX_pos hc hD hq hq₂ hL ht₀.1 0
  let ε : ℝ := min (r / 2) (rectX c D q q₂ L t₀ 0 / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hr_pos) (half_pos hX0)
  have hεX : ε < rectX c D q q₂ L t₀ 0 := (min_le_right _ _).trans_lt (half_lt_self hX0)
  refine ⟨ε, hε_pos, hεX, fun k ↦ rectK_subset_b2Set hc hD hq hq₂ hL ht₀.1 hε_pos hεX ?_ k⟩
  intro ψ hψ
  refine hball ?_
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
  refine ⟨?_, ?_⟩
  · have hψ_lt : |ψ| < r := hψ.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr_pos))
    simpa [Real.dist_eq, add_sub_cancel_left] using hψ_lt
  · simpa using hr_pos

end DomainContainment

/-! ### Section 3: Parabolic Image $f_2(\rectangle_k)$ and Branch Asymptotics (`\label{Lemma8}`) -/

section ParabolicImage

/-- Exact characterization of points in `f2Map c q H hc.le '' rectK c D q q₂ L t₀ ε k`. -/
theorem mem_f2Map_image_rectK_iff {c D q q₂ L t₀ ε H : ℝ} (hc : 0 < c) (hD : 1 ≤ D)
    (hq : 0 < q) (hq₂ : 0 ≤ q₂) (hL : 0 < L) (ht₀ : 0 < t₀) (hH : 0 < H) (hε : 0 < ε)
    (k : ℕ) (x' y' H' : ℝ) :
    (x', ![y', H']) ∈ f2Map c q H hc.le '' rectK c D q q₂ L t₀ ε k ↔
      H' = H ∧
        H * (rectX c D q q₂ L t₀ k - ε) / q ≤ y' ∧ y' ≤ H * rectX c D q q₂ L t₀ k / q ∧
        H * ((q * y' / H) ^ 2 + c * q ^ 2) / (q * rectY c D L t₀) ≤ x' ∧
        x' ≤ H * ((q * y' / H) ^ 2 + c * q ^ 2) /
          (q * (rectY c D L t₀ - rectDelta c D q q₂ L t₀ ε k)) := by
  have hY : 0 < rectY c D L t₀ := rectY_pos hc hD hL ht₀
  have hY_lo : 0 < rectY c D L t₀ - rectDelta c D q q₂ L t₀ ε k :=
    rectY_sub_rectDelta_pos hc hD hq hq₂ hL ht₀ hε k
  have hx0_pos (x : ℝ) : 0 < x ^ 2 + c * q ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg x) (mul_pos hc (sq_pos_of_pos hq))
  have hdiag_sq (x : ℝ) : diagQuadEllipsoid c hc.le ![x, q] ^ 2 = x ^ 2 + c * q ^ 2 := by
    rw [diagQuadEllipsoid_sq]; simp
  constructor
  · rintro ⟨⟨x, y⟩, hmem, hEq⟩
    rw [mem_rectK_iff] at hmem
    rcases hmem with ⟨hx_lo, hx_hi, hy_lo, hy_hi⟩
    have hx'_eq : x' = H * (x ^ 2 + c * q ^ 2) / (q * y) := by
      rw [f2Map_apply, hdiag_sq] at hEq
      exact (congrArg Prod.fst hEq).symm
    have hy'_eq : y' = H * x / q := by
      have h1 := congrFun (congrArg Prod.snd hEq) 0
      simpa [f2Map_apply] using h1.symm
    have hH'_eq : H' = H := by
      have h1 := congrFun (congrArg Prod.snd hEq) 1
      simpa [f2Map_apply] using h1.symm
    have hx_eq : q * y' / H = x := by rw [hy'_eq]; field_simp [hq.ne', hH.ne']
    have hy_pos : 0 < y := hY_lo.trans_le hy_lo
    refine ⟨hH'_eq, ?_, ?_, ?_, ?_⟩
    · rw [hy'_eq]; gcongr
    · rw [hy'_eq]; gcongr
    · rw [hx_eq, hx'_eq]; gcongr
    · rw [hx_eq, hx'_eq]; gcongr
  · rintro ⟨hH', hy'_lo, hy'_hi, hx'_lo, hx'_hi⟩
    subst hH'
    let x : ℝ := q * y' / H'
    have hA_pos : 0 < H' * (x ^ 2 + c * q ^ 2) / (q * rectY c D L t₀) :=
      div_pos (mul_pos hH (hx0_pos x)) (mul_pos hq hY)
    have hx'_pos : 0 < x' := hA_pos.trans_le hx'_lo
    let y : ℝ := H' * (x ^ 2 + c * q ^ 2) / (q * x')
    refine ⟨(x, y), ?_, ?_⟩
    · rw [mem_rectK_iff]
      refine ⟨?_, ?_, ?_, ?_⟩
      · have h1 : rectX c D q q₂ L t₀ k - ε = q * (H' * (rectX c D q q₂ L t₀ k - ε) / q) / H' := by
          field_simp [hq.ne', hH.ne']
        rw [h1]; dsimp [x]; gcongr
      · have h1 : rectX c D q q₂ L t₀ k = q * (H' * rectX c D q q₂ L t₀ k / q) / H' := by
          field_simp [hq.ne', hH.ne']
        rw [h1]; dsimp [x]; gcongr
      · dsimp [y]
        rw [le_div_iff₀ (mul_pos hq hx'_pos)]
        have hmul := (le_div_iff₀ (mul_pos hq hY_lo)).mp hx'_hi
        linarith [show (rectY c D L t₀ - rectDelta c D q q₂ L t₀ ε k) * (q * x') =
          x' * (q * (rectY c D L t₀ - rectDelta c D q q₂ L t₀ ε k)) by ring]
      · dsimp [y]
        rw [div_le_iff₀ (mul_pos hq hx'_pos)]
        have hmul := (div_le_iff₀ (mul_pos hq hY)).mp hx'_lo
        linarith [show rectY c D L t₀ * (q * x') = x' * (q * rectY c D L t₀) by ring]
    · apply Prod.ext
      · simp only [f2Map_apply, hdiag_sq, y]
        field_simp [hq.ne', hx'_pos.ne', hH.ne', (hx0_pos x).ne']
      · ext i; fin_cases i
        · simp only [f2Map_apply, x]; field_simp [hH.ne', hq.ne']
        · simp [f2Map_apply]

private lemma f2_branch_diff_eq {c q H yLo yHi x : ℝ} (hq : q ≠ 0) (hyLo : yLo ≠ 0)
    (hyHi : yHi ≠ 0) :
    H * (x ^ 2 + c * q ^ 2) / (q * yLo) - H * (x ^ 2 + c * q ^ 2) / (q * yHi) =
      (yHi - yLo) * H * (x ^ 2 + c * q ^ 2) / (q * yLo * yHi) := by
  field_simp [hq, hyLo, hyHi]

/-- Uniform lower bound for the horizontal slice width of `f2Map '' rectK` at any `x` with
`rectX c D q q₂ L t₀ k - ε ≤ x`. -/
theorem f2Rect_slice_width_ge {c D q q₂ L t₀ ε H : ℝ} (hc : 0 < c) (hD : 1 ≤ D) (hq : 0 < q)
    (hq₂ : 0 ≤ q₂) (hL : 0 < L) (ht₀ : 0 < t₀) (hH : 0 < H) (hε : 0 < ε)
    (hεX : ε < rectX c D q q₂ L t₀ 0) (k : ℕ) {x : ℝ}
    (hx : rectX c D q q₂ L t₀ k - ε ≤ x) :
    let yLo := rectY c D L t₀ - rectDelta c D q q₂ L t₀ ε k
    let yHi := rectY c D L t₀
    H * ((rectX c D q q₂ L t₀ k - ε) ^ 2 + c * q ^ 2) / (q * yLo) -
        H * ((rectX c D q q₂ L t₀ k - ε) ^ 2 + c * q ^ 2) / (q * yHi) ≤
      H * (x ^ 2 + c * q ^ 2) / (q * yLo) - H * (x ^ 2 + c * q ^ 2) / (q * yHi) := by
  intro yLo yHi
  have hY : 0 < yHi := rectY_pos hc hD hL ht₀
  have hY_lo : 0 < yLo := rectY_sub_rectDelta_pos hc hD hq hq₂ hL ht₀ hε k
  have hΔ : 0 ≤ yHi - yLo := by dsimp [yHi, yLo]; linarith [rectDelta_pos hc hD hq hq₂ hL ht₀ hε k]
  have hXk_ge : rectX c D q q₂ L t₀ 0 ≤ rectX c D q q₂ L t₀ k :=
    rectX_mono hc hD hq hL ht₀ (Nat.zero_le k)
  have hxLo_nn : 0 ≤ rectX c D q q₂ L t₀ k - ε := by linarith
  have hx_sq : (rectX c D q q₂ L t₀ k - ε) ^ 2 ≤ x ^ 2 :=
    pow_le_pow_left₀ hxLo_nn hx 2
  rw [f2_branch_diff_eq hq.ne' hY_lo.ne' hY.ne', f2_branch_diff_eq hq.ne' hY_lo.ne' hY.ne']
  gcongr

private lemma tendsto_f2_branch_diff_atTop {c D q q₂ L t₀ ε H : ℝ} (hc : 0 < c) (hD : 1 ≤ D)
    (hq : 0 < q) (hq₂ : 0 ≤ q₂) (hL : 0 < L) (ht₀ : 0 < t₀) (hH : 0 < H) (hε : 0 < ε)
    (s : ℝ) :
    Tendsto (fun k : ℕ ↦
      H * ((rectX c D q q₂ L t₀ k - s) ^ 2 + c * q ^ 2) /
          (q * (rectY c D L t₀ - rectDelta c D q q₂ L t₀ ε k)) -
        H * ((rectX c D q q₂ L t₀ k - s) ^ 2 + c * q ^ 2) / (q * rectY c D L t₀))
      atTop atTop := by
  have hY : 0 < rectY c D L t₀ := rectY_pos hc hD hL ht₀
  have hY_lo (k : ℕ) : 0 < rectY c D L t₀ - rectDelta c D q q₂ L t₀ ε k :=
    rectY_sub_rectDelta_pos hc hD hq hq₂ hL ht₀ hε k
  have hX_tend : Tendsto (rectX c D q q₂ L t₀) atTop atTop :=
    tendsto_rectX_atTop hc hD hq hL ht₀
  have hratio_tend : Tendsto (fun k : ℕ ↦
      (rectX c D q q₂ L t₀ k - s) ^ 2 / (rectX c D q q₂ L t₀ k + ε)) atTop atTop := by
    have hX_ev : ∀ᶠ k : ℕ in atTop, 2 * max s ε < rectX c D q q₂ L t₀ k :=
      hX_tend.eventually (eventually_gt_atTop (2 * max s ε))
    have hmono_tend : Tendsto (fun k : ℕ ↦ rectX c D q q₂ L t₀ k / 6) atTop atTop :=
      hX_tend.atTop_div_const (by norm_num)
    refine tendsto_atTop_mono' atTop ?_ hmono_tend
    refine hX_ev.mono fun k hk ↦ ?_
    have hk_pos : 0 < rectX c D q q₂ L t₀ k := rectX_pos hc hD hq hq₂ hL ht₀ k
    have hs_le : s ≤ rectX c D q q₂ L t₀ k / 2 := by
      have : s ≤ max s ε := le_max_left _ _; linarith
    have hε_le : ε ≤ rectX c D q q₂ L t₀ k / 2 := by
      have : ε ≤ max s ε := le_max_right _ _; linarith
    have hnum : (rectX c D q q₂ L t₀ k / 2) ^ 2 ≤ (rectX c D q q₂ L t₀ k - s) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hden : rectX c D q q₂ L t₀ k + ε ≤ (3 / 2) * rectX c D q q₂ L t₀ k := by linarith
    have hden_pos : 0 < rectX c D q q₂ L t₀ k + ε := add_pos hk_pos hε
    calc rectX c D q q₂ L t₀ k / 6
        = (rectX c D q q₂ L t₀ k / 2) ^ 2 / ((3 / 2) * rectX c D q q₂ L t₀ k) := by
          field_simp [hk_pos.ne']; ring
      _ ≤ (rectX c D q q₂ L t₀ k - s) ^ 2 / ((3 / 2) * rectX c D q q₂ L t₀ k) :=
          div_le_div_of_nonneg_right hnum (by linarith)
      _ ≤ (rectX c D q q₂ L t₀ k - s) ^ 2 / (rectX c D q q₂ L t₀ k + ε) :=
          div_le_div_of_nonneg_left (sq_nonneg _) hden_pos hden
  have hcoeff : 0 < ε * H / (q * rectY c D L t₀) := div_pos (mul_pos hε hH) (mul_pos hq hY)
  have hlower_tend : Tendsto (fun k : ℕ ↦
      (ε * H / (q * rectY c D L t₀)) *
        ((rectX c D q q₂ L t₀ k - s) ^ 2 / (rectX c D q q₂ L t₀ k + ε))) atTop atTop :=
    hratio_tend.const_mul_atTop hcoeff
  refine tendsto_atTop_mono (fun k ↦ ?_) hlower_tend
  have hYk_le : rectY c D L t₀ - rectDelta c D q q₂ L t₀ ε k ≤ rectY c D L t₀ := by
    linarith [rectDelta_pos hc hD hq hq₂ hL ht₀ hε k]
  rw [f2_branch_diff_eq hq.ne' (hY_lo k).ne' hY.ne']
  have hsub_eq : rectY c D L t₀ - (rectY c D L t₀ - rectDelta c D q q₂ L t₀ ε k) =
      rectY c D L t₀ * ε / (rectX c D q q₂ L t₀ k + ε) := by
    rw [rectDelta_def]; ring
  rw [hsub_eq]
  have h1 : (ε * H / (q * rectY c D L t₀)) *
      ((rectX c D q q₂ L t₀ k - s) ^ 2 / (rectX c D q q₂ L t₀ k + ε)) =
      (rectY c D L t₀ * ε / (rectX c D q q₂ L t₀ k + ε)) * H *
        (rectX c D q q₂ L t₀ k - s) ^ 2 / (q * rectY c D L t₀ * rectY c D L t₀) := by
    have hXkε : rectX c D q q₂ L t₀ k + ε ≠ 0 :=
      (add_pos (rectX_pos hc hD hq hq₂ hL ht₀ k) hε).ne'
    field_simp [hq.ne', hY.ne', hXkε]
  rw [h1]
  have hnum_le :
      (rectY c D L t₀ * ε / (rectX c D q q₂ L t₀ k + ε)) * H * (rectX c D q q₂ L t₀ k - s) ^ 2 ≤
        (rectY c D L t₀ * ε / (rectX c D q q₂ L t₀ k + ε)) * H *
          ((rectX c D q q₂ L t₀ k - s) ^ 2 + c * q ^ 2) := by
    have hc_nn : 0 ≤ c * q ^ 2 := by positivity
    have hΔ_nn : 0 ≤ rectY c D L t₀ * ε / (rectX c D q q₂ L t₀ k + ε) := by
      rw [← rectDelta_def]; exact (rectDelta_pos hc hD hq hq₂ hL ht₀ hε k).le
    gcongr; linarith
  have hnum_nn : 0 ≤ (rectY c D L t₀ * ε / (rectX c D q q₂ L t₀ k + ε)) * H *
      ((rectX c D q q₂ L t₀ k - s) ^ 2 + c * q ^ 2) := by
    have hΔ_nn : 0 ≤ rectY c D L t₀ * ε / (rectX c D q q₂ L t₀ k + ε) := by
      rw [← rectDelta_def]; exact (rectDelta_pos hc hD hq hq₂ hL ht₀ hε k).le
    exact mul_nonneg (mul_nonneg hΔ_nn hH.le) (add_nonneg (sq_nonneg _) (by positivity))
  have hden_le :
      q * (rectY c D L t₀ - rectDelta c D q q₂ L t₀ ε k) * rectY c D L t₀ ≤
        q * rectY c D L t₀ * rectY c D L t₀ := by
    gcongr
  have hden_pos : 0 < q * (rectY c D L t₀ - rectDelta c D q q₂ L t₀ ε k) * rectY c D L t₀ :=
    mul_pos (mul_pos hq (hY_lo k)) hY
  exact div_le_div₀ hnum_nn hnum_le hden_pos hden_le

/-- Left parabolic branch horizontal gap divergence: as `k → ∞`,
`(f2Map V₃).1 - (f2Map V₄).1 → +∞`. -/
theorem tendsto_f2Rect_branch_gap_left {c D q q₂ L t₀ ε H : ℝ} (hc : 0 < c) (hD : 1 ≤ D)
    (hq : 0 < q) (hq₂ : 0 ≤ q₂) (hL : 0 < L) (ht₀ : 0 < t₀) (hH : 0 < H) (hε : 0 < ε) :
    Tendsto (fun k : ℕ ↦
      (f2Map c q H hc.le (rectX c D q q₂ L t₀ k - ε,
        rectY c D L t₀ - rectDelta c D q q₂ L t₀ ε k)).1 -
      (f2Map c q H hc.le (rectX c D q q₂ L t₀ k - ε, rectY c D L t₀)).1)
      atTop atTop := by
  have hfun : (fun k : ℕ ↦
      (f2Map c q H hc.le (rectX c D q q₂ L t₀ k - ε,
        rectY c D L t₀ - rectDelta c D q q₂ L t₀ ε k)).1 -
      (f2Map c q H hc.le (rectX c D q q₂ L t₀ k - ε, rectY c D L t₀)).1) =
      fun k : ℕ ↦
        H * ((rectX c D q q₂ L t₀ k - ε) ^ 2 + c * q ^ 2) /
          (q * (rectY c D L t₀ - rectDelta c D q q₂ L t₀ ε k)) -
        H * ((rectX c D q q₂ L t₀ k - ε) ^ 2 + c * q ^ 2) / (q * rectY c D L t₀) := by
    ext k; simp only [f2Map_apply, diagQuadEllipsoid_sq]; simp
  rw [hfun]
  exact tendsto_f2_branch_diff_atTop hc hD hq hq₂ hL ht₀ hH hε ε

/-- Right parabolic branch horizontal gap divergence: as `k → ∞`,
`(f2Map V₂).1 - (f2Map V₁).1 → +∞`. -/
theorem tendsto_f2Rect_branch_gap_right {c D q q₂ L t₀ ε H : ℝ} (hc : 0 < c) (hD : 1 ≤ D)
    (hq : 0 < q) (hq₂ : 0 ≤ q₂) (hL : 0 < L) (ht₀ : 0 < t₀) (hH : 0 < H) (hε : 0 < ε) :
    Tendsto (fun k : ℕ ↦
      (f2Map c q H hc.le (rectX c D q q₂ L t₀ k,
        rectY c D L t₀ - rectDelta c D q q₂ L t₀ ε k)).1 -
      (f2Map c q H hc.le (rectX c D q q₂ L t₀ k, rectY c D L t₀)).1)
      atTop atTop := by
  have hfun : (fun k : ℕ ↦
      (f2Map c q H hc.le (rectX c D q q₂ L t₀ k,
        rectY c D L t₀ - rectDelta c D q q₂ L t₀ ε k)).1 -
      (f2Map c q H hc.le (rectX c D q q₂ L t₀ k, rectY c D L t₀)).1) =
      fun k : ℕ ↦
        H * ((rectX c D q q₂ L t₀ k - 0) ^ 2 + c * q ^ 2) /
          (q * (rectY c D L t₀ - rectDelta c D q q₂ L t₀ ε k)) -
        H * ((rectX c D q q₂ L t₀ k - 0) ^ 2 + c * q ^ 2) / (q * rectY c D L t₀) := by
    ext k; simp only [f2Map_apply, diagQuadEllipsoid_sq]; simp
  rw [hfun]
  exact tendsto_f2_branch_diff_atTop hc hD hq hq₂ hL ht₀ hH hε 0

/-- The vertical height between the top and bottom horizontal lines of `f2Map '' rectK` equals
`ε * H / q`. -/
theorem f2Rect_vertical_height (c D q q₂ L t₀ ε H : ℝ) (hc : 0 ≤ c) (hq : q ≠ 0) (k : ℕ) :
    (f2Map c q H hc (rectX c D q q₂ L t₀ k, rectY c D L t₀)).2 0 -
      (f2Map c q H hc (rectX c D q q₂ L t₀ k - ε, rectY c D L t₀)).2 0 = ε * H / q := by
  simp only [f2Map_apply, Matrix.cons_val_zero]
  field_simp [hq]
  ring

/-- Under `q * L * H = 1`, the vertical shift from `f2Map '' rectK ... k` to
`f2Map '' rectK ... (k + 1)` equals `q * H ^ 2 * rectY c D L t₀`. -/
theorem f2Rect_vertical_shift (c D q q₂ L t₀ H : ℝ) (hc : 0 ≤ c) (hq : q ≠ 0) (hL : L ≠ 0)
    (hLH : q * L * H = 1) (k : ℕ) :
    (f2Map c q H hc (rectX c D q q₂ L t₀ (k + 1), rectY c D L t₀)).2 0 -
      (f2Map c q H hc (rectX c D q q₂ L t₀ k, rectY c D L t₀)).2 0 =
      q * H ^ 2 * rectY c D L t₀ := by
  simp only [f2Map_apply, Matrix.cons_val_zero]
  rw [← sub_div, ← mul_sub, rectX_succ_sub c D q q₂ L t₀ hL k]
  calc H * (q * rectY c D L t₀ / L) / q
      = (H * (q * rectY c D L t₀ / L) / q) * (q * L * H) := by rw [hLH, mul_one]
    _ = q * H ^ 2 * rectY c D L t₀ := by field_simp [hq, hL]

end ParabolicImage

/-! ### Section 4: Kronecker Selection of $m$ Consecutive Lattice Points (`\label{Lemma9}`) -/

section KroneckerSelection

private lemma kronecker_linear_indep_singleton {θ : ℝ} (hθ_irr : Irrational θ) :
    ∀ x : ℤ × (Fin 1 → ℤ), (x.1 : ℝ) + ∑ j : Fin 1, (x.2 j : ℝ) * θ = 0 → x = 0 := by
  rintro ⟨a, b⟩ hab
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hab
  have hb0 : b 0 = 0 := by
    by_contra hne
    have hrat : θ = ((-a : ℚ) / (b 0 : ℚ) : ℚ) := by
      push_cast; field_simp [show (b 0 : ℝ) ≠ 0 from Int.cast_ne_zero.mpr hne]; linarith
    exact hθ_irr.ne_rat ((-a : ℚ) / (b 0 : ℚ)) hrat
  have ha0 : a = 0 := by exact_mod_cast (by simpa [hb0] using hab : (a : ℝ) = 0)
  exact Prod.ext ha0 (funext fun j ↦ by fin_cases j; exact hb0)

private lemma exists_kronecker_height_index_seq {c D q q₂ L t₀ ε H : ℝ} (hc : 0 < c)
    (hD : 1 ≤ D) (hq : 0 < q) (hL : 0 < L) (ht₀ : 0 < t₀) (hH : 0 < H)
    (hLH : q * L * H = 1) (hε : 0 < ε)
    (hirr : Irrational (H ^ 2 * q * rectY c D L t₀ / L))
    {m : ℕ} (hm : 0 < m) (i₀ : ℤ) (u : ℝ) :
    ∃ (κ₀ : ℕ → ℕ) (i₀Seq : ℕ → ℤ),
      StrictMono κ₀ ∧
      Tendsto (fun n : ℕ ↦ (i₀Seq n : ℝ)) atTop atTop ∧
      ∀ n : ℕ, ((i₀ + (m : ℤ) * i₀Seq n : ℤ) : ℝ) * L + u ∈
        Set.Icc (H * (rectX c D q q₂ L t₀ (κ₀ n) - ε) / q)
          (H * rectX c D q q₂ L t₀ (κ₀ n) / q) := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hmQ : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hY : 0 < rectY c D L t₀ := rectY_pos hc hD hL ht₀
  let θ : ℝ := H ^ 2 * q * rectY c D L t₀ / ((m : ℝ) * L)
  have hθ_pos : 0 < θ := by positivity
  have hθ_eq : θ = ((1 / (m : ℚ) : ℚ) : ℝ) * (H ^ 2 * q * rectY c D L t₀ / L) := by
    push_cast; dsimp [θ]; ring
  have hθ_irr : Irrational θ := by
    rw [hθ_eq]
    exact hirr.ratCast_mul (div_ne_zero one_ne_zero hmQ)
  let α₀ : ℝ := (H * (rectX c D q q₂ L t₀ 0 - ε) / q - u - (i₀ : ℝ) * L) / ((m : ℝ) * L)
  let β₀ : ℝ := (H * rectX c D q q₂ L t₀ 0 / q - u - (i₀ : ℝ) * L) / ((m : ℝ) * L)
  have hwid : β₀ - α₀ = ε * H / (q * (m : ℝ) * L) := by
    dsimp [α₀, β₀]; field_simp [hq.ne', hmR.ne', hL.ne']; ring
  have hwid_pos : 0 < β₀ - α₀ := by rw [hwid]; positivity
  let mid : ℝ := (α₀ + β₀) / 2
  let rad : ℝ := (β₀ - α₀) / 3
  have hkron := TauCeti.kronecker_approximation_nat (α := fun _ : Fin 1 ↦ θ)
    (kronecker_linear_indep_singleton hθ_irr) (fun _ : Fin 1 ↦ -mid) (by positivity : 0 < rad)
  let S : Set ℕ := {k : ℕ | ∃ x : Fin 1 → ℤ, ∀ j : Fin 1, |θ * (k : ℝ) - x j - (-mid)| ≤ rad}
  have hS_inf : S.Infinite := hkron
  let κ₀ : ℕ → ℕ := Nat.nth (· ∈ S)
  have hκ₀_mono : StrictMono κ₀ := Nat.nth_strictMono hS_inf
  have hκ₀_mem : ∀ n : ℕ, κ₀ n ∈ S := Nat.nth_mem_of_infinite hS_inf
  choose xFun hxFun using fun n : ℕ ↦ hκ₀_mem n
  let i₀Seq : ℕ → ℤ := fun n ↦ xFun n 0
  have hi₀_Ioo (n : ℕ) :
      α₀ + (κ₀ n : ℝ) * θ < (i₀Seq n : ℝ) ∧ (i₀Seq n : ℝ) < β₀ + (κ₀ n : ℝ) * θ := by
    have hbd := abs_le.mp (hxFun n 0)
    have hrad_lt : rad < (β₀ - α₀) / 2 := by dsimp [rad]; linarith
    dsimp [i₀Seq, mid] at hbd ⊢
    constructor <;> linarith
  have hi₀_tend : Tendsto (fun n : ℕ ↦ (i₀Seq n : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun n ↦ (hi₀_Ioo n).1.le) ?_
    exact tendsto_const_nhds.add_atTop
      ((tendsto_natCast_atTop_atTop.comp hκ₀_mono.tendsto_atTop).atTop_mul_const hθ_pos)
  refine ⟨κ₀, i₀Seq, hκ₀_mono, hi₀_tend, fun n ↦ ?_⟩
  have hlo := (hi₀_Ioo n).1
  have hhi := (hi₀_Ioo n).2
  have hmL : 0 < (m : ℝ) * L := mul_pos hmR hL
  have hmL_lo := mul_lt_mul_of_pos_right hlo hmL
  have hmL_hi := mul_lt_mul_of_pos_right hhi hmL
  have hα_mul : α₀ * ((m : ℝ) * L) = H * (rectX c D q q₂ L t₀ 0 - ε) / q - u - (i₀ : ℝ) * L :=
    div_mul_cancel₀ _ hmL.ne'
  have hβ_mul : β₀ * ((m : ℝ) * L) = H * rectX c D q q₂ L t₀ 0 / q - u - (i₀ : ℝ) * L :=
    div_mul_cancel₀ _ hmL.ne'
  have hθ_mul : θ * ((m : ℝ) * L) = H * rectY c D L t₀ / L := by
    calc θ * ((m : ℝ) * L) = H ^ 2 * q * rectY c D L t₀ := by
          dsimp [θ]; field_simp [hmR.ne', hL.ne']
      _ = (H * rectY c D L t₀ / L) * (q * L * H) := by field_simp [hL.ne']
      _ = H * rectY c D L t₀ / L := by rw [hLH, mul_one]
  have hX_shift :
      H * rectX c D q q₂ L t₀ (κ₀ n) / q =
        H * rectX c D q q₂ L t₀ 0 / q + (κ₀ n : ℝ) * (θ * ((m : ℝ) * L)) := by
    rw [rectX_eq_shear, hθ_mul]; field_simp [hq.ne', hL.ne']
  have hX_shift_lo :
      H * (rectX c D q q₂ L t₀ (κ₀ n) - ε) / q =
        H * (rectX c D q q₂ L t₀ 0 - ε) / q + (κ₀ n : ℝ) * (θ * ((m : ℝ) * L)) := by
    rw [rectX_eq_shear, hθ_mul]; field_simp [hq.ne', hL.ne']; ring
  rw [add_mul, mul_assoc] at hmL_lo hmL_hi
  rw [hα_mul] at hmL_lo; rw [hβ_mul] at hmL_hi
  push_cast
  exact ⟨by rw [hX_shift_lo]; linarith, by rw [hX_shift]; linarith⟩

private lemma tendsto_kronecker_sSeq {c D q q₂ L t₀ ε H : ℝ} (hc : 0 < c) (hD : 1 ≤ D)
    (hq : 0 < q) (hq₂ : 0 ≤ q₂) (hL : 0 < L) (ht₀ : 0 < t₀) (hH : 0 < H)
    (hεX : ε < rectX c D q q₂ L t₀ 0) {κ : ℕ → ℕ} (hκ_tend : Tendsto κ atTop atTop)
    {m : ℕ} (i₀ : ℤ) (u : ℝ) (q₃ σ : ℤ) (iSeq : ℕ → ℤ)
    (hy'_mem : ∀ n : ℕ, ((i₀ + (m : ℤ) * iSeq n : ℤ) : ℝ) * L + u ∈
      Set.Icc (H * (rectX c D q q₂ L t₀ (κ n) - ε) / q) (H * rectX c D q q₂ L t₀ (κ n) / q)) :
    let xCoord : ℕ → ℝ := fun n ↦ q * (((i₀ + (m : ℤ) * iSeq n : ℤ) : ℝ) * L + u) / H
    let A : ℕ → ℝ := fun n ↦ H * (xCoord n ^ 2 + c * q ^ 2) / (q * rectY c D L t₀)
    let xBase : ℕ → ℝ := fun n ↦ ((i₀ + (m : ℤ) * iSeq n : ℤ) : ℝ) * q₂ + ((σ * q₃ : ℤ) : ℝ)
    let sSeq : ℕ → ℤ := fun n ↦ ⌈(A n - xBase n) / q⌉
    Tendsto (fun n : ℕ ↦ (sSeq n : ℝ)) atTop atTop ∧
      Tendsto (fun n : ℕ ↦
        ((sSeq n : ℝ) * q + ((i₀ + (m : ℤ) * iSeq n : ℤ) : ℝ) * q₂ + ((σ * q₃ : ℤ) : ℝ)))
        atTop atTop := by
  intro xCoord A xBase sSeq
  have hY : 0 < rectY c D L t₀ := rectY_pos hc hD hL ht₀
  have hxCoord_mem (n : ℕ) :
      rectX c D q q₂ L t₀ (κ n) - ε ≤ xCoord n ∧ xCoord n ≤ rectX c D q q₂ L t₀ (κ n) := by
    have hym := hy'_mem n
    have h1 : rectX c D q q₂ L t₀ (κ n) - ε =
        q * (H * (rectX c D q q₂ L t₀ (κ n) - ε) / q) / H := by field_simp [hq.ne', hH.ne']
    have h2 : rectX c D q q₂ L t₀ (κ n) =
        q * (H * rectX c D q q₂ L t₀ (κ n) / q) / H := by field_simp [hq.ne', hH.ne']
    exact ⟨by rw [h1]; dsimp [xCoord]; gcongr; exact hym.1,
      by rw [h2]; dsimp [xCoord]; gcongr; exact hym.2⟩
  have hA_tend : Tendsto A atTop atTop := by
    have hX_tend : Tendsto (fun n : ℕ ↦ rectX c D q q₂ L t₀ (κ n) - ε) atTop atTop :=
      ((tendsto_rectX_atTop hc hD hq hL ht₀).comp hκ_tend).atTop_add tendsto_const_nhds
    have hsq_tend : Tendsto (fun n : ℕ ↦
        H * ((rectX c D q q₂ L t₀ (κ n) - ε) ^ 2 + c * q ^ 2) / (q * rectY c D L t₀))
        atTop atTop := by
      have hp : Tendsto (fun n : ℕ ↦ (rectX c D q q₂ L t₀ (κ n) - ε) ^ 2) atTop atTop :=
        (tendsto_pow_atTop two_ne_zero).comp hX_tend
      exact ((hp.atTop_add tendsto_const_nhds).const_mul_atTop hH).atTop_div_const (mul_pos hq hY)
    refine tendsto_atTop_mono (fun n ↦ ?_) hsq_tend
    have hxLo_nn : 0 ≤ rectX c D q q₂ L t₀ (κ n) - ε := by
      linarith [rectX_mono (q₂ := q₂) hc hD hq hL ht₀ (Nat.zero_le (κ n))]
    dsimp [A]; gcongr; exact (hxCoord_mem n).1
  have hs_tend : Tendsto (fun n : ℕ ↦ (sSeq n : ℝ)) atTop atTop := by
    let C₁ : ℝ := H / (q * rectY c D L t₀)
    let C₂ : ℝ := q₂ / L
    let C₃ : ℝ := (|u| * q₂ / L + |(σ * q₃ : ℤ)|)
    have hC₁ : 0 < C₁ := div_pos hH (mul_pos hq hY)
    have hquad : Tendsto (fun n : ℕ ↦
        (C₁ * (rectX c D q q₂ L t₀ (κ n) - ε) ^ 2 -
          C₂ * (H / q * rectX c D q q₂ L t₀ (κ n)) - C₃) / q) atTop atTop := by
      let f : ℝ → ℝ := fun z ↦ C₁ * (z - ε) ^ 2 - C₂ * (H / q * z) - C₃
      have hfx : f = fun z ↦ z * (C₁ * z - (2 * C₁ * ε + C₂ * H / q)) + (C₁ * ε ^ 2 - C₃) := by
        ext z; dsimp [f]; ring
      have hf : Tendsto f atTop atTop := by
        rw [hfx]
        exact (tendsto_id.atTop_mul_atTop₀
          ((tendsto_id.const_mul_atTop hC₁).atTop_add tendsto_const_nhds)).atTop_add
          tendsto_const_nhds
      exact (hf.comp ((tendsto_rectX_atTop hc hD hq hL ht₀).comp hκ_tend)).atTop_div_const hq
    refine tendsto_atTop_mono (fun n ↦ Int.le_ceil _) (tendsto_atTop_mono (fun n ↦ ?_) hquad)
    have hxLo_nn : 0 ≤ rectX c D q q₂ L t₀ (κ n) - ε := by
      linarith [rectX_mono (q₂ := q₂) hc hD hq hL ht₀ (Nat.zero_le (κ n))]
    have hA_lo : C₁ * (rectX c D q q₂ L t₀ (κ n) - ε) ^ 2 ≤ A n := by
      have hsq : (rectX c D q q₂ L t₀ (κ n) - ε) ^ 2 ≤ xCoord n ^ 2 :=
        pow_le_pow_left₀ hxLo_nn (hxCoord_mem n).1 2
      calc C₁ * (rectX c D q q₂ L t₀ (κ n) - ε) ^ 2
          = H * (rectX c D q q₂ L t₀ (κ n) - ε) ^ 2 / (q * rectY c D L t₀) := by
            dsimp [C₁]; ring
        _ ≤ H * (xCoord n ^ 2 + c * q ^ 2) / (q * rectY c D L t₀) := by
            have hc_nn : 0 ≤ c * q ^ 2 := by positivity
            gcongr; linarith
        _ = A n := rfl
    have hxBase_hi : xBase n ≤ C₂ * (H / q * rectX c D q q₂ L t₀ (κ n)) + C₃ := by
      have hy_hi : ((i₀ + (m : ℤ) * iSeq n : ℤ) : ℝ) * L + u ≤
          H * rectX c D q q₂ L t₀ (κ n) / q := (hy'_mem n).2
      have hIL_le : ((i₀ + (m : ℤ) * iSeq n : ℤ) : ℝ) * L ≤
          H / q * rectX c D q q₂ L t₀ (κ n) + |u| := by
        linarith [neg_le_abs u, le_abs_self u,
          show H * rectX c D q q₂ L t₀ (κ n) / q = H / q * rectX c D q q₂ L t₀ (κ n) by ring]
      have hI_le : ((i₀ + (m : ℤ) * iSeq n : ℤ) : ℝ) ≤
          (H / q * rectX c D q q₂ L t₀ (κ n) + |u|) / L := (le_div_iff₀ hL).mpr hIL_le
      have hq3_le : ((σ * q₃ : ℤ) : ℝ) ≤ ((|σ * q₃| : ℤ) : ℝ) := by
        exact_mod_cast le_abs_self (σ * q₃)
      calc xBase n = ((i₀ + (m : ℤ) * iSeq n : ℤ) : ℝ) * q₂ + ((σ * q₃ : ℤ) : ℝ) := rfl
        _ ≤ (H / q * rectX c D q q₂ L t₀ (κ n) + |u|) / L * q₂ + ((|σ * q₃| : ℤ) : ℝ) :=
            add_le_add (mul_le_mul_of_nonneg_right hI_le hq₂) hq3_le
        _ = C₂ * (H / q * rectX c D q q₂ L t₀ (κ n)) + C₃ := by dsimp [C₂, C₃]; ring
    exact div_le_div_of_nonneg_right (by linarith) hq.le
  have hqn_tend : Tendsto (fun n : ℕ ↦ (sSeq n : ℝ) * q + xBase n) atTop atTop := by
    refine tendsto_atTop_mono (fun n ↦ ?_) hA_tend
    have hceil := (div_le_iff₀ hq).mp (Int.le_ceil ((A n - xBase n) / q))
    linarith
  exact ⟨hs_tend, by simpa [xBase, add_assoc] using hqn_tend⟩

/-- Simultaneous Kronecker selection of `m` consecutive residue lattice points inside
`f2Map '' rectK`: assuming `Irrational (H ^ 2 * q * rectY / L)`, there exists a strictly
increasing index sequence `κ : ℕ → ℕ` and integer multiplier sequences `sSeq, iSeq : ℕ → ℤ`
diverging to `+∞` such that for all `n : ℕ` and `r < m`, the `m` shifted points
`((sSeq n + r) * q + (i₀ + m * iSeq n) * q₂ + σ * q₃, ![(i₀ + m * iSeq n) * L + u, H])`
belong to `f2Map c q H hc.le '' rectK c D q q₂ L t₀ ε (κ n)`. -/
theorem exists_kronecker_rectK_points {c D q q₂ L t₀ ε H : ℝ} (hc : 0 < c) (hD : 1 ≤ D)
    (hq : 0 < q) (hq₂ : 0 ≤ q₂) (hL : 0 < L) (ht₀ : 0 < t₀) (hH : 0 < H)
    (hLH : q * L * H = 1) (hε : 0 < ε) (hεX : ε < rectX c D q q₂ L t₀ 0)
    (hirr : Irrational (H ^ 2 * q * rectY c D L t₀ / L))
    {m : ℕ} (hm : 0 < m) (i₀ : ℤ) (u : ℝ) (q₃ σ : ℤ) :
    ∃ (κ : ℕ → ℕ) (sSeq iSeq : ℕ → ℤ),
      StrictMono κ ∧
      Tendsto (fun n : ℕ ↦ (sSeq n : ℝ)) atTop atTop ∧
      Tendsto (fun n : ℕ ↦ (iSeq n : ℝ)) atTop atTop ∧
      Tendsto (fun n : ℕ ↦
        ((sSeq n : ℝ) * q + ((i₀ + (m : ℤ) * iSeq n : ℤ) : ℝ) * q₂ + ((σ * q₃ : ℤ) : ℝ)))
        atTop atTop ∧
      ∀ n : ℕ, ∀ r : ℕ, r < m →
        ((((sSeq n + (r : ℤ) : ℤ) : ℝ) * q + ((i₀ + (m : ℤ) * iSeq n : ℤ) : ℝ) * q₂ +
            ((σ * q₃ : ℤ) : ℝ)),
          ![((i₀ + (m : ℤ) * iSeq n : ℤ) : ℝ) * L + u, H]) ∈
          f2Map c q H hc.le '' rectK c D q q₂ L t₀ ε (κ n) := by
  obtain ⟨κ₀, i₀Seq, hκ₀_mono, hi₀_tend, hy'_mem₀⟩ :=
    exists_kronecker_height_index_seq hc hD hq hL ht₀ hH hLH hε hirr hm i₀ u
  have hκ₀_tend : Tendsto κ₀ atTop atTop := hκ₀_mono.tendsto_atTop
  have hgap_tend : Tendsto (fun n : ℕ ↦
      H * ((rectX c D q q₂ L t₀ (κ₀ n) - ε) ^ 2 + c * q ^ 2) /
          (q * (rectY c D L t₀ - rectDelta c D q q₂ L t₀ ε (κ₀ n))) -
        H * ((rectX c D q q₂ L t₀ (κ₀ n) - ε) ^ 2 + c * q ^ 2) / (q * rectY c D L t₀))
      atTop atTop :=
    (tendsto_f2_branch_diff_atTop hc hD hq hq₂ hL ht₀ hH hε ε).comp hκ₀_tend
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hgap_tend.eventually (eventually_ge_atTop ((m : ℝ) * q)))
  let κ : ℕ → ℕ := fun n ↦ κ₀ (n + N₀)
  let iSeq : ℕ → ℤ := fun n ↦ i₀Seq (n + N₀)
  let xCoord : ℕ → ℝ := fun n ↦ q * (((i₀ + (m : ℤ) * iSeq n : ℤ) : ℝ) * L + u) / H
  let A : ℕ → ℝ := fun n ↦ H * (xCoord n ^ 2 + c * q ^ 2) / (q * rectY c D L t₀)
  let xBase : ℕ → ℝ := fun n ↦ ((i₀ + (m : ℤ) * iSeq n : ℤ) : ℝ) * q₂ + ((σ * q₃ : ℤ) : ℝ)
  let sSeq : ℕ → ℤ := fun n ↦ ⌈(A n - xBase n) / q⌉
  have hκ_mono : StrictMono κ := hκ₀_mono.comp (strictMono_id.add_const N₀)
  have hy'_mem (n : ℕ) := hy'_mem₀ (n + N₀)
  have hxCoord_mem (n : ℕ) :
      rectX c D q q₂ L t₀ (κ n) - ε ≤ xCoord n ∧ xCoord n ≤ rectX c D q q₂ L t₀ (κ n) := by
    have h1 : rectX c D q q₂ L t₀ (κ n) - ε =
        q * (H * (rectX c D q q₂ L t₀ (κ n) - ε) / q) / H := by field_simp [hq.ne', hH.ne']
    have h2 : rectX c D q q₂ L t₀ (κ n) =
        q * (H * rectX c D q q₂ L t₀ (κ n) / q) / H := by field_simp [hq.ne', hH.ne']
    exact ⟨by rw [h1]; dsimp [xCoord]; gcongr; exact (hy'_mem n).1,
      by rw [h2]; dsimp [xCoord]; gcongr; exact (hy'_mem n).2⟩
  obtain ⟨hs_tend, hqn_tend'⟩ := tendsto_kronecker_sSeq hc hD hq hq₂ hL ht₀ hH hεX
    hκ_mono.tendsto_atTop i₀ u q₃ σ iSeq hy'_mem
  refine ⟨κ, sSeq, iSeq, hκ_mono, hs_tend, hi₀_tend.comp (tendsto_add_atTop_nat N₀), hqn_tend',
    fun n r hr ↦ ?_⟩
  rw [mem_f2Map_image_rectK_iff hc hD hq hq₂ hL ht₀ hH hε (κ n)]
  refine ⟨rfl, (hy'_mem n).1, (hy'_mem n).2, ?_, ?_⟩
  · have hceil := (div_le_iff₀ hq).mp (Int.le_ceil ((A n - xBase n) / q))
    have hr_nn : (0 : ℝ) ≤ (r : ℝ) * q := mul_nonneg (Nat.cast_nonneg r) hq.le
    have hgoal : A n ≤ ((sSeq n : ℝ) + (r : ℝ)) * q + xBase n := by nlinarith
    simpa [A, xCoord, xBase, add_assoc] using hgoal
  · have hmul_lt : (sSeq n : ℝ) * q < A n - xBase n + q := by
      have h1 := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one ((A n - xBase n) / q)) hq
      rwa [add_mul, div_mul_cancel₀ _ hq.ne', one_mul] at h1
    have hr1 : ((r : ℝ) + 1) * q ≤ (m : ℝ) * q :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : r + 1 ≤ m)) hq.le
    have hgap := (f2Rect_slice_width_ge hc hD hq hq₂ hL ht₀ hH hε hεX (κ n)
      (hxCoord_mem n).1).trans' (hN₀ (n + N₀) (Nat.le_add_left N₀ n))
    have hgoal : ((sSeq n : ℝ) + (r : ℝ)) * q + xBase n ≤
        H * (xCoord n ^ 2 + c * q ^ 2) /
          (q * (rectY c D L t₀ - rectDelta c D q q₂ L t₀ ε (κ n))) := by
      dsimp [A] at hmul_lt hgap; linarith
    simpa [xCoord, xBase, add_assoc] using hgoal

end KroneckerSelection

/-! ### Section 5: Choosing $t_0 \in (0, 1)$ (`\label{Lemma10}`) and Concrete Witness -/

section ParameterSelection

/-- Parameter selection for shrinking rectangles: given `1 ≤ Dtilde` and a nonempty open interval
`(a, b)` inside `[0, ellipsoidBoundConstant 1 c D]`, there exist `t₀ ∈ (0, 1)` and `ε > 0`
(`ε < rectX ... 0`) such that `rectK ... k ⊆ b2Set` for all `k`,
`Irrational (H ^ 2 * q * rectY / L)`, and `Dtilde ^ 2 * (rectY / L) ∈ Set.Ioo (a ^ 2) (b ^ 2)`. -/
theorem exists_t0_irrational_rectK {c D q q₂ L H Dtilde a b : ℝ} (hc : 0 < c) (hD : 1 ≤ D)
    (hq : 0 < q) (hq₂ : 0 ≤ q₂) (hL : 0 < L) (hH : 0 < H) (hDtilde : 1 ≤ Dtilde)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ ellipsoidBoundConstant 1 c D) :
    ∃ t₀ ε : ℝ,
      t₀ ∈ Set.Ioo 0 1 ∧ 0 < ε ∧ ε < rectX c D q q₂ L t₀ 0 ∧
        (∀ k : ℕ, rectK c D q q₂ L t₀ ε k ⊆ b2Set c D q q₂ L hc.le) ∧
        Irrational (H ^ 2 * q * rectY c D L t₀ / L) ∧
        Dtilde ^ 2 * (rectY c D L t₀ / L) ∈ Set.Ioo (a ^ 2) (b ^ 2) := by
  have hden : 0 < 4 * D ^ 2 - 1 := by nlinarith
  let M : ℝ := ellipsoidBoundConstant 1 c D
  have hM_pos : 0 < M := ellipsoidBoundConstant_pos one_pos hc hD
  have hM_sq : M ^ 2 = Real.sqrt (4 * c / (4 * D ^ 2 - 1)) := by
    dsimp [M]; rw [ellipsoidBoundConstant_def, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast (_ ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul (by positivity)]
    norm_num
  have hDtilde_pos : 0 < Dtilde := zero_lt_one.trans_le hDtilde
  have hDtilde_sq : 1 ≤ Dtilde ^ 2 := by nlinarith
  have ha_sq_lt : a ^ 2 < b ^ 2 := pow_lt_pow_left₀ hab ha (by norm_num : 2 ≠ 0)
  have hb_sq_le : b ^ 2 ≤ Dtilde ^ 2 * M ^ 2 := by
    have hb2 : b ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (ha.trans hab.le) hb 2
    nlinarith [sq_nonneg M]
  let u : ℝ := a ^ 2 / (Dtilde ^ 2 * M ^ 2)
  let w : ℝ := b ^ 2 / (Dtilde ^ 2 * M ^ 2)
  have hu_nn : 0 ≤ u := by positivity
  have hw_le : w ≤ 1 := (div_le_one (by positivity)).mpr hb_sq_le
  have huw_lt : u < w := div_lt_div_of_pos_right ha_sq_lt (by positivity)
  let α : ℝ := H ^ 2 * q * Real.sqrt (4 * c / (4 * D ^ 2 - 1))
  have hα_pos : 0 < α := mul_pos (mul_pos (sq_pos_of_pos hH) hq) (Real.sqrt_pos.mpr (by positivity))
  obtain ⟨y, hy_irr, hy_lo, hy_hi⟩ := exists_irrational_btwn (mul_lt_mul_of_pos_left huw_lt hα_pos)
  let t₀ : ℝ := y / α
  have ht₀_u : u < t₀ := (lt_div_iff₀ hα_pos).mpr (by linarith)
  have ht₀_w : t₀ < w := (div_lt_iff₀ hα_pos).mpr (by linarith)
  have ht₀_Ioo : t₀ ∈ Set.Ioo 0 1 := ⟨hu_nn.trans_lt ht₀_u, ht₀_w.trans_le hw_le⟩
  obtain ⟨ε, hε_pos, hεX, hrect⟩ := exists_pos_rectK_subset_b2Set hc hD hq hq₂ hL ht₀_Ioo
  refine ⟨t₀, ε, ht₀_Ioo, hε_pos, hεX, hrect, ?_, ?_⟩
  · have hy_eq : H ^ 2 * q * rectY c D L t₀ / L = y := by
      rw [rectY_def]
      calc H ^ 2 * q * (t₀ * (Real.sqrt (4 * c / (4 * D ^ 2 - 1)) * L)) / L
          = α * (y / α) := by dsimp [α, t₀]; field_simp [hL.ne']
        _ = y := mul_div_cancel₀ y hα_pos.ne'
    rwa [hy_eq]
  · have hYL : Dtilde ^ 2 * (rectY c D L t₀ / L) = Dtilde ^ 2 * M ^ 2 * t₀ := by
      rw [rectY_def, hM_sq]; field_simp [hL.ne']
    rw [hYL]
    exact ⟨by calc a ^ 2 = (Dtilde ^ 2 * M ^ 2) * u := by dsimp [u]; field_simp
        _ < Dtilde ^ 2 * M ^ 2 * t₀ := mul_lt_mul_of_pos_left ht₀_u (by positivity),
      by calc Dtilde ^ 2 * M ^ 2 * t₀ < (Dtilde ^ 2 * M ^ 2) * w :=
            mul_lt_mul_of_pos_left ht₀_w (by positivity)
        _ = b ^ 2 := by dsimp [w]; field_simp⟩

/-- Concrete `[Nontrivial]` domain witness: at `(c, D, q, q₂, L, H) = (1, √2, 1, 0, 1, 1)` and
target interval `(0, 7^(-1/4))`, `exists_t0_irrational_rectK` and `exists_kronecker_rectK_points`
produce an infinite family of shrinking rectangles in `b2Set` whose $f_2$-images contain `m = 3`
consecutive congruence points. -/
theorem rectK_concrete_witness :
    let D := Real.sqrt 2
    ∃ t₀ ε : ℝ, t₀ ∈ Set.Ioo 0 1 ∧ 0 < ε ∧
      (∀ k : ℕ, rectK 1 D 1 0 1 t₀ ε k ⊆ b2Set 1 D 1 0 1 zero_le_one) ∧
      ∃ (κ : ℕ → ℕ) (sSeq iSeq : ℕ → ℤ),
        StrictMono κ ∧
        ∀ n : ℕ, ∀ r : ℕ, r < 3 →
          ((((sSeq n + (r : ℤ) : ℤ) : ℝ), ![((1 + (3 : ℤ) * iSeq n : ℤ) : ℝ), 1])) ∈
            f2Map 1 1 1 zero_le_one '' rectK 1 D 1 0 1 t₀ ε (κ n) := by
  intro D
  let b := ellipsoidBoundConstant 1 1 D
  have hD : 1 ≤ D := Real.one_le_sqrt.mpr (by norm_num)
  have hb_pos : 0 < b := ellipsoidBoundConstant_pos one_pos one_pos hD
  obtain ⟨t₀, ε, ht₀, hε, hεX, hsub, hirr, _⟩ :=
    exists_t0_irrational_rectK (c := 1) (D := D) (q := 1) (q₂ := 0) (L := 1) (H := 1) (Dtilde := 1)
      (a := 0) (b := b) one_pos hD one_pos le_rfl one_pos one_pos le_rfl le_rfl hb_pos le_rfl
  obtain ⟨κ, sSeq, iSeq, hκ_mono, _, _, _, hmem⟩ :=
    exists_kronecker_rectK_points one_pos hD one_pos le_rfl one_pos ht₀.1 one_pos (by norm_num) hε
      hεX hirr (m := 3) (by norm_num) 1 0 0 1
  refine ⟨t₀, ε, ht₀, hε, hsub, κ, sSeq, iSeq, hκ_mono, fun n r hr ↦ ?_⟩
  simpa using hmem n r hr

end ParameterSelection

end Papers.arxiv_2308_03049
