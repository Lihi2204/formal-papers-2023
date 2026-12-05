module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudharshan K, Shantanu Nene, "Concyclic
   Centroids and the Anti-Fuhrmann Triangle", arXiv:2312.02024 (v1),
   https://arxiv.org/abs/2312.02024v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02024.OrthologicCharts

/-!
# Isogonal Midpoint Characterization of Concurrent Orthocenter Circumspheres

Formalization of `Proposition 2.2` of `arXiv:2312.02024v1` (*Concyclic Centroids and the
Anti-Fuhrmann Triangle* by Sudharshan K and Shantanu Nene):

* Navneel Singhal's midpoint characterization (with erratum repair): the concurrent point $X'$
  of the circumcircles of $\triangle_A, \triangle_B, \triangle_C$ coincides with the **isogonal
  conjugate of** the midpoint of $Q Q^*$, where $Q$ is the isogonal conjugate of $P_0$ and $Q^*$
  is the inverse of $Q$ in the circumcircle of $ABC$ (`Proposition 2.2`:
  `orthocenterTriangles_circumspheres_mem_midpoint_isogonal_inversion`).
* Counterexample to the literal statement without the isogonal conjugation step:
  `midpoint_isogonal_inversion_notMem_subCircumsphere`.

## Main declarations
* `Papers.arxiv_2312_02024.orthocenterTriangles_circumspheres_mem_midpoint_isogonal_inversion`
* `Papers.arxiv_2312_02024.midpoint_isogonal_inversion_notMem_subCircumsphere`

## Source correspondence
* `main.tex` (`arXiv:2312.02024v1`):
  - Section 2 (`\label{prop:navneel}`, lines 156–159 & proof lines 170–179):
    `orthocenterTriangles_circumspheres_mem_midpoint_isogonal_inversion`,
    `midpoint_isogonal_inversion_notMem_subCircumsphere`.

## Formalization Notes
* `Proposition 2.2` (`\label{prop:navneel}`, `arXiv:2312.02024v1`, lines 156–159 vs proof lines
  176–179): The statement asserts that the circumcircles of $\triangle_A, \triangle_B,
  \triangle_C$ pass through the midpoint $M$ of $Q Q^*$, whereas the paper's proof (line 178)
  shows that $X'$ is the **isogonal conjugate of** $M$ (`isogonalConjugate hABC M = X'`). We
  formalize the repaired theorem (`isogonalConjugate ... (midpoint ℝ Q Q') = X'` and membership
  in the three circumcircles) and exhibit an explicit nondegenerate counterexample in
  `midpoint_isogonal_inversion_notMem_subCircumsphere`.
-/

public section

open Affine EuclideanGeometry Matrix
open scoped RealInnerProductSpace Matrix

namespace Papers.arxiv_2312_02024

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

section SectionTwoCircumspheres

private lemma center_unitBase_of_point_rel {M' : Matrix (Fin 3) (Fin 3) ℝ}
    (hD : M' 0 0 ^ 2 + M' 0 1 ^ 2 ≠ 0) (h11 : M' 1 1 = -M' 0 0)
    {c x₃ y₃ px py : ℝ} (hy₃ : y₃ ≠ 0) (hm02 : M' 0 2 = -(M' 0 0 * c) / 2)
    (hm12 : M' 1 2 = -(M' 0 0 * x₃ ^ 2 + 2 * M' 0 1 * x₃ * y₃ + M' 1 1 * y₃ ^ 2 -
      M' 0 0 * c * x₃) / (2 * y₃))
    (hP_rel : M' 0 0 * (px ^ 2 * y₃ - py ^ 2 * y₃ - c * px * y₃ -
      (x₃ ^ 2 - y₃ ^ 2 - c * x₃) * py) + 2 * M' 0 1 * (px - x₃) * py * y₃ = 0) :
    let aRel := px ^ 2 * y₃ - py ^ 2 * y₃ - c * px * y₃ - (x₃ ^ 2 - y₃ ^ 2 - c * x₃) * py
    let bRel := 2 * (px - x₃) * py * y₃
    aRel ^ 2 + bRel ^ 2 ≠ 0 → 2 * rectHyperbolaCenter M' 0 =
        (bRel ^ 2 * c * y₃ - aRel * bRel * (x₃ ^ 2 - y₃ ^ 2 - c * x₃) + 2 * aRel ^ 2 * x₃ * y₃) /
          (y₃ * (aRel ^ 2 + bRel ^ 2)) ∧
      2 * rectHyperbolaCenter M' 1 =
        (-aRel * bRel * c * y₃ - bRel ^ 2 * (x₃ ^ 2 - y₃ ^ 2 - c * x₃) +
          2 * aRel * bRel * x₃ * y₃) / (y₃ * (aRel ^ 2 + bRel ^ 2)) := by
  intro aRel bRel habRel
  have hP_ab : M' 0 0 * aRel + bRel * M' 0 1 = 0 := by
    have hdiff : M' 0 0 * aRel + bRel * M' 0 1 -
        (M' 0 0 * (px ^ 2 * y₃ - py ^ 2 * y₃ - c * px * y₃ -
          (x₃ ^ 2 - y₃ ^ 2 - c * x₃) * py) + 2 * M' 0 1 * (px - x₃) * py * y₃) = 0 := by
      dsimp only [aRel, bRel]; ring
    linear_combination hdiff + hP_rel
  have hL0 : 2 * rectHyperbolaCenter M' 0 =
      (M' 0 0 ^ 2 * c * y₃ + M' 0 1 * (M' 0 0 * x₃ ^ 2 + 2 * M' 0 1 * x₃ * y₃ -
        M' 0 0 * y₃ ^ 2 - M' 0 0 * c * x₃)) / (y₃ * (M' 0 0 ^ 2 + M' 0 1 ^ 2)) := by
    rw [rectHyperbolaCenter_zero, hm02, hm12, h11]; field_simp [hD, hy₃]; ring
  have hL1 : 2 * rectHyperbolaCenter M' 1 =
      (M' 0 0 * M' 0 1 * c * y₃ - M' 0 0 * (M' 0 0 * x₃ ^ 2 + 2 * M' 0 1 * x₃ * y₃ -
        M' 0 0 * y₃ ^ 2 - M' 0 0 * c * x₃)) / (y₃ * (M' 0 0 ^ 2 + M' 0 1 ^ 2)) := by
    rw [rectHyperbolaCenter_one, hm02, hm12, h11]; field_simp [hD, hy₃]; ring
  clear_value aRel bRel
  refine ⟨?_, ?_⟩
  · rw [hL0, div_eq_div_iff (mul_ne_zero hy₃ hD) (mul_ne_zero hy₃ habRel)]
    linear_combination (y₃ * (c * y₃ * (M' 0 0 * aRel - bRel * M' 0 1) +
      (x₃ ^ 2 - y₃ ^ 2 - c * x₃) * (M' 0 1 * aRel + M' 0 0 * bRel) +
      2 * x₃ * y₃ * (bRel * M' 0 1 - M' 0 0 * aRel))) * hP_ab
  · rw [hL1, div_eq_div_iff (mul_ne_zero hy₃ hD) (mul_ne_zero hy₃ habRel)]
    linear_combination (y₃ * (c * y₃ * (M' 0 1 * aRel + M' 0 0 * bRel) +
      (x₃ ^ 2 - y₃ ^ 2 - c * x₃) * (bRel * M' 0 1 - M' 0 0 * aRel) -
      2 * x₃ * y₃ * (M' 0 1 * aRel + M' 0 0 * bRel))) * hP_ab

private lemma prop22_algebra_identities (c x₃ y₃ px py : ℝ) :
    let U := c * y₃ - px * y₃ + py * x₃ - c * py
    let V := px * y₃ - py * x₃
    let W := c * py
    let a₂ := (x₃ - c) ^ 2 + y₃ ^ 2
    let b₂ := x₃ ^ 2 + y₃ ^ 2
    let d₀ := -y₃ * (px ^ 2 + py ^ 2) + b₂ * py + c * V
    let aRel := px ^ 2 * y₃ - py ^ 2 * y₃ - c * px * y₃ - (x₃ ^ 2 - y₃ ^ 2 - c * x₃) * py
    let bRel := 2 * (px - x₃) * py * y₃
    let hab := aRel ^ 2 + bRel ^ 2
    let k₁ := x₃ * (x₃ - c) - y₃ ^ 2
    let k₂ := y₃ * (2 * x₃ - c)
    let m₁' := k₁ * bRel - k₂ * aRel
    let m₂' := k₁ * aRel + k₂ * bRel
    let ka := d₀ ^ 2 - d₀ * U * x₃ - 2 * y₃ * U * V * py
    let kb := d₀ ^ 2 - d₀ * V * (c - x₃) - 2 * y₃ * U * V * py
    let kc := d₀ ^ 2 - d₀ * py * (b₂ - c * x₃) - 2 * y₃ * U * V * py
    let qX := px ^ 2 + py ^ 2 - c * px - x₃ * px - y₃ * py + c * x₃
    let DX_Xx := qX * (px * (c - px) * (-V) + (x₃ * px + y₃ * py) * (px - x₃) * py)
    let DX_Xy := qX * y₃ * (px ^ 2 + py ^ 2 - x₃ * px - y₃ * py) * py
    let DZ_Z0_2 := bRel ^ 2 * c * y₃ - aRel * bRel * (x₃ ^ 2 - y₃ ^ 2 - c * x₃) +
      2 * aRel ^ 2 * x₃ * y₃
    let DZ_Z1_2 := -aRel * bRel * c * y₃ - bRel ^ 2 * (x₃ ^ 2 - y₃ ^ 2 - c * x₃) +
      2 * aRel * bRel * x₃ * y₃
    (U * kb * kc + V * ka * kc + W * ka * kb = -c * y₃ ^ 2 * hab * U * V * py) ∧
      (m₁' ^ 2 + m₂' ^ 2 = a₂ * b₂ * hab) ∧
      (4 * (b₂ * py * U * kb + U * V * x₃ * kc) =
        2 * c * y₃ * d₀ * hab + (d₀ ^ 2 + hab) * m₁') ∧
      (4 * y₃ * (U * V * kc) = 2 * (b₂ - c * x₃) * d₀ * hab + (d₀ ^ 2 + hab) * m₂') ∧
      ((DZ_Z0_2 * U * V * py - y₃ * hab * DX_Xx) * (-c * y₃) =
        V * ka * kc * c + W * ka * kb * x₃) ∧
      ((DZ_Z1_2 * U * V * py - y₃ * hab * DX_Xy) * (-c * y₃) = W * ka * kb * y₃) := by
  intro U V W a₂ b₂ d₀ aRel bRel hab k₁ k₂ m₁' m₂' ka kb kc qX DX_Xx DX_Xy DZ_Z0_2 DZ_Z1_2
  set Q0 := px ^ 2 + py ^ 2 - c * px
  set Q1 := px ^ 2 + py ^ 2 - x₃ * px - y₃ * py
  set t := 2 * U * V * py
  set ka' := d₀ * qX + t
  set kb' := d₀ * Q1 + t
  set kc' := d₀ * Q0 + t
  have hka : ka = -y₃ * ka' := by dsimp only [ka, ka', qX, t, d₀, U, V, b₂]; ring
  have hkb : kb = -y₃ * kb' := by dsimp only [kb, kb', Q1, t, d₀, U, V, b₂]; ring
  have hkc : kc = -y₃ * kc' := by dsimp only [kc, kc', Q0, t, d₀, U, V, b₂]; ring
  have hhab : hab = d₀ ^ 2 - 2 * y₃ * t := by dsimp only [hab, aRel, bRel, t, d₀, U, V, b₂]; ring
  have hVpx : V + py * x₃ = px * y₃ := by dsimp only [V]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hUVW : U + V + W = c * y₃ := by dsimp only [U, V, W]; ring
    have hAB : d₀ * (U * Q1 * Q0 + V * qX * Q0 + W * qX * Q1 + c * U * V * py) +
        t * (U * (Q1 + Q0) + V * (qX + Q0) + W * (qX + Q1)) = 0 := by
      dsimp only [Q0, Q1, qX, t, d₀, U, V, W, b₂]; ring
    rw [hka, hkb, hkc, hhab]
    have hid : U * (-y₃ * kb') * (-y₃ * kc') + V * (-y₃ * ka') * (-y₃ * kc') +
        W * (-y₃ * ka') * (-y₃ * kb') - -c * y₃ ^ 2 * (d₀ ^ 2 - 2 * y₃ * t) * U * V * py =
        y₃ ^ 2 * (d₀ * (U * Q1 * Q0 + V * qX * Q0 + W * qX * Q1 + c * U * V * py) +
          t * (U * (Q1 + Q0) + V * (qX + Q0) + W * (qX + Q1)) +
          t * (U * t + V * t + W * t - c * y₃ * t)) := by
      dsimp only [ka', kb', kc', t]; ring
    have ht_id : U * t + V * t + W * t - c * y₃ * t = 0 := by linear_combination t * hUVW
    rw [← sub_eq_zero, hid, hAB, ht_id, mul_zero, add_zero, mul_zero]
  · have hk : k₁ ^ 2 + k₂ ^ 2 = a₂ * b₂ := by dsimp only [k₁, k₂, a₂, b₂]; ring
    rw [← hk]; dsimp only [m₁', m₂', hab]; ring
  · have ha : aRel = 2 * y₃ * py * (y₃ - py) - d₀ := by dsimp only [aRel, d₀, V, b₂]; ring
    rw [hhab]
    have h1 : 4 * (b₂ * py * U * kb + U * V * x₃ * kc) -
        (2 * c * y₃ * d₀ * (d₀ ^ 2 - 2 * y₃ * t) + (2 * d₀ ^ 2 - 2 * y₃ * t) * m₁') = 0 := by
      dsimp only [kb, kc, m₁']; rw [ha]; dsimp only [k₁, k₂, bRel, t, d₀, U, V, b₂]; ring
    linear_combination h1
  · have ha : aRel = 2 * y₃ * py * (y₃ - py) - d₀ := by dsimp only [aRel, d₀, V, b₂]; ring
    rw [hhab]
    have h2 : 4 * y₃ * (U * V * kc) -
        (2 * (b₂ - c * x₃) * d₀ * (d₀ ^ 2 - 2 * y₃ * t) + (2 * d₀ ^ 2 - 2 * y₃ * t) * m₂') = 0 := by
      dsimp only [kc, m₂']; rw [ha]; dsimp only [k₁, k₂, bRel, t, d₀, U, V, b₂]; ring
    linear_combination h2
  · set N0 := V * Q0 + py * x₃ * Q1
    have hN0 : N0 = px * (c - px) * (-V) + (x₃ * px + y₃ * py) * (px - x₃) * py := by
      dsimp only [N0, Q0, Q1, V]; ring
    set Z0_fac := 4 * (px - x₃) ^ 2 * py ^ 2 * y₃ ^ 2 * c -
      2 * aRel * (px - x₃) * py * (x₃ ^ 2 - y₃ ^ 2 - c * x₃) + 2 * aRel ^ 2 * x₃
    have hZ0 : DZ_Z0_2 = y₃ * Z0_fac := by dsimp only [DZ_Z0_2, Z0_fac, bRel]; ring
    have hrem0 : 2 * d₀ * (N0 + px * y₃ * qX) + 4 * y₃ * qX * N0 +
        4 * U * V * py * px * y₃ + Z0_fac = 0 := by
      dsimp only [Z0_fac, N0, qX, d₀, aRel, U, V, b₂]; ring
    have hprod : y₃ * ka' * (V * kc' + py * x₃ * kb') - y₃ * hab * DX_Xx +
        DZ_Z0_2 * U * V * py = 0 := by
      have hVkc : V * kc' + py * x₃ * kb' = d₀ * N0 + t * (px * y₃) := by
        dsimp only [kc', kb', N0]; linear_combination t * hVpx
      rw [hVkc, hZ0, hhab]; dsimp only [DX_Xx]; rw [← hN0]
      have hfac : y₃ * (d₀ * qX + t) * (d₀ * N0 + t * (px * y₃)) -
          y₃ * (d₀ ^ 2 - 2 * y₃ * t) * (qX * N0) + y₃ * Z0_fac * U * V * py =
          y₃ * U * V * py * (2 * d₀ * (N0 + px * y₃ * qX) + 4 * y₃ * qX * N0 +
            4 * U * V * py * px * y₃ + Z0_fac) := by dsimp only [t]; ring
      dsimp only [ka']; rw [hfac, hrem0, mul_zero]
    rw [hka, hkb, hkc]
    linear_combination (c * y₃) * hprod
  · set Z1_fac :=
      (px - x₃) * (aRel * (2 * x₃ - c) - 2 * (px - x₃) * py * (x₃ ^ 2 - y₃ ^ 2 - c * x₃))
    have hZ1 : DZ_Z1_2 = 2 * py * y₃ ^ 2 * Z1_fac := by dsimp only [DZ_Z1_2, Z1_fac, bRel]; ring
    have hrem1 : d₀ * (qX + Q1) + 2 * y₃ * qX * Q1 + 2 * U * V * py + Z1_fac = 0 := by
      dsimp only [Z1_fac, qX, Q1, d₀, aRel, U, V, b₂]; ring
    have hprod : ka' * kb' - hab * qX * Q1 + 2 * U * V * py * Z1_fac =
        2 * U * V * py * (d₀ * (qX + Q1) + 2 * y₃ * qX * Q1 + 2 * U * V * py + Z1_fac) := by
      rw [hhab]; dsimp only [ka', kb', t]; ring
    rw [hrem1, mul_zero] at hprod
    rw [hka, hkb]
    have hcore : (DZ_Z1_2 * U * V * py - y₃ * hab * DX_Xy) * (-c * y₃) -
        W * (-y₃ * ka') * (-y₃ * kb') * y₃ =
        -(c * py * y₃ ^ 3) * (ka' * kb' - hab * qX * Q1 + 2 * U * V * py * Z1_fac) := by
      rw [hZ1]; dsimp only [DX_Xy, Q1, W]; ring
    rw [← sub_eq_zero, hcore, hprod, mul_zero]

private lemma baryPoint_eucl_coord (e' : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)) {A B C : P}
    {ax ay bx by_ cx cy u v w : ℝ} (h : u + v + w ≠ 0)
    (heA : e' A = !₂[ax, ay]) (heB : e' B = !₂[bx, by_]) (heC : e' C = !₂[cx, cy]) :
    e' (baryPoint A B C u v w) =
      !₂[(u * ax + v * bx + w * cx) / (u + v + w), (u * ay + v * by_ + w * cy) / (u + v + w)] := by
  rw [map_baryPoint_eucl e' A B C h, baryPoint_eq_linear_combination _ _ _ h, heA, heB, heC]
  refine fin2_ext_eq ?_ ?_
  · change (u + v + w)⁻¹ * u * ax + (u + v + w)⁻¹ * v * bx + (u + v + w)⁻¹ * w * cx =
      (u * ax + v * bx + w * cx) / (u + v + w)
    field_simp [h]
  · change (u + v + w)⁻¹ * u * ay + (u + v + w)⁻¹ * v * by_ + (u + v + w)⁻¹ * w * cy =
      (u * ay + v * by_ + w * cy) / (u + v + w)
    field_simp [h]

private lemma isogonal_midpoint_bary_unitBase
    (e' : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)) (T : Affine.Triangle ℝ P) {P₀ : P}
    {c x₃ y₃ px py : ℝ} (hc : c ≠ 0) (hy₃ : y₃ ≠ 0)
    (he0 : e' (T.points 0) = !₂[0, 0]) (he1 : e' (T.points 1) = !₂[c, 0])
    (he2 : e' (T.points 2) = !₂[x₃, y₃]) (heP : e' P₀ = !₂[px, py])
    (hP_circ : P₀ ∉ T.circumsphere) (hP_orth : P₀ ≠ T.orthocenter)
    (hHA : AffineIndependent ℝ ![T.points 1, P₀, T.points 2])
    (hHB : AffineIndependent ℝ ![T.points 2, P₀, T.points 0])
    (hHC : AffineIndependent ℝ ![P₀, T.points 0, T.points 1]) :
    let U := c * y₃ - px * y₃ + py * x₃ - c * py
    let V := px * y₃ - py * x₃
    let W := c * py
    let b₂ := x₃ ^ 2 + y₃ ^ 2
    let d₀ := -y₃ * (px ^ 2 + py ^ 2) + b₂ * py + c * V
    let aRel := px ^ 2 * y₃ - py ^ 2 * y₃ - c * px * y₃ - (x₃ ^ 2 - y₃ ^ 2 - c * x₃) * py
    let bRel := 2 * (px - x₃) * py * y₃
    let hab := aRel ^ 2 + bRel ^ 2
    let ka := d₀ ^ 2 - d₀ * U * x₃ - 2 * y₃ * U * V * py
    let kb := d₀ ^ 2 - d₀ * V * (c - x₃) - 2 * y₃ * U * V * py
    let kc := d₀ ^ 2 - d₀ * py * (b₂ - c * x₃) - 2 * y₃ * U * V * py
    let hABC := triangle_affineIndependent T
    let Q := isogonalConjugate hABC P₀
    let M₀ := midpoint ℝ Q (inversion T.circumcenter T.circumradius Q)
    U ≠ 0 ∧ V ≠ 0 ∧ py ≠ 0 ∧ d₀ ≠ 0 ∧ hab ≠ 0 ∧
      U * kb * kc + V * ka * kc + W * ka * kb = -c * y₃ ^ 2 * hab * U * V * py ∧
      e' (isogonalConjugate hABC M₀) =
        !₂[(V * ka * kc * c + W * ka * kb * x₃) / (-c * y₃ ^ 2 * hab * U * V * py),
          (W * ka * kb * y₃) / (-c * y₃ ^ 2 * hab * U * V * py)] := by
  intro U V W b₂ d₀ aRel bRel hab ka kb kc hABC Q M₀
  have hU : U ≠ 0 := fun h0 ↦
    chart_det_ne_zero e' hHA he1 heP he2 (by dsimp only [U] at h0; linarith)
  have hV : V ≠ 0 := fun h0 ↦
    chart_det_ne_zero e' hHB he2 heP he0 (by dsimp only [V] at h0; linarith)
  have hpy : py ≠ 0 := fun h0 ↦ chart_det_ne_zero e' hHC heP he0 he1 (by rw [h0]; ring)
  set w := py / y₃; set v := V / (c * y₃); set u := 1 - v - w
  have huvw : u + v + w = 1 := by ring
  have h1 : u + v + w ≠ 0 := by rw [huvw]; exact one_ne_zero
  have hP_bary : P₀ = baryPoint (T.points 0) (T.points 1) (T.points 2) u v w := by
    apply e'.injective
    rw [baryPoint_eucl_coord e' h1 he0 he1 he2, heP]
    refine fin2_ext_eq ?_ ?_
    · rw [cons_two_zero, cons_two_zero, huvw]
      dsimp only [u, v, w, V]; field_simp [hc, hy₃]; ring
    · rw [cons_two_one, cons_two_one, huvw]
      dsimp only [u, v, w, V]; field_simp [hc, hy₃]; ring
  set a₂ := (x₃ - c) ^ 2 + y₃ ^ 2; set c₂ := c ^ 2
  have ha₂_dist : dist (T.points 1) (T.points 2) ^ 2 = a₂ := by
    rw [← e'.dist_map, eucl_dist_sq, he1, he2, cons_two_zero, cons_two_one,
      cons_two_zero, cons_two_one]; dsimp only [a₂]; ring
  have hb₂_dist : dist (T.points 2) (T.points 0) ^ 2 = b₂ := by
    rw [← e'.dist_map, eucl_dist_sq, he2, he0, cons_two_zero, cons_two_one,
      cons_two_zero, cons_two_one]; dsimp only [b₂]; ring
  have hc₂_dist : dist (T.points 0) (T.points 1) ^ 2 = c₂ := by
    rw [← e'.dist_map, eucl_dist_sq, he0, he1, cons_two_zero, cons_two_one,
      cons_two_zero, cons_two_one]; dsimp only [c₂]; ring
  have ha₂_norm : ‖T.points 1 -ᵥ T.points 2‖ ^ 2 = a₂ := by
    rw [← dist_eq_norm_vsub]; exact ha₂_dist
  have hb₂_norm : ‖T.points 2 -ᵥ T.points 0‖ ^ 2 = b₂ := by
    rw [← dist_eq_norm_vsub]; exact hb₂_dist
  have hc₂_norm : ‖T.points 0 -ᵥ T.points 1‖ ^ 2 = c₂ := by
    rw [← dist_eq_norm_vsub]; exact hc₂_dist
  set Siso := a₂ * v * w + b₂ * u * w + c₂ * u * v
  have hiso : Siso ≠ 0 := by
    intro h0; apply hP_circ; rw [hP_bary, baryPoint_mem_circumsphere_iff T h1]
    rw [ha₂_dist, hb₂_dist, hc₂_dist]; exact h0
  set dIso := a₂ * V * W + b₂ * U * W + c₂ * U * V
  have hdIso_fac : dIso = c ^ 2 * y₃ * d₀ := by
    dsimp only [dIso, d₀, a₂, b₂, c₂, U, V, W]; ring
  have hSiso_eq : Siso = dIso / (c * y₃) ^ 2 := by
    dsimp only [Siso, dIso, u, v, w, U, V, W]; field_simp [hc, hy₃]; ring
  have hd₀ : d₀ ≠ 0 := fun h0 ↦ hiso (by rw [hSiso_eq, hdIso_fac, h0]; simp)
  have hdIso : dIso ≠ 0 := fun h0 ↦ hiso (by rw [hSiso_eq, h0, zero_div])
  have hhab : hab ≠ 0 := by
    intro h0; obtain ⟨ha0, hb0⟩ := eq_zero_of_sq_add_sq_eq_zero h0
    have hpx : px = x₃ := by
      have hm : 2 * (px - x₃) * py * y₃ = 0 := hb0
      exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp
        ((mul_eq_zero.mp hm).resolve_right hy₃)).resolve_right hpy)).resolve_left two_ne_zero)
    have hpy_y3 : py ≠ y₃ := fun hpy3 ↦
      chart_det_ne_zero e' hHB he2 heP he0 (by rw [hpx, hpy3]; ring)
    have ha_fac : -(py - y₃) * (y₃ * py - x₃ * (c - x₃)) = 0 := by
      have ha' := ha0; dsimp only [aRel] at ha'; rw [hpx] at ha'; linear_combination ha'
    have hpy_H : y₃ * py - x₃ * (c - x₃) = 0 :=
      (mul_eq_zero.mp ha_fac).resolve_left (neg_ne_zero.mpr (sub_ne_zero.mpr hpy_y3))
    apply hP_orth; apply e'.injective
    rw [heP, orthocenter_unitBase_coord e' T hc hy₃ he0 he1 he2]
    exact fin2_ext_eq hpx (by
      change py = x₃ * (c - x₃) / y₃
      field_simp [hy₃]; linarith)
  set n₁ := b₂ * U * W * c + c₂ * U * V * x₃; set n₂ := c₂ * U * V * y₃
  set m₁ := 2 * y₃ * n₁ - c * y₃ * dIso; set m₂ := 2 * y₃ * n₂ - (b₂ - c * x₃) * dIso
  set k₁ := x₃ * (x₃ - c) - y₃ ^ 2; set k₂ := y₃ * (2 * x₃ - c)
  set m₁' := k₁ * bRel - k₂ * aRel; set m₂' := k₁ * aRel + k₂ * bRel
  have hm₁_fac : m₁ = c ^ 2 * y₃ * m₁' := by
    dsimp only [m₁, m₁', k₁, k₂, n₁, dIso, b₂, c₂, U, V, W, aRel, bRel]; ring
  have hm₂_fac : m₂ = c ^ 2 * y₃ * m₂' := by
    dsimp only [m₂, m₂', k₁, k₂, n₂, dIso, a₂, b₂, c₂, U, V, W, aRel, bRel]; ring
  have ha₂0 : a₂ ≠ 0 := by positivity
  have hb₂0 : b₂ ≠ 0 := by positivity
  have hQ_coord : e' Q = !₂[n₁ / dIso, n₂ / dIso] := by
    dsimp only [Q]
    rw [hP_bary, isogonalConjugate_baryPoint hABC h1, ha₂_norm, hb₂_norm, hc₂_norm,
      baryPoint_eucl_coord e' hiso he0 he1 he2]
    refine fin2_ext_eq ?_ ?_
    · rw [cons_two_zero, cons_two_zero, show a₂ * v * w + b₂ * u * w + c₂ * u * v = Siso from rfl,
        hSiso_eq]
      dsimp only [n₁, u, v, w, U, V, W]; field_simp [hc, hy₃, hdIso]; ring
    · rw [cons_two_one, cons_two_one, show a₂ * v * w + b₂ * u * w + c₂ * u * v = Siso from rfl,
        hSiso_eq]
      dsimp only [n₂, u, v, w, U, V, W]; field_simp [hc, hy₃, hdIso]; ring
  have hO := circumcenter_unitBase_coord e' T hc hy₃ he0 he1 he2
  set rNum := c ^ 2 * y₃ ^ 2 + (b₂ - c * x₃) ^ 2
  have hrNum_eq : rNum = a₂ * b₂ := by dsimp only [rNum, a₂, b₂]; ring
  obtain ⟨hWsum_Xp, hm12', hMx_id, hMy_id, _, _⟩ := prop22_algebra_identities c x₃ y₃ px py
  have hm12_sq : m₁ ^ 2 + m₂ ^ 2 = c ^ 4 * y₃ ^ 2 * rNum * hab := by
    rw [hm₁_fac, hm₂_fac, hrNum_eq]
    linear_combination c ^ 4 * y₃ ^ 2 * hm12'
  have hm12_ne : m₁ ^ 2 + m₂ ^ 2 ≠ 0 := by
    rw [hm12_sq, hrNum_eq]; positivity
  have hR2 : T.circumradius ^ 2 = rNum / (4 * y₃ ^ 2) := by
    have h0R : dist (T.points 0) T.circumcenter = T.circumradius :=
      Metric.mem_sphere.mp (T.mem_circumsphere 0)
    rw [← h0R, ← e'.dist_map, eucl_dist_sq, he0, hO,
      cons_two_zero, cons_two_one, cons_two_zero, cons_two_one]
    dsimp only [rNum, b₂]; field_simp [hy₃]; ring
  have hinv := (inversion_map e'.toAffineIsometry T.circumcenter T.circumradius Q).symm
  change e' (inversion T.circumcenter T.circumradius Q) =
    inversion (e' T.circumcenter) T.circumradius (e' Q) at hinv
  have hdiff1 : n₁ / dIso - c / 2 = m₁ / (2 * y₃ * dIso) := by
    dsimp only [m₁]; field_simp [hy₃, hdIso]
  have hdiff2 : n₂ / dIso - (b₂ - c * x₃) / (2 * y₃) = m₂ / (2 * y₃ * dIso) := by
    dsimp only [m₂, b₂]; field_simp [hy₃, hdIso]
  have hn1_eq : n₁ / dIso = c / 2 + m₁ / (2 * y₃ * dIso) := by linarith [hdiff1]
  have hn2_eq : n₂ / dIso = (b₂ - c * x₃) / (2 * y₃) + m₂ / (2 * y₃ * dIso) := by linarith [hdiff2]
  have heQ0 : e' Q 0 = n₁ / dIso := by rw [hQ_coord]; rfl
  have heQ1 : e' Q 1 = n₂ / dIso := by rw [hQ_coord]; rfl
  have hWsum_M : a₂ * V * W * ka + b₂ * U * W * kb + c₂ * U * V * kc = c ^ 2 * y₃ * d₀ * hab := by
    have hhab' : hab = d₀ ^ 2 - 4 * y₃ * U * V * py := by
      dsimp only [hab, aRel, bRel, d₀, U, V, b₂]; ring
    have hW1 : a₂ * W * x₃ + b₂ * W * (c - x₃) + c₂ * py * (b₂ - c * x₃) =
        2 * c ^ 2 * y₃ ^ 2 * py := by
      dsimp only [W, a₂, b₂, c₂]; ring
    have hW2 : a₂ * V * W * ka + b₂ * U * W * kb + c₂ * U * V * kc =
        (a₂ * V * W + b₂ * U * W + c₂ * U * V) * (d₀ ^ 2 - 2 * y₃ * U * V * py) -
          d₀ * U * V * (a₂ * W * x₃ + b₂ * W * (c - x₃) + c₂ * py * (b₂ - c * x₃)) := by
      dsimp only [ka, kb, kc]; ring
    rw [hW2, hW1, show a₂ * V * W + b₂ * U * W + c₂ * U * V = dIso from rfl, hdIso_fac, hhab']
    ring
  have hWsum_M_ne : a₂ * V * W * ka + b₂ * U * W * kb + c₂ * U * V * kc ≠ 0 := by
    rw [hWsum_M]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hc) hy₃) hd₀) hhab
  have hM₀_bary : M₀ = baryPoint (T.points 0) (T.points 1) (T.points 2)
      (a₂ * V * W * ka) (b₂ * U * W * kb) (c₂ * U * V * kc) := by
    apply e'.injective
    rw [baryPoint_eucl_coord e' hWsum_M_ne he0 he1 he2]
    dsimp only [M₀]; rw [map_midpoint_eucl, hinv]
    refine fin2_ext_eq ?_ ?_
    · rw [midpoint_eucl_zero, inversion_eq_coord, heQ0, heQ1, hO, hR2, cons_two_zero,
        cons_two_zero, cons_two_one, hdiff1, hdiff2, hn1_eq]
      change (1 / 2 : ℝ) * _ + _ =
        (a₂ * V * W * ka * 0 + b₂ * U * W * kb * c + c₂ * U * V * kc * x₃) /
          (a₂ * V * W * ka + b₂ * U * W * kb + c₂ * U * V * kc)
      rw [hWsum_M]
      have hlhs : (1 / 2 : ℝ) * (c / 2 + rNum / (4 * y₃ ^ 2) /
            ((m₁ / (2 * y₃ * dIso)) ^ 2 + (m₂ / (2 * y₃ * dIso)) ^ 2) * (m₁ / (2 * y₃ * dIso)) -
            (c / 2 + m₁ / (2 * y₃ * dIso))) + (c / 2 + m₁ / (2 * y₃ * dIso)) =
          (2 * c * y₃ * d₀ * hab + (d₀ ^ 2 + hab) * m₁') / (4 * y₃ * d₀ * hab) := by
        have hstep1 : (1 / 2 : ℝ) * (c / 2 + rNum / (4 * y₃ ^ 2) /
              ((m₁ / (2 * y₃ * dIso)) ^ 2 + (m₂ / (2 * y₃ * dIso)) ^ 2) * (m₁ / (2 * y₃ * dIso)) -
              (c / 2 + m₁ / (2 * y₃ * dIso))) + (c / 2 + m₁ / (2 * y₃ * dIso)) =
            (2 * c * y₃ * dIso * (m₁ ^ 2 + m₂ ^ 2) + (rNum * dIso ^ 2 + (m₁ ^ 2 + m₂ ^ 2)) * m₁) /
              (4 * y₃ * dIso * (m₁ ^ 2 + m₂ ^ 2)) := by
          clear_value rNum m₁ m₂ dIso hab
          field_simp [hy₃, hdIso, hm12_ne]; ring
        rw [hstep1, hm12_sq, hdIso_fac, hm₁_fac]
        have hrNum0 : rNum ≠ 0 := by rw [hrNum_eq]; exact mul_ne_zero ha₂0 hb₂0
        clear_value rNum d₀ hab m₁'
        field_simp [hc, hy₃, hd₀, hhab, hrNum0]
      have hid1 : 2 * c * y₃ * d₀ * hab + (d₀ ^ 2 + hab) * m₁' =
          4 * (b₂ * py * U * kb + U * V * x₃ * kc) := hMx_id.symm
      rw [hlhs, hid1]; dsimp only [W, c₂]
      clear_value b₂ d₀ hab U V kb kc ka a₂
      field_simp [hc, hy₃, hd₀, hhab]; ring
    · rw [midpoint_eucl_one, inversion_eq_coord, heQ0, heQ1, hO, hR2, cons_two_one,
        cons_two_zero, cons_two_one, hdiff1, hdiff2,
        show (x₃ ^ 2 + y₃ ^ 2 - c * x₃) = b₂ - c * x₃ from rfl, hn2_eq]
      change (1 / 2 : ℝ) * _ + _ =
        (a₂ * V * W * ka * 0 + b₂ * U * W * kb * 0 + c₂ * U * V * kc * y₃) /
          (a₂ * V * W * ka + b₂ * U * W * kb + c₂ * U * V * kc)
      rw [hWsum_M]
      have hlhs : (1 / 2 : ℝ) * ((b₂ - c * x₃) / (2 * y₃) + rNum / (4 * y₃ ^ 2) /
            ((m₁ / (2 * y₃ * dIso)) ^ 2 + (m₂ / (2 * y₃ * dIso)) ^ 2) * (m₂ / (2 * y₃ * dIso)) -
            ((b₂ - c * x₃) / (2 * y₃) + m₂ / (2 * y₃ * dIso))) +
            ((b₂ - c * x₃) / (2 * y₃) + m₂ / (2 * y₃ * dIso)) =
          (2 * (b₂ - c * x₃) * d₀ * hab + (d₀ ^ 2 + hab) * m₂') / (4 * y₃ * d₀ * hab) := by
        have hstep1 : (1 / 2 : ℝ) * ((b₂ - c * x₃) / (2 * y₃) + rNum / (4 * y₃ ^ 2) /
              ((m₁ / (2 * y₃ * dIso)) ^ 2 + (m₂ / (2 * y₃ * dIso)) ^ 2) * (m₂ / (2 * y₃ * dIso)) -
              ((b₂ - c * x₃) / (2 * y₃) + m₂ / (2 * y₃ * dIso))) +
              ((b₂ - c * x₃) / (2 * y₃) + m₂ / (2 * y₃ * dIso)) =
            (2 * (b₂ - c * x₃) * dIso * (m₁ ^ 2 + m₂ ^ 2) +
              (rNum * dIso ^ 2 + (m₁ ^ 2 + m₂ ^ 2)) * m₂) /
              (4 * y₃ * dIso * (m₁ ^ 2 + m₂ ^ 2)) := by
          clear_value rNum b₂ m₁ m₂ dIso hab
          field_simp [hy₃, hdIso, hm12_ne]; ring
        rw [hstep1, hm12_sq, hdIso_fac, hm₂_fac]
        have hrNum0 : rNum ≠ 0 := by rw [hrNum_eq]; exact mul_ne_zero ha₂0 hb₂0
        clear_value rNum b₂ d₀ hab m₂'
        field_simp [hc, hy₃, hd₀, hhab, hrNum0]
      have hid2 : 2 * (b₂ - c * x₃) * d₀ * hab + (d₀ ^ 2 + hab) * m₂' =
          4 * y₃ * (U * V * kc) := hMy_id.symm
      rw [hlhs, hid2]; dsimp only [c₂]
      clear_value b₂ d₀ hab U V ka kb kc a₂
      field_simp [hc, hy₃, hd₀, hhab]; ring
  have hW_ne : W ≠ 0 := mul_ne_zero hc hpy
  have hc₂0 : c₂ ≠ 0 := pow_ne_zero 2 hc
  have hscale : a₂ * b₂ * c₂ * U * V * W ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ha₂0 hb₂0) hc₂0) hU) hV) hW_ne
  have hden_xp : U * kb * kc + V * ka * kc + W * ka * kb = -c * y₃ ^ 2 * hab * U * V * py :=
    hWsum_Xp
  have hWsum_Xp_ne : U * kb * kc + V * ka * kc + W * ka * kb ≠ 0 := by
    rw [hden_xp]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (neg_ne_zero.mpr hc) (pow_ne_zero 2 hy₃)) hhab) hU) hV) hpy
  have hMisog_bary : isogonalConjugate hABC M₀ =
      baryPoint (T.points 0) (T.points 1) (T.points 2)
        (U * kb * kc) (V * ka * kc) (W * ka * kb) := by
    rw [hM₀_bary, isogonalConjugate_baryPoint hABC hWsum_M_ne, ha₂_norm, hb₂_norm, hc₂_norm,
      ← baryPoint_smul _ _ _ hscale (U * kb * kc) (V * ka * kc) (W * ka * kb)]
    clear_value a₂ b₂ c₂ U V W ka kb kc
    congr 1 <;> ring
  refine ⟨hU, hV, hpy, hd₀, hhab, hWsum_Xp, ?_⟩
  rw [hMisog_bary, baryPoint_eucl_coord e' hWsum_Xp_ne he0 he1 he2, hden_xp]
  clear_value U V W hab ka kb kc
  refine fin2_ext_eq ?_ ?_
  · rw [cons_two_zero, cons_two_zero]; ring
  · rw [cons_two_one, cons_two_one]; ring

/-- **Proposition 2.2 (`\label{prop:navneel}`, with erratum repair)**: If $Q$ is the isogonal
conjugate of $P_0 \notin T.\mathrm{circumsphere}$ with respect to $ABC$ ($P_0 \ne H$) and $Q^*$
is the inverse of $Q$ in the circumcircle of $ABC$, then the isogonal conjugate of
$\mathrm{midpoint}(Q, Q^*)$ equals the concurrent point $X'$ of the circumcircles of
$\triangle_A, \triangle_B, \triangle_C$, and hence the circumcircles of $\triangle_A,
\triangle_B, \triangle_C$ pass through
$\mathrm{isogonalConjugate}(ABC, \mathrm{midpoint}(Q, Q^*))$. -/
theorem orthocenterTriangles_circumspheres_mem_midpoint_isogonal_inversion
    [Fact (Module.finrank ℝ V = 2)]
    (e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)) {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : IsRectangularHyperbola M) (T : Affine.Triangle ℝ P) {P₀ : P}
    (h0 : T.points 0 ∈ ConicOn e M) (h1 : T.points 1 ∈ ConicOn e M)
    (h2 : T.points 2 ∈ ConicOn e M) (hP : P₀ ∈ ConicOn e M)
    (hP_circ : P₀ ∉ T.circumsphere) (hP_orth : P₀ ≠ T.orthocenter)
    (hHA : AffineIndependent ℝ ![T.points 1, P₀, T.points 2])
    (hHB : AffineIndependent ℝ ![T.points 2, P₀, T.points 0])
    (hHC : AffineIndependent ℝ ![P₀, T.points 0, T.points 1])
    (hA : AffineIndependent ℝ ![T.points 0, subOrthocenterB hHB, subOrthocenterC hHC])
    (hB : AffineIndependent ℝ ![T.points 1, subOrthocenterC hHC, subOrthocenterA hHA])
    (hC : AffineIndependent ℝ ![T.points 2, subOrthocenterA hHA, subOrthocenterB hHB]) :
    let hABC := triangle_affineIndependent T
    let Q := isogonalConjugate hABC P₀
    let Q' := inversion T.circumcenter T.circumradius Q
    let M₀ := midpoint ℝ Q Q'
    isogonalConjugate hABC M₀ =
        Equiv.pointReflection (conicCenter e M) (orthocenterTriangleA hA).orthocenter ∧
      isogonalConjugate hABC M₀ ∈ (orthocenterTriangleA hA).circumsphere ∧
      isogonalConjugate hABC M₀ ∈ (orthocenterTriangleB hB).circumsphere ∧
      isogonalConjugate hABC M₀ ∈ (orthocenterTriangleC hC).circumsphere := by
  intro hABC Q Q' M₀
  have hmid : isogonalConjugate hABC M₀ =
      Equiv.pointReflection (conicCenter e M) (orthocenterTriangleA hA).orthocenter := by
    obtain ⟨e', M', c, x₃, y₃, hc, hy₃, he0, he1, he2, hcon, hMsym', _, _, hcen, h11, hD,
      _, hm02, hm12, _⟩ := rectHyperbola_unitBase_setup e hM T h0 h1 h2
    set px := e' P₀ 0; set py := e' P₀ 1
    have heP : e' P₀ = !₂[px, py] := eucl_eq_pair _
    obtain ⟨hU, hV, hpy, _, hhab, _, heMisog⟩ :=
      isogonal_midpoint_bary_unitBase e' T hc.ne' hy₃ he0 he1 he2 heP
        hP_circ hP_orth hHA hHB hHC
    obtain ⟨hdB, _, hdX, hXx, hXy⟩ :=
      orthocenterTriangleA_unitBase_coord e' hc.ne' he0 he1 he2 heP hHA hHB hHC hA
    have hP_rel := rectHyperbola_unitBase_point_rel e' T hMsym' h11 hc.ne' hy₃ he0 he1 he2
      ((hcon _).mpr h0) ((hcon _).mpr h1) ((hcon _).mpr h2) ((hcon _).mpr hP)
    change M' 0 0 * (px ^ 2 * y₃ - py ^ 2 * y₃ - c * px * y₃ -
      (x₃ ^ 2 - y₃ ^ 2 - c * x₃) * py) + 2 * M' 0 1 * (px - x₃) * py * y₃ = 0 at hP_rel
    obtain ⟨hZ0, hZ1⟩ := center_unitBase_of_point_rel hD h11 hy₃ hm02 hm12 hP_rel hhab
    set U := c * y₃ - px * y₃ + py * x₃ - c * py
    set V := px * y₃ - py * x₃
    set W := c * py
    set b₂ := x₃ ^ 2 + y₃ ^ 2
    set d₀ := -y₃ * (px ^ 2 + py ^ 2) + b₂ * py + c * V
    set aRel := px ^ 2 * y₃ - py ^ 2 * y₃ - c * px * y₃ - (x₃ ^ 2 - y₃ ^ 2 - c * x₃) * py
    set bRel := 2 * (px - x₃) * py * y₃
    set hab := aRel ^ 2 + bRel ^ 2
    set ka := d₀ ^ 2 - d₀ * U * x₃ - 2 * y₃ * U * V * py
    set kb := d₀ ^ 2 - d₀ * V * (c - x₃) - 2 * y₃ * U * V * py
    set kc := d₀ ^ 2 - d₀ * py * (b₂ - c * x₃) - 2 * y₃ * U * V * py
    have hU_neg : c * (py - y₃) - (x₃ * py - y₃ * px) = -U := by dsimp only [U]; ring
    have hV_neg : x₃ * py - y₃ * px = -V := by dsimp only [V]; ring
    have hden_Xp : -c * y₃ ^ 2 * hab * U * V * py ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (neg_ne_zero.mpr hc.ne') (pow_ne_zero 2 hy₃)) hhab) hU) hV) hpy
    obtain ⟨_, _, _, _, hpx_id0, hpx_id1⟩ := prop22_algebra_identities c x₃ y₃ px py
    apply e'.injective
    rw [← hcen, map_pointReflection_eucl, conicCenter_def, AffineIsometryEquiv.apply_symm_apply,
      heMisog]
    refine fin2_ext_eq ?_ ?_
    · rw [Equiv.pointReflection_apply]
      change (V * ka * kc * c + W * ka * kb * x₃) / (-c * y₃ ^ 2 * hab * U * V * py) =
        (rectHyperbolaCenter M' 0 - e' (orthocenterTriangleA hA).orthocenter 0) +
          rectHyperbolaCenter M' 0
      have htwo : rectHyperbolaCenter M' 0 - e' (orthocenterTriangleA hA).orthocenter 0 +
          rectHyperbolaCenter M' 0 =
          2 * rectHyperbolaCenter M' 0 - e' (orthocenterTriangleA hA).orthocenter 0 := by ring
      rw [htwo, hZ0, hXx]
      have hrhs : (bRel ^ 2 * c * y₃ - aRel * bRel * (x₃ ^ 2 - y₃ ^ 2 - c * x₃) +
              2 * aRel ^ 2 * x₃ * y₃) / (y₃ * hab) -
            (px ^ 2 + py ^ 2 - c * px - x₃ * px - y₃ * py + c * x₃) *
              (px * (c - px) * (x₃ * py - y₃ * px) + (x₃ * px + y₃ * py) * (px - x₃) * py) /
              ((x₃ * py - y₃ * px) * py * (c * (py - y₃) - (x₃ * py - y₃ * px))) =
          ((bRel ^ 2 * c * y₃ - aRel * bRel * (x₃ ^ 2 - y₃ ^ 2 - c * x₃) +
              2 * aRel ^ 2 * x₃ * y₃) * U * V * py -
            y₃ * hab * ((px ^ 2 + py ^ 2 - c * px - x₃ * px - y₃ * py + c * x₃) *
              (px * (c - px) * (-V) + (x₃ * px + y₃ * py) * (px - x₃) * py))) /
            (y₃ * hab * U * V * py) := by
        rw [hU_neg, hV_neg]; clear_value U V aRel bRel hab
        field_simp [hy₃, hhab, hU, hV, hpy]
      rw [hrhs, div_eq_div_iff hden_Xp (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hy₃
        hhab) hU) hV) hpy)]
      have hid0 : ((bRel ^ 2 * c * y₃ - aRel * bRel * (x₃ ^ 2 - y₃ ^ 2 - c * x₃) +
            2 * aRel ^ 2 * x₃ * y₃) * U * V * py -
          y₃ * hab * ((px ^ 2 + py ^ 2 - c * px - x₃ * px - y₃ * py + c * x₃) *
            (px * (c - px) * (-V) + (x₃ * px + y₃ * py) * (px - x₃) * py))) * (-c * y₃) =
          V * ka * kc * c + W * ka * kb * x₃ := hpx_id0
      have hfac0 : ((bRel ^ 2 * c * y₃ - aRel * bRel * (x₃ ^ 2 - y₃ ^ 2 - c * x₃) +
            2 * aRel ^ 2 * x₃ * y₃) * U * V * py -
          y₃ * hab * ((px ^ 2 + py ^ 2 - c * px - x₃ * px - y₃ * py + c * x₃) *
            (px * (c - px) * (-V) + (x₃ * px + y₃ * py) * (px - x₃) * py))) *
          (-c * y₃ ^ 2 * hab * U * V * py) =
          (((bRel ^ 2 * c * y₃ - aRel * bRel * (x₃ ^ 2 - y₃ ^ 2 - c * x₃) +
            2 * aRel ^ 2 * x₃ * y₃) * U * V * py -
          y₃ * hab * ((px ^ 2 + py ^ 2 - c * px - x₃ * px - y₃ * py + c * x₃) *
            (px * (c - px) * (-V) + (x₃ * px + y₃ * py) * (px - x₃) * py))) * (-c * y₃)) *
          (y₃ * hab * U * V * py) := by
        clear_value U V aRel bRel hab; ring
      rw [hfac0, hid0]
    · rw [Equiv.pointReflection_apply]
      change W * ka * kb * y₃ / (-c * y₃ ^ 2 * hab * U * V * py) =
        (rectHyperbolaCenter M' 1 - e' (orthocenterTriangleA hA).orthocenter 1) +
          rectHyperbolaCenter M' 1
      have htwo : rectHyperbolaCenter M' 1 - e' (orthocenterTriangleA hA).orthocenter 1 +
          rectHyperbolaCenter M' 1 =
          2 * rectHyperbolaCenter M' 1 - e' (orthocenterTriangleA hA).orthocenter 1 := by ring
      rw [htwo, hZ1, hXy]
      have hrhs : (-aRel * bRel * c * y₃ - bRel ^ 2 * (x₃ ^ 2 - y₃ ^ 2 - c * x₃) +
              2 * aRel * bRel * x₃ * y₃) / (y₃ * hab) -
            (px ^ 2 + py ^ 2 - c * px - x₃ * px - y₃ * py + c * x₃) * y₃ *
              (px ^ 2 + py ^ 2 - x₃ * px - y₃ * py) /
              ((x₃ * py - y₃ * px) * (c * (py - y₃) - (x₃ * py - y₃ * px))) =
          ((-aRel * bRel * c * y₃ - bRel ^ 2 * (x₃ ^ 2 - y₃ ^ 2 - c * x₃) +
              2 * aRel * bRel * x₃ * y₃) * U * V * py -
            y₃ * hab * ((px ^ 2 + py ^ 2 - c * px - x₃ * px - y₃ * py + c * x₃) * y₃ *
              (px ^ 2 + py ^ 2 - x₃ * px - y₃ * py) * py)) /
            (y₃ * hab * U * V * py) := by
        rw [hU_neg, hV_neg]; clear_value U V aRel bRel hab
        field_simp [hy₃, hhab, hU, hV, hpy]
      rw [hrhs, div_eq_div_iff hden_Xp (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hy₃
        hhab) hU) hV) hpy)]
      have hid1 : ((-aRel * bRel * c * y₃ - bRel ^ 2 * (x₃ ^ 2 - y₃ ^ 2 - c * x₃) +
            2 * aRel * bRel * x₃ * y₃) * U * V * py -
          y₃ * hab * ((px ^ 2 + py ^ 2 - c * px - x₃ * px - y₃ * py + c * x₃) * y₃ *
            (px ^ 2 + py ^ 2 - x₃ * px - y₃ * py) * py)) * (-c * y₃) =
          W * ka * kb * y₃ := hpx_id1
      have hfac1 : ((-aRel * bRel * c * y₃ - bRel ^ 2 * (x₃ ^ 2 - y₃ ^ 2 - c * x₃) +
            2 * aRel * bRel * x₃ * y₃) * U * V * py -
          y₃ * hab * ((px ^ 2 + py ^ 2 - c * px - x₃ * px - y₃ * py + c * x₃) * y₃ *
            (px ^ 2 + py ^ 2 - x₃ * px - y₃ * py) * py)) * (-c * y₃ ^ 2 * hab * U * V * py) =
          (((-aRel * bRel * c * y₃ - bRel ^ 2 * (x₃ ^ 2 - y₃ ^ 2 - c * x₃) +
            2 * aRel * bRel * x₃ * y₃) * U * V * py -
          y₃ * hab * ((px ^ 2 + py ^ 2 - c * px - x₃ * px - y₃ * py + c * x₃) * y₃ *
            (px ^ 2 + py ^ 2 - x₃ * px - y₃ * py) * py)) * (-c * y₃)) *
          (y₃ * hab * U * V * py) := by
        clear_value U V aRel bRel hab; ring
      rw [hfac1, hid1]
  obtain ⟨_, hA_circ, hB_circ, hC_circ⟩ :=
    orthocenterTriangles_circumspheres_concurrent e hM T h0 h1 h2 hP hHA hHB hHC hA hB hC
  exact ⟨hmid, hmid ▸ hA_circ, hmid ▸ hB_circ, hmid ▸ hC_circ⟩

/-- Counterexample showing why the literal statement of Proposition 2.2 requires taking the
isogonal conjugate of $\mathrm{midpoint}(Q, Q^*)$: for $A = (0, 0), B = (4, 0), C = (1, 3)$,
$P_0 = (3, -3)$, and the nondegenerate rectangular hyperbola $-x^2 + 4 x y + y^2 + 4 x - 8 y = 0$,
all standing hypotheses hold ($Q = (2, -4)$, $Q^* = (2, 0)$), yet
$\mathrm{midpoint}(Q, Q^*) = (2, -2)$ does not lie on the circumcircle of $\triangle_A$
(center $(0, -5)$, radius $5$, $\mathrm{dist}((2, -2), (0, -5))^2 = 13 \ne 25$). -/
theorem midpoint_isogonal_inversion_notMem_subCircumsphere :
    let A : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
    let B : EuclideanSpace ℝ (Fin 2) := !₂[4, 0]
    let C : EuclideanSpace ℝ (Fin 2) := !₂[1, 3]
    let P₀ : EuclideanSpace ℝ (Fin 2) := !₂[3, -3]
    let M : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![-1, 2, 2], ![2, 1, -4], ![2, -4, 0]]
    let e := AffineIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))
    ∃ (hABC : AffineIndependent ℝ ![A, B, C])
      (hHA : AffineIndependent ℝ ![B, P₀, C])
      (hHB : AffineIndependent ℝ ![C, P₀, A])
      (hHC : AffineIndependent ℝ ![P₀, A, B]),
      let T := mkTriangle hABC
      ∃ (hA : AffineIndependent ℝ ![A, subOrthocenterB hHB, subOrthocenterC hHC]),
        AffineIndependent ℝ ![B, subOrthocenterC hHC, subOrthocenterA hHA] ∧
        AffineIndependent ℝ ![C, subOrthocenterA hHA, subOrthocenterB hHB] ∧
        IsRectangularHyperbola M ∧ M.det ≠ 0 ∧
          T.points 0 ∈ ConicOn e M ∧ T.points 1 ∈ ConicOn e M ∧
          T.points 2 ∈ ConicOn e M ∧ P₀ ∈ ConicOn e M ∧
          P₀ ∉ T.circumsphere ∧ P₀ ≠ T.orthocenter ∧
          let Q := isogonalConjugate (triangle_affineIndependent T) P₀
          let Q' := inversion T.circumcenter T.circumradius Q
          Q ≠ T.circumcenter ∧
            midpoint ℝ Q Q' ∉ (orthocenterTriangleA hA).circumsphere := by
  intro A B C P₀ M e
  have hABC : AffineIndependent ℝ ![A, B, C] := by
    rw [affineIndependent_eucl_iff]; change (4 - 0) * (3 - 0) - (0 - 0) * (1 - 0) ≠ 0; norm_num
  have hHA : AffineIndependent ℝ ![B, P₀, C] := by
    rw [affineIndependent_eucl_iff]; change (3 - 4) * (3 - 0) - (-3 - 0) * (1 - 4) ≠ 0; norm_num
  have hHB : AffineIndependent ℝ ![C, P₀, A] := by
    rw [affineIndependent_eucl_iff]; change (3 - 1) * (0 - 3) - (-3 - 3) * (0 - 1) ≠ 0; norm_num
  have hHC : AffineIndependent ℝ ![P₀, A, B] := by
    rw [affineIndependent_eucl_iff]; change (0 - 3) * (0 - -3) - (0 - -3) * (4 - 3) ≠ 0; norm_num
  set T := mkTriangle hABC
  have hMsym : M.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have heHA : subOrthocenterA hHA = !₂[7, 1] := by
    change e (subOrthocenterA hHA) = !₂[7, 1]
    rw [subOrthocenterA_def, mkTriangle_orthocenter_coord e hHA rfl rfl rfl]
    refine fin2_ext_eq ?_ ?_
    · norm_num
    · norm_num
  have heHB : subOrthocenterB hHB = !₂[-3, -1] := by
    change e (subOrthocenterB hHB) = !₂[-3, -1]
    rw [subOrthocenterB_def, mkTriangle_orthocenter_coord e hHB rfl rfl rfl]
    refine fin2_ext_eq ?_ ?_
    · norm_num
    · norm_num
  have heHC : subOrthocenterC hHC = !₂[3, -1] := by
    change e (subOrthocenterC hHC) = !₂[3, -1]
    rw [subOrthocenterC_def, mkTriangle_orthocenter_coord e hHC rfl rfl rfl]
    refine fin2_ext_eq ?_ ?_
    · norm_num
    · norm_num
  have hA : AffineIndependent ℝ ![A, subOrthocenterB hHB, subOrthocenterC hHC] := by
    rw [heHB, heHC, affineIndependent_eucl_iff]
    change (-3 - 0) * (-1 - 0) - (-1 - 0) * (3 - 0) ≠ 0; norm_num
  have hB : AffineIndependent ℝ ![B, subOrthocenterC hHC, subOrthocenterA hHA] := by
    rw [heHC, heHA, affineIndependent_eucl_iff]
    change (3 - 4) * (1 - 0) - (-1 - 0) * (7 - 4) ≠ 0; norm_num
  have hC : AffineIndependent ℝ ![C, subOrthocenterA hHA, subOrthocenterB hHB] := by
    rw [heHA, heHB, affineIndependent_eucl_iff]
    change (7 - 1) * (-1 - 3) - (1 - 3) * (-3 - 1) ≠ 0; norm_num
  have hMrect : IsRectangularHyperbola M := by
    rw [isRectangularHyperbola_def]
    exact ⟨hMsym, by change (-1 : ℝ) + 1 = 0; norm_num, Or.inl (by change (-1 : ℝ) ≠ 0; norm_num)⟩
  have hMdet : M.det ≠ 0 := by
    rw [det_fin_three]; dsimp only [M]; norm_num
  have hT0 : T.points 0 ∈ ConicOn e M := mem_conicOn_of_eq e hMsym (mkTriangle_points_zero hABC)
    (by change (-1 : ℝ) * 0 ^ 2 + 2 * 2 * 0 * 0 + 1 * 0 ^ 2 + 2 * 2 * 0 + 2 * -4 * 0 + 0 = 0
        norm_num)
  have hT1 : T.points 1 ∈ ConicOn e M := mem_conicOn_of_eq e hMsym (mkTriangle_points_one hABC)
    (by change (-1 : ℝ) * 4 ^ 2 + 2 * 2 * 4 * 0 + 1 * 0 ^ 2 + 2 * 2 * 4 + 2 * -4 * 0 + 0 = 0
        norm_num)
  have hT2 : T.points 2 ∈ ConicOn e M := mem_conicOn_of_eq e hMsym (mkTriangle_points_two hABC)
    (by change (-1 : ℝ) * 1 ^ 2 + 2 * 2 * 1 * 3 + 1 * 3 ^ 2 + 2 * 2 * 1 + 2 * -4 * 3 + 0 = 0
        norm_num)
  have hP_con : P₀ ∈ ConicOn e M := mem_conicOn_of_eq e hMsym rfl
    (by change (-1 : ℝ) * 3 ^ 2 + 2 * 2 * 3 * -3 + 1 * (-3) ^ 2 + 2 * 2 * 3 + 2 * -4 * -3 +
          0 = 0; norm_num)
  have hO : T.circumcenter = !₂[2, 1] := by
    change e T.circumcenter = !₂[2, 1]
    rw [circumcenter_unitBase_coord e T (c := 4) (x₃ := 1) (y₃ := 3) (by norm_num) (by norm_num)
      (by rw [mkTriangle_points_zero]; rfl) (by rw [mkTriangle_points_one]; rfl)
      (by rw [mkTriangle_points_two]; rfl)]
    refine fin2_ext_eq ?_ ?_ <;> norm_num
  have hH : T.orthocenter = !₂[1, 1] := by
    change e T.orthocenter = !₂[1, 1]
    rw [orthocenter_unitBase_coord e T (c := 4) (x₃ := 1) (y₃ := 3) (by norm_num) (by norm_num)
      (by rw [mkTriangle_points_zero]; rfl) (by rw [mkTriangle_points_one]; rfl)
      (by rw [mkTriangle_points_two]; rfl)]
    refine fin2_ext_eq ?_ ?_ <;> norm_num
  have hP_orth : P₀ ≠ T.orthocenter := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    rw [hH] at h0; norm_num [P₀] at h0
  have hR2 : T.circumradius ^ 2 = 5 := by
    have h0R : dist (T.points 0) T.circumcenter = T.circumradius :=
      Metric.mem_sphere.mp (T.mem_circumsphere 0)
    rw [← h0R, eucl_dist_sq, mkTriangle_points_zero, hO]; norm_num [A]
  have hP_circ : P₀ ∉ T.circumsphere := fun hmem ↦ by
    have hd : dist P₀ T.circumcenter ^ 2 = T.circumradius ^ 2 := by
      simpa [Affine.Simplex.circumsphere_center, Affine.Simplex.circumsphere_radius] using
        congrArg (· ^ 2) (Metric.mem_sphere.mp hmem)
    rw [hR2, eucl_dist_sq, hO] at hd; norm_num [P₀] at hd
  have hP_bary : P₀ = baryPoint (T.points 0) (T.points 1) (T.points 2) 1 1 (-1) := by
    rw [baryPoint_eq_linear_combination _ _ _ (by norm_num),
      mkTriangle_points_zero, mkTriangle_points_one, mkTriangle_points_two]
    refine fin2_ext_eq ?_ ?_
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      norm_num [A, B, C, P₀]
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      norm_num [A, B, C, P₀]
  have hQ_eq : isogonalConjugate (triangle_affineIndependent T) P₀ = !₂[2, -4] := by
    have ha₂ : ‖T.points 1 -ᵥ T.points 2‖ ^ 2 = 18 := by
      rw [← dist_eq_norm_vsub, eucl_dist_sq, mkTriangle_points_one, mkTriangle_points_two]
      norm_num [B, C]
    have hb₂ : ‖T.points 2 -ᵥ T.points 0‖ ^ 2 = 10 := by
      rw [← dist_eq_norm_vsub, eucl_dist_sq, mkTriangle_points_two, mkTriangle_points_zero]
      norm_num [C, A]
    have hc₂ : ‖T.points 0 -ᵥ T.points 1‖ ^ 2 = 16 := by
      rw [← dist_eq_norm_vsub, eucl_dist_sq, mkTriangle_points_zero, mkTriangle_points_one]
      norm_num [A, B]
    rw [hP_bary, isogonalConjugate_baryPoint (triangle_affineIndependent T) (by norm_num),
      ha₂, hb₂, hc₂, baryPoint_eq_linear_combination _ _ _ (by norm_num),
      mkTriangle_points_zero, mkTriangle_points_one, mkTriangle_points_two]
    refine fin2_ext_eq ?_ ?_
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [Matrix.cons_val_zero]; norm_num [A, B, C]
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [Matrix.cons_val_one]; norm_num [A, B, C]
  have hQ_ne : isogonalConjugate (triangle_affineIndependent T) P₀ ≠ T.circumcenter := by
    rw [hQ_eq, hO]; intro h; have h1' := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    norm_num at h1'
  have hQ'_eq : inversion T.circumcenter T.circumradius
      (isogonalConjugate (triangle_affineIndependent T) P₀) = !₂[2, 0] := by
    rw [hQ_eq, hO, inversion_eq_coord, hR2]
    refine fin2_ext_eq ?_ ?_ <;> norm_num
  have hM₀_eq : midpoint ℝ (isogonalConjugate (triangle_affineIndependent T) P₀)
      (inversion T.circumcenter T.circumradius
        (isogonalConjugate (triangle_affineIndependent T) P₀)) = !₂[2, -2] := by
    rw [hQ'_eq, hQ_eq]; refine fin2_ext_eq ?_ ?_
    · rw [midpoint_eucl_zero]; norm_num
    · rw [midpoint_eucl_one]; norm_num
  have hOA_eq : (orthocenterTriangleA hA).circumcenter = !₂[0, -5] := by
    rw [orthocenterTriangleA_def]
    have hdir : (affineSpan ℝ (Set.range (mkTriangle hA).points)).direction = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq ?_
      rw [direction_affineSpan, (mkTriangle hA).independent.finrank_vectorSpan,
        finrank_euclideanSpace]
      simp
    have hmem : (!₂[0, -5] : EuclideanSpace ℝ (Fin 2)) ∈
        affineSpan ℝ (Set.range (mkTriangle hA).points) :=
      (AffineSubspace.vsub_right_mem_direction_iff_mem
        (subset_affineSpan ℝ _ (Set.mem_range_self 0)) _).mp (by rw [hdir]; trivial)
    refine ((mkTriangle hA).eq_circumcenter_of_dist_eq hmem (r := 5) fun i ↦ ?_).symm
    fin_cases i <;> dsimp
    · rw [mkTriangle_points_zero, ← sq_eq_sq₀ dist_nonneg (by norm_num), eucl_dist_sq]
      norm_num [A]
    · rw [mkTriangle_points_one, heHB, ← sq_eq_sq₀ dist_nonneg (by norm_num), eucl_dist_sq]
      norm_num
    · rw [mkTriangle_points_two, heHC, ← sq_eq_sq₀ dist_nonneg (by norm_num), eucl_dist_sq]
      norm_num
  refine ⟨hABC, hHA, hHB, hHC, hA, hB, hC, hMrect, hMdet, hT0, hT1, hT2, hP_con,
    hP_circ, hP_orth, hQ_ne, fun hmem ↦ ?_⟩
  have hd : dist (midpoint ℝ (isogonalConjugate (triangle_affineIndependent T) P₀)
      (inversion T.circumcenter T.circumradius
        (isogonalConjugate (triangle_affineIndependent T) P₀)))
      (orthocenterTriangleA hA).circumcenter = (orthocenterTriangleA hA).circumradius := by
    simpa [T, Affine.Simplex.circumsphere_center, Affine.Simplex.circumsphere_radius] using
      Metric.mem_sphere.mp hmem
  have hR_A : (orthocenterTriangleA hA).circumradius = 5 := by
    rw [← (orthocenterTriangleA hA).dist_circumcenter_eq_circumradius 0, hOA_eq,
      orthocenterTriangleA_def, mkTriangle_points_zero, ← sq_eq_sq₀ dist_nonneg (by norm_num),
      eucl_dist_sq]
    norm_num [A]
  rw [hM₀_eq, hOA_eq, hR_A, ← sq_eq_sq₀ dist_nonneg (by norm_num), eucl_dist_sq] at hd
  norm_num at hd

end SectionTwoCircumspheres

end Papers.arxiv_2312_02024
