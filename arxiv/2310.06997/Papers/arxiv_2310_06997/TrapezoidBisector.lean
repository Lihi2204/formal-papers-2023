module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nasser Heydari, Kazuo Muroi, "Similarity of
   Triangles and Intercept Theorem in Elamite Mathematics", arXiv:2310.06997 (v1),
   https://arxiv.org/abs/2310.06997v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.TriangleSimilarity
public import Mathlib.Analysis.Convex.Between
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

/-!
# Trapezoid Area Bisector Transversal in Elamite Mathematics (SMT No. 23 & No. 25)

Formalization of Section 6 (*Similarity in the SMT*, eq. `eq-a` and Figure 5 right) of Heydari and
Muroi (`arXiv:2310.06997v1`), proving under standard Lean axioms that a transversal parallel to the
bases of a trapezoid that divides it into two subtrapezoids of equal area has length
`d = Real.sqrt ((a ^ 2 + b ^ 2) / 2)`, independent of the trapezoid's height.

## Main declarations
* `Papers.arxiv_2310_06997.trapezoidArea`,
  `Papers.arxiv_2310_06997.planarTriangleArea`: trapezoid area formula and 2D planar triangle
  area, with decomposition of a trapezoid into two triangles.
* `Papers.arxiv_2310_06997.trapezoid_transversal_height_interpolation`: height-interpolation
  relation `(d - a) * h₂ = (b - d) * h₁` for a parallel transversal of a planar trapezoid,
  proved via `EuclideanGeometry.triangle_transversal_similar` when `a ≠ b` and directly when
  `a = b`.
* `Papers.arxiv_2310_06997.trapezoid_bisector_formula_of_similarity`,
  `Papers.arxiv_2310_06997.trapezoid_bisector_transversal_length`: derivation of
  `2 * d ^ 2 = a ^ 2 + b ^ 2` and `d = Real.sqrt ((a ^ 2 + b ^ 2) / 2)` (eq. `eq-a`).
* `Papers.arxiv_2310_06997.exists_planar_trapezoid_bisector`: explicit construction in
  `EuclideanSpace ℝ (Fin 2)` of a trapezoid with bases `a, b > 0`, height `H > 0`, and
  area-bisecting parallel transversal of length `Real.sqrt ((a ^ 2 + b ^ 2) / 2)`.

## Source correspondence
* `Similarity.tex`, Section 6 (`Similarity in the SMT`, lines
  309–321), equation `\label{eq-a}`, Figure 5 (`\label{Figure5}`, right), and Susa Mathematical
  Texts No. 23 and No. 25.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2310_06997

open scoped Affine EuclideanGeometry

section Area

/-- Area of a trapezoid with parallel base lengths `base₁`, `base₂` and height `height`. -/
@[expose] noncomputable def trapezoidArea (base₁ base₂ height : ℝ) : ℝ :=
  (1 / 2) * (base₁ + base₂) * height

/-- Unapplied definitional equality for `trapezoidArea`. -/
theorem trapezoidArea_def :
    trapezoidArea = fun base₁ base₂ height ↦ (1 / 2) * (base₁ + base₂) * height := rfl

/-- Evaluation lemma for `trapezoidArea`. -/
@[simp] theorem trapezoidArea_apply (base₁ base₂ height : ℝ) :
    trapezoidArea base₁ base₂ height = (1 / 2) * (base₁ + base₂) * height := rfl

/-- Area of a triangle in the Euclidean plane `EuclideanSpace ℝ (Fin 2)` computed from the 2D
determinant of two edge vectors. -/
@[expose] noncomputable def planarTriangleArea (P Q R : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2) * |(Q 0 - P 0) * (R 1 - P 1) - (R 0 - P 0) * (Q 1 - P 1)|

/-- Unapplied definitional equality for `planarTriangleArea`. -/
theorem planarTriangleArea_def :
    planarTriangleArea = fun P Q R ↦
      (1 / 2) * |(Q 0 - P 0) * (R 1 - P 1) - (R 0 - P 0) * (Q 1 - P 1)| := rfl

/-- Evaluation lemma for `planarTriangleArea`. -/
@[simp] theorem planarTriangleArea_apply (P Q R : EuclideanSpace ℝ (Fin 2)) :
    planarTriangleArea P Q R =
      (1 / 2) * |(Q 0 - P 0) * (R 1 - P 1) - (R 0 - P 0) * (Q 1 - P 1)| := rfl

/-- A planar trapezoid `ABCD` with horizontal top base `AD` at height `H > 0` and bottom base
`BC` at height `0` decomposes along diagonal `BD` into two triangles `△ABD` and `△BCD` whose
areas sum to `trapezoidArea (D 0 - A 0) (C 0 - B 0) H`. -/
theorem trapezoidArea_eq_sum_planarTriangleArea {A B C D : EuclideanSpace ℝ (Fin 2)} {H : ℝ}
    (hH : 0 < H) (hAy : A 1 = H) (hDy : D 1 = H) (hBy : B 1 = 0) (hCy : C 1 = 0)
    (hAD : A 0 ≤ D 0) (hBC : B 0 ≤ C 0) :
    planarTriangleArea A B D + planarTriangleArea B C D =
      trapezoidArea (D 0 - A 0) (C 0 - B 0) H := by
  have h1 : (B 0 - A 0) * (D 1 - A 1) - (D 0 - A 0) * (B 1 - A 1) = (D 0 - A 0) * H := by
    rw [hAy, hDy, hBy]; ring
  have h2 : (C 0 - B 0) * (D 1 - B 1) - (D 0 - B 0) * (C 1 - B 1) = (C 0 - B 0) * H := by
    rw [hBy, hCy, hDy]; ring
  have hp1 : 0 ≤ (D 0 - A 0) * H := mul_nonneg (sub_nonneg.mpr hAD) hH.le
  have hp2 : 0 ≤ (C 0 - B 0) * H := mul_nonneg (sub_nonneg.mpr hBC) hH.le
  rw [planarTriangleArea_apply, planarTriangleArea_apply, h1, h2, abs_of_nonneg hp1,
    abs_of_nonneg hp2, trapezoidArea_apply]
  ring

/-- When a parallel transversal of length `d` at heights `h₁` (above) and `h₂` (below) satisfies
the similarity interpolation relation `(d - a) * h₂ = (b - d) * h₁`, the areas of the two
subtrapezoids sum to the area of the full trapezoid of height `h₁ + h₂`. -/
theorem trapezoidArea_add_of_interpolation {a b d h₁ h₂ : ℝ}
    (hsim : (d - a) * h₂ = (b - d) * h₁) :
    trapezoidArea a d h₁ + trapezoidArea d b h₂ = trapezoidArea a b (h₁ + h₂) := by
  simp only [trapezoidArea_apply]
  linarith

end Area

section PlanarHelpers

private lemma dist_eq_sub_of_snd_eq {P Q : EuclideanSpace ℝ (Fin 2)}
    (hy : P 1 = Q 1) (hx : P 0 ≤ Q 0) :
    dist P Q = Q 0 - P 0 := by
  have hsq : dist P Q ^ 2 = (Q 0 - P 0) ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [hy]
    ring
  nlinarith [dist_nonneg (x := P) (y := Q), sub_nonneg.mpr hx]

private lemma parallel_horizontal_lines {P Q R S : EuclideanSpace ℝ (Fin 2)}
    (hPQ : P 0 < Q 0) (hPQy : P 1 = Q 1) (hRS : R 0 < S 0) (hRSy : R 1 = S 1) :
    line[ℝ, P, Q] ∥ line[ℝ, R, S] := by
  have hPQ0 : Q 0 - P 0 ≠ 0 := sub_ne_zero.mpr hPQ.ne'
  have hRS0 : S 0 - R 0 ≠ 0 := sub_ne_zero.mpr hRS.ne'
  have hdir : R -ᵥ S = ((S 0 - R 0) / (Q 0 - P 0)) • (P -ᵥ Q) := by
    ext i
    fin_cases i
    · dsimp
      field_simp [hPQ0]
      ring
    · simp [hPQy, hRSy]
  refine AffineSubspace.parallel_iff_direction_eq_and_eq_bot_iff_eq_bot.mpr ⟨?_, ?_⟩
  · rw [direction_affineSpan, direction_affineSpan, vectorSpan_pair, vectorSpan_pair, hdir]
    refine Submodule.span_singleton_eq_span_singleton.mpr ?_
    exact ⟨Units.mk0 _ (div_ne_zero hRS0 hPQ0), rfl⟩
  · constructor
    · intro h
      have hP : P ∈ line[ℝ, P, Q] := left_mem_affineSpan_pair ℝ P Q
      rw [h] at hP
      exact False.elim (Set.notMem_empty P hP)
    · intro h
      have hR : R ∈ line[ℝ, R, S] := left_mem_affineSpan_pair ℝ R S
      rw [h] at hR
      exact False.elim (Set.notMem_empty R hR)

private lemma not_collinear_of_horizontal_line {O P Q : EuclideanSpace ℝ (Fin 2)} {y₀ : ℝ}
    (hPQ : P 0 < Q 0) (hPy : P 1 = y₀) (hQy : Q 1 = y₀) (hOy : O 1 ≠ y₀) :
    ¬Collinear ℝ ({O, P, Q} : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro hcol
  have hPQ_ne : P ≠ Q := fun h ↦ hPQ.ne (congrArg (fun X ↦ X 0) h)
  have hmem : O ∈ line[ℝ, P, Q] := by
    have hset : ({O, P, Q} : Set (EuclideanSpace ℝ (Fin 2))) = {P, Q, O} := by
      ext
      simp [or_left_comm, or_comm]
    rw [hset] at hcol
    exact hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hPQ_ne
  have hdir : O -ᵥ P ∈ (line[ℝ, P, Q]).direction :=
    AffineSubspace.vsub_mem_direction hmem (left_mem_affineSpan_pair ℝ P Q)
  rw [direction_affineSpan, vectorSpan_pair, Submodule.mem_span_singleton] at hdir
  obtain ⟨t, ht⟩ := hdir
  have hcoord : (t • (P -ᵥ Q)) 1 = (O -ᵥ P) 1 := congrArg (fun X ↦ X 1) ht
  simp only [vsub_eq_sub, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hPy, hQy, sub_self,
    mul_zero] at hcoord
  exact hOy (sub_eq_zero.mp hcoord.symm)

private lemma sbtw_lineMap_of_snd {P E Q : EuclideanSpace ℝ (Fin 2)} {H h₁ h₂ : ℝ}
    (hH : 0 < H) (hPy : P 1 = H) (hQy : Q 1 = 0) (hEy : E 1 = h₂) (hh₁ : h₁ = H - h₂)
    (hPEQ : Sbtw ℝ P E Q) :
    E = AffineMap.lineMap P Q (h₁ / H) := by
  obtain ⟨t, _, hline⟩ := hPEQ.wbtw
  have ht1 : (AffineMap.lineMap P Q t) 1 = E 1 := congrArg (fun X ↦ X 1) hline
  simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    hPy, hQy, hEy, mul_zero, add_zero] at ht1
  have ht_eq : t = h₁ / H := by
    rw [eq_div_iff hH.ne', hh₁]
    linarith
  rw [← hline, ht_eq]

private lemma sbtw_of_lineMap {P Q : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hPQ : P ≠ Q) (ht0 : 0 < t) (ht1 : t < 1) :
    Sbtw ℝ P (AffineMap.lineMap P Q t) Q := by
  refine ⟨⟨t, ⟨ht0.le, ht1.le⟩, rfl⟩, ?_, ?_⟩
  · intro h
    rcases AffineMap.lineMap_eq_left_iff.mp h with h0 | h0
    · exact hPQ h0
    · exact ht0.ne' h0
  · intro h
    rcases AffineMap.lineMap_eq_right_iff.mp h with h0 | h0
    · exact hPQ h0
    · exact ht1.ne h0

private lemma dist_lineMap_left {O B : EuclideanSpace ℝ (Fin 2)} {s : ℝ} (hs : 0 < s) :
    dist O (AffineMap.lineMap O B s) = s * dist O B := by
  have hv : AffineMap.lineMap O B s -ᵥ O = s • (B -ᵥ O) :=
    AffineMap.lineMap_vsub_left O B s
  rw [dist_comm O (AffineMap.lineMap O B s), dist_eq_norm_vsub, hv, norm_smul,
    Real.norm_of_nonneg hs.le, dist_comm O B, dist_eq_norm_vsub]

private lemma transversal_fst_lt {A B C D E F : EuclideanSpace ℝ (Fin 2)} {H h₁ h₂ a b : ℝ}
    (hH : 0 < H) (ha : 0 < a) (hb : 0 < b) (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (hh₁H : h₁ = H - h₂)
    (ha_eq : a = D 0 - A 0) (hb_eq : b = C 0 - B 0)
    (hE : E = AffineMap.lineMap A B (h₁ / H)) (hF : F = AffineMap.lineMap D C (h₁ / H)) :
    E 0 < F 0 := by
  have hEx0 : E 0 = (1 - h₁ / H) * A 0 + (h₁ / H) * B 0 := by
    simpa [AffineMap.lineMap_apply_module] using congrArg (fun X ↦ X 0) hE
  have hFx0 : F 0 = (1 - h₁ / H) * D 0 + (h₁ / H) * C 0 := by
    simpa [AffineMap.lineMap_apply_module] using congrArg (fun X ↦ X 0) hF
  have h1sub : 1 - h₁ / H = h₂ / H := by rw [hh₁H]; field_simp [hH.ne']; ring
  have hdiff : F 0 - E 0 = (h₂ * a + h₁ * b) / H := by
    rw [hFx0, hEx0, h1sub, ha_eq, hb_eq]
    field_simp [hH.ne']
    ring
  have hnum : 0 < h₂ * a + h₁ * b := add_pos (mul_pos hh₂ ha) (mul_pos hh₁ hb)
  linarith [div_pos hnum hH]

end PlanarHelpers

section TransversalTheorem

/-- Height-interpolation relation `(d - a) * h₂ = (b - d) * h₁` for a horizontal transversal `EF`
of length `d` dividing a planar trapezoid `ABCD` of height `H = h₁ + h₂` with parallel horizontal
bases `AD` (top, length `a`) and `BC` (bottom, length `b`). When `a ≠ b`, the proof extends the
non-parallel legs `AB` and `DC` to their intersection apex and applies
`EuclideanGeometry.triangle_transversal_similar`. -/
theorem trapezoid_transversal_height_interpolation
    {A B C D E F : EuclideanSpace ℝ (Fin 2)} {H h₁ h₂ a b d : ℝ}
    (hH : 0 < H) (hAy : A 1 = H) (hDy : D 1 = H) (hBy : B 1 = 0) (hCy : C 1 = 0)
    (hADx : A 0 < D 0) (hBCx : B 0 < C 0)
    (ha : a = dist A D) (hb : b = dist B C)
    (hE : Sbtw ℝ A E B) (hF : Sbtw ℝ D F C)
    (hEy : E 1 = h₂) (hFy : F 1 = h₂) (hh₂ : 0 < h₂) (hh₂H : h₂ < H) (hh₁ : h₁ = H - h₂)
    (hd : d = dist E F) :
    (d - a) * h₂ = (b - d) * h₁ := by
  have ha_eq : a = D 0 - A 0 := ha.trans (dist_eq_sub_of_snd_eq (hAy.trans hDy.symm) hADx.le)
  have hb_eq : b = C 0 - B 0 := hb.trans (dist_eq_sub_of_snd_eq (hBy.trans hCy.symm) hBCx.le)
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  have hh₁_pos : 0 < h₁ := by linarith
  have hE_line : E = AffineMap.lineMap A B (h₁ / H) := sbtw_lineMap_of_snd hH hAy hBy hEy hh₁ hE
  have hF_line : F = AffineMap.lineMap D C (h₁ / H) := sbtw_lineMap_of_snd hH hDy hCy hFy hh₁ hF
  have hEFx : E 0 < F 0 := transversal_fst_lt hH ha_pos hb_pos hh₁_pos hh₂ hh₁ ha_eq hb_eq
    hE_line hF_line
  have hd_pos : 0 < d := by
    rw [hd, dist_eq_sub_of_snd_eq (hEy.trans hFy.symm) hEFx.le]
    linarith
  rcases lt_trichotomy a b with hab | hab | hba
  · -- Case `a < b`: extend legs `AB` and `DC` upward to apex `O` above `AD`.
    have hba0 : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
    have hab0 : a - b ≠ 0 := sub_ne_zero.mpr hab.ne
    let O : EuclideanSpace ℝ (Fin 2) := AffineMap.lineMap A B (a / (a - b))
    have hOy : O 1 = b * H / (b - a) := by
      dsimp [O]
      simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        hAy, hBy, mul_zero, add_zero]
      field_simp [hab0, hba0]
      ring
    have hOy_ne : O 1 ≠ 0 := by
      rw [hOy]
      exact div_ne_zero (mul_ne_zero hb_pos.ne' hH.ne') hba0
    have hOB_ne : O ≠ B := fun h ↦ hOy_ne (by rw [congrArg (fun X ↦ X 1) h, hBy])
    have hA_OB : A = AffineMap.lineMap O B (a / b) := by
      ext i
      fin_cases i <;>
        · dsimp [O]
          simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            hAy, hBy, mul_zero, add_zero]
          field_simp [hb_pos.ne', hab0]
          ring
    have hD_OC : D = AffineMap.lineMap O C (a / b) := by
      have hD0 : D 0 = A 0 + a := by linarith
      have hC0 : C 0 = B 0 + b := by linarith
      ext i
      fin_cases i
      · dsimp [O]
        simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [hD0, hC0]
        field_simp [hb_pos.ne', hab0]
        ring
      · dsimp [O]
        simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          hAy, hBy, hDy, hCy, mul_zero, add_zero]
        field_simp [hb_pos.ne', hab0]
        ring
    let s : ℝ := (a * h₂ + b * h₁) / (b * H)
    have hs_pos : 0 < s :=
      div_pos (add_pos (mul_pos ha_pos hh₂) (mul_pos hb_pos hh₁_pos)) (mul_pos hb_pos hH)
    have hs_comb : (1 - h₁ / H) * (a / b) + h₁ / H = s := by
      have hH_sub : H - h₁ = h₂ := by linarith
      dsimp [s]
      field_simp [hb_pos.ne', hH.ne']
      rw [hH_sub]
      ring
    have hE_OB : E = AffineMap.lineMap O B s := by
      rw [hE_line, hA_OB, ← hs_comb]
      ext i
      simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hF_OC : F = AffineMap.lineMap O C s := by
      rw [hF_line, hD_OC, ← hs_comb]
      ext i
      simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hnc : ¬Collinear ℝ ({O, B, C} : Set (EuclideanSpace ℝ (Fin 2))) :=
      not_collinear_of_horizontal_line hBCx hBy hCy hOy_ne
    have hpar : line[ℝ, E, F] ∥ line[ℝ, B, C] :=
      parallel_horizontal_lines hEFx (hEy.trans hFy.symm) hBCx (hBy.trans hCy.symm)
    have hsim_ratio := (EuclideanGeometry.triangle_transversal_similar hnc
      (hE_OB ▸ AffineMap.lineMap_mem_affineSpan_pair s O B)
      (hF_OC ▸ AffineMap.lineMap_mem_affineSpan_pair s O C) hpar).2.2
    have hdOE : dist O E = s * dist O B := by
      rw [hE_OB, dist_lineMap_left hs_pos]
    have hdOB_ne : dist O B ≠ 0 := dist_ne_zero.mpr hOB_ne
    rw [hdOE, mul_div_cancel_right₀ s hdOB_ne, ← hd, ← hb] at hsim_ratio
    dsimp [s] at hsim_ratio
    have hcross : (a * h₂ + b * h₁) * b = d * (b * H) :=
      (div_eq_div_iff (mul_ne_zero hb_pos.ne' hH.ne') hb_pos.ne').mp hsim_ratio
    have hH_sum : H = h₁ + h₂ := by linarith
    have hlin : a * h₂ + b * h₁ = d * (h₁ + h₂) := by
      apply mul_right_cancel₀ hb_pos.ne'
      calc
        (a * h₂ + b * h₁) * b = d * (b * H) := hcross
        _ = d * (h₁ + h₂) * b := by rw [hH_sum]; ring
    linarith
  · -- Case `a = b`: parallelogram, so `d = a = b`.
    have hEx0 : E 0 = (1 - h₁ / H) * A 0 + (h₁ / H) * B 0 := by
      simpa [AffineMap.lineMap_apply_module] using congrArg (fun X ↦ X 0) hE_line
    have hFx0 : F 0 = (1 - h₁ / H) * D 0 + (h₁ / H) * C 0 := by
      simpa [AffineMap.lineMap_apply_module] using congrArg (fun X ↦ X 0) hF_line
    have hd_eq : d = a := by
      rw [hd, dist_eq_sub_of_snd_eq (hEy.trans hFy.symm) hEFx.le, hFx0, hEx0]
      have hD0 : D 0 = A 0 + a := by linarith
      have hC0 : C 0 = B 0 + b := by linarith
      rw [hD0, hC0, hab]
      field_simp [hH.ne']
      ring
    rw [hd_eq, hab]
    ring
  · -- Case `b < a`: extend legs `BA` and `CD` downward to apex `O` below `BC`.
    have hab0 : a - b ≠ 0 := sub_ne_zero.mpr hba.ne'
    have hba0 : b - a ≠ 0 := sub_ne_zero.mpr hba.ne
    let O : EuclideanSpace ℝ (Fin 2) := AffineMap.lineMap B A (b / (b - a))
    have hOy : O 1 = b * H / (b - a) := by
      dsimp [O]
      simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        hAy, hBy]
      ring
    have hOy_ne : O 1 ≠ H := by
      rw [hOy, ne_eq, div_eq_iff hba0]
      intro h
      have : a * H = 0 := by linarith
      exact mul_ne_zero ha_pos.ne' hH.ne' this
    have hOA_ne : O ≠ A := fun h ↦ hOy_ne (by rw [congrArg (fun X ↦ X 1) h, hAy])
    have hB_OA : B = AffineMap.lineMap O A (b / a) := by
      ext i
      fin_cases i <;>
        · dsimp [O]
          simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            hAy, hBy]
          field_simp [ha_pos.ne', hba0]
          ring
    have hC_OD : C = AffineMap.lineMap O D (b / a) := by
      have hD0 : D 0 = A 0 + a := by linarith
      have hC0 : C 0 = B 0 + b := by linarith
      ext i
      fin_cases i
      · dsimp [O]
        simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [hD0, hC0]
        field_simp [ha_pos.ne', hba0]
        ring
      · dsimp [O]
        simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          hAy, hBy, hDy, hCy]
        field_simp [ha_pos.ne', hba0]
        ring
    let s' : ℝ := (a * h₂ + b * h₁) / (a * H)
    have hs'_pos : 0 < s' :=
      div_pos (add_pos (mul_pos ha_pos hh₂) (mul_pos hb_pos hh₁_pos)) (mul_pos ha_pos hH)
    have hs'_comb : (1 - h₁ / H) + (h₁ / H) * (b / a) = s' := by
      have hH_sub : H - h₁ = h₂ := by linarith
      dsimp [s']
      field_simp [ha_pos.ne', hH.ne']
      rw [hH_sub]
      ring
    have hE_OA : E = AffineMap.lineMap O A s' := by
      rw [hE_line, hB_OA, ← hs'_comb]
      ext i
      simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hF_OD : F = AffineMap.lineMap O D s' := by
      rw [hF_line, hC_OD, ← hs'_comb]
      ext i
      simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hnc : ¬Collinear ℝ ({O, A, D} : Set (EuclideanSpace ℝ (Fin 2))) :=
      not_collinear_of_horizontal_line hADx hAy hDy hOy_ne
    have hpar : line[ℝ, E, F] ∥ line[ℝ, A, D] :=
      parallel_horizontal_lines hEFx (hEy.trans hFy.symm) hADx (hAy.trans hDy.symm)
    have hsim_ratio := (EuclideanGeometry.triangle_transversal_similar hnc
      (hE_OA ▸ AffineMap.lineMap_mem_affineSpan_pair s' O A)
      (hF_OD ▸ AffineMap.lineMap_mem_affineSpan_pair s' O D) hpar).2.2
    have hdOE : dist O E = s' * dist O A := by rw [hE_OA, dist_lineMap_left hs'_pos]
    have hdOA_ne : dist O A ≠ 0 := dist_ne_zero.mpr hOA_ne
    rw [hdOE, mul_div_cancel_right₀ s' hdOA_ne, ← hd, ← ha] at hsim_ratio
    dsimp [s'] at hsim_ratio
    have hcross : (a * h₂ + b * h₁) * a = d * (a * H) :=
      (div_eq_div_iff (mul_ne_zero ha_pos.ne' hH.ne') ha_pos.ne').mp hsim_ratio
    have hH_sum : H = h₁ + h₂ := by linarith
    have hlin : a * h₂ + b * h₁ = d * (h₁ + h₂) := by
      apply mul_right_cancel₀ ha_pos.ne'
      calc
        (a * h₂ + b * h₁) * a = d * (a * H) := hcross
        _ = d * (h₁ + h₂) * a := by rw [hH_sum]; ring
    linarith

/-- Pure algebraic-geometric consequence of triangle similarity and equal subtrapezoid areas:
if `(d - a) * h₂ = (b - d) * h₁` and `trapezoidArea a d h₁ = trapezoidArea d b h₂` with
`0 < d` and `0 < h₂`, then `2 * d ^ 2 = a ^ 2 + b ^ 2` and `d = Real.sqrt ((a ^ 2 + b ^ 2) / 2)`. -/
theorem trapezoid_bisector_formula_of_similarity {a b d h₁ h₂ : ℝ}
    (hd : 0 < d) (hh₂ : 0 < h₂)
    (hsim : (d - a) * h₂ = (b - d) * h₁)
    (harea : trapezoidArea a d h₁ = trapezoidArea d b h₂) :
    2 * d ^ 2 = a ^ 2 + b ^ 2 ∧ d = Real.sqrt ((a ^ 2 + b ^ 2) / 2) := by
  have harea_lin : (a + d) * h₁ = (d + b) * h₂ := by
    simp only [trapezoidArea_apply] at harea
    linarith
  have h1 : (b - d) * ((d + b) * h₂) = (b - d) * ((a + d) * h₁) := by rw [harea_lin]
  have h2 : (a + d) * ((d - a) * h₂) = (a + d) * ((b - d) * h₁) := by rw [hsim]
  have hmul : (2 * d ^ 2 - (a ^ 2 + b ^ 2)) * h₂ = 0 := by linarith
  have hsq : 2 * d ^ 2 = a ^ 2 + b ^ 2 := by
    have hzero := (mul_eq_zero.mp hmul).resolve_right hh₂.ne'
    linarith
  refine ⟨hsq, ?_⟩
  have hdiv : (a ^ 2 + b ^ 2) / 2 = d ^ 2 := by linarith
  rw [hdiv, Real.sqrt_sq hd.le]

/-- Main theorem on the area-bisecting parallel transversal of a trapezoid: if a transversal `EF`
parallel to the horizontal bases `AD` (length `a`) and `BC` (length `b`) of a planar trapezoid
`ABCD` divides it into two subtrapezoids with `trapezoidArea a d h₁ = trapezoidArea d b h₂`,
then `2 * d ^ 2 = a ^ 2 + b ^ 2` and `d = Real.sqrt ((a ^ 2 + b ^ 2) / 2)`. -/
theorem trapezoid_bisector_transversal_length
    {A B C D E F : EuclideanSpace ℝ (Fin 2)} {H h₁ h₂ a b d : ℝ}
    (hH : 0 < H) (hAy : A 1 = H) (hDy : D 1 = H) (hBy : B 1 = 0) (hCy : C 1 = 0)
    (hADx : A 0 < D 0) (hBCx : B 0 < C 0)
    (ha : a = dist A D) (hb : b = dist B C)
    (hE : Sbtw ℝ A E B) (hF : Sbtw ℝ D F C)
    (hEy : E 1 = h₂) (hFy : F 1 = h₂) (hh₂ : 0 < h₂) (hh₂H : h₂ < H) (hh₁ : h₁ = H - h₂)
    (hd : d = dist E F)
    (harea : trapezoidArea a d h₁ = trapezoidArea d b h₂) :
    2 * d ^ 2 = a ^ 2 + b ^ 2 ∧ d = Real.sqrt ((a ^ 2 + b ^ 2) / 2) := by
  have ha_eq : a = D 0 - A 0 := ha.trans (dist_eq_sub_of_snd_eq (hAy.trans hDy.symm) hADx.le)
  have hb_eq : b = C 0 - B 0 := hb.trans (dist_eq_sub_of_snd_eq (hBy.trans hCy.symm) hBCx.le)
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  have hh₁_pos : 0 < h₁ := by linarith
  have hE_line : E = AffineMap.lineMap A B (h₁ / H) := sbtw_lineMap_of_snd hH hAy hBy hEy hh₁ hE
  have hF_line : F = AffineMap.lineMap D C (h₁ / H) := sbtw_lineMap_of_snd hH hDy hCy hFy hh₁ hF
  have hEFx : E 0 < F 0 := transversal_fst_lt hH ha_pos hb_pos hh₁_pos hh₂ hh₁ ha_eq hb_eq
    hE_line hF_line
  have hd_pos : 0 < d := by
    rw [hd, dist_eq_sub_of_snd_eq (hEy.trans hFy.symm) hEFx.le]
    linarith
  have hsim := trapezoid_transversal_height_interpolation hH hAy hDy hBy hCy hADx hBCx
    ha hb hE hF hEy hFy hh₂ hh₂H hh₁ hd
  exact trapezoid_bisector_formula_of_similarity hd_pos hh₂ hsim harea

/-- Explicit existence and instantiation in `EuclideanSpace ℝ (Fin 2)`: for any base lengths
`a > 0`, `b > 0` and height `H > 0`, there exists a planar trapezoid `ABCD` with bases `a, b` and
a parallel transversal `EF` at height `h₂ = H - h₁` that bisects the trapezoid's area and has
length `Real.sqrt ((a ^ 2 + b ^ 2) / 2)`. -/
theorem exists_planar_trapezoid_bisector {a b H : ℝ} (ha : 0 < a) (hb : 0 < b) (hH : 0 < H) :
    ∃ (A B C D E F : EuclideanSpace ℝ (Fin 2)) (h₁ h₂ : ℝ),
      A 1 = H ∧ D 1 = H ∧ B 1 = 0 ∧ C 1 = 0 ∧
      A 0 < D 0 ∧ B 0 < C 0 ∧
      a = dist A D ∧ b = dist B C ∧
      line[ℝ, A, D] ∥ line[ℝ, B, C] ∧ line[ℝ, E, F] ∥ line[ℝ, B, C] ∧
      Sbtw ℝ A E B ∧ Sbtw ℝ D F C ∧
      E 1 = h₂ ∧ F 1 = h₂ ∧ 0 < h₂ ∧ h₂ < H ∧ h₁ = H - h₂ ∧
      trapezoidArea a (dist E F) h₁ = trapezoidArea (dist E F) b h₂ ∧
      dist E F = Real.sqrt ((a ^ 2 + b ^ 2) / 2) := by
  let d : ℝ := Real.sqrt ((a ^ 2 + b ^ 2) / 2)
  have hd_sq : d ^ 2 = (a ^ 2 + b ^ 2) / 2 := Real.sq_sqrt (by positivity)
  have hd_pos : 0 < d := Real.sqrt_pos.mpr (by positivity)
  let h₁ : ℝ := if a = b then H / 2 else H * (d - a) / (b - a)
  let h₂ : ℝ := H - h₁
  have hbounds : 0 < h₁ ∧ h₁ < H ∧ (d - a) * h₂ = (b - d) * h₁ := by
    by_cases hab : a = b
    · have hh1_eq : h₁ = H / 2 := ite_eq_left_iff.mpr fun h ↦ absurd hab h
      have hd_eq : d = a := by subst hab; nlinarith
      dsimp [h₂]
      rw [hh1_eq]
      refine ⟨by linarith, by linarith, ?_⟩
      rw [hd_eq, hab]
      ring
    · have hba0 : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
      have hh1_eq : h₁ = H * (d - a) / (b - a) := ite_eq_right_iff.mpr fun h ↦ absurd h hab
      dsimp [h₂]
      rw [hh1_eq]
      rcases lt_trichotomy a b with hlt | heq | hgt
      · have hba_pos : 0 < b - a := sub_pos.mpr hlt
        have hda_pos : 0 < d - a := by nlinarith
        have hbd_pos : 0 < b - d := by nlinarith
        refine ⟨div_pos (mul_pos hH hda_pos) hba_pos, ?_, ?_⟩
        · rw [div_lt_iff₀ hba_pos]
          nlinarith
        · field_simp [hba0]
          ring
      · exact False.elim (hab heq)
      · have hab_pos : 0 < a - b := sub_pos.mpr hgt
        have had_pos : 0 < a - d := by nlinarith
        have hdb_pos : 0 < d - b := by nlinarith
        have hnum_neg : H * (d - a) < 0 := mul_neg_of_pos_of_neg hH (by linarith)
        have hden_neg : b - a < 0 := by linarith
        refine ⟨div_pos_of_neg_of_neg hnum_neg hden_neg, ?_, ?_⟩
        · rw [div_lt_iff_of_neg hden_neg]
          nlinarith
        · field_simp [hba0]
          ring
  obtain ⟨hh₁_pos, hh₁_lt, hsim_h⟩ := hbounds
  have hh₂_pos : 0 < h₂ := by dsimp [h₂]; linarith
  have hh₂_lt : h₂ < H := by dsimp [h₂]; linarith
  let A : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, H]
  let D : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a, H]
  let B : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let C : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![b, 0]
  let E : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, h₂]
  let F : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![d, h₂]
  have hAy : A 1 = H := by simp [A]
  have hDy : D 1 = H := by simp [D]
  have hBy : B 1 = 0 := by simp [B]
  have hCy : C 1 = 0 := by simp [C]
  have hEy : E 1 = h₂ := by simp [E]
  have hFy : F 1 = h₂ := by simp [F]
  have hADx : A 0 < D 0 := by simp [A, D, ha]
  have hBCx : B 0 < C 0 := by simp [B, C, hb]
  have hEFx : E 0 < F 0 := by simp [E, F, hd_pos]
  have ha_dist : a = dist A D := by
    rw [dist_eq_sub_of_snd_eq (hAy.trans hDy.symm) hADx.le]; simp [A, D]
  have hb_dist : b = dist B C := by
    rw [dist_eq_sub_of_snd_eq (hBy.trans hCy.symm) hBCx.le]; simp [B, C]
  have hd_dist : dist E F = d := by
    rw [dist_eq_sub_of_snd_eq (hEy.trans hFy.symm) hEFx.le]; simp [E, F]
  have ht0 : 0 < h₁ / H := div_pos hh₁_pos hH
  have ht1 : h₁ / H < 1 := (div_lt_one hH).mpr hh₁_lt
  have hAB_ne : A ≠ B := fun h ↦ hH.ne' (by simpa [A, B] using congrArg (fun X ↦ X 1) h)
  have hDC_ne : D ≠ C := fun h ↦ hH.ne' (by simpa [D, C] using congrArg (fun X ↦ X 1) h)
  have h1sub : 1 - h₁ / H = h₂ / H := by dsimp [h₂]; field_simp [hH.ne']
  have hE_eq : E = AffineMap.lineMap A B (h₁ / H) := by
    ext i
    fin_cases i
    · simp [A, B, E, AffineMap.lineMap_apply_module]
    · simp only [A, B, E, AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul]
      dsimp [h₂]; field_simp [hH.ne']; ring
  have hF_eq : F = AffineMap.lineMap D C (h₁ / H) := by
    have hsum_h : h₁ + h₂ = H := by dsimp [h₂]; ring
    have hnum_eq : h₂ * a + h₁ * b = d * H := by linarith
    ext i
    fin_cases i
    · simp only [D, C, F, AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul]
      rw [h1sub]
      calc
        d = d * H / H := by field_simp [hH.ne']
        _ = (h₂ * a + h₁ * b) / H := by rw [hnum_eq]
        _ = h₂ / H * a + h₁ / H * b := by ring
    · simp only [D, C, F, AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul]
      dsimp [h₂]; field_simp [hH.ne']; ring
  have harea_eq : trapezoidArea a d h₁ = trapezoidArea d b h₂ := by
    simp only [trapezoidArea_apply]
    have hsq_diff : d ^ 2 - a ^ 2 = b ^ 2 - d ^ 2 := by linarith
    by_cases hab : a = b
    · have hh1_eq : h₁ = H / 2 := ite_eq_left_iff.mpr fun h ↦ absurd hab h
      have hd_eq : d = a := by subst hab; nlinarith
      dsimp [h₂]; rw [hh1_eq, hd_eq, hab]; ring
    · have hba0 : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
      have hh1_eq : h₁ = H * (d - a) / (b - a) := ite_eq_right_iff.mpr fun h ↦ absurd h hab
      dsimp [h₂]; rw [hh1_eq]; field_simp [hba0]; nlinarith [hsq_diff]
  refine ⟨A, B, C, D, E, F, h₁, h₂, hAy, hDy, hBy, hCy, hADx, hBCx, ha_dist, hb_dist,
    parallel_horizontal_lines hADx (hAy.trans hDy.symm) hBCx (hBy.trans hCy.symm),
    parallel_horizontal_lines hEFx (hEy.trans hFy.symm) hBCx (hBy.trans hCy.symm),
    hE_eq ▸ sbtw_of_lineMap hAB_ne ht0 ht1, hF_eq ▸ sbtw_of_lineMap hDC_ne ht0 ht1,
    hEy, hFy, hh₂_pos, hh₂_lt, by dsimp [h₂]; ring, ?_, hd_dist⟩
  rw [hd_dist]
  exact harea_eq

end TransversalTheorem

end Papers.arxiv_2310_06997
