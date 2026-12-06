module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giorgi Khimshiashvili, Dirk Siersma, "Hooke
   and Coulomn Energy of Tripod Spiders", arXiv:2301.09314 (v1),
   https://arxiv.org/abs/2301.09314. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_09314.SpiderMorse
public import TauCeti.Geometry.Manifold.Morse.EulerCharacteristic
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Surface
public import TauCeti.AlgebraicTopology.Singular.SurfaceGenus
public import TauCeti.AlgebraicTopology.Singular.BettiNumber
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Data.Set.Card.Arithmetic
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Geometry.Manifold.Morse.CWModel
import TauCeti.Geometry.Manifold.Morse.Hessian

/-!
# Proposition 3 Critical Counts, Euler Characteristic, and Genus (`arXiv:2301.09314v1`)

This module completes the Morse analysis of the 2-leg corner maxima (index `2`) and deduces
Section 2.5 Proposition 3 (`8` minima, `36` boundary saddles, `6` corner maxima), Euler
characteristic `-22`, rational Betti numbers `(1, 24, 1, 0, ...)`, and genus `12` for the 3-leg
spider configuration space $\mathcal{C}$ from Giorgi Khimshiashvili and Dirk Siersma, *"Hooke and
Coulomb Energy of Tripod Spiders"* (`arXiv:2301.09314v1`, `Spider3Leg_Jan12.tex`, lines 233–265).

## Main declarations

- `Papers.arxiv_2301_09314.spiderHookeEnergy_corner_morse`: exact index-`2` nondegeneracy on the
  3 outer corner strata.
- `Papers.arxiv_2301_09314.isMorse_spiderHookeEnergy`: `spiderHookeEnergy` is a Morse function
  on `SpiderConfiguration` under `IsProposition3Spider`.
- `Papers.arxiv_2301_09314.criticalCount_spiderHookeEnergy_zero` (`8`),
  `Papers.arxiv_2301_09314.criticalCount_spiderHookeEnergy_one` (`36`),
  `Papers.arxiv_2301_09314.criticalCount_spiderHookeEnergy_two` (`6`),
  `Papers.arxiv_2301_09314.criticalCount_spiderHookeEnergy_of_three_le` (`0`),
  `Papers.arxiv_2301_09314.totalCriticalCount_spiderHookeEnergy` (`50`): Proposition 3 critical
  point counts.
- `Papers.arxiv_2301_09314.finiteCWType_spiderConfiguration`,
  `Papers.arxiv_2301_09314.eulerChar_spiderConfiguration` (`-22`),
  `Papers.arxiv_2301_09314.bettiNumber_spiderConfiguration_zero` (`1`),
  `Papers.arxiv_2301_09314.bettiNumber_spiderConfiguration_one` (`24`),
  `Papers.arxiv_2301_09314.bettiNumber_spiderConfiguration_two` (`1`),
  `Papers.arxiv_2301_09314.bettiNumber_spiderConfiguration_of_three_le` (`0`),
  `Papers.arxiv_2301_09314.surfaceGenus_spiderConfiguration` (`12`): Euler characteristic,
  rational Betti numbers, and genus of $\mathcal{C}$.
- `Papers.arxiv_2301_09314.prop3_witness`: full unconditional instantiation on the rational
  witness `example_isProposition3Spider`.

## Source correspondence

- Section 2.5 (`Spider3Leg_Jan12.tex`, lines 233–265, Proposition 3): Euler characteristic $-22$,
  genus $12$, and Morse classification $(8, 36, 6)$ of `spiderHookeEnergy` on $\mathcal{C}$.

## Formalization Notes

None.
-/

public section

open Filter Function Metric Set Topology CategoryTheory AlgebraicTopology Module
open scoped RealInnerProductSpace ContDiff Manifold

namespace Papers.arxiv_2301_09314

/-! ### Section 1: 2-Leg Corner Stratum Critical Points (Maxima, Index 2) -/

section CornerStratum

private lemma negDef_max_2d {g : Plane → ℝ} (hg : ContDiffAt ℝ 2 g 0)
    (hcrit : fderiv ℝ g 0 = 0)
    (hneg : ∀ v : Plane, v ≠ 0 → fderiv ℝ (fderiv ℝ g) 0 v v < 0) :
    TauCeti.IsNondegenerateCriticalPoint g 0 ∧ TauCeti.morseIndex g 0 = 2 := by
  have hsep : (fderiv ℝ (fderiv ℝ g) 0).toBilinForm.SeparatingLeft := by
    intro v hv
    by_contra hv0
    have h0 : fderiv ℝ (fderiv ℝ g) 0 v v = 0 := by
      have h := hv v
      simpa only [ContinuousLinearMap.toBilinForm_apply] using h
    linarith [hneg v hv0]
  have hnd := TauCeti.isNondegenerateCriticalPoint_iff_separatingLeft.mpr ⟨hg, hcrit, hsep⟩
  have hpos : (-TauCeti.hessianQuadraticForm g 0).PosDef := fun v hv ↦ by
    rw [neg_apply, TauCeti.hessianQuadraticForm_apply]
    exact neg_pos.mpr (hneg v hv)
  have hidx := TauCeti.neg_hessianQuadraticForm_posDef_iff_morseIndex_eq_finrank.mp hpos
  rw [finrank_euclideanSpace_fin] at hidx
  exact ⟨hnd, hidx⟩

private lemma ne_inner_boundary_of_two_legs {P Q X : Plane} {rP Rq rq : ℝ}
    (hdisj : rP + rq < dist P Q) (hin : dist P Q + rP < Rq) (hXP : dist X P = rP) :
    ¬(dist X Q = rq ∨ dist X Q = Rq) := by
  rintro (h | h)
  · have ht := dist_triangle P X Q
    rw [dist_comm P X, hXP, h] at ht
    linarith
  · have ht := dist_triangle X P Q
    rw [hXP] at ht
    linarith

private lemma cornerLeg12_plane_morse {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (h : IsProposition3Spider A B C a₁ b₁ a₂ b₂ a₃ b₃)
    (c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)
    (h1 : EuclideanGeometry.planarCross (c.X - A) (c.P - A) = 0)
    (h2 : EuclideanGeometry.planarCross (c.X - B) (c.Q - B) = 0)
    (h3 : EuclideanGeometry.planarCross (c.X - C) (c.R - C) ≠ 0) :
    let : Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) := ⟨c⟩
    let u₁ := a₁⁻¹ • (c.P - A)
    let u₂ := a₂⁻¹ • (c.Q - B)
    let σ₁₂ := crossSignBool (EuclideanGeometry.planarCross (c.Q - c.P) (c.X - c.P))
    let s₃ := crossSignBool (EuclideanGeometry.planarCross (c.X - C) (c.R - C))
    ∃ hu₁ : ‖u₁‖ = 1, ∃ hu₂ : ‖u₂‖ = 1,
      let e := cornerLeg12Chart A B C h.a₁_pos h.b₁_pos h.a₂_pos h.b₂_pos
        h.a₃_pos.le h.b₃_pos.le u₁ hu₁ u₂ hu₂ σ₁₂ s₃
      c ∈ e.source ∧
      c.X = cornerAB A B C a₁ b₁ a₂ b₂ a₃ b₃ ∧
      fderiv ℝ (hookeEnergy A B C ∘ cornerProj A B u₁ u₂ a₁ b₁ a₂ b₂ σ₁₂ (xor σ₁₂ s₃))
        (e c) = 0 ∧
      TauCeti.IsNondegenerateCriticalPoint
        (hookeEnergy A B C ∘ cornerProj A B u₁ u₂ a₁ b₁ a₂ b₂ σ₁₂ (xor σ₁₂ s₃)) (e c) ∧
      TauCeti.morseIndex
        (hookeEnergy A B C ∘ cornerProj A B u₁ u₂ a₁ b₁ a₂ b₂ σ₁₂ (xor σ₁₂ s₃)) (e c) = 2 := by
  let : Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) := ⟨c⟩
  have h1b := boundary_of_planarCross_eq_zero c.dist_P_A c.dist_X_P h1
  have h2b := boundary_of_planarCross_eq_zero c.dist_Q_B c.dist_X_Q h2
  have hcW : c.X ∈ threeHoleWorkspace A B C (a₁ + b₁) (a₂ + b₂) (a₃ + b₃)
      |a₁ - b₁| |a₂ - b₂| |a₃ - b₃| := by
    rw [← range_spiderProj_eq_threeHoleWorkspace h.a₁_pos.le h.b₁_pos.le h.a₂_pos.le h.b₂_pos.le
      h.a₃_pos.le h.b₃_pos.le h.a₁_ne_b₁ h.a₂_ne_b₂ h.a₃_ne_b₃]
    exact ⟨c, spiderProj_def c⟩
  have hXA : dist c.X A = a₁ + b₁ := by
    rcases h1b with h1' | h1'
    · exact absurd h2b (ne_inner_boundary_of_two_legs h.disjoint_AB h.hole_A_in_B h1')
    · exact h1'
  have hXB : dist c.X B = a₂ + b₂ := by
    rcases h2b with h2' | h2'
    · exact absurd h1b (ne_inner_boundary_of_two_legs
        (by rw [add_comm, dist_comm]; exact h.disjoint_AB) h.hole_B_in_A h2')
    · exact h2'
  have hcK : c.X = cornerAB A B C a₁ b₁ a₂ b₂ a₃ b₃ :=
    eq_cornerAB_of_mem_workspace h hcW hXA hXB
  have hgen := h.isGenericSpider
  have htrans := hgen.transverse_AB c.X hcW h1b h2b
  have hQPX := corner_cross_ne_zero_of_transverse h.a₁_pos h.b₁_pos h.a₁_ne_b₁
    h.a₂_pos h.b₂_pos h.a₂_ne_b₂ c.dist_P_A c.dist_X_P c.dist_Q_B c.dist_X_Q h1b h2b htrans
  have hPQ := annulus_strict_of_planarCross_ne_zero (B := c.P) (X := c.Q) (Q := c.X)
    c.dist_X_P (dist_comm c.Q c.X ▸ c.dist_X_Q) hQPX
  rw [dist_comm c.Q c.P] at hPQ
  let u₁ := a₁⁻¹ • (c.P - A)
  let u₂ := a₂⁻¹ • (c.Q - B)
  obtain ⟨hu₁, hPA, hdirs₁⟩ :=
    fold_unit_dir_of_boundary h.a₁_pos h.b₁_pos c.dist_P_A c.dist_X_P h1b
  obtain ⟨hu₂, hQB, hdirs₂⟩ :=
    fold_unit_dir_of_boundary h.a₂_pos h.b₂_pos c.dist_Q_B c.dist_X_Q h2b
  have hXP : c.X - c.P = b₁ • u₁ := by
    rcases hdirs₁ with ⟨_, heq⟩ | ⟨habs, _⟩
    · exact heq
    · exfalso
      have : (a₁ - b₁) ^ 2 = (a₁ + b₁) ^ 2 := by rw [← sq_abs, ← habs, hXA]
      nlinarith [h.a₁_pos, h.b₁_pos]
  have hXQ : c.X - c.Q = b₂ • u₂ := by
    rcases hdirs₂ with ⟨_, heq⟩ | ⟨habs, _⟩
    · exact heq
    · exfalso
      have : (a₂ - b₂) ^ 2 = (a₂ + b₂) ^ 2 := by rw [← sq_abs, ← habs, hXB]
      nlinarith [h.a₂_pos, h.b₂_pos]
  have hP_eq : c.P = A + a₁ • u₁ := by rw [← hPA]; abel
  have hQ_eq : c.Q = B + a₂ • u₂ := by rw [← hQB]; abel
  let σ₁₂ := crossSignBool (EuclideanGeometry.planarCross (c.Q - c.P) (c.X - c.P))
  let s₃ := crossSignBool (EuclideanGeometry.planarCross (c.X - C) (c.R - C))
  let flip := xor σ₁₂ s₃
  have hc1 : 0 < ⟪c.P - A, u₁⟫ := by
    rw [hPA, real_inner_smul_left, real_inner_self_eq_norm_sq, hu₁, one_pow, mul_one]
    exact h.a₁_pos
  have hc2 : 0 < ⟪c.Q - B, u₂⟫ := by
    rw [hQB, real_inner_smul_left, real_inner_self_eq_norm_sq, hu₂, one_pow, mul_one]
    exact h.a₂_pos
  let e := cornerLeg12Chart A B C h.a₁_pos h.b₁_pos h.a₂_pos h.b₂_pos h.a₃_pos.le
    h.b₃_pos.le u₁ hu₁ u₂ hu₂ σ₁₂ s₃
  have hc_src : c ∈ e.source := by
    simp only [e, cornerLeg12Chart_source, Set.mem_ofPred_eq]
    exact ⟨hc1, hc2, hPQ.1, hPQ.2, mul_crossSignBool_pos hQPX, mul_crossSignBool_pos h3⟩
  have hec0 : e c = 0 := by
    have hp0 : ⟪c.P - A, EuclideanGeometry.rot90 u₁⟫ = 0 := by
      rw [hPA, real_inner_smul_left, EuclideanGeometry.inner_self_rot90, mul_zero]
    have hq0 : ⟪c.Q - B, EuclideanGeometry.rot90 u₂⟫ = 0 := by
      rw [hQB, real_inner_smul_left, EuclideanGeometry.inner_self_rot90, mul_zero]
    simp only [e, cornerLeg12Chart_apply, hp0, hq0, zero_smul, add_zero, orientReflect_zero]
  let φ := cornerProj A B u₁ u₂ a₁ b₁ a₂ b₂ σ₁₂ flip
  have hφ0 : φ 0 = c.X := by
    have hinv := congrArg spiderProj (e.left_inv hc_src)
    rw [hec0, spiderProj_def, spiderProj_def,
      cornerLeg12Chart_symm_X A B C h.a₁_pos h.b₁_pos h.a₂_pos h.b₂_pos h.a₃_pos.le
        h.b₃_pos.le u₁ hu₁ u₂ hu₂ σ₁₂ s₃ (hec0 ▸ e.map_source hc_src)] at hinv
    exact hinv
  have hlo : |b₁ - b₂| < dist (A + a₁ • u₁) (B + a₂ • u₂) := by
    rw [← hP_eq, ← hQ_eq]; exact hPQ.1
  have hhi : dist (A + a₁ • u₁) (B + a₂ • u₂) < b₁ + b₂ := by
    rw [← hP_eq, ← hQ_eq]; exact hPQ.2
  have hcr₁ : EuclideanGeometry.planarCross (φ 0 - A) (a₁ • u₁) = 0 := by
    rw [hφ0, ← hPA]; exact h1
  have hcr₂ : EuclideanGeometry.planarCross (φ 0 - B) (a₂ • u₂) = 0 := by
    rw [hφ0, ← hQB]; exact h2
  have hφ_cont : ContDiffAt ℝ ∞ φ 0 :=
    (cornerProj_setup A B u₁ u₂ h.b₁_pos.le h.b₂_pos.le σ₁₂ flip
      (by simpa using h.a₁_pos) (by simpa using h.a₂_pos)
      (by simpa [cornerP_zero h.a₁_pos.le, cornerQ_zero h.a₂_pos.le] using hlo)
      (by simpa [cornerP_zero h.a₁_pos.le, cornerQ_zero h.a₂_pos.le] using hhi)).2.2.1
  have hdφ0 : fderiv ℝ φ 0 = 0 :=
    fderiv_cornerProj_zero A B u₁ u₂ h.a₁_pos h.b₁_pos.le h.a₂_pos h.b₂_pos.le σ₁₂ flip
      hlo hhi hcr₁ hcr₂
  let g := hookeEnergy A B C ∘ φ
  have hg_cont : ContDiffAt ℝ 2 g 0 :=
    ((contDiff_hookeEnergy A B C).contDiffAt.comp 0 hφ_cont).of_le (by norm_num)
  have hdg0 : fderiv ℝ g 0 = 0 := by
    have hch := ((hasFDerivAt_hookeEnergy A B C (φ 0)).comp 0
      (hφ_cont.differentiableAt (by norm_num)).hasFDerivAt).fderiv
    rw [hch, hdφ0, ContinuousLinearMap.comp_zero]
  obtain ⟨lam₁, lam₂, hlam₁, hlam₂, hbar⟩ := cornerAB_centroid_barycentric h
  rw [← hcK] at hbar
  have hneg_hess : ∀ v : Plane, v ≠ 0 → fderiv ℝ (fderiv ℝ g) 0 v v < 0 := by
    intro v hv
    have hcomp := TauCeti.fderiv_fderiv_comp_apply
      ((contDiff_hookeEnergy A B C).contDiffAt.of_le (by norm_num))
      (hφ_cont.of_le (by norm_num)) v v
    rw [hdφ0] at hcomp
    simp only [zero_apply, map_zero, zero_add] at hcomp
    rw [hφ0, (hasFDerivAt_hookeEnergy A B C c.X).fderiv] at hcomp
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul] at hcomp
    have hsd := fderiv_fderiv_cornerProj_zero A B u₁ u₂ h.a₁_pos h.b₁_pos.le h.a₂_pos
      h.b₂_pos.le hu₁ hu₂ σ₁₂ flip hlo hhi hcr₁ hcr₂ v v
    change ⟪φ 0 - (A + a₁ • u₁), fderiv ℝ (fderiv ℝ φ) 0 v v⟫ =
        -(v 0 * v 0) * (1 + a₁⁻¹ * ⟪φ 0 - (A + a₁ • u₁), u₁⟫) ∧
      ⟪φ 0 - (B + a₂ • u₂), fderiv ℝ (fderiv ℝ φ) 0 v v⟫ =
        -(v 1 * v 1) * (1 + a₂⁻¹ * ⟪φ 0 - (B + a₂ • u₂), u₂⟫) at hsd
    rw [hφ0, ← hP_eq, ← hQ_eq] at hsd
    have hXP_u1 : ⟪c.X - c.P, u₁⟫ = b₁ := by
      rw [hXP, real_inner_smul_left, real_inner_self_eq_norm_sq, hu₁, one_pow, mul_one]
    have hXQ_u2 : ⟪c.X - c.Q, u₂⟫ = b₂ := by
      rw [hXQ, real_inner_smul_left, real_inner_self_eq_norm_sq, hu₂, one_pow, mul_one]
    have h1_eq : 1 + a₁⁻¹ * ⟪c.X - c.P, u₁⟫ = (a₁ + b₁) / a₁ := by
      rw [hXP_u1]; field_simp [h.a₁_pos.ne']
    have h2_eq : 1 + a₂⁻¹ * ⟪c.X - c.Q, u₂⟫ = (a₂ + b₂) / a₂ := by
      rw [hXQ_u2]; field_simp [h.a₂_pos.ne']
    rw [h1_eq] at hsd
    rw [h2_eq] at hsd
    have hAX : A - c.X = -((a₁ + b₁) / b₁) • (c.X - c.P) := by
      have hcXA : c.X - A = (a₁ + b₁) • u₁ := by
        calc
          c.X - A = (c.X - c.P) + (c.P - A) := by abel
          _ = b₁ • u₁ + a₁ • u₁ := congrArg₂ (· + ·) hXP hPA
          _ = (a₁ + b₁) • u₁ := by module
      have hmul : -((a₁ + b₁) / b₁) • (b₁ • u₁) = -((a₁ + b₁) • u₁) := by
        have hs : -((a₁ + b₁) / b₁) * b₁ = -(a₁ + b₁) := by field_simp [h.b₁_pos.ne']
        calc
          -((a₁ + b₁) / b₁) • (b₁ • u₁) = (-((a₁ + b₁) / b₁) * b₁) • u₁ :=
            smul_smul (-((a₁ + b₁) / b₁)) b₁ u₁
          _ = (-(a₁ + b₁)) • u₁ := congrArg (· • u₁) hs
          _ = -((a₁ + b₁) • u₁) := neg_smul _ _
      rw [hXP, hmul, ← hcXA]
      abel
    have hBX : B - c.X = -((a₂ + b₂) / b₂) • (c.X - c.Q) := by
      have hcXB : c.X - B = (a₂ + b₂) • u₂ := by
        calc
          c.X - B = (c.X - c.Q) + (c.Q - B) := by abel
          _ = b₂ • u₂ + a₂ • u₂ := congrArg₂ (· + ·) hXQ hQB
          _ = (a₂ + b₂) • u₂ := by module
      have hmul : -((a₂ + b₂) / b₂) • (b₂ • u₂) = -((a₂ + b₂) • u₂) := by
        have hs : -((a₂ + b₂) / b₂) * b₂ = -(a₂ + b₂) := by field_simp [h.b₂_pos.ne']
        calc
          -((a₂ + b₂) / b₂) • (b₂ • u₂) = (-((a₂ + b₂) / b₂) * b₂) • u₂ :=
            smul_smul (-((a₂ + b₂) / b₂)) b₂ u₂
          _ = (-(a₂ + b₂)) • u₂ := congrArg (· • u₂) hs
          _ = -((a₂ + b₂) • u₂) := neg_smul _ _
      rw [hXQ, hmul, ← hcXB]
      abel
    have hXZ_eq : c.X - centroid A B C =
        (lam₁ * ((a₁ + b₁) / b₁)) • (c.X - c.P) +
          (lam₂ * ((a₂ + b₂) / b₂)) • (c.X - c.Q) := by
      calc
        c.X - centroid A B C = -(centroid A B C - c.X) := by abel
        _ = -(lam₁ • (A - c.X) + lam₂ • (B - c.X)) := by rw [hbar]
        _ = (lam₁ * ((a₁ + b₁) / b₁)) • (c.X - c.P) +
            (lam₂ * ((a₂ + b₂) / b₂)) • (c.X - c.Q) := by
          rw [hAX, hBX, smul_smul, smul_smul]; module
    have hquad : fderiv ℝ (fderiv ℝ g) 0 v v =
        -(6 * lam₁ * ((a₁ + b₁) ^ 2 / (a₁ * b₁)) * (v 0) ^ 2 +
          6 * lam₂ * ((a₂ + b₂) ^ 2 / (a₂ * b₂)) * (v 1) ^ 2) := by
      rw [hcomp, hXZ_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        hsd.1, hsd.2]
      have ha₁ : a₁ ≠ 0 := h.a₁_pos.ne'
      have hb₁ : b₁ ≠ 0 := h.b₁_pos.ne'
      have ha₂ : a₂ ≠ 0 := h.a₂_pos.ne'
      have hb₂ : b₂ ≠ 0 := h.b₂_pos.ne'
      field_simp
      ring
    rw [hquad, neg_lt_zero]
    have hc₁ : 0 < 6 * lam₁ * ((a₁ + b₁) ^ 2 / (a₁ * b₁)) :=
      mul_pos (mul_pos (by norm_num) hlam₁)
        (div_pos (sq_pos_of_pos (add_pos h.a₁_pos h.b₁_pos)) (mul_pos h.a₁_pos h.b₁_pos))
    have hc₂ : 0 < 6 * lam₂ * ((a₂ + b₂) ^ 2 / (a₂ * b₂)) :=
      mul_pos (mul_pos (by norm_num) hlam₂)
        (div_pos (sq_pos_of_pos (add_pos h.a₂_pos h.b₂_pos)) (mul_pos h.a₂_pos h.b₂_pos))
    by_cases hv0 : v 0 = 0
    · have hv1 : v 1 ≠ 0 := fun h1' ↦ hv (by ext i; fin_cases i <;> assumption)
      have hpos2 : 0 < 6 * lam₂ * ((a₂ + b₂) ^ 2 / (a₂ * b₂)) * (v 1) ^ 2 :=
        mul_pos hc₂ (sq_pos_iff.mpr hv1)
      linarith [mul_nonneg hc₁.le (sq_nonneg (v 0))]
    · have hpos1 : 0 < 6 * lam₁ * ((a₁ + b₁) ^ 2 / (a₁ * b₁)) * (v 0) ^ 2 :=
        mul_pos hc₁ (sq_pos_iff.mpr hv0)
      linarith [mul_nonneg hc₂.le (sq_nonneg (v 1))]
  obtain ⟨hnd, hidx⟩ := negDef_max_2d hg_cont hdg0 hneg_hess
  refine ⟨hu₁, hu₂, hc_src, hcK, ?_, ?_, ?_⟩
  · change fderiv ℝ g (e c) = 0
    rw [hec0]
    exact hdg0
  · change TauCeti.IsNondegenerateCriticalPoint g (e c)
    rw [hec0]
    exact hnd
  · change TauCeti.morseIndex g (e c) = 2
    rw [hec0]
    exact hidx

private lemma cornerLeg12_morse {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (h : IsProposition3Spider A B C a₁ b₁ a₂ b₂ a₃ b₃)
    [Fact (IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃)]
    (c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)
    (h1 : EuclideanGeometry.planarCross (c.X - A) (c.P - A) = 0)
    (h2 : EuclideanGeometry.planarCross (c.X - B) (c.Q - B) = 0)
    (h3 : EuclideanGeometry.planarCross (c.X - C) (c.R - C) ≠ 0) :
    let f := spiderHookeEnergy A B C (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂)
      (a₃ := a₃) (b₃ := b₃)
    c.X = cornerPoint A B C a₁ b₁ a₂ b₂ a₃ b₃ 0 ∧
    c ∈ TauCeti.criticalPoints 𝓘(ℝ, Plane) f ∧
    TauCeti.IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, Plane) f c ∧
    TauCeti.manifoldMorseIndex 𝓘(ℝ, Plane) f c = 2 := by
  intro f
  let : Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) := ⟨c⟩
  obtain ⟨hu₁, hu₂, hc_src, hcK, hdg0, hnd_p, hidx_p⟩ :=
    cornerLeg12_plane_morse h c h1 h2 h3
  let u₁ := a₁⁻¹ • (c.P - A)
  let u₂ := a₂⁻¹ • (c.Q - B)
  let σ₁₂ := crossSignBool (EuclideanGeometry.planarCross (c.Q - c.P) (c.X - c.P))
  let s₃ := crossSignBool (EuclideanGeometry.planarCross (c.X - C) (c.R - C))
  have htr := chart_morse_transfer A B C a₁ b₁ a₂ b₂ a₃ b₃
    (cornerLeg12Chart_mem_maximalAtlas A B C a₁ b₁ a₂ b₂ a₃ b₃ u₁ hu₁ u₂ hu₂ σ₁₂ s₃) hc_src
    (spiderProj_comp_extend_symm_eqOn_cornerLeg12Chart h.a₁_pos h.b₁_pos h.a₂_pos h.b₂_pos
      h.a₃_pos.le h.b₃_pos.le u₁ hu₁ u₂ hu₂ σ₁₂ s₃)
  have hc_crit : c ∈ TauCeti.criticalPoints 𝓘(ℝ, Plane) f := htr.1.mpr hdg0
  exact ⟨by simpa only [cornerPoint_def, Matrix.cons_val_zero] using hcK,
    hc_crit, htr.2.1.mpr hnd_p,
    (htr.2.2 (TauCeti.mem_criticalPoints.mp hc_crit)).trans hidx_p⟩

private lemma cornerLeg23_morse {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (h : IsProposition3Spider A B C a₁ b₁ a₂ b₂ a₃ b₃)
    [Fact (IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃)]
    (c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)
    (h1 : EuclideanGeometry.planarCross (c.X - A) (c.P - A) ≠ 0)
    (h2 : EuclideanGeometry.planarCross (c.X - B) (c.Q - B) = 0)
    (h3 : EuclideanGeometry.planarCross (c.X - C) (c.R - C) = 0) :
    let f := spiderHookeEnergy A B C (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂)
      (a₃ := a₃) (b₃ := b₃)
    c.X = cornerPoint A B C a₁ b₁ a₂ b₂ a₃ b₃ 1 ∧
    c ∈ TauCeti.criticalPoints 𝓘(ℝ, Plane) f ∧
    TauCeti.IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, Plane) f c ∧
    TauCeti.manifoldMorseIndex 𝓘(ℝ, Plane) f c = 2 := by
  intro f
  let : Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) := ⟨c⟩
  let : Nonempty (SpiderConfiguration B C A a₂ b₂ a₃ b₃ a₁ b₁) := ⟨rotateConfig c⟩
  obtain ⟨hu₁, hu₂, hc_src, hcK, hdg0, hnd_p, hidx_p⟩ :=
    cornerLeg12_plane_morse h.rotate (rotateConfig c)
      (by simpa [rotateConfig_X, rotateConfig_P] using h2)
      (by simpa [rotateConfig_X, rotateConfig_Q] using h3)
      (by simpa [rotateConfig_X, rotateConfig_R] using h1)
  let u₁ := a₂⁻¹ • ((rotateConfig c).P - B)
  let u₂ := a₃⁻¹ • ((rotateConfig c).Q - C)
  let σ₁₂ := crossSignBool (EuclideanGeometry.planarCross
    ((rotateConfig c).Q - (rotateConfig c).P) ((rotateConfig c).X - (rotateConfig c).P))
  let s₃ := crossSignBool (EuclideanGeometry.planarCross
    ((rotateConfig c).X - A) ((rotateConfig c).R - A))
  let e₀ := cornerLeg12Chart B C A h.rotate.a₁_pos h.rotate.b₁_pos h.rotate.a₂_pos
    h.rotate.b₂_pos h.rotate.a₃_pos.le h.rotate.b₃_pos.le u₁ hu₁ u₂ hu₂ σ₁₂ s₃
  have hproj : EqOn (spiderProj ∘ ((rotateChart e₀).extend 𝓘(ℝ, Plane)).symm)
      (cornerProj B C u₁ u₂ a₂ b₂ a₃ b₃ σ₁₂ (xor σ₁₂ s₃)) (rotateChart e₀).target := by
    rw [spiderProj_comp_extend_symm_rotateChart, rotateChart_target]
    exact spiderProj_comp_extend_symm_eqOn_cornerLeg12Chart h.rotate.a₁_pos h.rotate.b₁_pos
      h.rotate.a₂_pos h.rotate.b₂_pos h.rotate.a₃_pos.le h.rotate.b₃_pos.le
      u₁ hu₁ u₂ hu₂ σ₁₂ s₃
  have htr := chart_morse_transfer A B C a₁ b₁ a₂ b₂ a₃ b₃
    (rotateChart_cornerLeg12Chart_mem_maximalAtlas A B C a₁ b₁ a₂ b₂ a₃ b₃ u₁ hu₁ u₂ hu₂
      σ₁₂ s₃)
    (by simpa only [rotateChart_source, Set.mem_preimage] using hc_src) hproj
  have hrot_fun :
      hookeEnergy A B C ∘ cornerProj B C u₁ u₂ a₂ b₂ a₃ b₃ σ₁₂ (xor σ₁₂ s₃) =
        hookeEnergy B C A ∘ cornerProj B C u₁ u₂ a₂ b₂ a₃ b₃ σ₁₂ (xor σ₁₂ s₃) :=
    funext fun x ↦ (hookeEnergy_rotate A B C _).symm
  rw [rotateChart_apply] at htr
  dsimp only [u₁, u₂, σ₁₂, s₃] at htr hrot_fun
  rw [hrot_fun] at htr
  have hc_crit : c ∈ TauCeti.criticalPoints 𝓘(ℝ, Plane) f := htr.1.mpr hdg0
  refine ⟨?_, hc_crit, htr.2.1.mpr hnd_p,
    (htr.2.2 (TauCeti.mem_criticalPoints.mp hc_crit)).trans hidx_p⟩
  simpa [cornerPoint_def, cornerBC_def, rotateConfig_X] using hcK

private lemma cornerLeg31_morse {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (h : IsProposition3Spider A B C a₁ b₁ a₂ b₂ a₃ b₃)
    [Fact (IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃)]
    (c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)
    (h1 : EuclideanGeometry.planarCross (c.X - A) (c.P - A) = 0)
    (h2 : EuclideanGeometry.planarCross (c.X - B) (c.Q - B) ≠ 0)
    (h3 : EuclideanGeometry.planarCross (c.X - C) (c.R - C) = 0) :
    let f := spiderHookeEnergy A B C (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂)
      (a₃ := a₃) (b₃ := b₃)
    c.X = cornerPoint A B C a₁ b₁ a₂ b₂ a₃ b₃ 2 ∧
    c ∈ TauCeti.criticalPoints 𝓘(ℝ, Plane) f ∧
    TauCeti.IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, Plane) f c ∧
    TauCeti.manifoldMorseIndex 𝓘(ℝ, Plane) f c = 2 := by
  intro f
  let : Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) := ⟨c⟩
  let : Nonempty (SpiderConfiguration C A B a₃ b₃ a₁ b₁ a₂ b₂) :=
    ⟨rotateConfig (rotateConfig c)⟩
  obtain ⟨hu₁, hu₂, hc_src, hcK, hdg0, hnd_p, hidx_p⟩ :=
    cornerLeg12_plane_morse h.rotate.rotate (rotateConfig (rotateConfig c))
      (by simpa [rotateConfig_X, rotateConfig_P] using h3)
      (by simpa [rotateConfig_X, rotateConfig_Q] using h1)
      (by simpa [rotateConfig_X, rotateConfig_R] using h2)
  let u₁ := a₃⁻¹ • ((rotateConfig (rotateConfig c)).P - C)
  let u₂ := a₁⁻¹ • ((rotateConfig (rotateConfig c)).Q - A)
  let σ₁₂ := crossSignBool (EuclideanGeometry.planarCross
    ((rotateConfig (rotateConfig c)).Q - (rotateConfig (rotateConfig c)).P)
    ((rotateConfig (rotateConfig c)).X - (rotateConfig (rotateConfig c)).P))
  let s₃ := crossSignBool (EuclideanGeometry.planarCross
    ((rotateConfig (rotateConfig c)).X - B) ((rotateConfig (rotateConfig c)).R - B))
  let e₀ := cornerLeg12Chart C A B h.rotate.rotate.a₁_pos h.rotate.rotate.b₁_pos
    h.rotate.rotate.a₂_pos h.rotate.rotate.b₂_pos h.rotate.rotate.a₃_pos.le
    h.rotate.rotate.b₃_pos.le u₁ hu₁ u₂ hu₂ σ₁₂ s₃
  have hproj : EqOn (spiderProj ∘ ((rotateChart (rotateChart e₀)).extend 𝓘(ℝ, Plane)).symm)
      (cornerProj C A u₁ u₂ a₃ b₃ a₁ b₁ σ₁₂ (xor σ₁₂ s₃))
      (rotateChart (rotateChart e₀)).target := by
    rw [spiderProj_comp_extend_symm_rotateChart, spiderProj_comp_extend_symm_rotateChart,
      rotateChart_target, rotateChart_target]
    exact spiderProj_comp_extend_symm_eqOn_cornerLeg12Chart h.rotate.rotate.a₁_pos
      h.rotate.rotate.b₁_pos h.rotate.rotate.a₂_pos h.rotate.rotate.b₂_pos
      h.rotate.rotate.a₃_pos.le h.rotate.rotate.b₃_pos.le u₁ hu₁ u₂ hu₂ σ₁₂ s₃
  have htr := chart_morse_transfer A B C a₁ b₁ a₂ b₂ a₃ b₃
    (rotateChart_rotateChart_cornerLeg12Chart_mem_maximalAtlas A B C a₁ b₁ a₂ b₂ a₃ b₃
      u₁ hu₁ u₂ hu₂ σ₁₂ s₃)
    (by simpa only [rotateChart_source, Set.mem_preimage] using hc_src) hproj
  have hrot_fun :
      hookeEnergy A B C ∘ cornerProj C A u₁ u₂ a₃ b₃ a₁ b₁ σ₁₂ (xor σ₁₂ s₃) =
        hookeEnergy C A B ∘ cornerProj C A u₁ u₂ a₃ b₃ a₁ b₁ σ₁₂ (xor σ₁₂ s₃) :=
    funext fun x ↦ by
      dsimp only [Function.comp_def]
      rw [← hookeEnergy_rotate A B C, ← hookeEnergy_rotate B C A]
  rw [rotateChart_apply, rotateChart_apply] at htr
  dsimp only [u₁, u₂, σ₁₂, s₃] at htr hrot_fun
  rw [hrot_fun] at htr
  have hc_crit : c ∈ TauCeti.criticalPoints 𝓘(ℝ, Plane) f := htr.1.mpr hdg0
  refine ⟨?_, hc_crit, htr.2.1.mpr hnd_p,
    (htr.2.2 (TauCeti.mem_criticalPoints.mp hc_crit)).trans hidx_p⟩
  simpa [cornerPoint_def, cornerCA_def, rotateConfig_X] using hcK

/-- Every configuration projecting to one of the 3 outer corners is a nondegenerate critical point
of `spiderHookeEnergy` with Morse index `2`. -/
theorem spiderHookeEnergy_corner_morse {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (h : IsProposition3Spider A B C a₁ b₁ a₂ b₂ a₃ b₃)
    [Fact (IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃)]
    {c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃} {i : Fin 3}
    (hci : c.X = cornerPoint A B C a₁ b₁ a₂ b₂ a₃ b₃ i) :
    c ∈ TauCeti.criticalPoints 𝓘(ℝ, Plane)
        (spiderHookeEnergy A B C (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂)
          (a₃ := a₃) (b₃ := b₃)) ∧
      TauCeti.IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, Plane)
        (spiderHookeEnergy A B C (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂)
          (a₃ := a₃) (b₃ := b₃)) c ∧
      TauCeti.manifoldMorseIndex 𝓘(ℝ, Plane)
        (spiderHookeEnergy A B C (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂)
          (a₃ := a₃) (b₃ := b₃)) c = 2 := by
  have hst := cornerPoint_stratum h i
  rw [← hci] at hst
  rcases hst with ⟨hA, hB, hCl, hCh⟩ | ⟨hB, hC, hAl, hAh⟩ | ⟨hC, hA, hBl, hBh⟩
  · have h1 : EuclideanGeometry.planarCross (c.X - A) (c.P - A) = 0 := by
      by_contra hnz
      exact (annulus_strict_of_planarCross_ne_zero c.dist_P_A c.dist_X_P hnz).2.ne hA
    have h2 : EuclideanGeometry.planarCross (c.X - B) (c.Q - B) = 0 := by
      by_contra hnz
      exact (annulus_strict_of_planarCross_ne_zero c.dist_Q_B c.dist_X_Q hnz).2.ne hB
    have h3 : EuclideanGeometry.planarCross (c.X - C) (c.R - C) ≠ 0 := fun hz ↦ by
      rcases boundary_of_planarCross_eq_zero c.dist_R_C c.dist_X_R hz with h' | h' <;> linarith
    exact (cornerLeg12_morse h c h1 h2 h3).2
  · have h2 : EuclideanGeometry.planarCross (c.X - B) (c.Q - B) = 0 := by
      by_contra hnz
      exact (annulus_strict_of_planarCross_ne_zero c.dist_Q_B c.dist_X_Q hnz).2.ne hB
    have h3 : EuclideanGeometry.planarCross (c.X - C) (c.R - C) = 0 := by
      by_contra hnz
      exact (annulus_strict_of_planarCross_ne_zero c.dist_R_C c.dist_X_R hnz).2.ne hC
    have h1 : EuclideanGeometry.planarCross (c.X - A) (c.P - A) ≠ 0 := fun hz ↦ by
      rcases boundary_of_planarCross_eq_zero c.dist_P_A c.dist_X_P hz with h' | h' <;> linarith
    exact (cornerLeg23_morse h c h1 h2 h3).2
  · have h3 : EuclideanGeometry.planarCross (c.X - C) (c.R - C) = 0 := by
      by_contra hnz
      exact (annulus_strict_of_planarCross_ne_zero c.dist_R_C c.dist_X_R hnz).2.ne hC
    have h1 : EuclideanGeometry.planarCross (c.X - A) (c.P - A) = 0 := by
      by_contra hnz
      exact (annulus_strict_of_planarCross_ne_zero c.dist_P_A c.dist_X_P hnz).2.ne hA
    have h2 : EuclideanGeometry.planarCross (c.X - B) (c.Q - B) ≠ 0 := fun hz ↦ by
      rcases boundary_of_planarCross_eq_zero c.dist_Q_B c.dist_X_Q hz with h' | h' <;> linarith
    exact (cornerLeg31_morse h c h1 h2 h3).2

end CornerStratum

/-! ### Section 2: Proposition 3 Classification and Critical Point Counts (8, 36, 6) -/

section Proposition3Counts

private lemma criticalPoint_classify {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (h : IsProposition3Spider A B C a₁ b₁ a₂ b₂ a₃ b₃)
    [Fact (IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃)]
    (c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)
    (hc : c ∈ TauCeti.criticalPoints 𝓘(ℝ, Plane)
      (spiderHookeEnergy A B C (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂)
        (a₃ := a₃) (b₃ := b₃))) :
    TauCeti.IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, Plane)
        (spiderHookeEnergy A B C (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂)
          (a₃ := a₃) (b₃ := b₃)) c ∧
      ((c.X = centroid A B C ∧
          TauCeti.manifoldMorseIndex 𝓘(ℝ, Plane)
            (spiderHookeEnergy A B C (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂)
              (a₃ := a₃) (b₃ := b₃)) c = 0) ∨
       ((∃ i : Fin 9, c.X = smoothBoundaryPoint A B C a₁ b₁ a₂ b₂ a₃ b₃ i) ∧
          TauCeti.manifoldMorseIndex 𝓘(ℝ, Plane)
            (spiderHookeEnergy A B C (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂)
              (a₃ := a₃) (b₃ := b₃)) c = 1) ∨
       ((∃ i : Fin 3, c.X = cornerPoint A B C a₁ b₁ a₂ b₂ a₃ b₃ i) ∧
          TauCeti.manifoldMorseIndex 𝓘(ℝ, Plane)
            (spiderHookeEnergy A B C (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂)
              (a₃ := a₃) (b₃ := b₃)) c = 2)) := by
  by_cases h1 : EuclideanGeometry.planarCross (c.X - A) (c.P - A) = 0 <;>
  by_cases h2 : EuclideanGeometry.planarCross (c.X - B) (c.Q - B) = 0 <;>
  by_cases h3 : EuclideanGeometry.planarCross (c.X - C) (c.R - C) = 0
  · exfalso
    have hcW : c.X ∈ threeHoleWorkspace A B C (a₁ + b₁) (a₂ + b₂) (a₃ + b₃)
        |a₁ - b₁| |a₂ - b₂| |a₃ - b₃| := by
      rw [← range_spiderProj_eq_threeHoleWorkspace h.a₁_pos.le h.b₁_pos.le h.a₂_pos.le
        h.b₂_pos.le h.a₃_pos.le h.b₃_pos.le h.a₁_ne_b₁ h.a₂_ne_b₂ h.a₃_ne_b₃]
      exact ⟨c, spiderProj_def c⟩
    exact h.isGenericSpider.not_three_boundary c.X hcW
      ⟨boundary_of_planarCross_eq_zero c.dist_P_A c.dist_X_P h1,
       boundary_of_planarCross_eq_zero c.dist_Q_B c.dist_X_Q h2,
       boundary_of_planarCross_eq_zero c.dist_R_C c.dist_X_R h3⟩
  · obtain ⟨hX, _, hnd, hidx⟩ := cornerLeg12_morse h c h1 h2 h3
    exact ⟨hnd, Or.inr (Or.inr ⟨⟨0, hX⟩, hidx⟩)⟩
  · obtain ⟨hX, _, hnd, hidx⟩ := cornerLeg31_morse h c h1 h2 h3
    exact ⟨hnd, Or.inr (Or.inr ⟨⟨2, hX⟩, hidx⟩)⟩
  · have hm := foldLeg1_morse h c h1 h2 h3
    have hsb := hm.1.mp hc
    obtain ⟨hnd, hidx⟩ := hm.2 hc
    refine ⟨hnd, Or.inr (Or.inl ⟨?_, hidx⟩)⟩
    rcases hsb with h0 | h1' | h2'
    · exact ⟨0, h0⟩
    · exact ⟨1, h1'⟩
    · exact ⟨2, h2'⟩
  · obtain ⟨hX, _, hnd, hidx⟩ := cornerLeg23_morse h c h1 h2 h3
    exact ⟨hnd, Or.inr (Or.inr ⟨⟨1, hX⟩, hidx⟩)⟩
  · have hm := foldLeg2_morse h c h1 h2 h3
    have hsb := hm.1.mp hc
    obtain ⟨hnd, hidx⟩ := hm.2 hc
    refine ⟨hnd, Or.inr (Or.inl ⟨?_, hidx⟩)⟩
    rcases hsb with h3' | h4' | h5'
    · exact ⟨3, h3'⟩
    · exact ⟨4, h4'⟩
    · exact ⟨5, h5'⟩
  · have hm := foldLeg3_morse h c h1 h2 h3
    have hsb := hm.1.mp hc
    obtain ⟨hnd, hidx⟩ := hm.2 hc
    refine ⟨hnd, Or.inr (Or.inl ⟨?_, hidx⟩)⟩
    rcases hsb with h6' | h7' | h8'
    · exact ⟨6, h6'⟩
    · exact ⟨7, h7'⟩
    · exact ⟨8, h8'⟩
  · have hm := interior_morse h c (isInteriorConfig_iff.mpr ⟨h1, h2, h3⟩)
    have hcZ := hm.1.mp hc
    obtain ⟨hnd, hidx⟩ := hm.2 hcZ
    exact ⟨hnd, Or.inl ⟨hcZ, hidx⟩⟩

section
open TauCeti (isMorseOn_univ isMorseOn_iff_criticalPoints)

/-- **Proposition 3 (`arXiv:2301.09314v1`, Section 2.5)**: `spiderHookeEnergy` is a Morse function
on the 3-leg spider configuration space under `IsProposition3Spider`. -/
theorem isMorse_spiderHookeEnergy {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (h : IsProposition3Spider A B C a₁ b₁ a₂ b₂ a₃ b₃)
    [Fact (IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃)] :
    TauCeti.IsMorse 𝓘(ℝ, Plane)
      (spiderHookeEnergy A B C (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂)
        (a₃ := a₃) (b₃ := b₃)) := by
  rw [isMorseOn_univ.symm, isMorseOn_iff_criticalPoints]
  exact ⟨(contMDiff_spiderHookeEnergy A B C a₁ b₁ a₂ b₂ a₃ b₃).contMDiffOn,
    fun c _ hc ↦ (criticalPoint_classify h c hc).1⟩

end

/-- Exact characterization of critical points of Morse index `0` (`c.X = centroid A B C`). -/
theorem criticalPoints_spiderHookeEnergy_index_zero {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (h : IsProposition3Spider A B C a₁ b₁ a₂ b₂ a₃ b₃)
    [Fact (IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃)] :
    {c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃ |
        c ∈ TauCeti.criticalPoints 𝓘(ℝ, Plane)
          (spiderHookeEnergy A B C (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂)
            (a₃ := a₃) (b₃ := b₃)) ∧
        TauCeti.manifoldMorseIndex 𝓘(ℝ, Plane)
          (spiderHookeEnergy A B C (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂)
            (a₃ := a₃) (b₃ := b₃)) c = 0} =
      spiderProj ⁻¹' {centroid A B C} := by
  ext c
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, spiderProj_def]
  constructor
  · rintro ⟨hc, hidx⟩
    rcases (criticalPoint_classify h c hc).2 with ⟨hZ, _⟩ | ⟨_, h1⟩ | ⟨_, h2⟩
    · exact hZ
    · omega
    · omega
  · intro hcZ
    have hm := spiderHookeEnergy_centroid_morse h hcZ
    exact ⟨hm.1, hm.2.2⟩

/-- Exact characterization of critical points of Morse index `1` (`c.X` is one of the 9 smooth
boundary points). -/
theorem criticalPoints_spiderHookeEnergy_index_one {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (h : IsProposition3Spider A B C a₁ b₁ a₂ b₂ a₃ b₃)
    [Fact (IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃)] :
    {c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃ |
        c ∈ TauCeti.criticalPoints 𝓘(ℝ, Plane)
          (spiderHookeEnergy A B C (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂)
            (a₃ := a₃) (b₃ := b₃)) ∧
        TauCeti.manifoldMorseIndex 𝓘(ℝ, Plane)
          (spiderHookeEnergy A B C (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂)
            (a₃ := a₃) (b₃ := b₃)) c = 1} =
      ⋃ i : Fin 9, spiderProj ⁻¹' {smoothBoundaryPoint A B C a₁ b₁ a₂ b₂ a₃ b₃ i} := by
  ext c
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff,
    spiderProj_def]
  constructor
  · rintro ⟨hc, hidx⟩
    rcases (criticalPoint_classify h c hc).2 with ⟨_, h0⟩ | ⟨⟨i, hi⟩, _⟩ | ⟨_, h2⟩
    · omega
    · exact ⟨i, hi⟩
    · omega
  · rintro ⟨i, hci⟩
    have hm := spiderHookeEnergy_smoothBoundary_morse h hci
    exact ⟨hm.1, hm.2.2⟩

/-- Exact characterization of critical points of Morse index `2` (`c.X` is one of the 3 outer
corners). -/
theorem criticalPoints_spiderHookeEnergy_index_two {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (h : IsProposition3Spider A B C a₁ b₁ a₂ b₂ a₃ b₃)
    [Fact (IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃)] :
    {c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃ |
        c ∈ TauCeti.criticalPoints 𝓘(ℝ, Plane)
          (spiderHookeEnergy A B C (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂)
            (a₃ := a₃) (b₃ := b₃)) ∧
        TauCeti.manifoldMorseIndex 𝓘(ℝ, Plane)
          (spiderHookeEnergy A B C (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂)
            (a₃ := a₃) (b₃ := b₃)) c = 2} =
      ⋃ i : Fin 3, spiderProj ⁻¹' {cornerPoint A B C a₁ b₁ a₂ b₂ a₃ b₃ i} := by
  ext c
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff,
    spiderProj_def]
  constructor
  · rintro ⟨hc, hidx⟩
    rcases (criticalPoint_classify h c hc).2 with ⟨_, h0⟩ | ⟨_, h1⟩ | ⟨⟨i, hi⟩, _⟩
    · omega
    · omega
    · exact ⟨i, hi⟩
  · rintro ⟨i, hci⟩
    have hm := spiderHookeEnergy_corner_morse h hci
    exact ⟨hm.1, hm.2.2⟩

private lemma encard_preimage_singleton_of_natCard_pos {α β : Type*} {π : α → β} {x : β}
    {k : ℕ} (hk : 0 < k) (hcard : Nat.card { c : α // π c = x } = k) :
    (π ⁻¹' {x}).encard = k := by
  have hfin : _root_.Finite { c : α // π c = x } :=
    (Nat.card_pos_iff.mp (hcard ▸ hk)).2
  have : Fintype { c : α // π c = x } := Fintype.ofFinite _
  change { c : α | π c = x }.encard = k
  rw [Set.encard_ofPred, ENat.card_eq_coe_fintype_card, ← Nat.card_eq_fintype_card, hcard]

/-- **Proposition 3 (minima)**: `spiderHookeEnergy` has exactly `8` critical points of Morse index
`0`. -/
theorem criticalCount_spiderHookeEnergy_zero {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (h : IsProposition3Spider A B C a₁ b₁ a₂ b₂ a₃ b₃)
    [Fact (IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃)] :
    TauCeti.criticalCount 𝓘(ℝ, Plane)
      (spiderHookeEnergy A B C (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂)
        (a₃ := a₃) (b₃ := b₃)) 0 = 8 := by
  rw [TauCeti.criticalCount_def, criticalPoints_spiderHookeEnergy_index_zero h]
  exact encard_preimage_singleton_of_natCard_pos (by norm_num)
    (natCard_spiderFiber_interior h.a₁_pos.le h.b₁_pos.le h.a₂_pos.le h.b₂_pos.le
      h.a₃_pos.le h.b₃_pos.le h.centroid_A.1 h.centroid_A.2 h.centroid_B.1 h.centroid_B.2
      h.centroid_C.1 h.centroid_C.2)

/-- **Proposition 3 (saddles)**: `spiderHookeEnergy` has exactly `36` critical points of Morse
index `1`. -/
theorem criticalCount_spiderHookeEnergy_one {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (h : IsProposition3Spider A B C a₁ b₁ a₂ b₂ a₃ b₃)
    [Fact (IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃)] :
    TauCeti.criticalCount 𝓘(ℝ, Plane)
      (spiderHookeEnergy A B C (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂)
        (a₃ := a₃) (b₃ := b₃)) 1 = 36 := by
  rw [TauCeti.criticalCount_def, criticalPoints_spiderHookeEnergy_index_one h]
  have hdisj : Pairwise (Disjoint on fun i : Fin 9 ↦
      spiderProj (A := A) (B := B) (C := C)
        (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂) (a₃ := a₃) (b₃ := b₃) ⁻¹'
        {smoothBoundaryPoint A B C a₁ b₁ a₂ b₂ a₃ b₃ i}) := fun i j hij ↦
    disjoint_left.2 fun c hi hj ↦ by
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hi hj
      exact hij (smoothBoundaryPoint_injective h (hi.symm.trans hj))
  rw [Set.encard_iUnion_of_finite hdisj, finsum_eq_sum_of_fintype]
  have hfib : ∀ i : Fin 9,
      (spiderProj (A := A) (B := B) (C := C)
          (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂) (a₃ := a₃) (b₃ := b₃) ⁻¹'
          {smoothBoundaryPoint A B C a₁ b₁ a₂ b₂ a₃ b₃ i}).encard = 4 := fun i ↦
    encard_preimage_singleton_of_natCard_pos (by norm_num)
      (natCard_spiderFiber_boundary h.a₁_pos.le h.b₁_pos.le h.a₂_pos.le h.b₂_pos.le
        h.a₃_pos.le h.b₃_pos.le h.a₁_ne_b₁ h.a₂_ne_b₂ h.a₃_ne_b₃
        (smoothBoundaryPoint_stratum h i))
  simp only [hfib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_cast

/-- **Proposition 3 (maxima)**: `spiderHookeEnergy` has exactly `6` critical points of Morse index
`2`. -/
theorem criticalCount_spiderHookeEnergy_two {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (h : IsProposition3Spider A B C a₁ b₁ a₂ b₂ a₃ b₃)
    [Fact (IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃)] :
    TauCeti.criticalCount 𝓘(ℝ, Plane)
      (spiderHookeEnergy A B C (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂)
        (a₃ := a₃) (b₃ := b₃)) 2 = 6 := by
  rw [TauCeti.criticalCount_def, criticalPoints_spiderHookeEnergy_index_two h]
  have hdisj : Pairwise (Disjoint on fun i : Fin 3 ↦
      spiderProj (A := A) (B := B) (C := C)
        (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂) (a₃ := a₃) (b₃ := b₃) ⁻¹'
        {cornerPoint A B C a₁ b₁ a₂ b₂ a₃ b₃ i}) := fun i j hij ↦
    disjoint_left.2 fun c hi hj ↦ by
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hi hj
      exact hij (cornerPoint_injective h (hi.symm.trans hj))
  rw [Set.encard_iUnion_of_finite hdisj, finsum_eq_sum_of_fintype]
  have hfib : ∀ i : Fin 3,
      (spiderProj (A := A) (B := B) (C := C)
          (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂) (a₃ := a₃) (b₃ := b₃) ⁻¹'
          {cornerPoint A B C a₁ b₁ a₂ b₂ a₃ b₃ i}).encard = 2 := by
    intro i
    refine encard_preimage_singleton_of_natCard_pos (by norm_num) ?_
    have hst := cornerPoint_stratum h i
    refine natCard_spiderFiber_corner h.a₁_pos.le h.b₁_pos.le h.a₂_pos.le h.b₂_pos.le
      h.a₃_pos.le h.b₃_pos.le h.a₁_ne_b₁ h.a₂_ne_b₂ h.a₃_ne_b₃ ?_
    rcases hst with ⟨hA, hB, hCl, hCh⟩ | ⟨hB, hC, hAl, hAh⟩ | ⟨hC, hA, hBl, hBh⟩
    · exact Or.inl ⟨Or.inr hA, Or.inr hB, ⟨hCl, hCh⟩⟩
    · exact Or.inr (Or.inl ⟨Or.inr hB, Or.inr hC, ⟨hAl, hAh⟩⟩)
    · exact Or.inr (Or.inr ⟨Or.inr hC, Or.inr hA, ⟨hBl, hBh⟩⟩)
  simp only [hfib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_cast

section
open TauCeti (criticalCount_eq_zero_of_finrank_lt)

/-- `spiderHookeEnergy` has no critical points of Morse index `≥ 3`. -/
theorem criticalCount_spiderHookeEnergy_of_three_le (A B C : Plane) (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ)
    [Fact (IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃)] {j : ℕ} (hj : 3 ≤ j) :
    TauCeti.criticalCount 𝓘(ℝ, Plane)
      (spiderHookeEnergy A B C (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂)
        (a₃ := a₃) (b₃ := b₃)) j = 0 :=
  criticalCount_eq_zero_of_finrank_lt (by rw [finrank_euclideanSpace_fin]; omega)

end

/-- `spiderHookeEnergy` has `50` critical points in total (`8 + 36 + 6`). -/
theorem totalCriticalCount_spiderHookeEnergy {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (h : IsProposition3Spider A B C a₁ b₁ a₂ b₂ a₃ b₃)
    [Fact (IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃)] :
    TauCeti.totalCriticalCount 𝓘(ℝ, Plane)
      (spiderHookeEnergy A B C (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂)
        (a₃ := a₃) (b₃ := b₃)) = 50 := by
  rw [← TauCeti.sum_criticalCount_eq_totalCriticalCount, finrank_euclideanSpace_fin,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, criticalCount_spiderHookeEnergy_zero h,
    criticalCount_spiderHookeEnergy_one h, criticalCount_spiderHookeEnergy_two h]
  norm_cast

end Proposition3Counts

/-! ### Section 3: Euler Characteristic (`-22`), Rational Betti Numbers, and Genus (`12`) -/

section TopologicalInvariants

section
open TauCeti (FiniteCWType)

/-- Every generic spider configuration space has finite CW type. -/
theorem finiteCWType_spiderConfiguration {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (h : IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃) :
    TauCeti.FiniteCWType (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) := by
  let : Fact (IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃) := ⟨h⟩
  exact FiniteCWType.of_isManifold (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) 𝓘(ℝ, Plane)

end

/-- **Euler characteristic of the 3-leg spider configuration space**:
$\chi(\mathcal{C}) = 8 - 36 + 6 = -22$ (`Spider3Leg_Jan12.tex`, line 239). -/
theorem eulerChar_spiderConfiguration {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (h : IsProposition3Spider A B C a₁ b₁ a₂ b₂ a₃ b₃)
    [TauCeti.FiniteCWType (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)] :
    TauCeti.eulerChar (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) = -22 := by
  let : Fact (IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃) := ⟨h.isGenericSpider⟩
  have he :=
    (isMorse_spiderHookeEnergy h).sum_range_neg_one_pow_mul_toNat_criticalCount_eq_eulerChar
  rw [finrank_euclideanSpace_fin] at he
  rw [← he, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, criticalCount_spiderHookeEnergy_zero h,
    criticalCount_spiderHookeEnergy_one h, criticalCount_spiderHookeEnergy_two h]
  norm_num

section
open TauCeti (bettiNumber_def)

/-- Zeroth rational Betti number of $\mathcal{C}$: $b_0(\mathcal{C}; \mathbb{Q}) = 1$. -/
theorem bettiNumber_spiderConfiguration_zero {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (h : IsProposition3Spider A B C a₁ b₁ a₂ b₂ a₃ b₃) :
    TauCeti.bettiNumber ℚ (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) 0 = 1 := by
  let : Fact (IsThreeHoleSpider A B C a₁ b₁ a₂ b₂ a₃ b₃) := ⟨h.toIsThreeHoleSpider⟩
  rw [bettiNumber_def,
    (asIso ((TopCat.of (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)).singularHomology₀ε
      (ModuleCat.of ℚ ℚ))).toLinearEquiv.finrank_eq]
  exact finrank_self ℚ

end

/-- Second rational Betti number of $\mathcal{C}$: $b_2(\mathcal{C}; \mathbb{Q}) = 1$. -/
theorem bettiNumber_spiderConfiguration_two {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (h : IsProposition3Spider A B C a₁ b₁ a₂ b₂ a₃ b₃) :
    TauCeti.bettiNumber ℚ (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) 2 = 1 := by
  let : Fact (IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃) := ⟨h.isGenericSpider⟩
  let : Fact (IsThreeHoleSpider A B C a₁ b₁ a₂ b₂ a₃ b₃) := ⟨h.toIsThreeHoleSpider⟩
  have hn : Module.finrank ℝ Plane = 2 := finrank_euclideanSpace_fin
  rw [TauCeti.bettiNumber_def,
    ((spiderHomologicalOrientation A B C a₁ b₁ a₂ b₂ a₃ b₃
      ).rationalFundamentalClassEquiv hn).symm.finrank_eq]
  exact finrank_self ℚ

/-- Higher rational Betti numbers of $\mathcal{C}$ vanish: $b_j(\mathcal{C}; \mathbb{Q}) = 0$ for
all $j \ge 3$. -/
theorem bettiNumber_spiderConfiguration_of_three_le {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (h : IsProposition3Spider A B C a₁ b₁ a₂ b₂ a₃ b₃) {j : ℕ} (hj : 3 ≤ j) :
    TauCeti.bettiNumber ℚ (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) j = 0 := by
  let : Fact (IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃) := ⟨h.isGenericSpider⟩
  have hn : Module.finrank ℝ Plane = 2 := finrank_euclideanSpace_fin
  have hz := TauCeti.isZero_singularHomology_of_compactSpace
    (M := SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) (E := Plane)
    (ModuleCat.of ℚ ℚ) hn (by omega : 2 < j)
  have : Subsingleton
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) j).obj
        (ModuleCat.of ℚ ℚ)).obj
        (TopCat.of (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃))) :=
    ModuleCat.isZero_iff_subsingleton.1 hz
  rw [TauCeti.bettiNumber_def]
  exact finrank_zero_of_subsingleton

/-- First rational Betti number of $\mathcal{C}$: $b_1(\mathcal{C}; \mathbb{Q}) = 24$. -/
theorem bettiNumber_spiderConfiguration_one {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (h : IsProposition3Spider A B C a₁ b₁ a₂ b₂ a₃ b₃) :
    TauCeti.bettiNumber ℚ (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) 1 = 24 := by
  let : Fact (IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃) := ⟨h.isGenericSpider⟩
  let : Fact (IsThreeHoleSpider A B C a₁ b₁ a₂ b₂ a₃ b₃) := ⟨h.toIsThreeHoleSpider⟩
  let : TauCeti.FiniteCWType (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) :=
    finiteCWType_spiderConfiguration h.isGenericSpider
  have hn : Module.finrank ℝ Plane = 2 := finrank_euclideanSpace_fin
  have hsurf := (spiderHomologicalOrientation A B C a₁ b₁ a₂ b₂ a₃ b₃
    ).eulerChar_eq_two_sub_finrank_singularHomology_one hn
  have hchi := eulerChar_spiderConfiguration h
  rw [hchi, ← TauCeti.bettiNumber_def ℚ
    (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) 1] at hsurf
  omega

section
open TauCeti (surfaceGenus_def bettiNumber_def)

/-- **Genus of the 3-leg spider configuration space**: $\mathcal{C}$ is a closed connected
orientable surface of genus $12$ (`Spider3Leg_Jan12.tex`, line 239). -/
theorem surfaceGenus_spiderConfiguration {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (h : IsProposition3Spider A B C a₁ b₁ a₂ b₂ a₃ b₃) :
    TauCeti.surfaceGenus (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) = 12 := by
  rw [surfaceGenus_def, ← bettiNumber_def ℚ
      (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) 1,
    bettiNumber_spiderConfiguration_one h]

end

/-- Unconditional concrete instantiation of Proposition 3, Euler characteristic `-22`, Betti
numbers `(1, 24, 1, 0, ...)`, and genus `12` on the rational 3-hole spider witness
$A = (-4, 0)$, $B = (4, 0)$, $C = (0, 3)$, $a_i = 11/2$, $b_i = 9/2$. -/
theorem prop3_witness :
    let A : Plane := WithLp.toLp 2 ![(-4 : ℝ), 0]
    let B : Plane := WithLp.toLp 2 ![(4 : ℝ), 0]
    let C : Plane := WithLp.toLp 2 ![(0 : ℝ), 3]
    let M := SpiderConfiguration A B C (11 / 2) (9 / 2) (11 / 2) (9 / 2) (11 / 2) (9 / 2)
    let : Fact (IsGenericSpider A B C (11 / 2) (9 / 2) (11 / 2) (9 / 2) (11 / 2) (9 / 2)) :=
      ⟨example_isProposition3Spider.isGenericSpider⟩
    let : TauCeti.FiniteCWType M :=
      finiteCWType_spiderConfiguration example_isProposition3Spider.isGenericSpider
    TauCeti.IsMorse 𝓘(ℝ, Plane) (spiderHookeEnergy A B C
      (a₁ := 11 / 2) (b₁ := 9 / 2) (a₂ := 11 / 2) (b₂ := 9 / 2)
      (a₃ := 11 / 2) (b₃ := 9 / 2)) ∧
    TauCeti.criticalCount 𝓘(ℝ, Plane) (spiderHookeEnergy A B C
      (a₁ := 11 / 2) (b₁ := 9 / 2) (a₂ := 11 / 2) (b₂ := 9 / 2)
      (a₃ := 11 / 2) (b₃ := 9 / 2)) 0 = 8 ∧
    TauCeti.criticalCount 𝓘(ℝ, Plane) (spiderHookeEnergy A B C
      (a₁ := 11 / 2) (b₁ := 9 / 2) (a₂ := 11 / 2) (b₂ := 9 / 2)
      (a₃ := 11 / 2) (b₃ := 9 / 2)) 1 = 36 ∧
    TauCeti.criticalCount 𝓘(ℝ, Plane) (spiderHookeEnergy A B C
      (a₁ := 11 / 2) (b₁ := 9 / 2) (a₂ := 11 / 2) (b₂ := 9 / 2)
      (a₃ := 11 / 2) (b₃ := 9 / 2)) 2 = 6 ∧
    TauCeti.totalCriticalCount 𝓘(ℝ, Plane) (spiderHookeEnergy A B C
      (a₁ := 11 / 2) (b₁ := 9 / 2) (a₂ := 11 / 2) (b₂ := 9 / 2)
      (a₃ := 11 / 2) (b₃ := 9 / 2)) = 50 ∧
    TauCeti.eulerChar M = -22 ∧
    TauCeti.bettiNumber ℚ M 0 = 1 ∧
    TauCeti.bettiNumber ℚ M 1 = 24 ∧
    TauCeti.bettiNumber ℚ M 2 = 1 ∧
    (∀ j ≥ 3, TauCeti.bettiNumber ℚ M j = 0) ∧
    TauCeti.surfaceGenus M = 12 := by
  intro A B C M _ _
  have h := example_isProposition3Spider
  exact ⟨isMorse_spiderHookeEnergy h, criticalCount_spiderHookeEnergy_zero h,
    criticalCount_spiderHookeEnergy_one h, criticalCount_spiderHookeEnergy_two h,
    totalCriticalCount_spiderHookeEnergy h, eulerChar_spiderConfiguration h,
    bettiNumber_spiderConfiguration_zero h, bettiNumber_spiderConfiguration_one h,
    bettiNumber_spiderConfiguration_two h,
    fun j hj ↦ bettiNumber_spiderConfiguration_of_three_le h hj,
    surfaceGenus_spiderConfiguration h⟩

end TopologicalInvariants

end Papers.arxiv_2301_09314
