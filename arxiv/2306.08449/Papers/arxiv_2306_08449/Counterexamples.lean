module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Ciolli, Giuseppe Ruzzi, Ezio
   Vasselli, "Where Charged Sectors are Localizable: A Viewpoint from Covariant Cohomology",
   arXiv:2306.08449, https://arxiv.org/abs/2306.08449, DOI:
   https://doi.org/10.1007/s00220-023-04919-y. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2306_08449.CategoryEquiv
public import Papers.arxiv_2306_08449.TensorBraiding

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Concrete Localization Posets, Non-Vacuity Models, and Sharpness Counterexamples

Formalization of Section 2.3 (`\subsection{Meaningful examples}`, lines `867–905`) of *Where
Charged Sectors are Localizable: A Viewpoint from Covariant Cohomology* (`arXiv:2306.08449`),
together with concrete joint non-vacuity models and sharpness counterexamples on genuine operator
carriers, under standard Lean axioms.

## Main declarations

* `CausalPath.homotopic_of_directed`
* `OpenBall3`, `OpenBall3.strictRel`, `OpenBall3.perp`, `instCausalPosetOpenBall3`,
  `instCausalSymmetryOpenBall3`
* `OpenInterval1`, `OpenInterval1.perp`, `originInterval1`, `leftInterval1`, `rightInterval1`,
  `not_complement_pathConnected_openInterval1`
* `scalarNet`, `not_hasNonTrivialLocalAlgebras_scalarNet`, `phaseCocycle`,
  `phaseCocycle_ne_unitCocycle`, `isIrreducible_phaseCocycle`, `braiding_phaseCocycle_self`
* `not_exists_isometry_range_zero`, `no_isometry_range_zero`,
  `not_splitsProjection_zero_intertwiner`, `not_exists_directSum_scalarNet`,
  `not_exists_isDirectSum_scalarNet`
* `scalarNet_two_globalVN_ne_top`, `diagProjTwo`, `unconstrained_intertwiner_proj_scalarNet2`,
  `nonconstant_local_intertwiner_without_transporter`, `outerSymmetryRep`,
  `outerSymmetryRep_covariant_and_not_mem_alg`

## Source correspondence

* Section 2.3 (4D Minkowski double cones parameterized by Cauchy-slice open 3-balls and
  translation symmetries): `OpenBall3`, `instCausalPosetOpenBall3`, and
  `instCausalSymmetryOpenBall3`.
* Section 2.3 (disconnectivity of causal complements of double cones in 2D Minkowski space):
  `OpenInterval1` and `not_complement_pathConnected_openInterval1`.
* Concrete reference observable net and non-trivial irreducible covariant 1-cocycle:
  `scalarNet`, `phaseCocycle`, `phaseCocycle_ne_unitCocycle`, `isIrreducible_phaseCocycle`, and
  `braiding_phaseCocycle_self`.

## Formalization Notes

* Section 2.2 (Borchers property at `E = 0`) and Section 3.2 (subobject splitting at `e = 0`):
  `no_isometry_range_zero` and `not_splitsProjection_zero_intertwiner`.
* Section 3.2 (direct-sum closure without non-trivial local algebras):
  `not_exists_directSum_scalarNet` and `not_exists_isDirectSum_scalarNet`.
* Section 3.3 (necessity of local algebra / transporter compatibility and innerness of symmetry
  implementers when `globalVN` is factorial without being irreducible):
  `unconstrained_intertwiner_proj_scalarNet2`,
  `nonconstant_local_intertwiner_without_transporter`, and
  `outerSymmetryRep_covariant_and_not_mem_alg`.
-/

@[expose] public section

namespace Papers.arxiv_2306_08449

open scoped Papers.arxiv_2306_08449

/-! ### Upward-directed posets are simply connected -/

section DirectedSimpleConnectedness

variable {K : Type*} [PartialOrder K]

/-- The 1-simplex `x → M` with support `M` determined by an upper bound `x ≤ M`. -/
@[reducible]
def coneSimplex1 (x M : K) (hx : x ≤ M) : Simplex1 K :=
  ⟨M, x, M, le_rfl, hx⟩

private theorem endpoints_le_of_inSet_le {M : K} :
    ∀ {a o : K} (p : CausalPath K a o), p.InSet { x | x ≤ M } → a ≤ M ∧ o ≤ M
  | _, _, .single b, hb => ⟨b.d1_le.trans hb, b.d0_le.trans hb⟩
  | _, _, .step b q, hp => ⟨(endpoints_le_of_inSet_le q hp.2).1, b.d0_le.trans hp.1⟩

private theorem step_coneSimplex1_homotopic {M : K} :
    ∀ {a o : K} (p : CausalPath K a o) (ha : a ≤ M) (ho : o ≤ M),
      p.InSet { x | x ≤ M } →
      CausalPath.Homotopic (CausalPath.step (coneSimplex1 o M ho) p)
        (CausalPath.single (coneSimplex1 a M ha))
  | _, _, .single b, ha, ho, hb =>
    let c : Simplex2 K :=
      ⟨coneSimplex1 b.d0 M ho, coneSimplex1 b.d1 M ha, b, M, le_rfl, le_rfl, hb, rfl, rfl, rfl⟩
    CausalPath.Homotopic.of_elemDeform (.single_contract c)
  | _, _, .step b q, ha, ho, hp =>
    let h1 : b.d1 ≤ M := b.d1_le.trans hp.1
    let c : Simplex2 K :=
      ⟨coneSimplex1 b.d0 M ho, coneSimplex1 b.d1 M h1, b, M, le_rfl, le_rfl, hp.1, rfl, rfl, rfl⟩
    (CausalPath.Homotopic.of_elemDeform (.step_contract c q)).trans
      (step_coneSimplex1_homotopic q ha h1 hp.2)

private theorem homotopic_cone_of_inSet_le {M a o : K} (p : CausalPath K a o)
    (ha : a ≤ M) (ho : o ≤ M) (hp : p.InSet { x | x ≤ M }) :
    CausalPath.Homotopic p
      (CausalPath.step (coneSimplex1 o M ho).rev (CausalPath.single (coneSimplex1 a M ha))) := by
  let eo := coneSimplex1 o M ho
  have h1 : CausalPath.Homotopic p (CausalPath.step eo.rev (CausalPath.step eo p)) := by
    have hrev : CausalPath.Homotopic
        (CausalPath.comp (CausalPath.step eo.rev (CausalPath.single eo)) p)
        (CausalPath.step (Simplex1.degen o) p) :=
      CausalPath.Homotopic.comp_left (CausalPath.Homotopic.rev_comp_single eo) p
    exact (CausalPath.Homotopic.single_degen_comp p).symm.trans hrev.symm
  exact h1.trans (CausalPath.Homotopic.step eo.rev (step_coneSimplex1_homotopic p ha ho hp))

private theorem exists_upper_bound_inSet (hdir : ∀ x y : K, ∃ m : K, x ≤ m ∧ y ≤ m) :
    ∀ {a o : K} (p : CausalPath K a o), ∃ M : K, p.InSet { x | x ≤ M }
  | _, _, .single b => ⟨b.supp, le_rfl⟩
  | _, _, .step b q => by
    obtain ⟨M₁, hM₁⟩ := exists_upper_bound_inSet hdir q
    obtain ⟨M, hbM, hMM₁⟩ := hdir b.supp M₁
    exact ⟨M, hbM, CausalPath.inSet_mono (fun _ hx => le_trans hx hMM₁) hM₁⟩

/-- In any upward-directed poset, every pair of simplicial paths sharing the same endpoints is
homotopic. -/
theorem CausalPath.homotopic_of_directed (hdir : ∀ x y : K, ∃ m : K, x ≤ m ∧ y ≤ m)
    {a o : K} (p q : CausalPath K a o) : CausalPath.Homotopic p q := by
  obtain ⟨M₁, hp₁⟩ := exists_upper_bound_inSet hdir p
  obtain ⟨M₂, hq₂⟩ := exists_upper_bound_inSet hdir q
  obtain ⟨M, h₁, h₂⟩ := hdir M₁ M₂
  have hp : p.InSet { x | x ≤ M } := CausalPath.inSet_mono (fun _ hx => le_trans hx h₁) hp₁
  have hq : q.InSet { x | x ≤ M } := CausalPath.inSet_mono (fun _ hx => le_trans hx h₂) hq₂
  obtain ⟨ha, ho⟩ := endpoints_le_of_inSet_le p hp
  exact (homotopic_cone_of_inSet_le p ha ho hp).trans
    (homotopic_cone_of_inSet_le q ha ho hq).symm

end DirectedSimpleConnectedness

/-! ### 3D Cauchy-slice open-ball poset for 4D Minkowski double cones -/

/-- Standard double cones centered on the `{t = 0}` Cauchy hyperplane in 4-dimensional Minkowski
spacetime, parameterized by their open 3-balls `B(center, radius) ⊂ ℝ³`. -/
@[ext]
structure OpenBall3 where
  /-- Spatial center in `ℝ³`. -/
  center : EuclideanSpace ℝ (Fin 3)
  /-- Positive radius of the open 3-ball. -/
  radius : ℝ
  /-- Strict positivity of the radius. -/
  radius_pos : 0 < radius

namespace OpenBall3

/-- Double-cone inclusion `o₁ ≤ o₂`, equivalent to `dist o₁.center o₂.center + o₁.radius ≤
o₂.radius`. -/
instance instLE : LE OpenBall3 where
  le o₁ o₂ := dist o₁.center o₂.center + o₁.radius ≤ o₂.radius

theorem le_def (o₁ o₂ : OpenBall3) :
    (o₁ ≤ o₂) = (dist o₁.center o₂.center + o₁.radius ≤ o₂.radius) := rfl

@[simp]
theorem le_iff (o₁ o₂ : OpenBall3) :
    o₁ ≤ o₂ ↔ dist o₁.center o₂.center + o₁.radius ≤ o₂.radius := Iff.rfl

/-- Partial order on `OpenBall3` induced by double-cone inclusion. -/
instance instPartialOrder : PartialOrder OpenBall3 where
  le_refl o := by simp [le_iff]
  le_trans o₁ o₂ o₃ h₁₂ h₂₃ := by
    rw [le_iff] at h₁₂ h₂₃ ⊢
    have htri : dist o₁.center o₃.center ≤ dist o₁.center o₂.center + dist o₂.center o₃.center :=
      dist_triangle o₁.center o₂.center o₃.center
    linarith
  le_antisymm o₁ o₂ h₁₂ h₂₁ := by
    rw [le_iff] at h₁₂ h₂₁
    have hcomm : dist o₂.center o₁.center = dist o₁.center o₂.center :=
      dist_comm o₂.center o₁.center
    have hnn : 0 ≤ dist o₁.center o₂.center := dist_nonneg
    have hd : dist o₁.center o₂.center = 0 := by linarith
    exact OpenBall3.ext (dist_eq_zero.mp hd) (by linarith)

/-- Closure inclusion `cl(o₁) ⊂ o₂` on `OpenBall3`. -/
def strictRel (o₁ o₂ : OpenBall3) : Prop :=
  dist o₁.center o₂.center + o₁.radius < o₂.radius

theorem strictRel_def (o₁ o₂ : OpenBall3) :
    strictRel o₁ o₂ = (dist o₁.center o₂.center + o₁.radius < o₂.radius) := rfl

@[simp]
theorem strictRel_iff (o₁ o₂ : OpenBall3) :
    strictRel o₁ o₂ ↔ dist o₁.center o₂.center + o₁.radius < o₂.radius := Iff.rfl

/-- Causal disjointness `J(cl(o₁)) ∩ cl(o₂) = ∅` on `OpenBall3`, equivalent to Euclidean closure
disjointness `o₁.radius + o₂.radius < dist o₁.center o₂.center` in `{t = 0}`. -/
def perp (o₁ o₂ : OpenBall3) : Prop :=
  o₁.radius + o₂.radius < dist o₁.center o₂.center

theorem perp_def (o₁ o₂ : OpenBall3) :
    perp o₁ o₂ = (o₁.radius + o₂.radius < dist o₁.center o₂.center) := rfl

@[simp]
theorem perp_iff (o₁ o₂ : OpenBall3) :
    perp o₁ o₂ ↔ o₁.radius + o₂.radius < dist o₁.center o₂.center := Iff.rfl

/-- The standard unit ball centered at the origin in `ℝ³`. -/
def unitBall : OpenBall3 := ⟨0, 1, zero_lt_one⟩

@[simp] theorem unitBall_center : unitBall.center = 0 := rfl
@[simp] theorem unitBall_radius : unitBall.radius = 1 := rfl

/-- Standard first basis unit vector `(1, 0, 0)` in `ℝ³`. -/
def e0Vec : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 0]

private theorem norm_e0Vec : ‖e0Vec‖ = 1 := by
  have hsq : ‖e0Vec‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    dsimp [e0Vec]; norm_num
  nlinarith [norm_nonneg e0Vec]

/-- Explicit 3D cross product on `EuclideanSpace ℝ (Fin 3)`. -/
def cross3 (u v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- Explicit 3D Euclidean dot product on `EuclideanSpace ℝ (Fin 3)`. -/
def dot3 (u v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

private theorem norm_sq_eq_dot3 (u : EuclideanSpace ℝ (Fin 3)) :
    ‖u‖ ^ 2 = dot3 u u := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, dot3]
  ring

private theorem dot3_smul_right (c : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    dot3 u (c • v) = c * dot3 u v := by
  simp only [dot3, PiLp.smul_apply, smul_eq_mul]; ring

private theorem dot3_smul_left (c : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    dot3 (c • u) v = c * dot3 u v := by
  simp only [dot3, PiLp.smul_apply, smul_eq_mul]; ring

private theorem dot3_cross3_left (u v : EuclideanSpace ℝ (Fin 3)) :
    dot3 u (cross3 u v) = 0 := by
  dsimp [dot3, cross3]; ring

private theorem dot3_cross3_right (u v : EuclideanSpace ℝ (Fin 3)) :
    dot3 v (cross3 u v) = 0 := by
  dsimp [dot3, cross3]; ring

private theorem exists_unit_orthogonal_pair (u₁ u₂ : EuclideanSpace ℝ (Fin 3))
    (hu₁ : ‖u₁‖ = 1) :
    ∃ w : EuclideanSpace ℝ (Fin 3), ‖w‖ = 1 ∧ dot3 u₁ w = 0 ∧ dot3 u₂ w = 0 := by
  have hu₁_sq : u₁ 0 ^ 2 + u₁ 1 ^ 2 + u₁ 2 ^ 2 = 1 := by
    have h := norm_sq_eq_dot3 u₁
    rw [hu₁, one_pow] at h
    dsimp [dot3] at h
    linarith
  by_cases hcr : cross3 u₁ u₂ ≠ 0
  · refine ⟨‖cross3 u₁ u₂‖⁻¹ • cross3 u₁ u₂, ?_, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hcr)
    · rw [dot3_smul_right, dot3_cross3_left, mul_zero]
    · rw [dot3_smul_right, dot3_cross3_right, mul_zero]
  · push Not at hcr
    have h0 : u₁ 1 * u₂ 2 - u₁ 2 * u₂ 1 = 0 := by
      simpa [cross3] using congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) hcr
    have h1 : u₁ 2 * u₂ 0 - u₁ 0 * u₂ 2 = 0 := by
      simpa [cross3] using congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) hcr
    have h2 : u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0 = 0 := by
      simpa [cross3] using congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) hcr
    have hu₂_eq : u₂ = dot3 u₁ u₂ • u₁ := by
      ext i; fin_cases i
      · change u₂ 0 = dot3 u₁ u₂ * u₁ 0
        dsimp [dot3]; linear_combination -u₂ 0 * hu₁_sq - u₁ 1 * h2 + u₁ 2 * h1
      · change u₂ 1 = dot3 u₁ u₂ * u₁ 1
        dsimp [dot3]; linear_combination -u₂ 1 * hu₁_sq + u₁ 0 * h2 - u₁ 2 * h0
      · change u₂ 2 = dot3 u₁ u₂ * u₁ 2
        dsimp [dot3]; linear_combination -u₂ 2 * hu₁_sq - u₁ 0 * h1 + u₁ 1 * h0
    let v : EuclideanSpace ℝ (Fin 3) :=
      if cross3 u₁ !₂[1, 0, 0] ≠ 0 then cross3 u₁ !₂[1, 0, 0] else cross3 u₁ !₂[0, 1, 0]
    have hv_ne : v ≠ 0 := by
      dsimp only [v]
      split_ifs with hv₀
      · exact hv₀
      · push Not at hv₀
        intro hv₁
        have hz2 : u₁ 2 = 0 := by
          simpa [cross3] using congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) hv₀
        have hz1 : u₁ 1 = 0 := by
          have h := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) hv₀
          dsimp [cross3] at h; linarith
        have hz0 : u₁ 0 = 0 := by
          have h := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) hv₁
          dsimp [cross3] at h; linarith
        rw [hz0, hz1, hz2] at hu₁_sq; norm_num at hu₁_sq
    have hv_orth₁ : dot3 u₁ v = 0 := by
      dsimp only [v]; split_ifs <;> exact dot3_cross3_left _ _
    refine ⟨‖v‖⁻¹ • v, ?_, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)
    · rw [dot3_smul_right, hv_orth₁, mul_zero]
    · rw [hu₂_eq, dot3_smul_left, dot3_smul_right, hv_orth₁, mul_zero, mul_zero]

private theorem exists_unit_dir (x y : EuclideanSpace ℝ (Fin 3)) :
    ∃ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 ∧ x = y + dist x y • u := by
  by_cases hxy : x = y
  · subst hxy
    exact ⟨e0Vec, norm_e0Vec, by simp⟩
  · have hd : dist x y ≠ 0 := dist_ne_zero.mpr hxy
    refine ⟨(dist x y)⁻¹ • (x - y), ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg dist_nonneg, ← dist_eq_norm]
      exact inv_mul_cancel₀ hd
    · rw [smul_smul, mul_inv_cancel₀ hd, one_smul, add_sub_cancel]

/-- Any two open 3-balls lie inside a common larger open 3-ball (`OpenBall3` is upward directed). -/
theorem exists_common_upper_bound (a b : OpenBall3) :
    ∃ M : OpenBall3, a ≤ M ∧ b ≤ M := by
  have hpos : 0 < ‖a.center‖ + a.radius + ‖b.center‖ + b.radius + 1 := by
    linarith [norm_nonneg a.center, a.radius_pos, norm_nonneg b.center, b.radius_pos]
  refine ⟨⟨0, ‖a.center‖ + a.radius + ‖b.center‖ + b.radius + 1, hpos⟩, ?_, ?_⟩
  · rw [le_iff, dist_zero_right]; linarith [norm_nonneg b.center, b.radius_pos]
  · rw [le_iff, dist_zero_right]; linarith [norm_nonneg a.center, a.radius_pos]

private theorem exists_perp_both (o a : OpenBall3) :
    ∃ c : OpenBall3, perp c o ∧ perp c a := by
  let R : ℝ := ‖o.center‖ + o.radius + ‖a.center‖ + a.radius + 3
  have hR : 0 < R := by
    dsimp [R]; linarith [norm_nonneg o.center, o.radius_pos, norm_nonneg a.center, a.radius_pos]
  let c : OpenBall3 := ⟨R • e0Vec, 1, zero_lt_one⟩
  have hc_norm : ‖c.center‖ = R := by
    change ‖R • e0Vec‖ = R
    rw [norm_smul, norm_e0Vec, mul_one, Real.norm_of_nonneg hR.le]
  refine ⟨c, ?_, ?_⟩
  · rw [perp_iff]
    have htri : ‖c.center‖ ≤ dist c.center o.center + ‖o.center‖ := by
      simpa [dist_zero_right] using dist_triangle c.center o.center 0
    change 1 + o.radius < dist c.center o.center
    linarith [norm_nonneg a.center, a.radius_pos]
  · rw [perp_iff]
    have htri : ‖c.center‖ ≤ dist c.center a.center + ‖a.center‖ := by
      simpa [dist_zero_right] using dist_triangle c.center a.center 0
    change 1 + a.radius < dist c.center a.center
    linarith [norm_nonneg o.center, o.radius_pos]

private theorem radial_perp_path (o a : OpenBall3) (ha : perp a o)
    {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1)
    (hcenter : a.center = o.center + dist a.center o.center • u)
    {ε R : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < a.radius) (hR : dist a.center o.center ≤ R) :
    ∃ p : CausalPath OpenBall3 a ⟨o.center + R • u, ε, hε_pos⟩,
      p.InSet { x | perp x o } := by
  let d : ℝ := dist a.center o.center
  have hd_gt : a.radius + o.radius < d := ha
  let s : OpenBall3 := ⟨a.center, ε, hε_pos⟩
  have hs_le : s ≤ a := by rw [le_iff]; simp [s, hε_lt.le]
  let far : OpenBall3 := ⟨o.center + R • u, ε, hε_pos⟩
  let mid : OpenBall3 := ⟨o.center + ((d + R) / 2) • u, (R - d) / 2 + ε, by linarith⟩
  have hs_mid : s ≤ mid := by
    rw [le_iff]
    have hdist : dist s.center mid.center = (R - d) / 2 := by
      change dist a.center (o.center + ((d + R) / 2) • u) = (R - d) / 2
      rw [hcenter, dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, hu, mul_one,
        Real.norm_eq_abs, show d - (d + R) / 2 = -((R - d) / 2) by ring, abs_neg,
        abs_of_nonneg (by linarith)]
    change dist s.center mid.center + ε ≤ (R - d) / 2 + ε
    linarith
  have hfar_mid : far ≤ mid := by
    rw [le_iff]
    have hdist : dist far.center mid.center = (R - d) / 2 := by
      change dist (o.center + R • u) (o.center + ((d + R) / 2) • u) = (R - d) / 2
      rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, hu, mul_one,
        Real.norm_eq_abs, show R - (d + R) / 2 = (R - d) / 2 by ring,
        abs_of_nonneg (by linarith)]
    change dist far.center mid.center + ε ≤ (R - d) / 2 + ε
    linarith
  have hmid_perp : perp mid o := by
    rw [perp_iff]
    have hdist : dist mid.center o.center = (d + R) / 2 := by
      change dist (o.center + ((d + R) / 2) • u) o.center = (d + R) / 2
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one,
        Real.norm_of_nonneg (by linarith [a.radius_pos, o.radius_pos])]
    change ((R - d) / 2 + ε) + o.radius < dist mid.center o.center
    linarith
  let b₁ : Simplex1 OpenBall3 := ⟨s, a, a, hs_le, le_rfl⟩
  let b₂ : Simplex1 OpenBall3 := ⟨far, s, mid, hfar_mid, hs_mid⟩
  exact ⟨CausalPath.step b₂ (CausalPath.single b₁), hmid_perp, ha⟩

private theorem corner_step_perp_path (o : OpenBall3)
    {u w : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (huw : dot3 u w = 0)
    {ε R : ℝ} (hε_pos : 0 < ε) (hR : 2 * (o.radius + ε) < R) :
    ∃ p : CausalPath OpenBall3 ⟨o.center + R • u, ε, hε_pos⟩
        ⟨o.center + (R • u + R • w), ε, hε_pos⟩,
      p.InSet { x | perp x o } := by
  have hR_pos : 0 < R := by linarith [o.radius_pos]
  let p₀ : OpenBall3 := ⟨o.center + R • u, ε, hε_pos⟩
  let p₁ : OpenBall3 := ⟨o.center + (R • u + R • w), ε, hε_pos⟩
  let mid : OpenBall3 := ⟨o.center + (R • u + (R / 2) • w), R / 2 + ε, by linarith⟩
  have hp₀_mid : p₀ ≤ mid := by
    rw [le_iff]
    have hdist : dist p₀.center mid.center = R / 2 := by
      change dist (o.center + R • u) (o.center + (R • u + (R / 2) • w)) = R / 2
      rw [dist_add_left, dist_eq_norm,
        show R • u - (R • u + (R / 2) • w) = -(R / 2) • w by abel_nf; module,
        norm_smul, hw, mul_one, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by linarith)]
    change dist p₀.center mid.center + ε ≤ R / 2 + ε
    linarith
  have hp₁_mid : p₁ ≤ mid := by
    rw [le_iff]
    have hdist : dist p₁.center mid.center = R / 2 := by
      change dist (o.center + (R • u + R • w)) (o.center + (R • u + (R / 2) • w)) = R / 2
      rw [dist_add_left, dist_eq_norm,
        show (R • u + R • w) - (R • u + (R / 2) • w) = (R / 2) • w by module,
        norm_smul, hw, mul_one, Real.norm_of_nonneg (by linarith)]
    change dist p₁.center mid.center + ε ≤ R / 2 + ε
    linarith
  have hmid_perp : perp mid o := by
    rw [perp_iff]
    have hu_sq := norm_sq_eq_dot3 u
    have hw_sq := norm_sq_eq_dot3 w
    rw [hu, one_pow] at hu_sq
    rw [hw, one_pow] at hw_sq
    have hnorm_sq : R ^ 2 ≤ ‖R • u + (R / 2) • w‖ ^ 2 := by
      rw [norm_sq_eq_dot3]
      have hid : dot3 (R • u + (R / 2) • w) (R • u + (R / 2) • w) =
          R ^ 2 * dot3 u u + R ^ 2 * dot3 u w + (R / 2) ^ 2 * dot3 w w := by
        simp only [dot3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hid, ← hu_sq, ← hw_sq, huw]
      nlinarith
    have hnorm : R ≤ dist mid.center o.center := by
      change R ≤ dist (o.center + (R • u + (R / 2) • w)) o.center
      rw [dist_eq_norm, add_sub_cancel_left]
      nlinarith [norm_nonneg (R • u + (R / 2) • w)]
    change (R / 2 + ε) + o.radius < dist mid.center o.center
    linarith
  exact ⟨CausalPath.single ⟨p₁, p₀, mid, hp₁_mid, hp₀_mid⟩, hmid_perp⟩

private theorem orthonormal_perp_path (o : OpenBall3)
    {u w : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (huw : dot3 u w = 0)
    {ε R : ℝ} (hε_pos : 0 < ε) (hR : 2 * (o.radius + ε) < R) :
    ∃ p : CausalPath OpenBall3 ⟨o.center + R • u, ε, hε_pos⟩ ⟨o.center + R • w, ε, hε_pos⟩,
      p.InSet { x | perp x o } := by
  have hwu : dot3 w u = 0 := by dsimp [dot3] at huw ⊢; linarith
  obtain ⟨p₁, hp₁⟩ := corner_step_perp_path o hu hw huw hε_pos hR
  obtain ⟨p₂, hp₂⟩ := corner_step_perp_path o hw hu hwu hε_pos hR
  have hcomm : o.center + (R • w + R • u) = o.center + (R • u + R • w) := by
    rw [add_comm (R • w) (R • u)]
  let q₂ : CausalPath OpenBall3 ⟨o.center + (R • u + R • w), ε, hε_pos⟩
      ⟨o.center + R • w, ε, hε_pos⟩ :=
    p₂.rev.cast (congrArg (fun c => (⟨c, ε, hε_pos⟩ : OpenBall3)) hcomm) rfl
  refine ⟨q₂.comp p₁, CausalPath.inSet_comp _ _ _ |>.mpr ⟨?_, hp₁⟩⟩
  simpa [q₂] using hp₂

/-- Concrete `CausalPoset` instance on 3D Cauchy-slice open balls representing standard double
cones in 4D Minkowski spacetime. -/
instance instCausalPosetOpenBall3 : CausalPoset OpenBall3 where
  nonempty := ⟨unitBall⟩
  strictRel := strictRel
  strictRel_le {o a} h := (strictRel_iff o a |>.mp h).le
  strictRel_ne {o a} h heq := by
    subst heq; rw [strictRel_iff, dist_self, zero_add] at h; exact lt_irrefl _ h
  perp := perp
  perp_symm {o a} h := by
    rw [perp_iff] at h ⊢; rw [add_comm, dist_comm]; exact h
  perp_irrefl o h := by
    rw [perp_iff, dist_self] at h; linarith [o.radius_pos]
  k1 o :=
    ⟨⟨o.center, o.radius / 2, half_pos o.radius_pos⟩,
      ⟨o.center, 2 * o.radius, by linarith [o.radius_pos]⟩,
      by rw [strictRel_iff]; simp; linarith [o.radius_pos],
      by rw [strictRel_iff]; simp; linarith [o.radius_pos]⟩
  k2 {o o_hat a} hoa hle := by
    rw [perp_iff] at hoa ⊢; rw [le_iff] at hle
    have htri : dist o.center a.center ≤ dist o_hat.center o.center + dist o_hat.center a.center :=
      by simpa [dist_comm o.center o_hat.center] using dist_triangle o.center o_hat.center a.center
    linarith
  k3 o a := by
    refine ⟨fun h => ?_, fun hao c hco => ?_⟩
    · by_contra hnot
      rw [le_iff, not_le] at hnot
      obtain ⟨u, hu, ha_eq⟩ := exists_unit_dir a.center o.center
      let d : ℝ := dist a.center o.center
      let t : ℝ := d + a.radius
      let ε : ℝ := (d + a.radius - o.radius) / 2
      have hε : 0 < ε := by dsimp [ε, d]; linarith
      have ht : 0 < t := by
        dsimp [t, d]; linarith [@dist_nonneg _ _ a.center o.center, a.radius_pos]
      let c : OpenBall3 := ⟨o.center + t • u, ε, hε⟩
      have hco : perp c o := by
        rw [perp_iff]
        have hdist : dist c.center o.center = t := by
          change dist (o.center + t • u) o.center = t
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one,
            Real.norm_of_nonneg ht.le]
        change ε + o.radius < dist c.center o.center
        rw [hdist]; dsimp [ε, t, d]; linarith
      have hca : perp c a := h c hco
      rw [perp_iff] at hca
      have hdist_ca : dist c.center a.center = a.radius := by
        change dist (o.center + t • u) a.center = a.radius
        rw [ha_eq, dist_add_left, dist_eq_norm, ← sub_smul,
          show t - d = a.radius by dsimp [t]; ring, norm_smul, hu, mul_one,
          Real.norm_of_nonneg a.radius_pos.le]
      change ε + a.radius < dist c.center a.center at hca
      linarith
    · rw [perp_iff] at hco ⊢; rw [le_iff] at hao
      have htri : dist c.center o.center ≤ dist c.center a.center + dist a.center o.center :=
        dist_triangle c.center a.center o.center
      linarith
  k4 o a := by
    refine ⟨fun _ => exists_perp_both o a, fun _ => ?_⟩
    let o_tilde : OpenBall3 := ⟨o.center, o.radius / 2, half_pos o.radius_pos⟩
    refine ⟨o_tilde, ?_, exists_perp_both o_tilde a⟩
    rw [strictRel_iff]; dsimp [o_tilde]; rw [dist_self]; linarith [o.radius_pos]
  k6_total a o := by
    obtain ⟨M, haM, hoM⟩ := exists_common_upper_bound a o
    exact ⟨CausalPath.single ⟨o, a, M, hoM, haM⟩⟩
  k6_complement o a₁ a₂ ha₁ ha₂ := by
    obtain ⟨u₁, hu₁, hc₁⟩ := exists_unit_dir a₁.center o.center
    obtain ⟨u₂, hu₂, hc₂⟩ := exists_unit_dir a₂.center o.center
    obtain ⟨w, hw, hu₁w, hu₂w⟩ := exists_unit_orthogonal_pair u₁ u₂ hu₁
    let ε : ℝ := min a₁.radius a₂.radius / 2
    have hε_pos : 0 < ε := half_pos (lt_min a₁.radius_pos a₂.radius_pos)
    have hε_lt₁ : ε < a₁.radius :=
      (half_lt_self (lt_min a₁.radius_pos a₂.radius_pos)).trans_le (min_le_left _ _)
    have hε_lt₂ : ε < a₂.radius :=
      (half_lt_self (lt_min a₁.radius_pos a₂.radius_pos)).trans_le (min_le_right _ _)
    let R : ℝ := dist a₁.center o.center + dist a₂.center o.center + 2 * (o.radius + ε) + 1
    have hR₁ : dist a₁.center o.center ≤ R := by
      dsimp [R]; linarith [@dist_nonneg _ _ a₂.center o.center, o.radius_pos]
    have hR₂ : dist a₂.center o.center ≤ R := by
      dsimp [R]; linarith [@dist_nonneg _ _ a₁.center o.center, o.radius_pos]
    have hR_corner : 2 * (o.radius + ε) < R := by
      dsimp [R]; linarith [@dist_nonneg _ _ a₁.center o.center,
        @dist_nonneg _ _ a₂.center o.center]
    obtain ⟨p_rad₁, hp_rad₁⟩ := radial_perp_path o a₁ ha₁ hu₁ hc₁ hε_pos hε_lt₁ hR₁
    obtain ⟨p_rad₂, hp_rad₂⟩ := radial_perp_path o a₂ ha₂ hu₂ hc₂ hε_pos hε_lt₂ hR₂
    obtain ⟨p_arc₁, hp_arc₁⟩ := orthonormal_perp_path o hu₁ hw hu₁w hε_pos hR_corner
    obtain ⟨p_arc₂, hp_arc₂⟩ := orthonormal_perp_path o hu₂ hw hu₂w hε_pos hR_corner
    refine ⟨p_rad₂.rev.comp (p_arc₂.rev.comp (p_arc₁.comp p_rad₁)), ?_⟩
    simp only [CausalPath.inSet_comp, CausalPath.inSet_rev]
    exact ⟨hp_rad₂, hp_arc₂, hp_arc₁, hp_rad₁⟩
  k7 := CausalPath.homotopic_of_directed exists_common_upper_bound

/-- Spatial translation action of `Multiplicative (EuclideanSpace ℝ (Fin 3))` on `OpenBall3`. -/
instance instMulActionTranslation :
    MulAction (Multiplicative (EuclideanSpace ℝ (Fin 3))) OpenBall3 where
  smul g o := ⟨Multiplicative.toAdd g + o.center, o.radius, o.radius_pos⟩
  one_smul o := OpenBall3.ext (by change Multiplicative.toAdd 1 + o.center = o.center; simp) rfl
  mul_smul g h o := OpenBall3.ext
    (by change Multiplicative.toAdd (g * h) + o.center =
          Multiplicative.toAdd g + (Multiplicative.toAdd h + o.center)
        rw [toAdd_mul, add_assoc]) rfl

@[simp]
theorem smul_center (g : Multiplicative (EuclideanSpace ℝ (Fin 3))) (o : OpenBall3) :
    (g • o).center = Multiplicative.toAdd g + o.center := rfl

@[simp]
theorem smul_radius (g : Multiplicative (EuclideanSpace ℝ (Fin 3))) (o : OpenBall3) :
    (g • o).radius = o.radius := rfl

/-- Translation covariance instance (`CausalSymmetry`) on `OpenBall3`. -/
instance instCausalSymmetryOpenBall3 :
    CausalSymmetry OpenBall3 (Multiplicative (EuclideanSpace ℝ (Fin 3))) where
  smul_mono g {a o} h := by simpa [le_iff, dist_add_left] using h
  smul_strict g {a o} h := by simpa [CausalPoset.strictRel, strictRel_iff, dist_add_left] using h
  smul_perp g {a o} h := by simpa [CausalPoset.perp, perp_iff, dist_add_left] using h

end OpenBall3

/-! ### Disconnectivity of causal complements of double cones in 2D Minkowski space -/

/-- Open intervals `(center - radius, center + radius) ⊂ ℝ` parameterizing standard double cones
centered on `{t = 0}` in 2-dimensional Minkowski spacetime. -/
@[ext]
structure OpenInterval1 where
  /-- Spatial center in `ℝ`. -/
  center : ℝ
  /-- Positive half-width of the interval. -/
  radius : ℝ
  /-- Positivity of the radius. -/
  radius_pos : 0 < radius

namespace OpenInterval1

/-- Inclusion of 1D double cones: `|I₁.center - I₂.center| + I₁.radius ≤ I₂.radius`. -/
instance instLE : LE OpenInterval1 where
  le I₁ I₂ := |I₁.center - I₂.center| + I₁.radius ≤ I₂.radius

@[simp]
theorem le_iff (I₁ I₂ : OpenInterval1) :
    I₁ ≤ I₂ ↔ |I₁.center - I₂.center| + I₁.radius ≤ I₂.radius := Iff.rfl

/-- Partial order on `OpenInterval1`. -/
instance instPartialOrder : PartialOrder OpenInterval1 where
  le_refl I := by simp [le_iff]
  le_trans I₁ I₂ I₃ h₁₂ h₂₃ := by
    rw [le_iff] at h₁₂ h₂₃ ⊢
    have htri := abs_sub_le I₁.center I₂.center I₃.center
    linarith
  le_antisymm I₁ I₂ h₁₂ h₂₁ := by
    rw [le_iff] at h₁₂ h₂₁
    have hcomm := abs_sub_comm I₂.center I₁.center
    have hnn := abs_nonneg (I₁.center - I₂.center)
    have hzero : |I₁.center - I₂.center| = 0 := by linarith
    exact OpenInterval1.ext (sub_eq_zero.mp (abs_eq_zero.mp hzero)) (by linarith)

/-- Causal disjointness `I₁.radius + I₂.radius < |I₁.center - I₂.center|` of 1D double cones. -/
def perp (I₁ I₂ : OpenInterval1) : Prop :=
  I₁.radius + I₂.radius < |I₁.center - I₂.center|

theorem perp_def (I₁ I₂ : OpenInterval1) :
    perp I₁ I₂ = (I₁.radius + I₂.radius < |I₁.center - I₂.center|) := rfl

@[simp]
theorem perp_iff (I₁ I₂ : OpenInterval1) :
    perp I₁ I₂ ↔ I₁.radius + I₂.radius < |I₁.center - I₂.center| := Iff.rfl

private theorem center_lt_of_simplex1_perp {o : OpenInterval1} (b : Simplex1 OpenInterval1)
    (hb : perp b.supp o) (h1 : b.d1.center < o.center) : b.d0.center < o.center := by
  have hd1 := (le_iff b.d1 b.supp).mp b.d1_le
  have hd0 := (le_iff b.d0 b.supp).mp b.d0_le
  rw [perp_iff] at hb
  have hsupp_lt : b.supp.center < o.center := by
    by_contra hge; push Not at hge
    have habs1 : b.supp.center - b.d1.center ≤ |b.d1.center - b.supp.center| := by
      rw [abs_sub_comm]; exact le_abs_self _
    have habs2 : |b.supp.center - o.center| = b.supp.center - o.center :=
      abs_of_nonneg (by linarith)
    rw [habs2] at hb
    linarith [b.d1.radius_pos, o.radius_pos]
  by_contra hge; push Not at hge
  have habs0 : b.d0.center - b.supp.center ≤ |b.d0.center - b.supp.center| := le_abs_self _
  have habs2 : |b.supp.center - o.center| = -(b.supp.center - o.center) :=
    abs_of_neg (by linarith)
  rw [habs2] at hb
  linarith [b.d0.radius_pos, o.radius_pos]

private theorem center_lt_of_path_inSet_perp {o : OpenInterval1} :
    ∀ {a₁ a₂ : OpenInterval1} (p : CausalPath OpenInterval1 a₁ a₂),
      p.InSet { x | perp x o } → a₁.center < o.center → a₂.center < o.center
  | _, _, .single b, hb, h1 => center_lt_of_simplex1_perp b hb h1
  | _, _, .step b q, hp, h1 =>
    center_lt_of_simplex1_perp b hp.1 (center_lt_of_path_inSet_perp q hp.2 h1)

end OpenInterval1

/-- The reference interval `(-1, 1)` centered at `0`. -/
def originInterval1 : OpenInterval1 := ⟨0, 1, zero_lt_one⟩

/-- The interval `(-4, -2)` in the left component of the causal complement of `(-1, 1)`. -/
def leftInterval1 : OpenInterval1 := ⟨-3, 1, zero_lt_one⟩

/-- The interval `(2, 4)` in the right component of the causal complement of `(-1, 1)`. -/
def rightInterval1 : OpenInterval1 := ⟨3, 1, zero_lt_one⟩

/-- In 2-dimensional Minkowski space, the causal complement of the double cone `(-1, 1)` contains
both `(-4, -2)` and `(2, 4)`, yet no simplicial path inside the causal complement connects them. -/
theorem not_complement_pathConnected_openInterval1 :
    OpenInterval1.perp leftInterval1 originInterval1 ∧
      OpenInterval1.perp rightInterval1 originInterval1 ∧
      ¬ ∃ p : CausalPath OpenInterval1 leftInterval1 rightInterval1,
        p.InSet { x | OpenInterval1.perp x originInterval1 } := by
  refine ⟨by rw [OpenInterval1.perp_iff]; dsimp [leftInterval1, originInterval1]; norm_num,
    by rw [OpenInterval1.perp_iff]; dsimp [rightInterval1, originInterval1]; norm_num, ?_⟩
  rintro ⟨p, hp⟩
  have hlt := OpenInterval1.center_lt_of_path_inSet_perp p hp
    (by dsimp [leftInterval1, originInterval1]; norm_num)
  dsimp [rightInterval1, originInterval1] at hlt
  linarith

/-! ### Concrete scalar observable net and non-unit covariant 1-cocycle -/

section ScalarNetAndPhaseCocycle

/-- Concrete observable net over `OpenBall3` on any nontrivial Hilbert space `H` with local
algebras `𝒜(o) = ⊥ = ℂ · 1_H` and trivial translation representation `rep = 1`. -/
noncomputable def scalarNet (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H] :
    ObservableNet OpenBall3 (Multiplicative (EuclideanSpace ℝ (Fin 3))) H where
  alg _ := ⊥
  isotony _ := le_rfl
  causality _ := bot_le
  rep := 1
  covariant g o A := by simp
  factoriality := by rw [iSup_const]; exact VonNeumannAlgebra.isFactor_bot
  borchers {_ _} _ E hE hproj hne := by
    obtain ⟨c, hc⟩ := VonNeumannAlgebra.mem_bot.mp hE
    rw [Algebra.algebraMap_eq_smul_one] at hc
    subst hc
    have hc_ne : c ≠ 0 := fun h0 => hne (by simp [h0])
    have hidem : (c * c) • (1 : H →L[ℂ] H) = c • (1 : H →L[ℂ] H) := by
      have h := hproj.isIdempotentElem.eq
      rwa [smul_mul_smul_comm, mul_one] at h
    have hc_one : c = 1 := by
      have hsub : (c * c - c) • (1 : H →L[ℂ] H) = 0 := by
        rw [sub_smul, hidem, sub_self]
      rcases smul_eq_zero.mp hsub with hcz | hone
      · exact mul_left_cancel₀ hc_ne (by linear_combination hcz)
      · exact absurd hone one_ne_zero
    subst hc_one
    exact ⟨1, one_mem _, by simp, by simp⟩
  relativeHaagDuality o := by rw [iSup_const, bot_inf_eq]

@[simp]
theorem scalarNet_alg (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H] (o : OpenBall3) :
    (scalarNet H).alg o = ⊥ := rfl

@[simp]
theorem scalarNet_rep (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H] (g : Multiplicative (EuclideanSpace ℝ (Fin 3))) :
    (scalarNet H).rep g = 1 := rfl

@[simp]
theorem scalarNet_repOp (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H] (g : Multiplicative (EuclideanSpace ℝ (Fin 3))) :
    (scalarNet H).repOp g = 1 := rfl

@[simp]
theorem scalarNet_aut (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H] (g : Multiplicative (EuclideanSpace ℝ (Fin 3)))
    (A : H →L[ℂ] H) :
    (scalarNet H).aut g A = A := by
  simp [ObservableNet.aut_def]

@[simp]
theorem scalarNet_autInv (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H] (g : Multiplicative (EuclideanSpace ℝ (Fin 3)))
    (A : H →L[ℂ] H) :
    (scalarNet H).autInv g A = A := by
  simp [ObservableNet.autInv_def]

@[simp]
theorem scalarNet_globalVN (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H] :
    (scalarNet H).globalVN = ⊥ := by
  change (⨆ _ : OpenBall3, (⊥ : VonNeumannAlgebra H)) = ⊥
  exact iSup_const

private theorem eq_zero_or_one_of_mem_bot_isStarProjection {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    {E : H →L[ℂ] H} (hE : E ∈ (⊥ : VonNeumannAlgebra H)) (hproj : IsStarProjection E) :
    E = 0 ∨ E = 1 := by
  by_cases h0 : E = 0
  · exact Or.inl h0
  · obtain ⟨c, hc⟩ := VonNeumannAlgebra.mem_bot.mp hE
    rw [Algebra.algebraMap_eq_smul_one] at hc
    subst hc
    have hc_ne : c ≠ 0 := fun hz => h0 (by simp [hz])
    have hidem : (c * c - c) • (1 : H →L[ℂ] H) = 0 := by
      have h := hproj.isIdempotentElem.eq
      rw [smul_mul_smul_comm, mul_one] at h
      rw [sub_smul, h, sub_self]
    rcases smul_eq_zero.mp hidem with hcz | hone
    · have hc1 : c = 1 := mul_left_cancel₀ hc_ne (by linear_combination hcz)
      exact Or.inr (by simp [hc1])
    · exact absurd hone one_ne_zero

/-- The scalar observable net `scalarNet H` does not satisfy `HasNonTrivialLocalAlgebras`. -/
theorem not_hasNonTrivialLocalAlgebras_scalarNet (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] :
    ¬ (scalarNet H).HasNonTrivialLocalAlgebras := by
  intro hnt
  obtain ⟨E, hE, hproj, hne0, hne1⟩ := hnt OpenBall3.unitBall
  rcases eq_zero_or_one_of_mem_bot_isStarProjection hE hproj with rfl | rfl
  · exact hne0 rfl
  · exact hne1 rfl

/-- Unitary character `g ↦ exp(i · (toAdd g)_0)` of the 3D spatial translation group. -/
noncomputable def translationPhaseChar
    (g : Multiplicative (EuclideanSpace ℝ (Fin 3))) : ℂ :=
  Complex.exp ((Multiplicative.toAdd g 0 : ℂ) * Complex.I)

@[simp]
theorem translationPhaseChar_one : translationPhaseChar 1 = 1 := by
  simp [translationPhaseChar]

theorem translationPhaseChar_mul (σ g : Multiplicative (EuclideanSpace ℝ (Fin 3))) :
    translationPhaseChar (σ * g) = translationPhaseChar σ * translationPhaseChar g := by
  simp only [translationPhaseChar, toAdd_mul, PiLp.add_apply, Complex.ofReal_add, add_mul,
    Complex.exp_add]

theorem star_translationPhaseChar_mul (g : Multiplicative (EuclideanSpace ℝ (Fin 3))) :
    star (translationPhaseChar g) * translationPhaseChar g = 1 := by
  simp only [translationPhaseChar, Complex.star_def, ← Complex.exp_conj, map_mul,
    Complex.conj_ofReal, Complex.conj_I, mul_neg, ← Complex.exp_add, neg_add_cancel,
    Complex.exp_zero]

theorem translationPhaseChar_mul_star (g : Multiplicative (EuclideanSpace ℝ (Fin 3))) :
    translationPhaseChar g * star (translationPhaseChar g) = 1 := by
  rw [mul_comm]; exact star_translationPhaseChar_mul g

/-- Non-unit covariant 1-cocycle on `scalarNet ℂ` twisting translation covariance by
`translationPhaseChar`. -/
noncomputable def phaseCocycle : CovariantCocycle (scalarNet ℂ) where
  op g _ := translationPhaseChar g • 1
  op_mem_alg g _ := SMulMemClass.smul_mem (translationPhaseChar g) (one_mem _)
  star_op_mul_op g _ := by
    rw [star_smul, star_one, smul_mul_smul_comm, one_mul, star_translationPhaseChar_mul, one_smul]
  op_mul_star_op g _ := by
    rw [star_smul, star_one, smul_mul_smul_comm, one_mul, translationPhaseChar_mul_star, one_smul]
  cocycle_eq _ σ g := by
    rw [scalarNet_autInv, smul_mul_smul_comm, mul_one, translationPhaseChar_mul]

@[simp]
theorem phaseCocycle_op (g : Multiplicative (EuclideanSpace ℝ (Fin 3))) (b : Simplex1 OpenBall3) :
    phaseCocycle.op g b = translationPhaseChar g • 1 := rfl

@[simp]
theorem phaseCocycle_roberts (b : Simplex1 OpenBall3) :
    phaseCocycle.roberts b = 1 := by
  simp [CovariantCocycle.roberts_def]

@[simp]
theorem phaseCocycle_evalPath {a o : OpenBall3} (p : CausalPath OpenBall3 a o) :
    phaseCocycle.evalPath p = 1 := by
  induction p with
  | single _ => simp
  | step _ _ ih => simp [ih]

/-- `phaseCocycle` is strictly distinct from the trivial cocycle `unitCocycle (scalarNet ℂ)`. -/
theorem phaseCocycle_ne_unitCocycle : phaseCocycle ≠ unitCocycle (scalarNet ℂ) := by
  intro heq
  let g : Multiplicative (EuclideanSpace ℝ (Fin 3)) :=
    Multiplicative.ofAdd !₂[Real.pi, 0, 0]
  have h := DFunLike.congr_fun
    (congrArg (fun X : CovariantCocycle (scalarNet ℂ) =>
      X.op g (Simplex1.degen OpenBall3.unitBall)) heq) (1 : ℂ)
  have hchr : translationPhaseChar g = -1 := by
    simp [translationPhaseChar, g]
  simp [hchr] at h
  norm_num at h

/-- `phaseCocycle` is an irreducible object of `Z^1_c(scalarNet ℂ)`. -/
theorem isIrreducible_phaseCocycle : phaseCocycle.IsIrreducible := by
  intro t
  have hconst : ∀ a : OpenBall3, t.app a = t.app OpenBall3.unitBall := fun a => by
    obtain ⟨p⟩ := CausalPoset.k6_total OpenBall3.unitBall a
    simpa using t.app_eq_conj_evalPath p
  obtain ⟨c, hc⟩ := (scalarNet ℂ).eq_smul_one_of_forall_mem_alg fun a => hconst a ▸ t.mem_alg a
  exact ⟨c, Intertwiner.ext (funext fun a => by simp [hconst a, hc])⟩

private theorem phaseCocycle_evalRhoAt (a : OpenBall3) {a₂ o₂ : OpenBall3}
    (q : CausalPath OpenBall3 a₂ o₂) :
    phaseCocycle.evalRhoAt phaseCocycle a q = 1 := by
  induction q with
  | single _ => simp
  | step _ _ ih => simp [ih]

/-- The permutation symmetry `braiding phaseCocycle phaseCocycle` is the identity intertwiner. -/
theorem braiding_phaseCocycle_self :
    braiding phaseCocycle phaseCocycle = Intertwiner.id (phaseCocycle.tensor phaseCocycle) := by
  refine Intertwiner.ext (funext fun a => ?_)
  rw [braiding_app, Intertwiner.id_app, braidOp_def,
    phaseCocycle.crossPath_degen_right phaseCocycle _,
    phaseCocycle.crossPath_degen_left phaseCocycle _,
    phaseCocycle_evalPath, phaseCocycle_evalRhoAt, star_one, one_mul]

end ScalarNetAndPhaseCocycle

/-! ### Sharpness counterexamples for zero projections, direct sums, and innerness -/

section Counterexamples

/-- On any nontrivial Hilbert space `H`, no bounded operator `V` is simultaneously an isometry
(`star V * V = 1`) and has zero range projection (`V * star V = 0`). -/
theorem not_exists_isometry_range_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] :
    ¬ ∃ V : H →L[ℂ] H, star V * V = 1 ∧ V * star V = 0 := by
  rintro ⟨V, hiso, hzero⟩
  have h1 : (1 : H →L[ℂ] H) = 0 := by
    calc (1 : H →L[ℂ] H) = (star V * V) * (star V * V) := by rw [hiso, one_mul]
      _ = star V * (V * star V) * V := by simp only [mul_assoc]
      _ = 0 := by rw [hzero, mul_zero, zero_mul]
  exact one_ne_zero h1

/-- Counterexample to an unrestricted Borchers property at `E = 0`: on `scalarNet ℂ`, there exist
regions `o, a : OpenBall3` with `strictRel o a` and a `*`-projection `E ∈ 𝒜(o)` (`E = 0`) that is
not of the form `V * star V` for any isometry `V ∈ 𝒜(a)`. -/
theorem no_isometry_range_zero :
    ∃ (o a : OpenBall3) (E : ℂ →L[ℂ] ℂ),
      CausalPoset.strictRel o a ∧ E ∈ (scalarNet ℂ).alg o ∧ IsStarProjection E ∧
        ¬ ∃ V ∈ (scalarNet ℂ).alg a, star V * V = 1 ∧ V * star V = E := by
  let o : OpenBall3 := ⟨0, 1, zero_lt_one⟩
  let a : OpenBall3 := ⟨0, 2, zero_lt_two⟩
  refine ⟨o, a, 0, ?_, zero_mem _, ⟨zero_mul 0, IsSelfAdjoint.zero _⟩, ?_⟩
  · change OpenBall3.strictRel o a
    rw [OpenBall3.strictRel_iff]; simp [o, a]
  · rintro ⟨V, _, hiso, hzero⟩
    exact not_exists_isometry_range_zero ⟨V, hiso, hzero⟩

/-- Counterexample to unrestricted subobject splitting at `e = 0`: the zero intertwiner on
`unitCocycle (scalarNet ℂ)` is a `*`-projection in `covariantCocycleCStarCategory (scalarNet ℂ)`
that fails `CStarCategory.SplitsProjection`. -/
theorem not_splitsProjection_zero_intertwiner :
    (covariantCocycleCStarCategory (scalarNet ℂ)).IsStarProjection
        (0 : Intertwiner (unitCocycle (scalarNet ℂ)) (unitCocycle (scalarNet ℂ))) ∧
      ¬ (covariantCocycleCStarCategory (scalarNet ℂ)).SplitsProjection
        (0 : Intertwiner (unitCocycle (scalarNet ℂ)) (unitCocycle (scalarNet ℂ))) := by
  refine ⟨(covariantCocycleCStarCategory (scalarNet ℂ)).isStarProjection_zero _, fun hsplit => ?_⟩
  obtain ⟨Y, w, hiso, hzero⟩ :=
    ((covariantCocycleCStarCategory (scalarNet ℂ)).splitsProjection_iff _).mp hsplit
  have hiso' : w.star.comp w = Intertwiner.id Y := (isIsometry_intertwiner_iff w).mp hiso
  change w.comp w.star = 0 at hzero
  have hiso_app : star (w.app OpenBall3.unitBall) * w.app OpenBall3.unitBall = 1 :=
    congrArg (fun t => t.app OpenBall3.unitBall) hiso'
  have hzero_app : w.app OpenBall3.unitBall * star (w.app OpenBall3.unitBall) = 0 :=
    congrArg (fun t => t.app OpenBall3.unitBall) hzero
  exact not_exists_isometry_range_zero ⟨w.app OpenBall3.unitBall, hiso_app, hzero_app⟩

/-- Counterexample to direct-sum closure without `HasNonTrivialLocalAlgebras`: on `scalarNet ℂ`,
`unitCocycle (scalarNet ℂ)` admits no direct sum with itself in `Z^1_c(scalarNet ℂ)`. -/
theorem not_exists_directSum_scalarNet :
    ¬ ∃ (Z : CovariantCocycle (scalarNet ℂ))
      (w v : Intertwiner (unitCocycle (scalarNet ℂ)) Z),
      w.star.comp w = Intertwiner.id (unitCocycle (scalarNet ℂ)) ∧
        v.star.comp v = Intertwiner.id (unitCocycle (scalarNet ℂ)) ∧
        w.comp w.star + v.comp v.star = Intertwiner.id Z := by
  rintro ⟨Z, w, v, hw, hv, hsum⟩
  let o := OpenBall3.unitBall
  obtain ⟨α, hα⟩ := VonNeumannAlgebra.mem_bot.mp (w.mem_alg o)
  obtain ⟨β, hβ⟩ := VonNeumannAlgebra.mem_bot.mp (v.mem_alg o)
  rw [Algebra.algebraMap_eq_smul_one] at hα hβ
  have hw_iso : star (w.app o) * w.app o = 1 := congrArg (fun t => t.app o) hw
  have hv_iso : star (v.app o) * v.app o = 1 := congrArg (fun t => t.app o) hv
  have hw_proj : w.app o * star (w.app o) = 1 := by
    rw [← hα] at hw_iso ⊢
    rw [star_smul, star_one, smul_mul_smul_comm, mul_one] at hw_iso ⊢
    rwa [mul_comm]
  have hv_proj : v.app o * star (v.app o) = 1 := by
    rw [← hβ] at hv_iso ⊢
    rw [star_smul, star_one, smul_mul_smul_comm, mul_one] at hv_iso ⊢
    rwa [mul_comm]
  have hsum_o : w.app o * star (w.app o) + v.app o * star (v.app o) = 1 :=
    congrArg (fun t => t.app o) hsum
  rw [hw_proj, hv_proj] at hsum_o
  have h10 : (1 : ℂ →L[ℂ] ℂ) = 0 := by
    have h := congrArg (· - 1) hsum_o
    rwa [add_sub_cancel_right, sub_self] at h
  exact one_ne_zero h10

/-- `CStarCategory.IsDirectSum` formulation of `not_exists_directSum_scalarNet`. -/
theorem not_exists_isDirectSum_scalarNet :
    ¬ ∃ (Z : CovariantCocycle (scalarNet ℂ))
      (ι : ∀ i : Fin ([unitCocycle (scalarNet ℂ), unitCocycle (scalarNet ℂ)].length),
        (covariantCocycleCStarCategory (scalarNet ℂ)).Hom
          ([unitCocycle (scalarNet ℂ), unitCocycle (scalarNet ℂ)].get i) Z),
      (covariantCocycleCStarCategory (scalarNet ℂ)).IsDirectSum
        [unitCocycle (scalarNet ℂ), unitCocycle (scalarNet ℂ)] Z ι := by
  rintro ⟨Z, ι, hds⟩
  obtain ⟨hiso, hsum⟩ :=
    ((covariantCocycleCStarCategory (scalarNet ℂ)).isDirectSum_iff _ _ _).mp hds
  have hw_iso : (ι 0).star.comp (ι 0) = Intertwiner.id _ :=
    (isIsometry_intertwiner_iff (ι 0)).mp (hiso 0)
  have hv_iso : (ι 1).star.comp (ι 1) = Intertwiner.id _ :=
    (isIsometry_intertwiner_iff (ι 1)).mp (hiso 1)
  have hsum' : (ι 0).comp (ι 0).star + (ι 1).comp (ι 1).star = Intertwiner.id Z :=
    (Fin.sum_univ_two (fun i : Fin 2 => (ι i).comp (ι i).star)).symm.trans hsum
  exact not_exists_directSum_scalarNet ⟨Z, ι 0, ι 1, hw_iso, hv_iso, hsum'⟩

/-- Two-dimensional complex Hilbert space `ℂ²` is nontrivial, enabling `scalarNet` on `ℂ²`. -/
local instance instNontrivialEuclideanTwo : Nontrivial (EuclideanSpace ℂ (Fin 2)) :=
  ⟨0, PiLp.single 2 (0 : Fin 2) (1 : ℂ), fun h => by
    have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 0) h
    simp at h0⟩

/-- Coordinate projection `diag(1, 0)` on `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def diagProjTwo : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  VonNeumannAlgebra.diagTwoStarAlgHom ![1, 0]

theorem isStarProjection_diagProjTwo : IsStarProjection diagProjTwo := by
  refine ⟨?_, ?_⟩
  · change VonNeumannAlgebra.diagTwoStarAlgHom ![1, 0] *
        VonNeumannAlgebra.diagTwoStarAlgHom ![1, 0] = _
    rw [← map_mul]; congr 1; ext i; fin_cases i <;> simp
  · change star (VonNeumannAlgebra.diagTwoStarAlgHom ![1, 0]) = _
    rw [← map_star]; congr 1; ext i; fin_cases i <;> simp

theorem diagProjTwo_ne_zero : diagProjTwo ≠ 0 := by
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 0)
    (DFunLike.congr_fun h (PiLp.single 2 (0 : Fin 2) (1 : ℂ)))
  simp [diagProjTwo, VonNeumannAlgebra.diagTwoStarAlgHom_apply] at h0

theorem diagProjTwo_ne_one : diagProjTwo ≠ 1 := by
  intro h
  have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 1)
    (DFunLike.congr_fun h (PiLp.single 2 (1 : Fin 2) (1 : ℂ)))
  simp [diagProjTwo, VonNeumannAlgebra.diagTwoStarAlgHom_apply] at h1

theorem diagProjTwo_not_mem_bot :
    diagProjTwo ∉ (⊥ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) := by
  intro hbot
  rcases eq_zero_or_one_of_mem_bot_isStarProjection hbot isStarProjection_diagProjTwo with h | h
  · exact diagProjTwo_ne_zero h
  · exact diagProjTwo_ne_one h

/-- On `H₂ = EuclideanSpace ℂ (Fin 2)`, `scalarNet H₂` is factorial (`globalVN = ⊥`) without being
irreducible (`globalVN ≠ ⊤`). -/
theorem scalarNet_two_globalVN_ne_top :
    (scalarNet (EuclideanSpace ℂ (Fin 2))).globalVN ≠ ⊤ := by
  rw [scalarNet_globalVN]
  intro h
  exact diagProjTwo_not_mem_bot (h.symm ▸ VonNeumannAlgebra.mem_top)

/-- On the non-irreducible factorial net `scalarNet (EuclideanSpace ℂ (Fin 2))`, the non-scalar
projection `diagProjTwo` commutes with every local algebra, the reference symmetry representation,
and the localized maps and covariant representation of `cocycleToMorphism (unitCocycle _)`, yet no
nonzero non-identity projection exists in `Intertwiner (unitCocycle _) (unitCocycle _)`. -/
theorem unconstrained_intertwiner_proj_scalarNet2 :
    let net₂ := scalarNet (EuclideanSpace ℂ (Fin 2))
    let ι := cocycleToMorphism (unitCocycle net₂)
    IsStarProjection diagProjTwo ∧ diagProjTwo ≠ 0 ∧ diagProjTwo ≠ 1 ∧
      (∀ (a : OpenBall3) (A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
        A ∈ net₂.alg a → diagProjTwo * A = A * diagProjTwo) ∧
      (∀ g : Multiplicative (EuclideanSpace ℝ (Fin 3)),
        diagProjTwo * net₂.repOp g = net₂.repOp g * diagProjTwo) ∧
      (∀ (o a : OpenBall3) (x : net₂.alg a),
        diagProjTwo * ι.map o a x = ι.map o a x * diagProjTwo) ∧
      (∀ (o : OpenBall3) (g : Multiplicative (EuclideanSpace ℝ (Fin 3))),
        diagProjTwo * (ι.rep o g : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
          (ι.rep o g : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) * diagProjTwo) ∧
      ¬ ∃ e : Intertwiner (unitCocycle net₂) (unitCocycle net₂),
        (covariantCocycleCStarCategory net₂).IsStarProjection e ∧
          e ≠ 0 ∧ e ≠ Intertwiner.id (unitCocycle net₂) := by
  dsimp only
  have hcomm_bot : ∀ A ∈ (⊥ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))),
      diagProjTwo * A = A * diagProjTwo := by
    intro A hA
    obtain ⟨c, hc⟩ := VonNeumannAlgebra.mem_bot.mp hA
    rw [← hc, Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  refine ⟨isStarProjection_diagProjTwo, diagProjTwo_ne_zero, diagProjTwo_ne_one,
    fun _ A hA => hcomm_bot A hA, fun _ => by simp, ?_, ?_, ?_⟩
  · intro o a x
    change diagProjTwo * (unitCocycle _).rhoAt o a x.1 = (unitCocycle _).rhoAt o a x.1 * diagProjTwo
    rw [CovariantCocycle.rhoAt_def, unitCocycle_transporter, star_one, one_mul, mul_one]
    exact hcomm_bot x.1 x.2
  · intro o g
    change diagProjTwo * (unitCocycle _).covRep o g = (unitCocycle _).covRep o g * diagProjTwo
    simp [CovariantCocycle.covRep_def]
  · rintro ⟨e, he, hne0, hne1⟩
    obtain ⟨c, rfl⟩ := isIrreducible_unitCocycle (scalarNet (EuclideanSpace ℂ (Fin 2))) e
    have hproj_o := isStarProjection_intertwiner_app he OpenBall3.unitBall
    have hmem_o : (c • Intertwiner.id (unitCocycle (scalarNet (EuclideanSpace ℂ (Fin 2))))).app
        OpenBall3.unitBall ∈ (⊥ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) := by
      have hm := (c • Intertwiner.id (unitCocycle (scalarNet (EuclideanSpace ℂ (Fin 2))))).mem_alg
        OpenBall3.unitBall
      rwa [scalarNet_alg] at hm
    rcases eq_zero_or_one_of_mem_bot_isStarProjection hmem_o hproj_o with h0 | h1
    · exact hne0 (Intertwiner.ext_at OpenBall3.unitBall h0)
    · exact hne1 (Intertwiner.ext_at OpenBall3.unitBall h1)

/-- Without `intertwine_transporter`, a local operator field `t_o ∈ 𝒜(o)` on `scalarNet ℂ` can
intertwine both the localized maps and covariant representations of `cocycleToMorphism (unitCocycle
_)` while being non-constant across `OpenBall3`, violating irreducibility of the identity object. -/
theorem nonconstant_local_intertwiner_without_transporter :
    let net := scalarNet ℂ
    let ι := cocycleToMorphism (unitCocycle net)
    ∃ t : OpenBall3 → (ℂ →L[ℂ] ℂ),
      (∀ o : OpenBall3, t o ∈ net.alg o) ∧
      (∀ (o a : OpenBall3) (x : net.alg a), t o * ι.map o a x = ι.map o a x * t o) ∧
      (∀ (o : OpenBall3) (g : Multiplicative (EuclideanSpace ℝ (Fin 3))),
        t o * (ι.rep o g : ℂ →L[ℂ] ℂ) = (ι.rep o g : ℂ →L[ℂ] ℂ) * t o) ∧
      ¬ ∀ a o : OpenBall3, t o * ι.transporter a o = ι.transporter a o * t a := by
  dsimp only
  classical
  let t : OpenBall3 → (ℂ →L[ℂ] ℂ) := fun o => if o.radius ≤ 1 then 1 else 0
  refine ⟨t, fun o => ?_, fun o a x => ?_, fun o g => ?_, ?_⟩
  · dsimp [t]; split_ifs <;> simp [one_mem, zero_mem]
  · change t o * (unitCocycle (scalarNet ℂ)).rhoAt o a x.1 =
      (unitCocycle (scalarNet ℂ)).rhoAt o a x.1 * t o
    rw [CovariantCocycle.rhoAt_def, unitCocycle_transporter, star_one, one_mul, mul_one]
    dsimp [t]; split_ifs <;> simp
  · change t o * (unitCocycle (scalarNet ℂ)).covRep o g =
      (unitCocycle (scalarNet ℂ)).covRep o g * t o
    simp [CovariantCocycle.covRep_def]
  · intro htr
    have h := htr ⟨0, 1, zero_lt_one⟩ ⟨0, 2, zero_lt_two⟩
    simp only [cocycleToMorphism_transporter, unitCocycle_transporter, mul_one, one_mul, t] at h
    norm_num at h

/-- Outer unitary representation `g ↦ diag(translationPhaseChar g, 1)` of the 3D translation group
on `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def outerSymmetryRep :
    Multiplicative (EuclideanSpace ℝ (Fin 3)) →*
      unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) where
  toFun g :=
    ⟨VonNeumannAlgebra.diagTwoStarAlgHom ![translationPhaseChar g, 1],
      Unitary.mem_iff.mpr ⟨by
        rw [← map_star, ← map_mul]
        convert map_one VonNeumannAlgebra.diagTwoStarAlgHom
        ext i; fin_cases i
        · exact star_translationPhaseChar_mul g
        · simp, by
        rw [← map_star, ← map_mul]
        convert map_one VonNeumannAlgebra.diagTwoStarAlgHom
        ext i; fin_cases i
        · exact translationPhaseChar_mul_star g
        · simp⟩⟩
  map_one' := by
    apply Subtype.ext
    change VonNeumannAlgebra.diagTwoStarAlgHom ![translationPhaseChar 1, 1] = 1
    convert map_one VonNeumannAlgebra.diagTwoStarAlgHom
    ext i; fin_cases i <;> simp
  map_mul' σ g := by
    apply Subtype.ext
    change VonNeumannAlgebra.diagTwoStarAlgHom ![translationPhaseChar (σ * g), 1] =
      VonNeumannAlgebra.diagTwoStarAlgHom ![translationPhaseChar σ, 1] *
        VonNeumannAlgebra.diagTwoStarAlgHom ![translationPhaseChar g, 1]
    rw [← map_mul]; congr 1
    ext i; fin_cases i <;> simp [translationPhaseChar_mul]

/-- On `net₂ = scalarNet (EuclideanSpace ℂ (Fin 2))`, `outerSymmetryRep` implements covariance of
the identity net morphism `cocycleToMorphism (unitCocycle net₂)` and commutes with all charge
transporters, yet the reconstructed operator `star (net₂.repOp g) * 1 * outerSymmetryRep g * 1`
fails to lie in `net₂.alg b.supp` (and even in `net₂.globalVN`), demonstrating the necessity of
`CovariantNetMorphism.rep_inner`. -/
theorem outerSymmetryRep_covariant_and_not_mem_alg :
    let net₂ := scalarNet (EuclideanSpace ℂ (Fin 2))
    let ι := cocycleToMorphism (unitCocycle net₂)
    (∀ (o a : OpenBall3) (g : Multiplicative (EuclideanSpace ℝ (Fin 3))) (x : net₂.alg a),
      (outerSymmetryRep g : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) *
          ι.map o a x *
          star (outerSymmetryRep g : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
        ι.map o (g • a) ⟨net₂.aut g x, net₂.aut_mem_alg x.2⟩) ∧
      (∀ (o o' : OpenBall3) (g : Multiplicative (EuclideanSpace ℝ (Fin 3))),
        ι.transporter o o' *
            (outerSymmetryRep g : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
          (outerSymmetryRep g : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) *
            ι.transporter o o') ∧
      ∃ (pole : OpenBall3) (b : Simplex1 OpenBall3)
        (g : Multiplicative (EuclideanSpace ℝ (Fin 3))),
        star (net₂.repOp g) * ι.transporter pole (g • b.d0) *
            (outerSymmetryRep g : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) *
            ι.transporter b.d1 pole ∉ net₂.alg b.supp ∧
          star (net₂.repOp g) *
            (outerSymmetryRep g : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ∉
              net₂.globalVN := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro o a g x
    obtain ⟨c, hc⟩ := VonNeumannAlgebra.mem_bot.mp x.2
    rw [Algebra.algebraMap_eq_smul_one] at hc
    change (outerSymmetryRep g : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) *
        (unitCocycle _).rhoAt o a x.1 *
        star (outerSymmetryRep g : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
      (unitCocycle _).rhoAt o (g • a) ((scalarNet _).aut g x.1)
    rw [CovariantCocycle.rhoAt_def, CovariantCocycle.rhoAt_def, unitCocycle_transporter,
      unitCocycle_transporter, star_one, one_mul, mul_one, one_mul, mul_one, scalarNet_aut, ← hc,
      mul_smul_comm, mul_one, smul_mul_assoc, Unitary.mul_star_self_of_mem (outerSymmetryRep g).2]
  · intro o o' g
    simp
  · let pole := OpenBall3.unitBall
    let b := Simplex1.degen pole
    let g : Multiplicative (EuclideanSpace ℝ (Fin 3)) :=
      Multiplicative.ofAdd !₂[Real.pi, 0, 0]
    have hnot_bot :
        (outerSymmetryRep g : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ∉
          (⊥ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) := by
      intro hmem
      obtain ⟨c, hc⟩ := VonNeumannAlgebra.mem_bot.mp hmem
      rw [Algebra.algebraMap_eq_smul_one] at hc
      have hchr : translationPhaseChar g = -1 := by
        simp [translationPhaseChar, g]
      have h0 : c = -1 := by
        simpa [outerSymmetryRep, VonNeumannAlgebra.diagTwoStarAlgHom_apply, hchr] using
          congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 0)
            (DFunLike.congr_fun hc (PiLp.single 2 (0 : Fin 2) (1 : ℂ)))
      have h1 : c = 1 := by
        simpa [outerSymmetryRep, VonNeumannAlgebra.diagTwoStarAlgHom_apply] using
          congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 1)
            (DFunLike.congr_fun hc (PiLp.single 2 (1 : Fin 2) (1 : ℂ)))
      have hneg : (-1 : ℂ) = 1 := h0.symm.trans h1
      norm_num at hneg
    refine ⟨pole, b, g, ?_, ?_⟩
    · simpa using hnot_bot
    · simpa using hnot_bot

end Counterexamples

end Papers.arxiv_2306_08449
