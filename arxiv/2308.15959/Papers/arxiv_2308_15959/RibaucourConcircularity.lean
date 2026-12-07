module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Doliwa, "B\"{a}cklund transformations
   as integrable discretization. The geometric approach", arXiv:2308.15959 (v3),
   https://arxiv.org/abs/2308.15959v3, DOI: https://doi.org/10.46298/ocnmp.12215. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_15959.RibaucourTransform
public import Papers.arxiv_2308_15959.CircularLattices
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Demoulin–Eisenhart Concircularity and Curved 3D Ribaucour Witness

This module formalizes the Demoulin–Eisenhart concircularity theorem in Section 4 of Adam Doliwa,
*"Bäcklund transformations as integrable discretization. The geometric approach"*,
`arXiv:2308.15959v3`, together with an explicit curved 3D cylindrical Ribaucour witness in
`EuclideanSpace ℝ (Fin 3)`, under standard Lean axioms.

## Main declarations

* `ribaucour_inner_tangent_sum_iff`, `existsUnique_ribaucourCenterParams`,
  `ribaucourCenter_mem_four_perpBisectors`, `ribaucourQuad_concyclic`,
  `ribaucourQuad_opp_angles_and_unitTangents`: Demoulin–Eisenhart concircularity, four
  perpendicular-bisector concurrency, opposite-angle sum `π`, and unit-tangent orthogonality.
* `ribaucourWitnessDomain`, `ribaucourWitnessR`, `ribaucourWitnessTheta`,
  `ribaucourWitness_valid`: concrete 3D curved cylindrical witness on
  `(1, 2) × (-1/2, 1/2) × (0, 1)` in `EuclideanSpace ℝ (Fin 3)`.

## Source correspondence

Corresponds to `OCNMP_Special_1_Doliwa.tex` (`arXiv:2308.15959v3`,
Section 4, lines 874–911): `\label{eq:circ-l-m}`, and Figure
`\label{fig:Rib-circ}`.

## Formalization Notes

None.
-/

public section

open Filter Function Matrix Set AffineSubspace
open scoped ContDiff RealInnerProductSpace Topology Matrix.Norms.Operator Affine EuclideanSpace

namespace Papers.arxiv_2308_15959

open CoordPartial EuclideanGeometry

section Helpers

private lemma dAt {N : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set (Fin N → ℝ)} (hU : IsOpen U) {n : WithTop ℕ∞} (hn : 1 ≤ n) {f : (Fin N → ℝ) → F}
    (hf : ContDiffOn ℝ n f U) {x : Fin N → ℝ} (hx : x ∈ U) (i : Fin N) :
    DifferentiableAt ℝ (fun t ↦ f (Function.update x i t)) (x i) :=
  hf.differentiableAt_update hU hn hx i

private noncomputable def matEntryCLM_loc {K L : Type*} [Fintype K] [Fintype L] (p : K)
    (q : L) : Matrix K L ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M p q, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun M ↦ by
      change ‖M p q‖ ≤ 1 * ‖M‖; simpa using Matrix.norm_apply_le_linfty_opNorm M p q

private lemma contDiffOn_matrix_of_loc {N : ℕ} {K L : Type*} [Fintype K] [Fintype L]
    {n : WithTop ℕ∞} {U : Set (Fin N → ℝ)} {F : (Fin N → ℝ) → K → L → ℝ}
    (hF : ∀ p q, ContDiffOn ℝ n (fun y ↦ F y p q) U) :
    ContDiffOn ℝ n (fun y ↦ Matrix.of (F y)) U := by
  let matOf : (K → L → ℝ) →L[ℝ] Matrix K L ℝ := LinearMap.mkContinuous
    { toFun := Matrix.of, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    (Fintype.card L) fun f ↦ by
      have hsup : ((Finset.univ : Finset K).sup fun k ↦ ∑ l : L, ‖f k l‖₊) ≤
          (Fintype.card L : NNReal) * ‖f‖₊ :=
        Finset.sup_le fun k _ ↦ (Finset.sum_le_sum fun l _ ↦
          (nnNorm_le_pi_nnNorm (f k) l).trans (nnNorm_le_pi_nnNorm f k)).trans (by simp)
      change ‖Matrix.of f‖ ≤ (Fintype.card L : ℝ) * ‖f‖
      rw [Matrix.linfty_opNorm_def]; exact_mod_cast hsup
  exact matOf.contDiff.comp_contDiffOn
    (contDiffOn_pi.mpr fun p ↦ contDiffOn_pi.mpr fun q ↦ hF p q)

private lemma coordPartial_matrix_apply_loc {N : ℕ} {K L : Type*} [Fintype K] [Fintype L]
    {U : Set (Fin N → ℝ)} (hU : IsOpen U) {B : (Fin N → ℝ) → Matrix K L ℝ}
    (hB : ContDiffOn ℝ 1 B U) {x : Fin N → ℝ} (hx : x ∈ U) (i : Fin N) (p : K) (q : L) :
    coordPartial (fun y ↦ B y p q) i x = coordPartial B i x p q := by
  rw [coordPartial_def, coordPartial_def]
  exact ((matEntryCLM_loc p q).hasFDerivAt.comp_hasDerivAt (x i)
    (dAt hU le_rfl hB hx i).hasDerivAt).deriv

private lemma mulVec_inv_mulVec_cancel {K : Type*} [Fintype K] [DecidableEq K]
    {M : Matrix K K ℝ} (hM : IsUnit M) (v : K → ℝ) : M *ᵥ (M⁻¹ *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM),
    Matrix.one_mulVec]

end Helpers

/-! ### 1. Demoulin–Eisenhart Concircularity and Tangent Orthogonality -/

section DemoulinConcircularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Tangent-vector orthogonality relation**:
under `2 * θ_aa = ⟪X_a, X_a⟫`, `2 * θ_bb = ⟪X_b, X_b⟫`, `θ_aa ≠ 0`, `θ_bb ≠ 0`,
for `X_b^{\{a\}} = X_b - (θ_{ab} / θ_{aa}) • X_a` and
`X_a^{\{b\}} = X_a - (θ_{ba} / θ_{bb}) • X_b`,
we have `⟪X_a, X_b^{\{a\}}⟫ + ⟪X_b, X_a^{\{b\}}⟫ = 0 ↔ θ_{ab} + θ_{ba} = ⟪X_a, X_b⟫`,
and under the off-diagonal Ribaucour constraint `θ_{ab} + θ_{ba} = ⟪X_a, X_b⟫` the individual
terms equal `θ_{ba} - θ_{ab}` and `θ_{ab} - θ_{ba}`. -/
theorem ribaucour_inner_tangent_sum_iff {Xa Xb : E} {θaa θab θba θbb : ℝ}
    (haa : 2 * θaa = ⟪Xa, Xa⟫) (hbb : 2 * θbb = ⟪Xb, Xb⟫) (haa_ne : θaa ≠ 0) (hbb_ne : θbb ≠ 0) :
    let Xb_a : E := Xb - (θab / θaa) • Xa; let Xa_b : E := Xa - (θba / θbb) • Xb
    (⟪Xa, Xb_a⟫ + ⟪Xb, Xa_b⟫ = 0 ↔ θab + θba = ⟪Xa, Xb⟫) ∧
    (θab + θba = ⟪Xa, Xb⟫ → ⟪Xa, Xb_a⟫ = θba - θab ∧ ⟪Xb, Xa_b⟫ = θab - θba) := by
  have h1 : ⟪Xa, Xb - (θab / θaa) • Xa⟫ = ⟪Xa, Xb⟫ - 2 * θab := by
    rw [inner_sub_right, real_inner_smul_right, ← haa]; field_simp
  have h2 : ⟪Xb, Xa - (θba / θbb) • Xb⟫ = ⟪Xa, Xb⟫ - 2 * θba := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_comm Xa Xb, ← hbb]; field_simp
  dsimp only; rw [h1, h2]
  exact ⟨⟨fun h ↦ by linarith, fun h ↦ by linarith⟩, fun _ ↦ ⟨by linarith, by linarith⟩⟩

/-- **Existence and uniqueness of circle-center parameters `(λ, μ)`**:
for linearly independent `X_a, X_b`, there exists a unique `(λ, μ) : ℝ × ℝ` solving
`θ_a + ⟪λ • X_a + μ • X_b, X_a⟫ = 0` and `θ_b + ⟪λ • X_a + μ • X_b, X_b⟫ = 0`. -/
theorem existsUnique_ribaucourCenterParams {Xa Xb : E}
    (hli : LinearIndependent ℝ ![Xa, Xb]) (θa θb : ℝ) :
    ∃! p : ℝ × ℝ,
      θa + ⟪p.1 • Xa + p.2 • Xb, Xa⟫ = 0 ∧ θb + ⟪p.1 • Xa + p.2 • Xb, Xb⟫ = 0 := by
  have hpos : ∀ z : E, z ≠ 0 → 0 < ⟪z, z⟫ := fun z hz ↦
    lt_of_le_of_ne real_inner_self_nonneg (Ne.symm (mt inner_self_eq_zero.mp hz))
  have hbb_pos : 0 < ⟪Xb, Xb⟫ := hpos Xb (hli.ne_zero 1)
  have hXaXb : ⟪Xb, Xa⟫ = ⟪Xa, Xb⟫ := real_inner_comm _ _
  let t : ℝ := -⟪Xa, Xb⟫ / ⟪Xb, Xb⟫
  have hlin_ne : Xa + t • Xb ≠ 0 := fun h0 ↦ by
    have hc := Fintype.linearIndependent_iff.mp hli ![1, t]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul] at hc
    simpa using hc h0 0
  let Δ : ℝ := ⟪Xa, Xa⟫ * ⟪Xb, Xb⟫ - ⟪Xa, Xb⟫ ^ 2
  have hΔ_pos : 0 < Δ := by
    have hp := hpos _ hlin_ne
    have hexp : ⟪Xa + t • Xb, Xa + t • Xb⟫ = Δ / ⟪Xb, Xb⟫ := by
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
      rw [hXaXb]; dsimp only [t, Δ]; field_simp; ring
    rwa [hexp, div_pos_iff_of_pos_right hbb_pos] at hp
  have hΔ_ne : Δ ≠ 0 := hΔ_pos.ne'
  let lam : ℝ := (-θa * ⟪Xb, Xb⟫ + θb * ⟪Xa, Xb⟫) / Δ
  let mu : ℝ := (-θb * ⟪Xa, Xa⟫ + θa * ⟪Xa, Xb⟫) / Δ
  have hsol : θa + ⟪lam • Xa + mu • Xb, Xa⟫ = 0 ∧ θb + ⟪lam • Xa + mu • Xb, Xb⟫ = 0 := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hXaXb,
      inner_add_left, real_inner_smul_left, real_inner_smul_left]
    dsimp only [lam, mu]; constructor <;> (field_simp [hΔ_ne]; dsimp only [Δ]; ring)
  refine ⟨(lam, mu), hsol, fun ⟨lam', mu'⟩ ⟨h1', h2'⟩ ↦ ?_⟩
  dsimp only at h1' h2'; have h1 := hsol.1; have h2 := hsol.2
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hXaXb] at h1 h1'
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left] at h2 h2'
  let d : E := (lam' - lam) • Xa + (mu' - mu) • Xb
  have hdXa : ⟪d, Xa⟫ = 0 := by
    dsimp only [d]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hXaXb]; linarith
  have hdXb : ⟪d, Xb⟫ = 0 := by
    dsimp only [d]; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]; linarith
  have hdd : ⟪d, d⟫ = 0 := by
    nth_rw 2 [show d = (lam' - lam) • Xa + (mu' - mu) • Xb from rfl]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hdXa, hdXb]; ring
  have hcoeff := Fintype.linearIndependent_iff.mp hli ![lam' - lam, mu' - mu] (by
    simpa [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, d] using
      inner_self_eq_zero.mp hdd)
  exact Prod.ext (sub_eq_zero.mp (hcoeff 0)) (sub_eq_zero.mp (hcoeff 1))

private lemma ribaucour_center_perp_side {Xa Xb : E} {θa θb θaa θab θba θbb lam mu v0 v1 : ℝ}
    (r : E) (haa : 2 * θaa = ⟪Xa, Xa⟫) (hbb : 2 * θbb = ⟪Xb, Xb⟫)
    (hsum : θab + θba = ⟪Xa, Xb⟫) (haa_ne : θaa ≠ 0)
    (hlam : θa + ⟪lam • Xa + mu • Xb, Xa⟫ = 0) (hmu : θb + ⟪lam • Xa + mu • Xb, Xb⟫ = 0)
    (hv0 : θaa * v0 + θab * v1 = θa) (hv1 : θba * v0 + θbb * v1 = θb) :
    let r_a := r - (θa / θaa) • Xa; let r_ab := r - (v0 • Xa + v1 • Xb)
    let Xb_a := Xb - (θab / θaa) • Xa; let c := r + lam • Xa + mu • Xb
    ⟪midpoint ℝ r_a r_ab -ᵥ c, Xb_a⟫ = 0 ∧ c ∈ AffineSubspace.perpBisector r_a r_ab := by
  dsimp only
  have hXaXb : ⟪Xb, Xa⟫ = ⟪Xa, Xb⟫ := real_inner_comm _ _
  have hwXa : ⟪lam • Xa + mu • Xb, Xa⟫ = -θa := by linarith
  have hwXb : ⟪lam • Xa + mu • Xb, Xb⟫ = -θb := by linarith
  have hXa_Xba : ⟪Xa, Xb - (θab / θaa) • Xa⟫ = θba - θab := by
    rw [inner_sub_right, real_inner_smul_right, ← hsum, ← haa]; field_simp; ring
  have hXba_sq :
      ⟪Xb - (θab / θaa) • Xa, Xb - (θab / θaa) • Xa⟫ = 2 * (θbb - θab * θba / θaa) := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    rw [hXaXb, ← hbb, ← haa, ← hsum]; field_simp; ring
  have hv0_eq : v0 = θa / θaa - v1 * (θab / θaa) := by
    have : θaa * v0 = θa - θab * v1 := by linarith
    field_simp; linarith
  have hrab_diff : r - (v0 • Xa + v1 • Xb) -ᵥ (r - (θa / θaa) • Xa) =
      (-v1) • (Xb - (θab / θaa) • Xa) := by rw [vsub_eq_sub, hv0_eq]; module
  have hmid : midpoint ℝ (r - (θa / θaa) • Xa) (r - (v0 • Xa + v1 • Xb)) -ᵥ
      (r + lam • Xa + mu • Xb) =
      -(lam • Xa + mu • Xb) - (θa / θaa) • Xa - (v1 / 2) • (Xb - (θab / θaa) • Xa) := by
    rw [vsub_eq_sub, midpoint_eq_smul_add, invOf_eq_inv, hv0_eq]; norm_num; module
  have hperp : ⟪midpoint ℝ (r - (θa / θaa) • Xa) (r - (v0 • Xa + v1 • Xb)) -ᵥ
      (r + lam • Xa + mu • Xb), Xb - (θab / θaa) • Xa⟫ = 0 := by
    rw [hmid, inner_sub_left, inner_sub_left, inner_neg_left, real_inner_smul_left,
      real_inner_smul_left, inner_sub_right, real_inner_smul_right, hwXb, hwXa, hXa_Xba, hXba_sq]
    have hv_rel : θaa * θb - θba * θa = v1 * (θaa * θbb - θab * θba) := by
      linear_combination θba * hv0 - θaa * hv1
    field_simp; linarith
  refine ⟨hperp, ?_⟩
  rw [AffineSubspace.mem_perpBisector_iff_inner_eq_zero, ← neg_vsub_eq_vsub_rev,
    inner_neg_left, hrab_diff, real_inner_smul_right, hperp]; ring

/-- **Four perpendicular-bisector characterization**:
given pointwise Ribaucour superposition data `(Xa, Xb, θa, θb, θaa, θab, θba, θbb)` satisfying the
quadratic and off-diagonal constraints, linear independence of `Xa, Xb`, nondegeneracy, and circle
center `c = r + λ • X_a + μ • X_b` satisfying the circle-center equations, we have
`¬ Collinear ℝ {r, r_a, r_b}`, `r_ab ∈ affineSpan ℝ {r, r_a, r_b}`,
`c ∈ affineSpan ℝ {r, r_a, r_b}`, the orthogonality identities for `[r_a, r_ab]` and
`[r_b, r_ab]`, and `c` lies on all four perpendicular bisectors. -/
theorem ribaucourCenter_mem_four_perpBisectors (r Xa Xb : E)
    {θa θb θaa θab θba θbb lam mu : ℝ} (haa : 2 * θaa = ⟪Xa, Xa⟫) (hbb : 2 * θbb = ⟪Xb, Xb⟫)
    (hsum : θab + θba = ⟪Xa, Xb⟫) (haa_ne : θaa ≠ 0) (hbb_ne : θbb ≠ 0)
    (ha_ne : θa ≠ 0) (hb_ne : θb ≠ 0) (hdet : θaa * θbb - θab * θba ≠ 0)
    (hli : LinearIndependent ℝ ![Xa, Xb])
    (hlam : θa + ⟪lam • Xa + mu • Xb, Xa⟫ = 0) (hmu : θb + ⟪lam • Xa + mu • Xb, Xb⟫ = 0) :
    let Θ₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![θaa, θab], ![θba, θbb]]
    let v : Fin 2 → ℝ := Θ₂⁻¹ *ᵥ ![θa, θb]
    let r_a : E := r - (θa / θaa) • Xa; let r_b : E := r - (θb / θbb) • Xb
    let r_ab : E := r - (v 0 • Xa + v 1 • Xb)
    let Xb_a : E := Xb - (θab / θaa) • Xa; let Xa_b : E := Xa - (θba / θbb) • Xb
    let c : E := r + lam • Xa + mu • Xb
    ¬ Collinear ℝ ({r, r_a, r_b} : Set E) ∧
    r_ab ∈ affineSpan ℝ ({r, r_a, r_b} : Set E) ∧ c ∈ affineSpan ℝ ({r, r_a, r_b} : Set E) ∧
    ⟪midpoint ℝ r_a r_ab -ᵥ c, Xb_a⟫ = 0 ∧ ⟪midpoint ℝ r_b r_ab -ᵥ c, Xa_b⟫ = 0 ∧
    c ∈ AffineSubspace.perpBisector r r_a ∧ c ∈ AffineSubspace.perpBisector r r_b ∧
    c ∈ AffineSubspace.perpBisector r_a r_ab ∧ c ∈ AffineSubspace.perpBisector r_b r_ab := by
  dsimp only
  let Θ₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![θaa, θab], ![θba, θbb]]
  let v : Fin 2 → ℝ := Θ₂⁻¹ *ᵥ ![θa, θb]
  let r_a : E := r - (θa / θaa) • Xa; let r_b : E := r - (θb / θbb) • Xb
  let r_ab : E := r - (v 0 • Xa + v 1 • Xb); let c : E := r + lam • Xa + mu • Xb
  have hΘ₂v : Θ₂ *ᵥ v = ![θa, θb] := by
    dsimp only [v]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Θ₂
      (by rw [Matrix.det_fin_two]; exact hdet.isUnit), Matrix.one_mulVec]
  have hv0 : θaa * v 0 + θab * v 1 = θa := by
    simpa [Θ₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hΘ₂v 0
  have hv1 : θba * v 0 + θbb * v 1 = θb := by
    simpa [Θ₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hΘ₂v 1
  have hncol : ¬ Collinear ℝ ({r, r_a, r_b} : Set E) := fun hcol ↦ by
    obtain ⟨w, hw⟩ :=
      (collinear_iff_of_mem (by simp : r ∈ ({r, r_a, r_b} : Set E))).mp hcol
    obtain ⟨s₁, hs₁⟩ := hw r_a (by simp); obtain ⟨s₂, hs₂⟩ := hw r_b (by simp)
    have hda : -(θa / θaa) • Xa = s₁ • w := by
      have : r_a - r = -(θa / θaa) • Xa := by dsimp [r_a]; module
      rw [← this, hs₁, vadd_eq_add]; module
    have hdb : -(θb / θbb) • Xb = s₂ • w := by
      have : r_b - r = -(θb / θbb) • Xb := by dsimp [r_b]; module
      rw [← this, hs₂, vadd_eq_add]; module
    have hlin0 : (s₂ * -(θa / θaa)) • Xa + (-(s₁ * -(θb / θbb))) • Xb = 0 := by
      calc _ = s₂ • (-(θa / θaa) • Xa) - s₁ • (-(θb / θbb) • Xb) := by module
        _ = 0 := by rw [hda, hdb]; module
    have hc := Fintype.linearIndependent_iff.mp hli ![s₂ * -(θa / θaa), -(s₁ * -(θb / θbb))]
      (by simpa [Fin.sum_univ_two] using hlin0)
    have hs20 : s₂ = 0 := (mul_eq_zero.mp (by simpa using hc 0)).resolve_right
      (neg_ne_zero.mpr (div_ne_zero ha_ne haa_ne))
    rw [hs20, zero_smul] at hdb
    exact hli.ne_zero 1
      ((smul_eq_zero.mp hdb).resolve_left (neg_ne_zero.mpr (div_ne_zero hb_ne hbb_ne)))
  have hr_mem : r ∈ affineSpan ℝ ({r, r_a, r_b} : Set E) := mem_affineSpan ℝ (by simp)
  have hdir : ∀ (z : E) (θ₁ θ₀ : ℝ), θ₁ ≠ 0 → θ₀ ≠ 0 →
      r - (θ₁ / θ₀) • z ∈ ({r, r_a, r_b} : Set E) →
      z ∈ (affineSpan ℝ ({r, r_a, r_b} : Set E)).direction := fun z θ₁ θ₀ h1 h0 hz ↦ by
    have hzeq : z = -(θ₀ / θ₁) • (r - (θ₁ / θ₀) • z -ᵥ r) := by
      change z = -(θ₀ / θ₁) • (r - (θ₁ / θ₀) • z - r)
      rw [sub_sub_cancel_left, smul_neg, neg_smul, neg_neg, smul_smul]; field_simp; simp
    rw [hzeq]; exact Submodule.smul_mem _ _ (vsub_mem_direction (mem_affineSpan ℝ hz) hr_mem)
  have hXa_dir := hdir Xa θa θaa ha_ne haa_ne (by simp [r_a])
  have hXb_dir := hdir Xb θb θbb hb_ne hbb_ne (by simp [r_b])
  have hrab_mem : r_ab ∈ affineSpan ℝ ({r, r_a, r_b} : Set E) := by
    simpa [r_ab, sub_eq_add_neg, add_comm] using AffineSubspace.vadd_mem_of_mem_direction
      (Submodule.neg_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ hXa_dir) (Submodule.smul_mem _ _ hXb_dir))) hr_mem
  have hc_mem : c ∈ affineSpan ℝ ({r, r_a, r_b} : Set E) := by
    simpa [c, add_assoc, add_comm] using AffineSubspace.vadd_mem_of_mem_direction
      (Submodule.add_mem _ (Submodule.smul_mem _ _ hXa_dir) (Submodule.smul_mem _ _ hXb_dir))
      hr_mem
  have hperp_r : ∀ (z : E) (θ₁ θ₀ : ℝ), 2 * θ₀ = ⟪z, z⟫ → θ₀ ≠ 0 →
      ⟪lam • Xa + mu • Xb, z⟫ = -θ₁ →
      c ∈ AffineSubspace.perpBisector r (r - (θ₁ / θ₀) • z) :=
    fun z θ₁ θ₀ hzz h0 hw ↦ by
      rw [AffineSubspace.mem_perpBisector_iff_inner_eq_zero]
      have hdiff : (r - (θ₁ / θ₀) • z) -ᵥ r = -(θ₁ / θ₀) • z := by rw [vsub_eq_sub]; module
      have hmid : c -ᵥ midpoint ℝ r (r - (θ₁ / θ₀) • z) =
          (lam • Xa + mu • Xb) + (θ₁ / (2 * θ₀)) • z := by
        rw [vsub_eq_sub, midpoint_eq_smul_add, invOf_eq_inv]; dsimp [c]; norm_num; module
      rw [hmid, hdiff, real_inner_smul_right, inner_add_left, real_inner_smul_left, hw, ← hzz]
      field_simp; ring
  have hside_a := ribaucour_center_perp_side r haa hbb hsum haa_ne hlam hmu hv0 hv1
  have hside_b := ribaucour_center_perp_side (Xa := Xb) (Xb := Xa) r hbb haa
    (by rw [add_comm, real_inner_comm, hsum]) hbb_ne
    (by simpa [add_comm (lam • Xa)] using hmu) (by simpa [add_comm (lam • Xa)] using hlam)
    (by linarith : θbb * v 1 + θba * v 0 = θb) (by linarith : θab * v 1 + θaa * v 0 = θa)
  rw [show r + mu • Xb + lam • Xa = c by dsimp [c]; module,
    show r - (v 1 • Xb + v 0 • Xa) = r_ab by dsimp [r_ab]; module] at hside_b
  exact ⟨hncol, hrab_mem, hc_mem, hside_a.1, hside_b.1,
    hperp_r Xa θa θaa haa haa_ne (by linarith), hperp_r Xb θb θbb hbb hbb_ne (by linarith),
    hside_a.2, hside_b.2⟩

/-- **Demoulin's concircularity theorem**:
under the quadratic and off-diagonal Ribaucour constraints and nondegeneracy hypotheses, the four
points `r, r_a, r_b, r_ab` of the superposition of two scalar Ribaucour transformations are
concircular (`Concyclic ({r, r_a, r_b, r_ab} : Set E)`). -/
theorem ribaucourQuad_concyclic (r Xa Xb : E) {θa θb θaa θab θba θbb : ℝ}
    (haa : 2 * θaa = ⟪Xa, Xa⟫) (hbb : 2 * θbb = ⟪Xb, Xb⟫)
    (hsum : θab + θba = ⟪Xa, Xb⟫) (haa_ne : θaa ≠ 0) (hbb_ne : θbb ≠ 0)
    (ha_ne : θa ≠ 0) (hb_ne : θb ≠ 0) (hdet : θaa * θbb - θab * θba ≠ 0)
    (hli : LinearIndependent ℝ ![Xa, Xb]) :
    let Θ₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![θaa, θab], ![θba, θbb]]
    let v : Fin 2 → ℝ := Θ₂⁻¹ *ᵥ ![θa, θb]
    let r_a : E := r - (θa / θaa) • Xa; let r_b : E := r - (θb / θbb) • Xb
    let r_ab : E := r - (v 0 • Xa + v 1 • Xb)
    Concyclic ({r, r_a, r_b, r_ab} : Set E) := by
  dsimp only
  obtain ⟨⟨lam, mu⟩, ⟨hlam, hmu⟩, _⟩ := existsUnique_ribaucourCenterParams hli θa θb
  obtain ⟨hncol, hrab_mem, hc_mem, _, _, hc1, hc2, hc3, hc4⟩ :=
    ribaucourCenter_mem_four_perpBisectors r Xa Xb haa hbb hsum haa_ne hbb_ne ha_ne hb_ne hdet
      hli hlam hmu
  exact (circularQuad_four_perpBisectors_iff hncol).mpr
    ⟨hrab_mem, _, hc_mem, hc1, hc2, hc3, hc4⟩

/-- Opposite-angle sum `π` and vanishing unit-tangent inner-product sum for a Ribaucour
superposition quadrilateral when `r_a` and `r_b` lie on strictly opposite sides of the diagonal
`line[ℝ, r, r_ab]`. -/
theorem ribaucourQuad_opp_angles_and_unitTangents (r Xa Xb : E) {θa θb θaa θab θba θbb : ℝ}
    (haa : 2 * θaa = ⟪Xa, Xa⟫) (hbb : 2 * θbb = ⟪Xb, Xb⟫)
    (hsum : θab + θba = ⟪Xa, Xb⟫) (haa_ne : θaa ≠ 0) (hbb_ne : θbb ≠ 0)
    (ha_ne : θa ≠ 0) (hb_ne : θb ≠ 0) (hdet : θaa * θbb - θab * θba ≠ 0)
    (hli : LinearIndependent ℝ ![Xa, Xb])
    (hopp :
      let Θ₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![θaa, θab], ![θba, θbb]]
      let v : Fin 2 → ℝ := Θ₂⁻¹ *ᵥ ![θa, θb]
      let r_a : E := r - (θa / θaa) • Xa; let r_b : E := r - (θb / θbb) • Xb
      let r_ab : E := r - (v 0 • Xa + v 1 • Xb)
      line[ℝ, r, r_ab].SOppSide r_a r_b) :
    let Θ₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![θaa, θab], ![θba, θbb]]
    let v : Fin 2 → ℝ := Θ₂⁻¹ *ᵥ ![θa, θb]
    let r_a : E := r - (θa / θaa) • Xa; let r_b : E := r - (θb / θbb) • Xb
    let r_ab : E := r - (v 0 • Xa + v 1 • Xb)
    InnerProductGeometry.angle (r -ᵥ r_a) (r_ab -ᵥ r_a) +
      InnerProductGeometry.angle (r -ᵥ r_b) (r_ab -ᵥ r_b) = Real.pi ∧
    ⟪unitEdgeTangent r r_a, unitEdgeTangent r_a r_ab⟫ +
      ⟪unitEdgeTangent r r_b, unitEdgeTangent r_b r_ab⟫ = 0 :=
  let hcirc :=
    ribaucourQuad_concyclic r Xa Xb haa hbb hsum haa_ne hbb_ne ha_ne hb_ne hdet hli
  ⟨circularQuad_opposite_angles_add_eq_pi hcirc hopp,
    circularQuad_unitTangent_inner_add_eq_zero hcirc hopp⟩

end DemoulinConcircularity

/-! ### 2. Concrete 3D Curved Cylindrical Witness (`EuclideanSpace ℝ (Fin 3)`) -/

section Witness3DRibaucour

/-- Open parameter box `(1, 2) × (-1/2, 1/2) × (0, 1)` for the curved 3D cylindrical Ribaucour
witness. -/
noncomputable def ribaucourWitnessDomain : Set (Fin 3 → ℝ) :=
  Set.univ.pi ![Set.Ioo (1 : ℝ) 2, Set.Ioo (-(1 / 2 : ℝ)) (1 / 2), Set.Ioo (0 : ℝ) 1]

/-- Definitional unfolding of `ribaucourWitnessDomain`. -/
theorem ribaucourWitnessDomain_def : ribaucourWitnessDomain =
    Set.univ.pi ![Set.Ioo (1 : ℝ) 2, Set.Ioo (-(1 / 2 : ℝ)) (1 / 2), Set.Ioo (0 : ℝ) 1] := by
  rfl

/-- Cylindrical coordinate surface `r(u) = (u₀ cos u₁, u₀ sin u₁, u₂)` in
`EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def ribaucourWitnessR (u : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![u 0 * Real.cos (u 1), u 0 * Real.sin (u 1), u 2]

/-- Definitional unfolding of `ribaucourWitnessR`. -/
theorem ribaucourWitnessR_def (u : Fin 3 → ℝ) : ribaucourWitnessR u =
    (EuclideanSpace.equiv (Fin 3) ℝ).symm ![u 0 * Real.cos (u 1), u 0 * Real.sin (u 1), u 2] :=
  by rfl

/-- Pointwise evaluation of `ribaucourWitnessR`. -/
@[simp, grind =]
theorem ribaucourWitnessR_apply (u : Fin 3 → ℝ) : ribaucourWitnessR u =
    (EuclideanSpace.equiv (Fin 3) ℝ).symm
      ![u 0 * Real.cos (u 1), u 0 * Real.sin (u 1), u 2] := by rfl

private noncomputable def witFrame (i : Fin 3) (u : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  match i with
  | 0 => (EuclideanSpace.equiv (Fin 3) ℝ).symm ![Real.cos (u 1), Real.sin (u 1), 0]
  | 1 => (EuclideanSpace.equiv (Fin 3) ℝ).symm ![-Real.sin (u 1), Real.cos (u 1), 0]
  | 2 => (EuclideanSpace.equiv (Fin 3) ℝ).symm ![0, 0, 1]

private def witLame (i : Fin 3) (u : Fin 3 → ℝ) : ℝ := match i with | 0 => 1 | 1 => u 0 | 2 => 1
private def witBeta (i j : Fin 3) (_u : Fin 3 → ℝ) : ℝ := if i = 0 ∧ j = 1 then 1 else 0
private def witYstara (i : Fin 3) (u : Fin 3 → ℝ) : ℝ := match i with | 0 => 1 | 1 => u 0 | 2 => 0
private def witYstarb (i : Fin 3) (_u : Fin 3 → ℝ) : ℝ := match i with | 0 => 0 | 1 => 1 | 2 => 1
private noncomputable def witOmegaa (u : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm
    ![u 0 * Real.cos (u 1) + 20, u 0 * Real.sin (u 1), 0]
private noncomputable def witOmegab (u : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm
    ![Real.cos (u 1), Real.sin (u 1), u 2 + 20]
private noncomputable def witOmega (u : Fin 3 → ℝ) (p : Fin 2) : EuclideanSpace ℝ (Fin 3) :=
  if p = 0 then witOmegaa u else witOmegab u
private noncomputable def witYstar (i : Fin 3) (u : Fin 3 → ℝ) (p : Fin 2) : ℝ :=
  if p = 0 then witYstara i u else witYstarb i u
private noncomputable def witChia (u : Fin 3 → ℝ) : ℝ := (1 / 2 : ℝ) * u 0 ^ 2 + 10
private noncomputable def witChib (u : Fin 3 → ℝ) : ℝ := (1 / 2 : ℝ) * u 2 ^ 2
private noncomputable def witChi (u : Fin 3 → ℝ) (p : Fin 2) : ℝ :=
  if p = 0 then witChia u else witChib u
private noncomputable def witPhi (u : Fin 3 → ℝ) (p : Fin 2) : ℝ :=
  ⟪witOmega u p, ribaucourWitnessR u⟫ - witChi u p

/-- Concrete `2 × 2` Ribaucour matrix potential `Θ` for the curved 3D cylindrical witness. -/
noncomputable def ribaucourWitnessTheta (u : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![
    ![(1 / 2 : ℝ) * ((u 0 * Real.cos (u 1) + 20) ^ 2 + (u 0 * Real.sin (u 1)) ^ 2),
      20 * Real.cos (u 1) + 1],
    ![u 0 - 1, (1 / 2 : ℝ) * (1 + (u 2 + 20) ^ 2)]]

/-- Definitional unfolding of `ribaucourWitnessTheta`. -/
theorem ribaucourWitnessTheta_def (u : Fin 3 → ℝ) : ribaucourWitnessTheta u = Matrix.of ![
    ![(1 / 2 : ℝ) * ((u 0 * Real.cos (u 1) + 20) ^ 2 + (u 0 * Real.sin (u 1)) ^ 2),
      20 * Real.cos (u 1) + 1],
    ![u 0 - 1, (1 / 2 : ℝ) * (1 + (u 2 + 20) ^ 2)]] := by rfl

/-- Pointwise evaluation of `ribaucourWitnessTheta`. -/
@[simp, grind =]
theorem ribaucourWitnessTheta_apply (u : Fin 3 → ℝ) : ribaucourWitnessTheta u = Matrix.of ![
    ![(1 / 2 : ℝ) * ((u 0 * Real.cos (u 1) + 20) ^ 2 + (u 0 * Real.sin (u 1)) ^ 2),
      20 * Real.cos (u 1) + 1],
    ![u 0 - 1, (1 / 2 : ℝ) * (1 + (u 2 + 20) ^ 2)]] := by rfl

private lemma coordPartial_of_hasDerivAt {f : (Fin 3 → ℝ) → ℝ} {f' : ℝ} {i : Fin 3}
    {x : Fin 3 → ℝ} (hf : HasDerivAt (fun t ↦ f (Function.update x i t)) f' (x i)) :
    coordPartial f i x = f' := by rw [coordPartial_def, hf.deriv]

private lemma coordPartial_euc3_vec3 (a b c : (Fin 3 → ℝ) → ℝ) (a' b' c' : ℝ)
    (i : Fin 3) (x : Fin 3 → ℝ) (ha : HasDerivAt (fun t ↦ a (Function.update x i t)) a' (x i))
    (hb : HasDerivAt (fun t ↦ b (Function.update x i t)) b' (x i))
    (hc : HasDerivAt (fun t ↦ c (Function.update x i t)) c' (x i)) :
    coordPartial (fun y ↦ (EuclideanSpace.equiv (Fin 3) ℝ).symm ![a y, b y, c y]) i x =
      (EuclideanSpace.equiv (Fin 3) ℝ).symm ![a', b', c'] := by
  have hpi : HasDerivAt (fun t ↦ ![a (Function.update x i t),
      b (Function.update x i t), c (Function.update x i t)]) ![a', b', c'] (x i) :=
    hasDerivAt_pi.mpr fun k ↦ by fin_cases k <;> assumption
  rw [coordPartial_def]
  let L := (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap
  exact (L.hasFDerivAt.comp_hasDerivAt (x i) hpi).deriv

private lemma contDiffOn_euc3_vec3 {n : WithTop ℕ∞} {U : Set (Fin 3 → ℝ)}
    {a b c : (Fin 3 → ℝ) → ℝ} (ha : ContDiffOn ℝ n a U) (hb : ContDiffOn ℝ n b U)
    (hc : ContDiffOn ℝ n c U) :
    ContDiffOn ℝ n (fun y ↦ (EuclideanSpace.equiv (Fin 3) ℝ).symm ![a y, b y, c y]) U :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.contDiff.comp_contDiffOn
    (contDiffOn_pi.mpr fun k ↦ by fin_cases k <;> assumption)

private lemma hasDerivAt_coord_update (k i : Fin 3) (x : Fin 3 → ℝ) :
    HasDerivAt (fun t ↦ Function.update x i t k) (if k = i then 1 else 0) (x i) := by
  by_cases hki : k = i
  · subst hki; simpa using (hasDerivAt_id (x k)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ Function.update_self k t x)
  · simpa [hki, Function.update_of_ne hki] using hasDerivAt_const (x i) (x k)

private lemma hasDerivAt_cos_coord1 (i : Fin 3) (x : Fin 3 → ℝ) :
    HasDerivAt (fun t ↦ Real.cos (Function.update x i t 1))
      (-Real.sin (x 1) * (if (1 : Fin 3) = i then 1 else 0)) (x i) := by
  have hc : HasDerivAt Real.cos (-Real.sin (x 1)) (Function.update x i (x i) 1) := by
    rw [Function.update_eq_self]; exact Real.hasDerivAt_cos (x 1)
  exact hc.comp (x i) (hasDerivAt_coord_update 1 i x)

private lemma hasDerivAt_sin_coord1 (i : Fin 3) (x : Fin 3 → ℝ) :
    HasDerivAt (fun t ↦ Real.sin (Function.update x i t 1))
      (Real.cos (x 1) * (if (1 : Fin 3) = i then 1 else 0)) (x i) := by
  have hs : HasDerivAt Real.sin (Real.cos (x 1)) (Function.update x i (x i) 1) := by
    rw [Function.update_eq_self]; exact Real.hasDerivAt_sin (x 1)
  exact hs.comp (x i) (hasDerivAt_coord_update 1 i x)

private lemma wit_euc3_inner_gen (a b : EuclideanSpace ℝ (Fin 3)) :
    ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three]
  simp [add_assoc]; ring

private lemma wit_euc3_inner (a b : Fin 3 → ℝ) :
    ⟪(EuclideanSpace.equiv (Fin 3) ℝ).symm a, (EuclideanSpace.equiv (Fin 3) ℝ).symm b⟫ =
      a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := wit_euc3_inner_gen _ _

private lemma witTheta_bounds {u : Fin 3 → ℝ} (hu : u ∈ ribaucourWitnessDomain) :
    162 ≤ ribaucourWitnessTheta u 0 0 ∧ ribaucourWitnessTheta u 0 0 ≤ 242 ∧
    200 ≤ ribaucourWitnessTheta u 1 1 ∧ ribaucourWitnessTheta u 1 1 ≤ 221 ∧
    |ribaucourWitnessTheta u 0 1| ≤ 21 ∧ |ribaucourWitnessTheta u 1 0| ≤ 1 ∧
    32379 ≤ (ribaucourWitnessTheta u).det := by
  have hu0 := hu 0 (Set.mem_univ 0); have hu2 := hu 2 (Set.mem_univ 2)
  simp only [Set.mem_Ioo, Matrix.cons_val_zero, Matrix.cons_val] at hu0 hu2
  have hcos_b := abs_le.mp (Real.abs_cos_le_one (u 1)); have hsc := Real.cos_sq_add_sin_sq (u 1)
  have h00 : ribaucourWitnessTheta u 0 0 =
      (1 / 2 : ℝ) * (u 0 ^ 2 + 40 * u 0 * Real.cos (u 1) + 400) := by
    simp only [ribaucourWitnessTheta_apply, Matrix.of_apply, Matrix.cons_val_zero]
    linear_combination (1 / 2 : ℝ) * u 0 ^ 2 * hsc
  have h11 : ribaucourWitnessTheta u 1 1 = (1 / 2 : ℝ) * (1 + (u 2 + 20) ^ 2) := by
    simp [ribaucourWitnessTheta_apply]
  have h00_lo : 162 ≤ ribaucourWitnessTheta u 0 0 := by rw [h00]; nlinarith [hu0.1, hu0.2]
  have h11_lo : 200 ≤ ribaucourWitnessTheta u 1 1 := by rw [h11]; nlinarith [hu2.1, hu2.2]
  have h01 : |ribaucourWitnessTheta u 0 1| ≤ 21 := by
    simp only [ribaucourWitnessTheta_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h10 : |ribaucourWitnessTheta u 1 0| ≤ 1 := by
    simp only [ribaucourWitnessTheta_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hprod : |ribaucourWitnessTheta u 0 1 * ribaucourWitnessTheta u 1 0| ≤ 21 := by
    rw [abs_mul]; nlinarith [abs_nonneg (ribaucourWitnessTheta u 0 1),
      abs_nonneg (ribaucourWitnessTheta u 1 0)]
  have hprod' := (abs_le.mp hprod).2
  refine ⟨h00_lo, by rw [h00]; nlinarith [hu0.1, hu0.2], h11_lo,
    by rw [h11]; nlinarith [hu2.1, hu2.2], h01, h10, ?_⟩
  rw [Matrix.det_fin_two]; nlinarith

private lemma witPhi_bounds {u : Fin 3 → ℝ} (hu : u ∈ ribaucourWitnessDomain) :
    |witPhi u 0| ≤ 50 ∧ |witPhi u 1| ≤ 23 := by
  have hu0 := hu 0 (Set.mem_univ 0); have hu2 := hu 2 (Set.mem_univ 2)
  simp only [Set.mem_Ioo, Matrix.cons_val_zero, Matrix.cons_val] at hu0 hu2
  have hcos_b := abs_le.mp (Real.abs_cos_le_one (u 1)); have hsc := Real.cos_sq_add_sin_sq (u 1)
  have h0 : witPhi u 0 = (1 / 2 : ℝ) * u 0 ^ 2 + 20 * u 0 * Real.cos (u 1) - 10 := by
    simp only [witPhi, witOmega, witOmegaa, witChi, witChia, ribaucourWitnessR_apply,
      ↓reduceIte, wit_euc3_inner, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination u 0 ^ 2 * hsc
  have h1 : witPhi u 1 = u 0 + (1 / 2 : ℝ) * u 2 ^ 2 + 20 * u 2 := by
    simp only [witPhi, witOmega, witOmegab, witChi, witChib, ribaucourWitnessR_apply,
      one_ne_zero, ↓reduceIte, wit_euc3_inner, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    linear_combination u 0 * hsc
  exact ⟨abs_le.mpr
    ⟨by rw [h0]; nlinarith [hu0.1, hu0.2], by rw [h0]; nlinarith [hu0.1, hu0.2]⟩,
    abs_le.mpr ⟨by rw [h1]; nlinarith [hu0.1, hu2.1], by rw [h1]; nlinarith [hu0.2, hu2.2]⟩⟩

private lemma witHhat_pos (m : Fin 3) {u : Fin 3 → ℝ} (hu : u ∈ ribaucourWitnessDomain) :
    0 < fundamentalTransformH witLame witYstar ribaucourWitnessTheta witPhi m u := by
  obtain ⟨h00l, h00h, h11l, h11h, h01b, h10b, hdet⟩ := witTheta_bounds hu
  obtain ⟨hφ0, hφ1⟩ := witPhi_bounds hu
  let Θ := ribaucourWitnessTheta u; let φ := witPhi u
  have hdet_pos : 0 < Θ.det := by linarith
  have hinv : Θ⁻¹ = Θ.det⁻¹ • Matrix.of ![![Θ 1 1, -Θ 0 1], ![-Θ 1 0, Θ 0 0]] := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.adjugate_fin_two]
  have hinv0 : (Θ⁻¹ *ᵥ φ) 0 = (Θ 1 1 * φ 0 - Θ 0 1 * φ 1) / Θ.det := by
    rw [hinv]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, div_eq_inv_mul]; ring
  have hinv1 : (Θ⁻¹ *ᵥ φ) 1 = (-Θ 1 0 * φ 0 + Θ 0 0 * φ 1) / Θ.det := by
    rw [hinv]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, div_eq_inv_mul]; ring
  have hb0 : |Θ 1 1 * φ 0 - Θ 0 1 * φ 1| ≤ 11533 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ Θ 1 1)]
    nlinarith [abs_nonneg (φ 0), abs_nonneg (Θ 0 1), abs_nonneg (φ 1), h01b, hφ0, hφ1]
  have hb1 : |-Θ 1 0 * φ 0 + Θ 0 0 * φ 1| ≤ 5616 := by
    refine (abs_add_le _ _).trans ?_
    rw [neg_mul, abs_neg, abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ Θ 0 0)]
    nlinarith [abs_nonneg (Θ 1 0), abs_nonneg (φ 0), abs_nonneg (φ 1), h10b, hφ0, hφ1]
  have hu0 := hu 0 (Set.mem_univ 0); simp only [Set.mem_Ioo, Matrix.cons_val_zero] at hu0
  have hnum0 := abs_le.mp hb0; have hnum1 := abs_le.mp hb1
  rw [fundamentalTransformH_apply, dotProduct, Fin.sum_univ_two,
    show (ribaucourWitnessTheta u)⁻¹ *ᵥ witPhi u = Θ⁻¹ *ᵥ φ from rfl, hinv0, hinv1]
  fin_cases m <;> simp only [witLame, witYstar, witYstara, witYstarb, one_ne_zero, ↓reduceIte,
    zero_mul, one_mul, add_zero, zero_add]
  · rw [sub_pos, div_lt_one hdet_pos]; linarith
  · have hnum : 0 < u 0 * (Θ.det - (Θ 1 1 * φ 0 - Θ 0 1 * φ 1)) -
        (-Θ 1 0 * φ 0 + Θ 0 0 * φ 1) := by nlinarith [hu0.1]
    have heq : u 0 - (u 0 * ((Θ 1 1 * φ 0 - Θ 0 1 * φ 1) / Θ.det) +
        (-Θ 1 0 * φ 0 + Θ 0 0 * φ 1) / Θ.det) =
        (u 0 * (Θ.det - (Θ 1 1 * φ 0 - Θ 0 1 * φ 1)) -
          (-Θ 1 0 * φ 0 + Θ 0 0 * φ 1)) / Θ.det := by field_simp [hdet_pos.ne']; ring
    rw [heq]; exact div_pos hnum hdet_pos
  · rw [sub_pos, div_lt_one hdet_pos]; linarith

private lemma wit_hrX (m : Fin 3) (u : Fin 3 → ℝ) :
    coordPartial ribaucourWitnessR m u = witLame m u • witFrame m u := by
  change coordPartial (fun y ↦ (EuclideanSpace.equiv (Fin 3) ℝ).symm
    ![y 0 * Real.cos (y 1), y 0 * Real.sin (y 1), y 2]) m u = _
  rw [coordPartial_euc3_vec3 _ _ _ _ _ _ m u
    ((hasDerivAt_coord_update 0 m u).mul (hasDerivAt_cos_coord1 m u))
    ((hasDerivAt_coord_update 0 m u).mul (hasDerivAt_sin_coord1 m u))
    (hasDerivAt_coord_update 2 m u)]
  fin_cases m <;> · ext k; fin_cases k <;> simp [witLame, witFrame]

private lemma wit_hX_eq {m n : Fin 3} (hmn : m ≠ n) (u : Fin 3 → ℝ) :
    coordPartial (witFrame m) n u = witBeta m n u • witFrame n u := by
  fin_cases m
  · change coordPartial (fun y ↦ (EuclideanSpace.equiv (Fin 3) ℝ).symm
      ![Real.cos (y 1), Real.sin (y 1), 0]) n u = _
    rw [coordPartial_euc3_vec3 _ _ _ _ _ _ n u (hasDerivAt_cos_coord1 n u)
      (hasDerivAt_sin_coord1 n u) (hasDerivAt_const (u n) (0 : ℝ))]
    fin_cases n <;> simp_all [witBeta, witFrame]
  · change coordPartial (fun y ↦ (EuclideanSpace.equiv (Fin 3) ℝ).symm
      ![-Real.sin (y 1), Real.cos (y 1), 0]) n u = _
    rw [coordPartial_euc3_vec3 _ _ _ _ _ _ n u (hasDerivAt_sin_coord1 n u).neg
      (hasDerivAt_cos_coord1 n u) (hasDerivAt_const (u n) (0 : ℝ))]
    fin_cases n <;> simp_all [witBeta, witFrame]
  · change coordPartial
        (fun y ↦ (EuclideanSpace.equiv (Fin 3) ℝ).symm ![(0 : ℝ), 0, 1]) n u = _
    rw [coordPartial_euc3_vec3 _ _ _ _ _ _ n u (hasDerivAt_const (u n) (0 : ℝ))
      (hasDerivAt_const (u n) (0 : ℝ)) (hasDerivAt_const (u n) (1 : ℝ))]
    fin_cases n <;> simp_all [witBeta, witFrame]

private lemma wit_hh_eq {m n : Fin 3} (hmn : m ≠ n) (u : Fin 3 → ℝ) :
    coordPartial (witLame n) m u = witBeta m n u * witLame m u := by
  fin_cases n <;> fin_cases m
  · exact absurd rfl hmn
  · simpa [witLame, witBeta] using coordPartial_of_hasDerivAt (hasDerivAt_const (u 1) (1 : ℝ))
  · simpa [witLame, witBeta] using coordPartial_of_hasDerivAt (hasDerivAt_const (u 2) (1 : ℝ))
  · change coordPartial (fun y : Fin 3 → ℝ ↦ y 0) 0 u = witBeta 0 1 u * witLame 0 u
    rw [coordPartial_of_hasDerivAt (hasDerivAt_coord_update 0 0 u)]; simp [witLame, witBeta]
  · exact absurd rfl hmn
  · change coordPartial (fun y : Fin 3 → ℝ ↦ y 0) 2 u = witBeta 2 1 u * witLame 2 u
    rw [coordPartial_of_hasDerivAt (hasDerivAt_coord_update 0 2 u)]; simp [witLame, witBeta]
  · simpa [witLame, witBeta] using coordPartial_of_hasDerivAt (hasDerivAt_const (u 0) (1 : ℝ))
  · simpa [witLame, witBeta] using coordPartial_of_hasDerivAt (hasDerivAt_const (u 1) (1 : ℝ))
  · exact absurd rfl hmn

private lemma wit_hβ_eq (m n s : Fin 3) (u : Fin 3 → ℝ) :
    coordPartial (witBeta m n) s u = witBeta m s u * witBeta s n u := by
  rw [show witBeta m n = fun _ ↦ (if m = 0 ∧ n = 1 then (1 : ℝ) else 0) from rfl,
    coordPartial_of_hasDerivAt (hasDerivAt_const (u s) _)]; fin_cases s <;> simp [witBeta]

private lemma wit_hYs_eq {m n : Fin 3} (hmn : m ≠ n) (p : Fin 2) (u : Fin 3 → ℝ) :
    coordPartial (fun z ↦ witYstar n z p) m u = witBeta m n u * witYstar m u p := by
  fin_cases p <;> fin_cases n <;> fin_cases m <;>
    simp_all [witYstar, witYstara, witYstarb, witBeta]

private lemma wit_hΩ_pot :
    IsVecPotentialOn ribaucourWitnessDomain witFrame witYstar witOmega := by
  rw [isVecPotentialOn_def]; intro i p u _; fin_cases p
  · change coordPartial (fun y ↦ (EuclideanSpace.equiv (Fin 3) ℝ).symm
      ![y 0 * Real.cos (y 1) + 20, y 0 * Real.sin (y 1), 0]) i u = _
    rw [coordPartial_euc3_vec3 _ _ _ _ _ _ i u
      (((hasDerivAt_coord_update 0 i u).mul (hasDerivAt_cos_coord1 i u)).add
        (hasDerivAt_const (u i) 20))
      ((hasDerivAt_coord_update 0 i u).mul (hasDerivAt_sin_coord1 i u))
      (hasDerivAt_const (u i) (0 : ℝ))]
    fin_cases i <;> · ext k; fin_cases k <;> simp [witYstar, witYstara, witFrame]
  · change coordPartial (fun y ↦ (EuclideanSpace.equiv (Fin 3) ℝ).symm
      ![Real.cos (y 1), Real.sin (y 1), y 2 + 20]) i u = _
    rw [coordPartial_euc3_vec3 _ _ _ _ _ _ i u (hasDerivAt_cos_coord1 i u)
      (hasDerivAt_sin_coord1 i u)
      ((hasDerivAt_coord_update 2 i u).add (hasDerivAt_const (u i) 20))]
    fin_cases i <;> simp [witYstar, witYstarb, witFrame]

private lemma wit_hY_val (i : Fin 3) (u : Fin 3 → ℝ) (p : Fin 2) :
    ribaucourDualSol witOmega witFrame i u p = match p, i with
      | 0, 0 => u 0 + 20 * Real.cos (u 1) | 0, 1 => -20 * Real.sin (u 1) | 0, 2 => 0
      | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => u 2 + 20 := by
  have hsc := Real.cos_sq_add_sin_sq (u 1)
  rcases (by fin_cases p <;> simp : p = 0 ∨ p = 1) with rfl | rfl <;>
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
    simp only [ribaucourDualSol_apply, witOmega, witOmegaa, witOmegab, witFrame,
      one_ne_zero, ↓reduceIte] <;>
    rw [wit_euc3_inner] <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    first | linear_combination u 0 * hsc | linear_combination hsc | ring

private lemma wit_hΘ_pot (hU : IsOpen ribaucourWitnessDomain)
    (hΘ_cd : ContDiffOn ℝ 3 ribaucourWitnessTheta ribaucourWitnessDomain) :
    IsMatrixPotentialOn ribaucourWitnessDomain (ribaucourDualSol witOmega witFrame) witYstar
      ribaucourWitnessTheta := by
  rw [isMatrixPotentialOn_def]; intro i u hu; ext p q
  rw [← coordPartial_matrix_apply_loc hU (hΘ_cd.of_le (by norm_num)) hu i p q, Matrix.of_apply,
    wit_hY_val i u p]
  rcases (by fin_cases p <;> simp : p = 0 ∨ p = 1) with rfl | rfl <;>
    rcases (by fin_cases q <;> simp : q = 0 ∨ q = 1) with rfl | rfl
  · have h0d := ((hasDerivAt_coord_update 0 i u).mul (hasDerivAt_cos_coord1 i u)).add
      (hasDerivAt_const (u i) 20)
    rw [show (fun y ↦ ribaucourWitnessTheta y 0 0) = fun y ↦ (1 / 2 : ℝ) *
        ((y 0 * Real.cos (y 1) + 20) ^ 2 + (y 0 * Real.sin (y 1)) ^ 2) from rfl,
      coordPartial_of_hasDerivAt ((hasDerivAt_const (u i) (1 / 2 : ℝ)).mul ((h0d.pow 2).add
        (((hasDerivAt_coord_update 0 i u).mul (hasDerivAt_sin_coord1 i u)).pow 2)))]
    have hsc := Real.cos_sq_add_sin_sq (u 1)
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · simp only [Fin.isValue, Pi.add_apply, Pi.pow_apply, Pi.mul_apply, Function.update_eq_self,
        zero_mul, one_div, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, ↓reduceIte,
        one_ne_zero, mul_one, mul_zero, add_zero, witYstar, witYstara]
      linear_combination u 0 * hsc
    · simp only [Fin.isValue, Pi.add_apply, Pi.pow_apply, Pi.mul_apply, Function.update_eq_self,
        zero_mul, one_div, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, ↓reduceIte,
        zero_ne_one, zero_add, mul_one, mul_neg, witYstar, witYstara]
      ring
    · simp only [Fin.isValue, Pi.add_apply, Pi.pow_apply, Pi.mul_apply, Function.update_eq_self,
        zero_mul, one_div, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Fin.reduceEq, ↓reduceIte,
        mul_zero, add_zero, witYstar, witYstara]
  · rw [show (fun y ↦ ribaucourWitnessTheta y 0 1) = fun y ↦ 20 * Real.cos (y 1) + 1 from rfl,
      coordPartial_of_hasDerivAt (((hasDerivAt_const (u i) 20).mul
        (hasDerivAt_cos_coord1 i u)).add (hasDerivAt_const (u i) 1))]
    fin_cases i <;> simp [witYstar, witYstarb]
  · rw [show (fun y ↦ ribaucourWitnessTheta y 1 0) = fun y ↦ y 0 - 1 from rfl,
      coordPartial_of_hasDerivAt ((hasDerivAt_coord_update 0 i u).sub (hasDerivAt_const (u i) 1))]
    fin_cases i <;> simp [witYstar, witYstara]
  · rw [show (fun y ↦ ribaucourWitnessTheta y 1 1) =
        fun y ↦ (1 / 2 : ℝ) * (1 + (y 2 + 20) ^ 2) from rfl,
      coordPartial_of_hasDerivAt ((hasDerivAt_const (u i) (1 / 2 : ℝ)).mul
        ((hasDerivAt_const (u i) 1).add (((hasDerivAt_coord_update 2 i u).add
          (hasDerivAt_const (u i) 20)).pow 2)))]
    fin_cases i <;> simp [witYstar, witYstarb]

private lemma wit_hχ_eq (i : Fin 3) (p : Fin 2) (u : Fin 3 → ℝ) :
    coordPartial (fun y ↦ witChi y p) i u =
      ribaucourPosProj ribaucourWitnessR witFrame i u * witYstar i u p := by
  have hXcirc : ribaucourPosProj ribaucourWitnessR witFrame i u =
      match i with | 0 => u 0 | 1 => 0 | 2 => u 2 := by
    have hsc := Real.cos_sq_add_sin_sq (u 1)
    fin_cases i <;> simp only [ribaucourPosProj_apply, ribaucourWitnessR_apply, witFrame] <;>
      rw [wit_euc3_inner] <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      first | linear_combination u 0 * hsc | ring
  rw [hXcirc]; rcases (by fin_cases p <;> simp : p = 0 ∨ p = 1) with rfl | rfl
  · simp only [witChi, witChia, witYstar, witYstara, ↓reduceIte]
    rw [coordPartial_of_hasDerivAt (((hasDerivAt_const (u i) (1 / 2 : ℝ)).mul
      ((hasDerivAt_coord_update 0 i u).pow 2)).add (hasDerivAt_const (u i) 10))]
    fin_cases i <;> simp
  · simp only [witChi, witChib, witYstar, witYstarb, one_ne_zero, ↓reduceIte]
    rw [coordPartial_of_hasDerivAt ((hasDerivAt_const (u i) (1 / 2 : ℝ)).mul
      ((hasDerivAt_coord_update 2 i u).pow 2))]
    fin_cases i <;> simp

private lemma wit_hΘ_constr :
    IsRibaucourMatrixConstraintOn ribaucourWitnessDomain witOmega ribaucourWitnessTheta := by
  rw [isRibaucourMatrixConstraintOn_iff]
  intro p q u _; have hsc := Real.cos_sq_add_sin_sq (u 1)
  rcases (by fin_cases p <;> simp : p = 0 ∨ p = 1) with rfl | rfl <;>
    rcases (by fin_cases q <;> simp : q = 0 ∨ q = 1) with rfl | rfl <;>
    simp only [ribaucourWitnessTheta_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, witOmega, witOmegaa, witOmegab, one_ne_zero, ↓reduceIte] <;>
    rw [wit_euc3_inner] <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · ring
  · linear_combination -u 0 * hsc
  · linear_combination -u 0 * hsc
  · linear_combination -hsc

/-- **Concrete 3D curved witness**: on `U = ribaucourWitnessDomain`, the cylindrical net
`r = ribaucourWitnessR` is a genuine curved orthogonal conjugate net (`X₀, X₁` non-constant),
`ribaucourWitnessTheta` is an invertible non-diagonal `2 × 2` Ribaucour matrix potential, all
Ribaucour reduction PDEs and constraints hold, the transformed net `r̂` is an orthogonal conjugate
net with `r̂(x₀) ≠ r(x₀)`, and the elementary superposition quadrilateral at `x₀` is
non-collinear and concircular. -/
theorem ribaucourWitness_valid :
    ∃ (X : Fin 3 → (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3))
      (h : Fin 3 → (Fin 3 → ℝ) → ℝ) (β : Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℝ)
      (Ystar : Fin 3 → (Fin 3 → ℝ) → Fin 2 → ℝ)
      (Ω : (Fin 3 → ℝ) → Fin 2 → EuclideanSpace ℝ (Fin 3))
      (φ χ : (Fin 3 → ℝ) → Fin 2 → ℝ),
      let r := ribaucourWitnessR; let Θ := ribaucourWitnessTheta
      let U := ribaucourWitnessDomain; let Y := ribaucourDualSol Ω X
      let rhat := fundamentalTransformR r Ω Θ φ; let hhat := fundamentalTransformH h Ystar Θ φ
      let a := fun i j x ↦ coordPartial (h i) j x / h i x
      let ahat := fun i j x ↦ coordPartial (hhat i) j x / hhat i x
      let x₀ : Fin 3 → ℝ := ![3 / 2, 0, 1 / 2]; let x₁ : Fin 3 → ℝ := ![3 / 2, 1 / 4, 1 / 2]
      x₀ ∈ U ∧ x₁ ∈ U ∧ (∀ u ∈ U, IsUnit (Θ u)) ∧ Θ x₀ 0 1 ≠ 0 ∧
      IsOrthogonalConjugateNetOn r U a ∧ (X 0 x₀ ≠ X 0 x₁ ∧ X 1 x₀ ≠ X 1 x₁) ∧
      (∀ m, ∀ u ∈ U, coordPartial r m u = h m u • X m u) ∧
      (∀ m n, m ≠ n → ∀ u ∈ U, coordPartial (X m) n u = β m n u • X n u) ∧
      IsVecPotentialOn U X Ystar Ω ∧ IsMatrixPotentialOn U Y Ystar Θ ∧
      IsColPotentialOn U Y h φ ∧ IsRibaucourMatrixConstraintOn U Ω Θ ∧
      IsRibaucourColConstraintOn U r Ω φ χ ∧
      (∀ i p, ∀ u ∈ U,
        coordPartial (fun y ↦ χ y p) i u = ribaucourPosProj r X i u * Ystar i u p) ∧
      (∀ m, ∀ u ∈ U, 0 < hhat m u) ∧
      IsOrthogonalConjugateNetOn rhat U ahat ∧ rhat x₀ ≠ r x₀ ∧
      let v := (Θ x₀)⁻¹ *ᵥ φ x₀
      let r_a := r x₀ - (φ x₀ 0 / Θ x₀ 0 0) • Ω x₀ 0
      let r_b := r x₀ - (φ x₀ 1 / Θ x₀ 1 1) • Ω x₀ 1
      let r_ab := r x₀ - (v 0 • Ω x₀ 0 + v 1 • Ω x₀ 1)
      ¬ Collinear ℝ ({r x₀, r_a, r_b} : Set (EuclideanSpace ℝ (Fin 3))) ∧
      Concyclic ({r x₀, r_a, r_b, r_ab} : Set (EuclideanSpace ℝ (Fin 3))) := by
  refine ⟨witFrame, witLame, witBeta, witYstar, witOmega, witPhi, witChi, ?_⟩; dsimp only
  let U := ribaucourWitnessDomain
  let x₀ : Fin 3 → ℝ := ![3 / 2, 0, 1 / 2]; let x₁ : Fin 3 → ℝ := ![3 / 2, 1 / 4, 1 / 2]
  have hU : IsOpen U := isOpen_set_pi Set.finite_univ fun k _ ↦ by
    fin_cases k <;> exact isOpen_Ioo
  have hx₀ : x₀ ∈ U := fun k _ ↦ by fin_cases k <;> simp [x₀] <;> norm_num
  have hx₁ : x₁ ∈ U := fun k _ ↦ by fin_cases k <;> simp [x₁] <;> norm_num
  have hΘ_unit : ∀ u ∈ U, IsUnit (ribaucourWitnessTheta u) := fun u hu ↦
    (Matrix.isUnit_iff_isUnit_det _).mpr
      ((by linarith [(witTheta_bounds hu).2.2.2.2.2.2] :
        (ribaucourWitnessTheta u).det ≠ 0).isUnit)
  have hΘ01 : ribaucourWitnessTheta x₀ 0 1 ≠ 0 := by
    simp [ribaucourWitnessTheta_apply, x₀, Real.cos_zero]; norm_num
  have hcd_c : ∀ k : Fin 3, ContDiffOn ℝ 3 (fun y : Fin 3 → ℝ ↦ y k) U := fun k ↦
    (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) k).contDiffOn
  have hc1 := Real.contDiff_cos.contDiffOn.comp (hcd_c 1) fun _ _ ↦ Set.mem_univ _
  have hs1 := Real.contDiff_sin.contDiffOn.comp (hcd_c 1) fun _ _ ↦ Set.mem_univ _
  have hr_cd : ContDiffOn ℝ 3 ribaucourWitnessR U :=
    (contDiffOn_euc3_vec3 ((hcd_c 0).mul hc1) ((hcd_c 0).mul hs1) (hcd_c 2)).congr fun y _ ↦ by
      rw [ribaucourWitnessR_apply]; rfl
  have hX_cd : ∀ m, ContDiffOn ℝ 1 (witFrame m) U := fun m ↦ by
    fin_cases m
    · exact contDiffOn_euc3_vec3 (hc1.of_le (by norm_num)) (hs1.of_le (by norm_num))
        contDiffOn_const
    · exact contDiffOn_euc3_vec3 (hs1.neg.of_le (by norm_num)) (hc1.of_le (by norm_num))
        contDiffOn_const
    · exact contDiffOn_const
  have hh_cd : ∀ m, ContDiffOn ℝ 2 (witLame m) U := fun m ↦ by
    fin_cases m <;> first | exact contDiffOn_const | exact (hcd_c 0).of_le (by norm_num)
  have hh_ne : ∀ m, ∀ u ∈ U, witLame m u ≠ 0 := fun m u hu ↦ by
    have hu0 := hu 0 (Set.mem_univ 0); simp only [Set.mem_Ioo, Matrix.cons_val_zero] at hu0
    fin_cases m <;> simp [witLame]; linarith
  have hYs_cd : ∀ m p, ContDiffOn ℝ 2 (fun y ↦ witYstar m y p) U := fun m p ↦ by
    rcases (by fin_cases p <;> simp : p = 0 ∨ p = 1) with rfl | rfl
    · simp only [witYstar, ↓reduceIte]
      rcases (by fin_cases m <;> simp : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl <;>
        first | exact contDiffOn_const | exact (hcd_c 0).of_le (by norm_num)
    · simp only [witYstar, one_ne_zero, ↓reduceIte]
      exact contDiffOn_const
  have hΩ_cd : ∀ p, ContDiffOn ℝ 3 (fun y ↦ witOmega y p) U := fun p ↦ by
    fin_cases p
    · exact contDiffOn_euc3_vec3 (((hcd_c 0).mul hc1).add contDiffOn_const)
        ((hcd_c 0).mul hs1) contDiffOn_const
    · exact contDiffOn_euc3_vec3 hc1 hs1 ((hcd_c 2).add contDiffOn_const)
  have hΘ_cd : ContDiffOn ℝ 3 ribaucourWitnessTheta U := by
    refine (contDiffOn_matrix_of_loc (F := fun y p q ↦ ribaucourWitnessTheta y p q)
      fun p q ↦ ?_).congr fun y _ ↦ by ext p q; rfl
    fin_cases p <;> fin_cases q <;> simp only [ribaucourWitnessTheta_apply, Matrix.of_apply]
    · exact contDiffOn_const.mul ((((hcd_c 0).mul hc1).add contDiffOn_const).pow 2 |>.add
        (((hcd_c 0).mul hs1).pow 2))
    · exact (contDiffOn_const.mul hc1).add contDiffOn_const
    · exact (hcd_c 0).sub contDiffOn_const
    · exact contDiffOn_const.mul
        (contDiffOn_const.add (((hcd_c 2).add contDiffOn_const).pow 2))
  have hχ3 : ∀ p, ContDiffOn ℝ 3 (fun y ↦ witChi y p) U := fun p ↦ by
    rcases (by fin_cases p <;> simp : p = 0 ∨ p = 1) with rfl | rfl
    · simp only [witChi, witChia, ↓reduceIte]
      exact (contDiffOn_const.mul ((hcd_c 0).pow 2)).add contDiffOn_const
    · simp only [witChi, witChib, one_ne_zero, ↓reduceIte]
      exact contDiffOn_const.mul ((hcd_c 2).pow 2)
  have hφ_cd : ∀ p, ContDiffOn ℝ 3 (fun y ↦ witPhi y p) U := fun p ↦
    ((hΩ_cd p).inner ℝ hr_cd).sub (hχ3 p)
  have hrX : ∀ m, ∀ u ∈ U, coordPartial ribaucourWitnessR m u = witLame m u • witFrame m u :=
    fun m u _ ↦ wit_hrX m u
  have hX_eq : ∀ m n, m ≠ n → ∀ u ∈ U,
      coordPartial (witFrame m) n u = witBeta m n u • witFrame n u :=
    fun _ _ hmn u _ ↦ wit_hX_eq hmn u
  have hr_orth : ∀ m n, m ≠ n → ∀ u ∈ U,
      ⟪coordPartial ribaucourWitnessR m u, coordPartial ribaucourWitnessR n u⟫ = 0 := by
    intro m n hmn u hu; rw [hrX m u hu, hrX n u hu, real_inner_smul_left, real_inner_smul_right]
    have hXorth : ⟪witFrame m u, witFrame n u⟫ = 0 := by
      rcases (by fin_cases m <;> simp : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl <;>
        rcases (by fin_cases n <;> simp : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl <;>
        first
        | exact absurd rfl hmn
        | { simp only [witFrame]; rw [wit_euc3_inner]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring }
    rw [hXorth, mul_zero, mul_zero]
  have hnet_conj := isConjugateNetOn_of_scaledTangents_and_rotationCoeffs
    hU hr_cd hX_cd hh_cd hh_ne (fun _ _ _ ↦ contDiffOn_const) hrX hX_eq
    (fun _ _ hmn u _ ↦ wit_hh_eq hmn u) fun m n s _ _ _ u _ ↦ wit_hβ_eq m n s u
  have hΘ_pot := wit_hΘ_pot hU hΘ_cd
  have hsub := isColPotentialOn_ribaucourSub hU (hr_cd.of_le (by norm_num))
    (fun p ↦ (hΩ_cd p).of_le (by norm_num)) (fun p ↦ (hχ3 p).of_le (by norm_num)) hrX
    wit_hΩ_pot fun i p u _ ↦ wit_hχ_eq i p u
  have hX_ne : witFrame 0 x₀ ≠ witFrame 0 x₁ ∧ witFrame 1 x₀ ≠ witFrame 1 x₁ := by
    have hsin_pos : 0 < Real.sin (1 / 4) := Real.sin_pos_of_pos_of_lt_pi
      (by norm_num) (lt_of_lt_of_le (by norm_num) Real.two_le_pi)
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h1 := congrFun (congrArg (EuclideanSpace.equiv (Fin 3) ℝ) h) 1
      simp [witFrame, x₀, x₁, Real.sin_zero] at h1; linarith
    · have h0 := congrFun (congrArg (EuclideanSpace.equiv (Fin 3) ℝ) h) 0
      simp [witFrame, x₀, x₁, Real.sin_zero] at h0; linarith
  have hrhat_res := ribaucourTransform_isOrthogonalConjugateNetOn hU hr_cd
    hX_cd hh_cd (fun _ _ _ ↦ contDiffOn_const) hYs_cd hΩ_cd hΘ_cd hΘ_unit hφ_cd hrX hX_eq
    (fun _ _ hmn u _ ↦ wit_hh_eq hmn u) (fun m n s _ _ _ u _ ↦ wit_hβ_eq m n s u)
    (fun _ _ hmn p u _ ↦ wit_hYs_eq hmn p u) hh_ne hr_orth wit_hΩ_pot hΘ_pot hsub.1 wit_hΘ_constr
    fun m u hu ↦ (witHhat_pos m hu).ne'
  have hli : LinearIndependent ℝ ![witOmega x₀ 0, witOmega x₀ 1] := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have h2 := congrFun (congrArg (EuclideanSpace.equiv (Fin 3) ℝ) hc) 2
    have h0 := congrFun (congrArg (EuclideanSpace.equiv (Fin 3) ℝ) hc) 0
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, witOmega, witOmegaa,
      witOmegab, one_ne_zero, ↓reduceIte, x₀, Real.cos_zero, Real.sin_zero,
      ContinuousLinearEquiv.map_add, ContinuousLinearEquiv.map_smul,
      ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.map_zero, Pi.add_apply,
      Pi.smul_apply, Pi.zero_apply, smul_eq_mul, Matrix.cons_val] at h2 h0
    have hc1 : c 1 = 0 := by linarith
    have hc0 : c 0 = 0 := by linarith
    fin_cases i <;> assumption
  have hφ0_ne : witPhi x₀ 0 ≠ 0 := by
    simp only [witPhi, witOmega, witOmegaa, witChi, witChia, ribaucourWitnessR_apply, ↓reduceIte]
    rw [wit_euc3_inner]
    simp only [x₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Real.cos_zero, Real.sin_zero]
    norm_num
  have hφ1_ne : witPhi x₀ 1 ≠ 0 := by
    simp only [witPhi, witOmega, witOmegab, witChi, witChib, ribaucourWitnessR_apply,
      one_ne_zero, ↓reduceIte]
    rw [wit_euc3_inner]
    simp only [x₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Real.cos_zero, Real.sin_zero]
    norm_num
  have hrhat_ne : fundamentalTransformR ribaucourWitnessR witOmega ribaucourWitnessTheta
      witPhi x₀ ≠ ribaucourWitnessR x₀ := by
    intro heq; rw [fundamentalTransformR_apply, sub_eq_self] at heq
    have hcoeff := Fintype.linearIndependent_iff.mp hli
      ((ribaucourWitnessTheta x₀)⁻¹ *ᵥ witPhi x₀) (by simpa [Fin.sum_univ_two] using heq)
    have hmul := mulVec_inv_mulVec_cancel (hΘ_unit x₀ hx₀) (witPhi x₀)
    rw [show (ribaucourWitnessTheta x₀)⁻¹ *ᵥ witPhi x₀ = 0 from funext hcoeff, Matrix.mulVec_zero]
      at hmul; exact hφ0_ne (congrFun hmul.symm 0)
  have hΘ_c := (isRibaucourMatrixConstraintOn_iff _ _ _).mp wit_hΘ_constr
  have haa : 2 * ribaucourWitnessTheta x₀ 0 0 = ⟪witOmega x₀ 0, witOmega x₀ 0⟫ := by
    linarith [hΘ_c 0 0 x₀ hx₀]
  have hbb : 2 * ribaucourWitnessTheta x₀ 1 1 = ⟪witOmega x₀ 1, witOmega x₀ 1⟫ := by
    linarith [hΘ_c 1 1 x₀ hx₀]
  have hsum : ribaucourWitnessTheta x₀ 0 1 + ribaucourWitnessTheta x₀ 1 0 =
      ⟪witOmega x₀ 0, witOmega x₀ 1⟫ := by linarith [hΘ_c 0 1 x₀ hx₀]
  have haa_ne : ribaucourWitnessTheta x₀ 0 0 ≠ 0 := by linarith [(witTheta_bounds hx₀).1]
  have hbb_ne : ribaucourWitnessTheta x₀ 1 1 ≠ 0 := by linarith [(witTheta_bounds hx₀).2.2.1]
  have hdet_ne : ribaucourWitnessTheta x₀ 0 0 * ribaucourWitnessTheta x₀ 1 1 -
      ribaucourWitnessTheta x₀ 0 1 * ribaucourWitnessTheta x₀ 1 0 ≠ 0 := by
    rw [← Matrix.det_fin_two]; linarith [(witTheta_bounds hx₀).2.2.2.2.2.2]
  obtain ⟨⟨lam, mu⟩, ⟨hlam, hmu⟩, _⟩ :=
    existsUnique_ribaucourCenterParams hli (witPhi x₀ 0) (witPhi x₀ 1)
  obtain ⟨hncol, _⟩ := ribaucourCenter_mem_four_perpBisectors (ribaucourWitnessR x₀)
    (witOmega x₀ 0) (witOmega x₀ 1) haa hbb hsum haa_ne hbb_ne hφ0_ne hφ1_ne hdet_ne hli hlam hmu
  have hcirc := ribaucourQuad_concyclic (ribaucourWitnessR x₀) (witOmega x₀ 0)
    (witOmega x₀ 1) haa hbb hsum haa_ne hbb_ne hφ0_ne hφ1_ne hdet_ne hli
  rw [show Matrix.of ![![ribaucourWitnessTheta x₀ 0 0, ribaucourWitnessTheta x₀ 0 1],
        ![ribaucourWitnessTheta x₀ 1 0, ribaucourWitnessTheta x₀ 1 1]] =
        ribaucourWitnessTheta x₀ by ext p q; fin_cases p <;> fin_cases q <;> rfl,
    show ![witPhi x₀ 0, witPhi x₀ 1] = witPhi x₀ by ext p; fin_cases p <;> rfl] at hcirc
  exact ⟨hx₀, hx₁, hΘ_unit, hΘ01,
    (isOrthogonalConjugateNetOn_iff _ _ _).mpr ⟨hnet_conj.1, hr_orth⟩,
    hX_ne, hrX, hX_eq, wit_hΩ_pot, hΘ_pot, hsub.1, wit_hΘ_constr, hsub.2,
    fun i p u _ ↦ wit_hχ_eq i p u, fun m u hu ↦ witHhat_pos m hu, hrhat_res.1, hrhat_ne, hncol,
    hcirc⟩

end Witness3DRibaucour

end Papers.arxiv_2308_15959
