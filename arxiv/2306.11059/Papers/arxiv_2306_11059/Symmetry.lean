module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donald M. Davis, "Geodesic complexity of a
   tetrahedron", arXiv:2306.11059, https://arxiv.org/abs/2306.11059. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_11059.ExpandedCutLocus

import all Papers.arxiv_2306_11059.ExpandedCutLocus
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Tetrahedral Symmetries of `TetraOrbifold` and Fundamental Domain Covering

Lifts planar affine normalizers of `TetraGroup` to `TetraOrbifold`, proves preservation of
`TauCeti.geodesicPaths` and `lineMapPath`, constructs the six tetrahedral symmetries (`orbReflY`,
`orbRot120C`, `orbRot180M`, `orbRot180BC`, `orbRot180AB`, `orbReflAC`) and `TetraA4`, and proves
fundamental domain covering into `inClosedKite` and `inClosedACM`.

## Source correspondence

- `arXiv:2306.11059v1`, Sections 2–4 (`main.tex`).

## Formalization Notes

None.
-/

public section

open Filter Metric MulAction PaperLib Set Topology
open scoped unitInterval

namespace Papers.arxiv_2306_11059

/-! ### Coordinate helpers and `ExpandedCutLocus` unfolding API -/

private theorem vec2_ext {z w : EuclideanSpace ℝ (Fin 2)} (h0 : z 0 = w 0) (h1 : z 1 = w 1) :
    z = w := by ext i; fin_cases i <;> assumption
private theorem sqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
private theorem sqrt3_ne_zero : Real.sqrt 3 ≠ 0 := sqrt3_pos.ne'
private theorem sq_sqrt3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
private theorem dist_sq_eucl (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]
private theorem isometry_of_dist_sq {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hsq : ∀ x y, dist (f x) (f y) ^ 2 = dist x y ^ 2) : Isometry f :=
  Isometry.of_dist_eq fun x y ↦ by
    nlinarith [hsq x y, dist_nonneg (x := f x) (y := f y), dist_nonneg (x := x) (y := y)]
private theorem vertexLattice_iff_of_invol
    {f : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2)} (hs : f.symm = f)
    (fwd : ∀ v ∈ vertexLattice, f v ∈ vertexLattice) (z : EuclideanSpace ℝ (Fin 2)) :
    f z ∈ vertexLattice ↔ z ∈ vertexLattice :=
  ⟨fun h ↦ by
    have hz : f (f z) = z := by simpa [hs] using f.apply_symm_apply z
    rw [← hz]; exact fwd _ h, fwd z⟩

theorem ptA_def : ptA = vec2 0 (Real.sqrt 3) := by rfl
theorem ptB_def : ptB = vec2 (-1) 0 := by rfl
theorem ptC_def : ptC = vec2 1 0 := by rfl
theorem ptD_def : ptD = vec2 0 (-Real.sqrt 3) := by rfl
theorem ptDPlus_def : ptDPlus = vec2 2 (Real.sqrt 3) := by rfl
theorem ptDMinus_def : ptDMinus = vec2 (-2) (Real.sqrt 3) := by rfl
theorem ptCentroid_def : ptCentroid = vec2 0 (Real.sqrt 3 / 3) := by rfl
theorem ptMidAC_def : ptMidAC = vec2 (1 / 2) (Real.sqrt 3 / 2) := by rfl
theorem ptMidBD_def : ptMidBD = vec2 (-1 / 2) (-Real.sqrt 3 / 2) := by rfl
theorem ptBDown_def : ptBDown = ptMidBD := by rfl
theorem ptBUp_def : ptBUp = vec2 (3 / 2) (3 * Real.sqrt 3 / 2) := by rfl
theorem ptBLeft_def : ptBLeft = vec2 (-3 / 2) (Real.sqrt 3 / 2) := by rfl
theorem ptBRight_def : ptBRight = vec2 (5 / 2) (Real.sqrt 3 / 2) := by rfl
theorem lineMapPath_apply (x y : EuclideanSpace ℝ (Fin 2)) (t : I) :
    lineMapPath x y t = (⟦AffineMap.lineMap x y (t : ℝ)⟧ : TetraOrbifold) := by rfl

/-! ### Faithfulness of `TetraGroup` and lifting planar normalizers to `TetraOrbifold` -/

/-- The action of `TetraGroup` on `EuclideanSpace ℝ (Fin 2)` is faithful. -/
theorem tetraGroup_faithful {g₁ g₂ : TetraGroup}
    (h : ∀ z : EuclideanSpace ℝ (Fin 2), g₁ • z = g₂ • z) : g₁ = g₂ := by
  rcases g₁ with ⟨p₁, q₁, r₁⟩; rcases g₂ with ⟨p₂, q₂, r₂⟩
  have hd := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0)
    (congrArg₂ HSub.hSub (h (vec2 1 0)) (h 0))
  have h0 := h 0
  have hr : r₁ = r₂ := by
    cases r₁ <;> cases r₂ <;> first | rfl |
      (simp only [smul_def, PiLp.sub_apply, PiLp.add_apply, PiLp.zero_apply, vec2_zero,
        Bool.false_eq_true, ↓reduceIte] at hd; linarith)
  subst hr
  have hpq : tetraLatticeVec p₁ q₁ = tetraLatticeVec p₂ q₂ := by
    cases r₁ <;> simp only [smul_def, Bool.false_eq_true, ↓reduceIte, zero_add, sub_zero] at h0
    · exact h0
    · exact add_left_cancel h0
  have hq : q₁ = q₂ := Int.cast_injective (show (q₁ : ℝ) = (q₂ : ℝ) by
    have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) hpq
    simp only [tetraLatticeVec_apply_one] at h1; linarith [mul_right_cancel₀ sqrt3_ne_zero h1])
  have hp : p₁ = p₂ := Int.cast_injective (show (p₁ : ℝ) = (p₂ : ℝ) by
    have h0' := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) hpq
    simp only [tetraLatticeVec_apply_zero, hq] at h0'; linarith)
  subst hp; subst hq; rfl

private def tetraMulEquivOfEquiv
    (f : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2)) (φ : TetraGroup ≃ TetraGroup)
    (hφ : ∀ g z, f (g • z) = φ g • f z) : TetraGroup ≃* TetraGroup where
  toEquiv := φ
  map_mul' g₁ g₂ := tetraGroup_faithful fun w ↦ by
    obtain ⟨z, rfl⟩ := f.surjective w; change φ (g₁ * g₂) • f z = (φ g₁ * φ g₂) • f z
    rw [← hφ (g₁ * g₂) z, mul_smul, hφ g₁ (g₂ • z), hφ g₂ z, mul_smul]

/-- Lift a planar isometry normalizing `TetraGroup` via `φ` to `TetraOrbifold ≃ᵢ TetraOrbifold`. -/
noncomputable def liftTetraIso
    (f : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2)) (φ : TetraGroup ≃* TetraGroup)
    (hφ : ∀ g z, f (g • z) = φ g • f z) : TetraOrbifold ≃ᵢ TetraOrbifold where
  toFun := Quotient.lift (fun z ↦ (⟦f z⟧ : TetraOrbifold)) fun z₁ z₂ hz ↦ by
    rcases hz with ⟨g, rfl⟩; change (⟦f (g • z₂)⟧ : TetraOrbifold) = ⟦f z₂⟧
    rw [hφ]; exact MulAction.orbitRel.Quotient.quotient_smul_eq
  invFun := Quotient.lift (fun w ↦ (⟦f.symm w⟧ : TetraOrbifold)) fun w₁ w₂ hw ↦ by
    rcases hw with ⟨g, rfl⟩; change (⟦f.symm (g • w₂)⟧ : TetraOrbifold) = ⟦f.symm w₂⟧
    rw [show f.symm (g • w₂) = φ.symm g • f.symm w₂ from f.injective (by
      rw [f.apply_symm_apply, hφ, MulEquiv.apply_symm_apply, f.apply_symm_apply])]
    exact MulAction.orbitRel.Quotient.quotient_smul_eq
  left_inv q := Quotient.inductionOn q fun z ↦ by
    change (⟦f.symm (f z)⟧ : TetraOrbifold) = ⟦z⟧; rw [f.symm_apply_apply]
  right_inv q := Quotient.inductionOn q fun w ↦ by
    change (⟦f (f.symm w)⟧ : TetraOrbifold) = ⟦w⟧; rw [f.apply_symm_apply]
  isometry_toFun := Isometry.of_dist_eq fun q₁ q₂ ↦
    Quotient.inductionOn₂ q₁ q₂ fun x y ↦ by
      change dist (⟦f x⟧ : TetraOrbifold) ⟦f y⟧ = dist (⟦x⟧ : TetraOrbifold) ⟦y⟧
      rw [tetraOrbifold_dist_eq_orbitDist, tetraOrbifold_dist_eq_orbitDist]
      refine le_antisymm ?_ ?_
      · obtain ⟨g, hg⟩ := exists_smul_dist_eq_orbitDist x y
        exact (MulAction.orbitDist_mk_le_dist_smul _ _ _).trans_eq
          (by rw [← hφ, f.dist_eq]; exact hg)
      · obtain ⟨g', hg'⟩ := exists_smul_dist_eq_orbitDist (f x) (f y)
        exact (MulAction.orbitDist_mk_le_dist_smul _ _ _).trans_eq
          (by rw [← f.dist_eq, hφ, MulEquiv.apply_symm_apply]; exact hg')

@[simp] theorem liftTetraIso_apply (f : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2))
    (φ : TetraGroup ≃* TetraGroup) (hφ : ∀ g z, f (g • z) = φ g • f z)
    (z : EuclideanSpace ℝ (Fin 2)) : liftTetraIso f φ hφ ⟦z⟧ = ⟦f z⟧ := by rfl
@[simp] theorem liftTetraIso_symm_apply (f : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2))
    (φ : TetraGroup ≃* TetraGroup) (hφ : ∀ g z, f (g • z) = φ g • f z)
    (z : EuclideanSpace ℝ (Fin 2)) : (liftTetraIso f φ hφ).symm ⟦z⟧ = ⟦f.symm z⟧ := by rfl
private theorem liftTetraIso_symm_eq_self
    {f : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2)} {φ : TetraGroup ≃* TetraGroup}
    {hφ : ∀ g z, f (g • z) = φ g • f z} (hs : f.symm = f) :
    (liftTetraIso f φ hφ).symm = liftTetraIso f φ hφ := by
  ext q; induction q using Quotient.inductionOn with | h z => simp [hs]

/-- Any isometry of `TetraOrbifold` preserves membership in `TauCeti.geodesicPaths`. -/
theorem liftTetraIso_preserves_geodesicPaths (e : TetraOrbifold ≃ᵢ TetraOrbifold)
    (γ : C(I, TetraOrbifold)) :
    (⟨e, e.continuous⟩ : C(TetraOrbifold, TetraOrbifold)).comp γ ∈
        TauCeti.geodesicPaths TetraOrbifold ↔ γ ∈ TauCeti.geodesicPaths TetraOrbifold := by
  simp only [TauCeti.mem_geodesicPaths_iff, ContinuousMap.comp_apply,
    ContinuousMap.coe_mk, e.dist_eq]

/-- Post-composition by any `TetraOrbifold` isometry preserves `TauCeti.geodesicPaths`. -/
theorem orbIso_geodesicPaths_image (e : TetraOrbifold ≃ᵢ TetraOrbifold) :
    (fun γ : C(I, TetraOrbifold) ↦
        (⟨e, e.continuous⟩ : C(TetraOrbifold, TetraOrbifold)).comp γ) ''
        TauCeti.geodesicPaths TetraOrbifold = TauCeti.geodesicPaths TetraOrbifold := by
  ext γ; refine ⟨fun ⟨η, hη, h⟩ ↦ h ▸ (liftTetraIso_preserves_geodesicPaths e η).mpr hη,
    fun hγ ↦ ⟨(⟨e.symm, e.symm.continuous⟩ : C(TetraOrbifold, TetraOrbifold)).comp γ,
      (liftTetraIso_preserves_geodesicPaths e.symm γ).mpr hγ, by ext t; simp⟩⟩

/-- An orbifold isometry lifting an affine planar map transports `lineMapPath x y`. -/
theorem isometryEquiv_comp_lineMapPath (e : TetraOrbifold ≃ᵢ TetraOrbifold)
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (he : ∀ z, e ⟦z⟧ = ⟦f z⟧)
    (hf_aff : ∀ x y (t : ℝ), f (AffineMap.lineMap x y t) = AffineMap.lineMap (f x) (f y) t)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    (⟨e, e.continuous⟩ : C(TetraOrbifold, TetraOrbifold)).comp (lineMapPath x y) =
      lineMapPath (f x) (f y) := by
  ext t; simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, lineMapPath_apply, he, hf_aff]

/-! ### Reflection across $x = 0$ (`symReflY`) and $120^\circ$ centroid rotation (`symRot120C`) -/

/-- Reflection across the vertical axis $x = 0$: $(x, y) \mapsto (-x, y)$. -/
def symReflY : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2) where
  toFun z := vec2 (-z 0) (z 1); invFun z := vec2 (-z 0) (z 1)
  left_inv z := by apply vec2_ext <;> simp
  right_inv z := by apply vec2_ext <;> simp
  isometry_toFun := isometry_of_dist_sq fun x y ↦ by
    rw [dist_sq_eucl, dist_sq_eucl]; simp only [vec2_zero, vec2_one]; ring
@[simp] theorem symReflY_apply (z : EuclideanSpace ℝ (Fin 2)) :
    symReflY z = vec2 (-z 0) (z 1) := by rfl
@[simp] theorem symReflY_symm : symReflY.symm = symReflY := by rfl
theorem symReflY_lineMap (x y : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    symReflY (AffineMap.lineMap x y t) = AffineMap.lineMap (symReflY x) (symReflY y) t := by
  apply vec2_ext <;> simp [AffineMap.lineMap_apply_module']; ring
private def normReflYFun (g : TetraGroup) : TetraGroup :=
  if g.rot then halfTurn (-g.p - g.q - 1) g.q else trans (-g.p - g.q) g.q
private theorem symReflY_smul_aux (g : TetraGroup) (z : EuclideanSpace ℝ (Fin 2)) :
    symReflY (g • z) = normReflYFun g • symReflY z := by
  cases h : g.rot <;> apply vec2_ext <;> simp [smul_def, normReflYFun, h] <;> ring
/-- Normalizer automorphism of `TetraGroup` induced by `symReflY`. -/
def normReflY : TetraGroup ≃* TetraGroup :=
  tetraMulEquivOfEquiv symReflY ⟨normReflYFun, normReflYFun,
    fun g ↦ by cases h : g.rot <;> ext <;> simp [normReflYFun, h]; ring,
    fun g ↦ by cases h : g.rot <;> ext <;> simp [normReflYFun, h]; ring⟩ symReflY_smul_aux
theorem symReflY_smul (g : TetraGroup) (z : EuclideanSpace ℝ (Fin 2)) :
    symReflY (g • z) = normReflY g • symReflY z := symReflY_smul_aux g z
theorem symReflY_mem_vertexLattice_iff (z : EuclideanSpace ℝ (Fin 2)) :
    symReflY z ∈ vertexLattice ↔ z ∈ vertexLattice :=
  vertexLattice_iff_of_invol symReflY_symm (fun v hv ↦ by
    rcases (mem_vertexLattice_iff _).mp hv with ⟨m, n, rfl⟩
    exact (mem_vertexLattice_iff _).mpr ⟨-m - n + 1, n, by apply vec2_ext <;> simp; ring⟩) z
/-- Orbifold reflection across $ad$ swapping $b \leftrightarrow c$, induced by `symReflY`. -/
noncomputable def orbReflY : TetraOrbifold ≃ᵢ TetraOrbifold :=
  liftTetraIso symReflY normReflY symReflY_smul
@[simp] theorem orbReflY_apply (z : EuclideanSpace ℝ (Fin 2)) :
    orbReflY ⟦z⟧ = ⟦symReflY z⟧ := by rfl
@[simp] theorem orbReflY_symm : orbReflY.symm = orbReflY := liftTetraIso_symm_eq_self symReflY_symm

/-- Counterclockwise $120^\circ$ rotation around centroid $C = (0, \sqrt{3}/3)$ cycling
$a \mapsto b \mapsto c \mapsto a$. -/
noncomputable def symRot120C : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2) where
  toFun z := vec2 (-z 0 / 2 - Real.sqrt 3 / 2 * z 1 + 1 / 2)
    (Real.sqrt 3 / 2 * z 0 - z 1 / 2 + Real.sqrt 3 / 2)
  invFun z := vec2 (-z 0 / 2 + Real.sqrt 3 / 2 * z 1 - 1 / 2)
    (-Real.sqrt 3 / 2 * z 0 - z 1 / 2 + Real.sqrt 3 / 2)
  left_inv z := by
    apply vec2_ext <;> simp only [vec2_zero, vec2_one] <;>
      ring_nf <;> simp only [sq_sqrt3] <;> ring
  right_inv z := by
    apply vec2_ext <;> simp only [vec2_zero, vec2_one] <;>
      ring_nf <;> simp only [sq_sqrt3] <;> ring
  isometry_toFun := isometry_of_dist_sq fun x y ↦ by
    rw [dist_sq_eucl, dist_sq_eucl]; simp only [vec2_zero, vec2_one]
    ring_nf; simp only [sq_sqrt3]; ring
@[simp] theorem symRot120C_apply (z : EuclideanSpace ℝ (Fin 2)) :
    symRot120C z = vec2 (-z 0 / 2 - Real.sqrt 3 / 2 * z 1 + 1 / 2)
      (Real.sqrt 3 / 2 * z 0 - z 1 / 2 + Real.sqrt 3 / 2) := by rfl
@[simp] theorem symRot120C_symm_apply (z : EuclideanSpace ℝ (Fin 2)) :
    symRot120C.symm z = vec2 (-z 0 / 2 + Real.sqrt 3 / 2 * z 1 - 1 / 2)
      (-Real.sqrt 3 / 2 * z 0 - z 1 / 2 + Real.sqrt 3 / 2) := by rfl
theorem symRot120C_sq_eq_symm (z : EuclideanSpace ℝ (Fin 2)) :
    symRot120C (symRot120C z) = symRot120C.symm z := by
  apply vec2_ext <;> simp only [symRot120C_apply, symRot120C_symm_apply, vec2_zero, vec2_one] <;>
    ring_nf <;> simp only [sq_sqrt3] <;> ring
theorem symRot120C_cube (z : EuclideanSpace ℝ (Fin 2)) :
    symRot120C (symRot120C (symRot120C z)) = z := by
  rw [symRot120C_sq_eq_symm, symRot120C.symm_apply_apply]
theorem symRot120C_lineMap (x y : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    symRot120C (AffineMap.lineMap x y t) =
      AffineMap.lineMap (symRot120C x) (symRot120C y) t := by
  apply vec2_ext <;> simp [AffineMap.lineMap_apply_module'] <;> ring
private def normRot120CFun (g : TetraGroup) : TetraGroup :=
  if g.rot then halfTurn (-g.p - g.q - 1) (g.p + 1) else trans (-g.p - g.q) g.p
private def normRot120CInvFun (g : TetraGroup) : TetraGroup :=
  if g.rot then halfTurn (g.q - 1) (-g.p - g.q) else trans g.q (-g.p - g.q)
private theorem symRot120C_smul_aux (g : TetraGroup) (z : EuclideanSpace ℝ (Fin 2)) :
    symRot120C (g • z) = normRot120CFun g • symRot120C z := by
  cases h : g.rot <;>
    (apply vec2_ext <;> simp [smul_def, normRot120CFun, h] <;> ring_nf; simp only [sq_sqrt3]; ring)
/-- Normalizer automorphism of `TetraGroup` induced by `symRot120C`. -/
noncomputable def normRot120C : TetraGroup ≃* TetraGroup :=
  tetraMulEquivOfEquiv symRot120C ⟨normRot120CFun, normRot120CInvFun,
    fun g ↦ by cases h : g.rot <;> ext <;> simp [normRot120CFun, normRot120CInvFun, h]; ring,
    fun g ↦ by cases h : g.rot <;> ext <;> simp [normRot120CFun, normRot120CInvFun, h]; ring⟩
    symRot120C_smul_aux
theorem symRot120C_smul (g : TetraGroup) (z : EuclideanSpace ℝ (Fin 2)) :
    symRot120C (g • z) = normRot120C g • symRot120C z := symRot120C_smul_aux g z
theorem symRot120C_mem_vertexLattice_iff (z : EuclideanSpace ℝ (Fin 2)) :
    symRot120C z ∈ vertexLattice ↔ z ∈ vertexLattice := by
  have fwd : ∀ v ∈ vertexLattice, symRot120C v ∈ vertexLattice := fun v hv ↦ by
    rcases (mem_vertexLattice_iff _).mp hv with ⟨m, n, rfl⟩
    refine (mem_vertexLattice_iff _).mpr ⟨-m - n + 1, m, ?_⟩
    apply vec2_ext <;> simp only [symRot120C_apply, vec2_zero, vec2_one] <;>
      push_cast <;> ring_nf; simp only [sq_sqrt3]; ring
  refine ⟨fun h ↦ ?_, fwd z⟩; rw [← symRot120C_cube z]; exact fwd _ (fwd _ h)
/-- Order-3 orbifold rotation cycling $a \mapsto b \mapsto c \mapsto a$ and fixing $d$. -/
noncomputable def orbRot120C : TetraOrbifold ≃ᵢ TetraOrbifold :=
  liftTetraIso symRot120C normRot120C symRot120C_smul
@[simp] theorem orbRot120C_apply (z : EuclideanSpace ℝ (Fin 2)) :
    orbRot120C ⟦z⟧ = ⟦symRot120C z⟧ := by rfl
theorem orbRot120C_cube (q : TetraOrbifold) : orbRot120C (orbRot120C (orbRot120C q)) = q := by
  induction q using Quotient.inductionOn with | h z => simp only [orbRot120C_apply, symRot120C_cube]

/-! ### Shared Klein-4 half-turns (`symRot180M`, `symRot180BC`, `symRot180AB`) and `symReflAC` -/

private noncomputable def halfTurnIso (a b : ℤ) :
    EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2) where
  toFun z := vec2 ((a : ℝ) - z 0) ((b : ℝ) * Real.sqrt 3 - z 1)
  invFun z := vec2 ((a : ℝ) - z 0) ((b : ℝ) * Real.sqrt 3 - z 1)
  left_inv z := by apply vec2_ext <;> simp
  right_inv z := by apply vec2_ext <;> simp
  isometry_toFun := isometry_of_dist_sq fun x y ↦ by
    rw [dist_sq_eucl, dist_sq_eucl]; simp only [vec2_zero, vec2_one]; ring
private theorem halfTurnIso_apply (a b : ℤ) (z : EuclideanSpace ℝ (Fin 2)) :
    halfTurnIso a b z = vec2 ((a : ℝ) - z 0) ((b : ℝ) * Real.sqrt 3 - z 1) := by rfl
private theorem halfTurnIso_symm_eq (a b : ℤ) : (halfTurnIso a b).symm = halfTurnIso a b := by rfl
private theorem halfTurnIso_lineMap (a b : ℤ) (x y : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    halfTurnIso a b (AffineMap.lineMap x y t) =
      AffineMap.lineMap (halfTurnIso a b x) (halfTurnIso a b y) t := by
  apply vec2_ext <;> simp [halfTurnIso_apply, AffineMap.lineMap_apply_module'] <;> ring
private def halfTurnNormFun (k b : ℤ) (g : TetraGroup) : TetraGroup :=
  if g.rot then halfTurn (-g.p + k - 1) (b - g.q) else trans (-g.p) (-g.q)
private theorem halfTurnIso_smul_aux (a b k : ℤ) (hk : 2 * k + b = a)
    (g : TetraGroup) (z : EuclideanSpace ℝ (Fin 2)) :
    halfTurnIso a b (g • z) = halfTurnNormFun k b g • halfTurnIso a b z := by
  have hk_r : (2 * k + b : ℝ) = a := by exact_mod_cast hk
  cases h : g.rot
  · apply vec2_ext <;> simp [smul_def, halfTurnIso_apply, halfTurnNormFun, h] <;> ring
  · apply vec2_ext <;> (simp [smul_def, halfTurnIso_apply, halfTurnNormFun, h]; linarith)
private noncomputable def halfTurnNorm (a b k : ℤ) (hk : 2 * k + b = a) :
    TetraGroup ≃* TetraGroup :=
  tetraMulEquivOfEquiv (halfTurnIso a b) ⟨halfTurnNormFun k b, halfTurnNormFun k b,
    fun g ↦ by cases h : g.rot <;> ext <;> simp [halfTurnNormFun, h]; ring,
    fun g ↦ by cases h : g.rot <;> ext <;> simp [halfTurnNormFun, h]; ring⟩
    (halfTurnIso_smul_aux a b k hk)
private theorem halfTurnIso_mem_vertexLattice_iff (a b k : ℤ) (hk : 2 * k + b = a)
    (z : EuclideanSpace ℝ (Fin 2)) : halfTurnIso a b z ∈ vertexLattice ↔ z ∈ vertexLattice :=
  vertexLattice_iff_of_invol (halfTurnIso_symm_eq a b) (fun v hv ↦ by
    rcases (mem_vertexLattice_iff _).mp hv with ⟨m, n, rfl⟩
    have hk_r : (2 * k + b : ℝ) = a := by exact_mod_cast hk
    exact (mem_vertexLattice_iff _).mpr ⟨k + 1 - m, b - n, by
      apply vec2_ext <;> (simp only [halfTurnIso_apply, vec2_zero, vec2_one]; push_cast; linarith)⟩)
    z

/-- Half-turn around $M = (1/2, \sqrt{3}/2)$: $(x, y) \mapsto (1 - x, \sqrt{3} - y)$. -/
noncomputable def symRot180M : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2) :=
  halfTurnIso 1 1
@[simp] theorem symRot180M_apply (z : EuclideanSpace ℝ (Fin 2)) :
    symRot180M z = vec2 (1 - z 0) (Real.sqrt 3 - z 1) := by rw [symRot180M, halfTurnIso_apply]; simp
@[simp] theorem symRot180M_symm : symRot180M.symm = symRot180M := by rfl
theorem symRot180M_lineMap (x y : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    symRot180M (AffineMap.lineMap x y t) =
      AffineMap.lineMap (symRot180M x) (symRot180M y) t := halfTurnIso_lineMap 1 1 x y t
/-- Normalizer automorphism of `TetraGroup` induced by `symRot180M`. -/
noncomputable def normRot180M : TetraGroup ≃* TetraGroup := halfTurnNorm 1 1 0 rfl
theorem symRot180M_smul (g : TetraGroup) (z : EuclideanSpace ℝ (Fin 2)) :
    symRot180M (g • z) = normRot180M g • symRot180M z := halfTurnIso_smul_aux 1 1 0 rfl g z
theorem symRot180M_mem_vertexLattice_iff (z : EuclideanSpace ℝ (Fin 2)) :
    symRot180M z ∈ vertexLattice ↔ z ∈ vertexLattice :=
  halfTurnIso_mem_vertexLattice_iff 1 1 0 rfl z
/-- Orbifold half-turn around $M$, swapping $a \leftrightarrow c$ and $b \leftrightarrow d$. -/
noncomputable def orbRot180M : TetraOrbifold ≃ᵢ TetraOrbifold :=
  liftTetraIso symRot180M normRot180M symRot180M_smul
@[simp] theorem orbRot180M_apply (z : EuclideanSpace ℝ (Fin 2)) :
    orbRot180M ⟦z⟧ = ⟦symRot180M z⟧ := by rfl
@[simp] theorem orbRot180M_symm : orbRot180M.symm = orbRot180M :=
  liftTetraIso_symm_eq_self symRot180M_symm

/-- Half-turn around $(0, 0)$ (midpoint of $bc$): $(x, y) \mapsto (-x, -y)$. -/
noncomputable def symRot180BC : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2) :=
  halfTurnIso 0 0
@[simp] theorem symRot180BC_apply (z : EuclideanSpace ℝ (Fin 2)) :
    symRot180BC z = vec2 (-z 0) (-z 1) := by rw [symRot180BC, halfTurnIso_apply]; simp
@[simp] theorem symRot180BC_symm : symRot180BC.symm = symRot180BC := by rfl
theorem symRot180BC_lineMap (x y : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    symRot180BC (AffineMap.lineMap x y t) =
      AffineMap.lineMap (symRot180BC x) (symRot180BC y) t := halfTurnIso_lineMap 0 0 x y t
/-- Normalizer automorphism of `TetraGroup` induced by `symRot180BC`. -/
noncomputable def normRot180BC : TetraGroup ≃* TetraGroup := halfTurnNorm 0 0 0 rfl
theorem symRot180BC_smul (g : TetraGroup) (z : EuclideanSpace ℝ (Fin 2)) :
    symRot180BC (g • z) = normRot180BC g • symRot180BC z := halfTurnIso_smul_aux 0 0 0 rfl g z
theorem symRot180BC_mem_vertexLattice_iff (z : EuclideanSpace ℝ (Fin 2)) :
    symRot180BC z ∈ vertexLattice ↔ z ∈ vertexLattice :=
  halfTurnIso_mem_vertexLattice_iff 0 0 0 rfl z
/-- Orbifold half-turn swapping $b \leftrightarrow c$ and $a \leftrightarrow d$. -/
noncomputable def orbRot180BC : TetraOrbifold ≃ᵢ TetraOrbifold :=
  liftTetraIso symRot180BC normRot180BC symRot180BC_smul
@[simp] theorem orbRot180BC_apply (z : EuclideanSpace ℝ (Fin 2)) :
    orbRot180BC ⟦z⟧ = ⟦symRot180BC z⟧ := by rfl
@[simp] theorem orbRot180BC_symm : orbRot180BC.symm = orbRot180BC :=
  liftTetraIso_symm_eq_self symRot180BC_symm

/-- Half-turn around midpoint $(-1/2, \sqrt{3}/2)$ of $ab$: $(x, y) \mapsto (-1 - x, \sqrt{3} - y)$.
-/
noncomputable def symRot180AB : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2) :=
  halfTurnIso (-1) 1
@[simp] theorem symRot180AB_apply (z : EuclideanSpace ℝ (Fin 2)) :
    symRot180AB z = vec2 (-1 - z 0) (Real.sqrt 3 - z 1) := by
  rw [symRot180AB, halfTurnIso_apply]; simp [sub_eq_add_neg]
@[simp] theorem symRot180AB_symm : symRot180AB.symm = symRot180AB := by rfl
theorem symRot180AB_lineMap (x y : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    symRot180AB (AffineMap.lineMap x y t) =
      AffineMap.lineMap (symRot180AB x) (symRot180AB y) t := halfTurnIso_lineMap (-1) 1 x y t
/-- Normalizer automorphism of `TetraGroup` induced by `symRot180AB`. -/
noncomputable def normRot180AB : TetraGroup ≃* TetraGroup := halfTurnNorm (-1) 1 (-1) rfl
theorem symRot180AB_smul (g : TetraGroup) (z : EuclideanSpace ℝ (Fin 2)) :
    symRot180AB (g • z) = normRot180AB g • symRot180AB z := halfTurnIso_smul_aux (-1) 1 (-1) rfl g z
theorem symRot180AB_mem_vertexLattice_iff (z : EuclideanSpace ℝ (Fin 2)) :
    symRot180AB z ∈ vertexLattice ↔ z ∈ vertexLattice :=
  halfTurnIso_mem_vertexLattice_iff (-1) 1 (-1) rfl z
/-- Orbifold half-turn swapping $a \leftrightarrow b$ and $c \leftrightarrow d$. -/
noncomputable def orbRot180AB : TetraOrbifold ≃ᵢ TetraOrbifold :=
  liftTetraIso symRot180AB normRot180AB symRot180AB_smul
@[simp] theorem orbRot180AB_apply (z : EuclideanSpace ℝ (Fin 2)) :
    orbRot180AB ⟦z⟧ = ⟦symRot180AB z⟧ := by rfl
@[simp] theorem orbRot180AB_symm : orbRot180AB.symm = orbRot180AB :=
  liftTetraIso_symm_eq_self symRot180AB_symm

private noncomputable def reflACFun (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  vec2 (-1 + (z 0 + 1) / 2 + Real.sqrt 3 / 2 * z 1) (Real.sqrt 3 / 2 * (z 0 + 1) - z 1 / 2)
private theorem reflACFun_invol (z : EuclideanSpace ℝ (Fin 2)) :
    reflACFun (reflACFun z) = z := by
  apply vec2_ext <;> simp only [reflACFun, vec2_zero, vec2_one] <;>
    ring_nf <;> simp only [sq_sqrt3] <;> ring

/-- Reflection swapping $a \leftrightarrow c$ and fixing $b, d, M, [B_0]$. -/
noncomputable def symReflAC : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2) where
  toFun := reflACFun; invFun := reflACFun
  left_inv := reflACFun_invol; right_inv := reflACFun_invol
  isometry_toFun := isometry_of_dist_sq fun x y ↦ by
    rw [dist_sq_eucl, dist_sq_eucl]; simp only [reflACFun, vec2_zero, vec2_one]
    ring_nf; simp only [sq_sqrt3]; ring
@[simp] theorem symReflAC_apply (z : EuclideanSpace ℝ (Fin 2)) :
    symReflAC z = vec2 (-1 + (z 0 + 1) / 2 + Real.sqrt 3 / 2 * z 1)
      (Real.sqrt 3 / 2 * (z 0 + 1) - z 1 / 2) := by rfl
@[simp] theorem symReflAC_symm : symReflAC.symm = symReflAC := by rfl
theorem symReflAC_lineMap (x y : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    symReflAC (AffineMap.lineMap x y t) = AffineMap.lineMap (symReflAC x) (symReflAC y) t := by
  apply vec2_ext <;> simp [AffineMap.lineMap_apply_module'] <;> ring
private def normReflACFun (g : TetraGroup) : TetraGroup :=
  if g.rot then halfTurn (g.q - 1) (g.p + 1) else trans g.q g.p
private theorem symReflAC_smul_aux (g : TetraGroup) (z : EuclideanSpace ℝ (Fin 2)) :
    symReflAC (g • z) = normReflACFun g • symReflAC z := by
  cases h : g.rot <;>
    (apply vec2_ext <;> simp [smul_def, normReflACFun, h] <;> ring_nf; simp only [sq_sqrt3]; ring)
/-- Normalizer automorphism of `TetraGroup` induced by `symReflAC`. -/
noncomputable def normReflAC : TetraGroup ≃* TetraGroup :=
  tetraMulEquivOfEquiv symReflAC ⟨normReflACFun, normReflACFun,
    fun g ↦ by cases h : g.rot <;> ext <;> simp [normReflACFun, h],
    fun g ↦ by cases h : g.rot <;> ext <;> simp [normReflACFun, h]⟩ symReflAC_smul_aux
theorem symReflAC_smul (g : TetraGroup) (z : EuclideanSpace ℝ (Fin 2)) :
    symReflAC (g • z) = normReflAC g • symReflAC z := symReflAC_smul_aux g z
theorem symReflAC_mem_vertexLattice_iff (z : EuclideanSpace ℝ (Fin 2)) :
    symReflAC z ∈ vertexLattice ↔ z ∈ vertexLattice :=
  vertexLattice_iff_of_invol symReflAC_symm (fun v hv ↦ by
    rcases (mem_vertexLattice_iff _).mp hv with ⟨m, n, rfl⟩
    refine (mem_vertexLattice_iff _).mpr ⟨n, m, by
      apply vec2_ext <;> simp only [symReflAC_apply, vec2_zero, vec2_one] <;>
        ring_nf; simp only [sq_sqrt3]; ring⟩) z
/-- Orbifold reflection swapping $a \leftrightarrow c$ and fixing $b, d, M, [B_0]$. -/
noncomputable def orbReflAC : TetraOrbifold ≃ᵢ TetraOrbifold :=
  liftTetraIso symReflAC normReflAC symReflAC_smul
@[simp] theorem orbReflAC_apply (z : EuclideanSpace ℝ (Fin 2)) :
    orbReflAC ⟦z⟧ = ⟦symReflAC z⟧ := by rfl
@[simp] theorem orbReflAC_symm : orbReflAC.symm = orbReflAC :=
  liftTetraIso_symm_eq_self symReflAC_symm

/-! ### Action on tetrahedron vertices and opposite-midpoint geodesic endpoints -/

theorem symReflY_ptA : symReflY ptA = ptA := by apply vec2_ext <;> simp [ptA_def]
theorem symReflY_ptB : symReflY ptB = ptC := by apply vec2_ext <;> simp [ptB_def, ptC_def]
theorem symReflY_ptC : symReflY ptC = ptB := by apply vec2_ext <;> simp [ptB_def, ptC_def]
theorem symReflY_ptD : symReflY ptD = ptD := by apply vec2_ext <;> simp [ptD_def]
theorem symReflY_ptDPlus : symReflY ptDPlus = ptDMinus := by
  apply vec2_ext <;> simp [ptDPlus_def, ptDMinus_def]
theorem symRot120C_ptA : symRot120C ptA = ptB := by
  apply vec2_ext <;> simp [ptA_def, ptB_def]; ring_nf; simp only [sq_sqrt3]; ring
theorem symRot120C_ptB : symRot120C ptB = ptC := by
  apply vec2_ext <;> simp [ptB_def, ptC_def]; ring
theorem symRot120C_ptC : symRot120C ptC = ptA := by
  apply vec2_ext <;> simp [ptC_def, ptA_def]; ring
theorem symRot120C_ptD : symRot120C ptD = ptDPlus := by
  apply vec2_ext <;> simp [ptD_def, ptDPlus_def] <;> ring_nf; simp only [sq_sqrt3]; ring
theorem orbRot120C_ptD : orbRot120C ⟦ptD⟧ = ⟦ptD⟧ := by
  rw [orbRot120C_apply, symRot120C_ptD, ← show trans 0 1 • ptD = ptDPlus from by
    apply vec2_ext <;> simp [trans_smul, ptD_def, ptDPlus_def]; ring]
  exact MulAction.orbitRel.Quotient.quotient_smul_eq
theorem symRot180M_ptA : symRot180M ptA = ptC := by apply vec2_ext <;> simp [ptA_def, ptC_def]
theorem symRot180M_ptB : symRot180M ptB = ptDPlus := by
  apply vec2_ext <;> simp [ptB_def, ptDPlus_def]; norm_num
theorem symRot180M_ptC : symRot180M ptC = ptA := by apply vec2_ext <;> simp [ptC_def, ptA_def]
theorem symRot180M_ptDPlus : symRot180M ptDPlus = ptB := by
  apply vec2_ext <;> simp [ptDPlus_def, ptB_def]; norm_num
theorem symRot180M_ptD : symRot180M ptD = trans 0 1 • ptB := by
  apply vec2_ext <;> simp [ptD_def, ptB_def, trans_smul] <;> ring
theorem orbRot180M_ptD : orbRot180M ⟦ptD⟧ = ⟦ptB⟧ := by
  rw [orbRot180M_apply, symRot180M_ptD]; exact MulAction.orbitRel.Quotient.quotient_smul_eq
theorem symRot180BC_ptA : symRot180BC ptA = ptD := by apply vec2_ext <;> simp [ptA_def, ptD_def]
theorem symRot180BC_ptB : symRot180BC ptB = ptC := by apply vec2_ext <;> simp [ptB_def, ptC_def]
theorem symRot180BC_ptC : symRot180BC ptC = ptB := by apply vec2_ext <;> simp [ptB_def, ptC_def]
theorem symRot180BC_ptD : symRot180BC ptD = ptA := by apply vec2_ext <;> simp [ptA_def, ptD_def]
theorem symRot180AB_ptA : symRot180AB ptA = ptB := by apply vec2_ext <;> simp [ptA_def, ptB_def]
theorem symRot180AB_ptB : symRot180AB ptB = ptA := by apply vec2_ext <;> simp [ptA_def, ptB_def]
theorem symRot180AB_ptC : symRot180AB ptC = ptDMinus := by
  apply vec2_ext <;> simp [ptC_def, ptDMinus_def]; norm_num
theorem symRot180AB_ptD : symRot180AB ptD = trans (-1) 1 • ptC := by
  apply vec2_ext <;> simp [ptD_def, ptC_def, trans_smul] <;> ring
theorem orbRot180AB_ptC : orbRot180AB ⟦ptC⟧ = ⟦ptD⟧ := by
  rw [orbRot180AB_apply, symRot180AB_ptC, ← show trans (-1) 1 • ptD = ptDMinus from by
    apply vec2_ext <;> simp [trans_smul, ptD_def, ptDMinus_def] <;> ring]
  exact MulAction.orbitRel.Quotient.quotient_smul_eq
theorem orbRot180AB_ptD : orbRot180AB ⟦ptD⟧ = ⟦ptC⟧ := by
  rw [orbRot180AB_apply, symRot180AB_ptD]; exact MulAction.orbitRel.Quotient.quotient_smul_eq
theorem symReflAC_ptA : symReflAC ptA = ptC := by
  apply vec2_ext <;> simp [ptA_def, ptC_def]; ring_nf; simp only [sq_sqrt3]; ring
theorem symReflAC_ptB : symReflAC ptB = ptB := by apply vec2_ext <;> simp [ptB_def]
theorem symReflAC_ptC : symReflAC ptC = ptA := by apply vec2_ext <;> simp [ptC_def, ptA_def]; ring
theorem symReflAC_ptD : symReflAC ptD = ptDMinus := by
  apply vec2_ext <;> simp [ptD_def, ptDMinus_def] <;> ring_nf; simp only [sq_sqrt3]; ring
theorem symReflAC_ptDPlus : symReflAC ptDPlus = ptDPlus := by
  apply vec2_ext <;> simp [ptDPlus_def] <;> ring_nf; simp only [sq_sqrt3]; ring
theorem orbReflAC_ptD : orbReflAC ⟦ptD⟧ = ⟦ptD⟧ := by
  rw [orbReflAC_apply, symReflAC_ptD, ← show trans (-1) 1 • ptD = ptDMinus from by
    apply vec2_ext <;> simp [trans_smul, ptD_def, ptDMinus_def] <;> ring]
  exact MulAction.orbitRel.Quotient.quotient_smul_eq
theorem symRot180M_ptMidAC : symRot180M ptMidAC = ptMidAC := by
  apply vec2_ext <;> simp [ptMidAC_def] <;> ring
theorem symRot180M_ptMidBD : symRot180M ptMidBD = ptBUp := by
  apply vec2_ext <;> simp [ptMidBD_def, ptBUp_def] <;> ring
theorem symRot180M_ptBDown : symRot180M ptBDown = ptBUp := by rw [ptBDown_def, symRot180M_ptMidBD]
theorem symRot180M_ptBUp : symRot180M ptBUp = ptBDown := by
  rw [ptBDown_def]; apply vec2_ext <;> simp [ptBUp_def, ptMidBD_def] <;> ring
theorem symRot180M_ptBLeft : symRot180M ptBLeft = ptBRight := by
  apply vec2_ext <;> simp [ptBLeft_def, ptBRight_def] <;> ring
theorem symRot180M_ptBRight : symRot180M ptBRight = ptBLeft := by
  apply vec2_ext <;> simp [ptBRight_def, ptBLeft_def] <;> ring
theorem orbRot180M_ptMidAC : orbRot180M ⟦ptMidAC⟧ = ⟦ptMidAC⟧ := by
  rw [orbRot180M_apply, symRot180M_ptMidAC]
theorem orbRot180M_ptMidBD : orbRot180M ⟦ptMidBD⟧ = ⟦ptMidBD⟧ := by
  rw [orbRot180M_apply, symRot180M_ptMidBD, ← show trans 0 1 • ptMidBD = ptBUp from by
    apply vec2_ext <;> simp [trans_smul, ptMidBD_def, ptBUp_def] <;> ring]
  exact MulAction.orbitRel.Quotient.quotient_smul_eq
theorem symReflAC_ptMidAC : symReflAC ptMidAC = ptMidAC := by
  apply vec2_ext <;> simp [ptMidAC_def] <;> ring_nf; simp only [sq_sqrt3]; ring
theorem symReflAC_ptMidBD : symReflAC ptMidBD = ptBLeft := by
  apply vec2_ext <;> simp [ptMidBD_def, ptBLeft_def] <;> ring_nf; simp only [sq_sqrt3]; ring
theorem symReflAC_ptBDown : symReflAC ptBDown = ptBLeft := by rw [ptBDown_def, symReflAC_ptMidBD]
theorem symReflAC_ptBLeft : symReflAC ptBLeft = ptBDown := by
  rw [ptBDown_def]; apply vec2_ext <;> simp [ptBLeft_def, ptMidBD_def] <;>
    ring_nf; simp only [sq_sqrt3]; ring
theorem symReflAC_ptBUp : symReflAC ptBUp = ptBRight := by
  apply vec2_ext <;> simp [ptBUp_def, ptBRight_def] <;> ring_nf; simp only [sq_sqrt3]; ring
theorem symReflAC_ptBRight : symReflAC ptBRight = ptBUp := by
  apply vec2_ext <;> simp [ptBRight_def, ptBUp_def] <;> ring_nf; simp only [sq_sqrt3]; ring
theorem orbReflAC_ptMidAC : orbReflAC ⟦ptMidAC⟧ = ⟦ptMidAC⟧ := by
  rw [orbReflAC_apply, symReflAC_ptMidAC]
theorem orbReflAC_ptMidBD : orbReflAC ⟦ptMidBD⟧ = ⟦ptMidBD⟧ := by
  rw [orbReflAC_apply, symReflAC_ptMidBD, ← show halfTurn (-1) 0 • ptMidBD = ptBLeft from by
    apply vec2_ext <;> simp [halfTurn_smul, ptMidBD_def, ptBLeft_def] <;> ring]
  exact MulAction.orbitRel.Quotient.quotient_smul_eq
private theorem orbRot180M_lineMapPath (x y : EuclideanSpace ℝ (Fin 2)) :
    (⟨orbRot180M, orbRot180M.continuous⟩ : C(TetraOrbifold, TetraOrbifold)).comp
      (lineMapPath x y) = lineMapPath (symRot180M x) (symRot180M y) :=
  isometryEquiv_comp_lineMapPath _ _ orbRot180M_apply symRot180M_lineMap x y
private theorem orbReflAC_lineMapPath (x y : EuclideanSpace ℝ (Fin 2)) :
    (⟨orbReflAC, orbReflAC.continuous⟩ : C(TetraOrbifold, TetraOrbifold)).comp
      (lineMapPath x y) = lineMapPath (symReflAC x) (symReflAC y) :=
  isometryEquiv_comp_lineMapPath _ _ orbReflAC_apply symReflAC_lineMap x y
theorem orbRot180M_comp_lineMapPath_bDown :
    (⟨orbRot180M, orbRot180M.continuous⟩ : C(TetraOrbifold, TetraOrbifold)).comp
        (lineMapPath ptMidAC ptBDown) = lineMapPath ptMidAC ptBUp := by
  rw [orbRot180M_lineMapPath, symRot180M_ptMidAC, symRot180M_ptBDown]
theorem orbRot180M_comp_lineMapPath_bUp :
    (⟨orbRot180M, orbRot180M.continuous⟩ : C(TetraOrbifold, TetraOrbifold)).comp
        (lineMapPath ptMidAC ptBUp) = lineMapPath ptMidAC ptBDown := by
  rw [orbRot180M_lineMapPath, symRot180M_ptMidAC, symRot180M_ptBUp]
theorem orbRot180M_comp_lineMapPath_bLeft :
    (⟨orbRot180M, orbRot180M.continuous⟩ : C(TetraOrbifold, TetraOrbifold)).comp
        (lineMapPath ptMidAC ptBLeft) = lineMapPath ptMidAC ptBRight := by
  rw [orbRot180M_lineMapPath, symRot180M_ptMidAC, symRot180M_ptBLeft]
theorem orbRot180M_comp_lineMapPath_bRight :
    (⟨orbRot180M, orbRot180M.continuous⟩ : C(TetraOrbifold, TetraOrbifold)).comp
        (lineMapPath ptMidAC ptBRight) = lineMapPath ptMidAC ptBLeft := by
  rw [orbRot180M_lineMapPath, symRot180M_ptMidAC, symRot180M_ptBRight]
theorem orbReflAC_comp_lineMapPath_bDown :
    (⟨orbReflAC, orbReflAC.continuous⟩ : C(TetraOrbifold, TetraOrbifold)).comp
        (lineMapPath ptMidAC ptBDown) = lineMapPath ptMidAC ptBLeft := by
  rw [orbReflAC_lineMapPath, symReflAC_ptMidAC, symReflAC_ptBDown]
theorem orbReflAC_comp_lineMapPath_bLeft :
    (⟨orbReflAC, orbReflAC.continuous⟩ : C(TetraOrbifold, TetraOrbifold)).comp
        (lineMapPath ptMidAC ptBLeft) = lineMapPath ptMidAC ptBDown := by
  rw [orbReflAC_lineMapPath, symReflAC_ptMidAC, symReflAC_ptBLeft]
theorem orbReflAC_comp_lineMapPath_bUp :
    (⟨orbReflAC, orbReflAC.continuous⟩ : C(TetraOrbifold, TetraOrbifold)).comp
        (lineMapPath ptMidAC ptBUp) = lineMapPath ptMidAC ptBRight := by
  rw [orbReflAC_lineMapPath, symReflAC_ptMidAC, symReflAC_ptBUp]
theorem orbReflAC_comp_lineMapPath_bRight :
    (⟨orbReflAC, orbReflAC.continuous⟩ : C(TetraOrbifold, TetraOrbifold)).comp
        (lineMapPath ptMidAC ptBRight) = lineMapPath ptMidAC ptBUp := by
  rw [orbReflAC_lineMapPath, symReflAC_ptMidAC, symReflAC_ptBRight]

/-! ### Alternating group $A_4$, planar determinant, and fundamental domain covering -/

/-- The $2 \times 2$ determinant $u_0 v_1 - u_1 v_0$ of two vectors in $\mathbb{R}^2$. -/
def det2 (u v : EuclideanSpace ℝ (Fin 2)) : ℝ := u 0 * v 1 - u 1 * v 0
theorem det2_def (u v : EuclideanSpace ℝ (Fin 2)) : det2 u v = u 0 * v 1 - u 1 * v 0 := by rw [det2]
theorem symRot120C_det2 (z₁ z₂ p : EuclideanSpace ℝ (Fin 2)) :
    det2 (symRot120C z₁ - symRot120C p) (symRot120C z₂ - symRot120C p) =
      det2 (z₁ - p) (z₂ - p) := by
  simp only [det2_def, PiLp.sub_apply, symRot120C_apply, vec2_zero, vec2_one]
  ring_nf; simp only [sq_sqrt3]; ring
private theorem det2_neg_diff (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hf : ∀ z p, f z - f p = -(z - p)) (z₁ z₂ p : EuclideanSpace ℝ (Fin 2)) :
    det2 (f z₁ - f p) (f z₂ - f p) = det2 (z₁ - p) (z₂ - p) := by
  rw [hf z₁ p, hf z₂ p]; simp only [det2_def, PiLp.neg_apply]; ring
theorem symRot180BC_det2 (z₁ z₂ p : EuclideanSpace ℝ (Fin 2)) :
    det2 (symRot180BC z₁ - symRot180BC p) (symRot180BC z₂ - symRot180BC p) =
      det2 (z₁ - p) (z₂ - p) :=
  det2_neg_diff symRot180BC (fun z p ↦ by apply vec2_ext <;> simp <;> ring) z₁ z₂ p
theorem symRot180M_det2 (z₁ z₂ p : EuclideanSpace ℝ (Fin 2)) :
    det2 (symRot180M z₁ - symRot180M p) (symRot180M z₂ - symRot180M p) =
      det2 (z₁ - p) (z₂ - p) :=
  det2_neg_diff symRot180M (fun z p ↦ by apply vec2_ext <;> simp) z₁ z₂ p
theorem symRot180AB_det2 (z₁ z₂ p : EuclideanSpace ℝ (Fin 2)) :
    det2 (symRot180AB z₁ - symRot180AB p) (symRot180AB z₂ - symRot180AB p) =
      det2 (z₁ - p) (z₂ - p) :=
  det2_neg_diff symRot180AB (fun z p ↦ by apply vec2_ext <;> simp) z₁ z₂ p
theorem symReflY_det2 (z₁ z₂ p : EuclideanSpace ℝ (Fin 2)) :
    det2 (symReflY z₁ - symReflY p) (symReflY z₂ - symReflY p) = -det2 (z₁ - p) (z₂ - p) := by
  simp only [det2_def, PiLp.sub_apply, symReflY_apply, vec2_zero, vec2_one]; ring
theorem symReflAC_det2 (z₁ z₂ p : EuclideanSpace ℝ (Fin 2)) :
    det2 (symReflAC z₁ - symReflAC p) (symReflAC z₂ - symReflAC p) = -det2 (z₁ - p) (z₂ - p) := by
  simp only [det2_def, PiLp.sub_apply, symReflAC_apply, vec2_zero, vec2_one]
  ring_nf; simp only [sq_sqrt3]; ring

/-- Klein-4 planar symmetry indexed by `Fin 4`: `id`, `symRot180BC`, `symRot180M`, `symRot180AB`. -/
noncomputable def applyV4Planar : Fin 4 → EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2)
  | 0 => IsometryEquiv.refl _ | 1 => symRot180BC | 2 => symRot180M | 3 => symRot180AB
@[simp] theorem applyV4Planar_zero : applyV4Planar 0 = IsometryEquiv.refl _ := by rw [applyV4Planar]
@[simp] theorem applyV4Planar_one : applyV4Planar 1 = symRot180BC := by rw [applyV4Planar]
@[simp] theorem applyV4Planar_two : applyV4Planar 2 = symRot180M := by rw [applyV4Planar]
@[simp] theorem applyV4Planar_three : applyV4Planar 3 = symRot180AB := by rw [applyV4Planar]
/-- Klein-4 orbifold symmetry indexed by `Fin 4`. -/
noncomputable def applyV4 : Fin 4 → TetraOrbifold ≃ᵢ TetraOrbifold
  | 0 => IsometryEquiv.refl _ | 1 => orbRot180BC | 2 => orbRot180M | 3 => orbRot180AB
@[simp] theorem applyV4_apply (v : Fin 4) (z : EuclideanSpace ℝ (Fin 2)) :
    applyV4 v ⟦z⟧ = ⟦applyV4Planar v z⟧ := by fin_cases v <;> rfl
@[simp] theorem applyV4_symm (v : Fin 4) : (applyV4 v).symm = applyV4 v := by fin_cases v <;> rfl
theorem applyV4Planar_lineMap (v : Fin 4) (x y : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    applyV4Planar v (AffineMap.lineMap x y t) =
      AffineMap.lineMap (applyV4Planar v x) (applyV4Planar v y) t := by
  fin_cases v <;> first | rfl | exact symRot180BC_lineMap x y t |
    exact symRot180M_lineMap x y t | exact symRot180AB_lineMap x y t
theorem applyV4Planar_mem_vertexLattice_iff (v : Fin 4) (z : EuclideanSpace ℝ (Fin 2)) :
    applyV4Planar v z ∈ vertexLattice ↔ z ∈ vertexLattice := by
  fin_cases v <;> first | rfl | exact symRot180BC_mem_vertexLattice_iff z |
    exact symRot180M_mem_vertexLattice_iff z | exact symRot180AB_mem_vertexLattice_iff z
theorem applyV4Planar_det2 (v : Fin 4) (z₁ z₂ p : EuclideanSpace ℝ (Fin 2)) :
    det2 (applyV4Planar v z₁ - applyV4Planar v p) (applyV4Planar v z₂ - applyV4Planar v p) =
      det2 (z₁ - p) (z₂ - p) := by
  fin_cases v <;> first | rfl | exact symRot180BC_det2 z₁ z₂ p |
    exact symRot180M_det2 z₁ z₂ p | exact symRot180AB_det2 z₁ z₂ p

/-- Cyclic order-3 planar rotation around centroid $C$ indexed by `Fin 3`. -/
noncomputable def applyC3Planar : Fin 3 → EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2)
  | 0 => IsometryEquiv.refl _ | 1 => symRot120C | 2 => symRot120C.trans symRot120C
@[simp] theorem applyC3Planar_zero : applyC3Planar 0 = IsometryEquiv.refl _ := by rw [applyC3Planar]
@[simp] theorem applyC3Planar_one : applyC3Planar 1 = symRot120C := by rw [applyC3Planar]
@[simp] theorem applyC3Planar_two :
    applyC3Planar 2 = symRot120C.trans symRot120C := by rw [applyC3Planar]
/-- Cyclic order-3 orbifold rotation indexed by `Fin 3`. -/
noncomputable def applyC3 : Fin 3 → TetraOrbifold ≃ᵢ TetraOrbifold
  | 0 => IsometryEquiv.refl _ | 1 => orbRot120C | 2 => orbRot120C.trans orbRot120C
@[simp] theorem applyC3_apply (c : Fin 3) (z : EuclideanSpace ℝ (Fin 2)) :
    applyC3 c ⟦z⟧ = ⟦applyC3Planar c z⟧ := by fin_cases c <;> rfl
theorem applyC3_neg_apply (c : Fin 3) (q : TetraOrbifold) : applyC3 (-c) (applyC3 c q) = q := by
  induction q using Quotient.inductionOn with
  | h z => fin_cases c <;> first | rfl | exact orbRot120C_cube ⟦z⟧
private theorem applyC3Planar_lineMap (c : Fin 3) (x y : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    applyC3Planar c (AffineMap.lineMap x y t) =
      AffineMap.lineMap (applyC3Planar c x) (applyC3Planar c y) t := by
  fin_cases c <;> first | rfl | exact symRot120C_lineMap x y t |
    (dsimp [applyC3Planar]; simp only [symRot120C_lineMap])
private theorem applyC3Planar_mem_vertexLattice_iff (c : Fin 3) (z : EuclideanSpace ℝ (Fin 2)) :
    applyC3Planar c z ∈ vertexLattice ↔ z ∈ vertexLattice := by
  fin_cases c <;> first | rfl | exact symRot120C_mem_vertexLattice_iff z |
    (dsimp [applyC3Planar]; simp only [symRot120C_mem_vertexLattice_iff])
private theorem applyC3Planar_det2 (c : Fin 3) (z₁ z₂ p : EuclideanSpace ℝ (Fin 2)) :
    det2 (applyC3Planar c z₁ - applyC3Planar c p) (applyC3Planar c z₂ - applyC3Planar c p) =
      det2 (z₁ - p) (z₂ - p) := by
  fin_cases c <;> first | rfl | exact symRot120C_det2 z₁ z₂ p |
    (dsimp [applyC3Planar]; simp only [symRot120C_det2])

/-- Elements of the $12$-element orientation-preserving tetrahedral group $A_4$. -/
@[ext]
structure TetraA4 where
  /-- Order-3 rotation exponent around centroid $C$. -/
  c3 : Fin 3
  /-- Klein-4 index choosing `{id, symRot180BC, symRot180M, symRot180AB}`. -/
  v4 : Fin 4
  deriving DecidableEq
/-- Planar affine representative of `a : TetraA4`. -/
noncomputable def applyA4Planar (a : TetraA4) :
    EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2) :=
  (applyC3Planar a.c3).trans (applyV4Planar a.v4)
theorem applyA4Planar_def (a : TetraA4) :
    applyA4Planar a = (applyC3Planar a.c3).trans (applyV4Planar a.v4) := by rw [applyA4Planar]
/-- Orbifold isometry of `TetraOrbifold` induced by `a : TetraA4`. -/
noncomputable def applyA4 (a : TetraA4) : TetraOrbifold ≃ᵢ TetraOrbifold :=
  (applyC3 a.c3).trans (applyV4 a.v4)
theorem applyA4_def (a : TetraA4) :
    applyA4 a = (applyC3 a.c3).trans (applyV4 a.v4) := by rw [applyA4]
@[simp] theorem applyA4_apply (a : TetraA4) (z : EuclideanSpace ℝ (Fin 2)) :
    applyA4 a ⟦z⟧ = ⟦applyA4Planar a z⟧ := by simp [applyA4_def, applyA4Planar_def]
theorem applyA4Planar_lineMap (a : TetraA4) (x y : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    applyA4Planar a (AffineMap.lineMap x y t) =
      AffineMap.lineMap (applyA4Planar a x) (applyA4Planar a y) t := by
  simp only [applyA4Planar_def, IsometryEquiv.trans_apply, applyC3Planar_lineMap,
    applyV4Planar_lineMap]
@[simp] theorem applyA4Planar_mem_vertexLattice_iff (a : TetraA4) (z : EuclideanSpace ℝ (Fin 2)) :
    applyA4Planar a z ∈ vertexLattice ↔ z ∈ vertexLattice := by
  simp only [applyA4Planar_def, IsometryEquiv.trans_apply, applyV4Planar_mem_vertexLattice_iff,
    applyC3Planar_mem_vertexLattice_iff]
/-- Every `applyA4Planar a` is orientation-preserving (`det2` invariant). -/
theorem applyA4Planar_det2 (a : TetraA4) (z₁ z₂ p : EuclideanSpace ℝ (Fin 2)) :
    det2 (applyA4Planar a z₁ - applyA4Planar a p) (applyA4Planar a z₂ - applyA4Planar a p) =
      det2 (z₁ - p) (z₂ - p) := by
  simp only [applyA4Planar_def, IsometryEquiv.trans_apply, applyV4Planar_det2, applyC3Planar_det2]

/-- The 4-triangle big fundamental domain with vertices $d = (0, -\sqrt{3})$,
$d_\pm = (\pm 2, \sqrt{3})$. -/
def inBigTriangle (z : EuclideanSpace ℝ (Fin 2)) : Prop :=
  -Real.sqrt 3 ≤ z 1 ∧ z 1 ≤ Real.sqrt 3 ∧ |z 0| ≤ 1 + z 1 / Real.sqrt 3
theorem inBigTriangle_iff (z : EuclideanSpace ℝ (Fin 2)) :
    inBigTriangle z ↔ -Real.sqrt 3 ≤ z 1 ∧ z 1 ≤ Real.sqrt 3 ∧ |z 0| ≤ 1 + z 1 / Real.sqrt 3 := by
  rw [inBigTriangle]
/-- The central face triangle $abc$ with vertices $a = (0, \sqrt{3})$, $b = (-1, 0)$,
$c = (1, 0)$. -/
def inFaceABC (z : EuclideanSpace ℝ (Fin 2)) : Prop :=
  0 ≤ z 1 ∧ z 1 ≤ Real.sqrt 3 ∧ |z 0| ≤ 1 - z 1 / Real.sqrt 3
theorem inFaceABC_iff (z : EuclideanSpace ℝ (Fin 2)) :
    inFaceABC z ↔ 0 ≤ z 1 ∧ z 1 ≤ Real.sqrt 3 ∧ |z 0| ≤ 1 - z 1 / Real.sqrt 3 := by
  rw [inFaceABC]
/-- The closed kite $aMCN$ inside face $abc$ of points closest to vertex $a$. -/
def inClosedKite (z : EuclideanSpace ℝ (Fin 2)) : Prop :=
  |z 0| ≤ 1 / 2 ∧ (1 + |z 0|) / 3 ≤ z 1 / Real.sqrt 3 ∧ z 1 / Real.sqrt 3 ≤ 1 - |z 0|
theorem inClosedKite_iff (z : EuclideanSpace ℝ (Fin 2)) :
    inClosedKite z ↔ |z 0| ≤ 1 / 2 ∧ (1 + |z 0|) / 3 ≤ z 1 / Real.sqrt 3 ∧
      z 1 / Real.sqrt 3 ≤ 1 - |z 0| := by rw [inClosedKite]
/-- The closed subtriangle $aCM$ inside face $abc$. -/
def inClosedACM (z : EuclideanSpace ℝ (Fin 2)) : Prop :=
  0 ≤ z 0 ∧ z 0 ≤ 1 / 2 ∧ (1 + z 0) / 3 ≤ z 1 / Real.sqrt 3 ∧ z 1 / Real.sqrt 3 ≤ 1 - z 0
theorem inClosedACM_iff (z : EuclideanSpace ℝ (Fin 2)) :
    inClosedACM z ↔ 0 ≤ z 0 ∧ z 0 ≤ 1 / 2 ∧ (1 + z 0) / 3 ≤ z 1 / Real.sqrt 3 ∧
      z 1 / Real.sqrt 3 ≤ 1 - z 0 := by rw [inClosedACM]
theorem inClosedACM_inClosedKite {z : EuclideanSpace ℝ (Fin 2)} (hz : inClosedACM z) :
    inClosedKite z := by
  rw [inClosedACM_iff] at hz; rw [inClosedKite_iff, abs_of_nonneg hz.1]; exact hz.2
theorem inClosedKite_inFaceABC {z : EuclideanSpace ℝ (Fin 2)} (hz : inClosedKite z) :
    inFaceABC z := by
  rw [inClosedKite_iff] at hz; rw [inFaceABC_iff]
  have hy1 : 1 / 3 ≤ z 1 / Real.sqrt 3 := by linarith [abs_nonneg (z 0), hz.2.1]
  have hy2 : z 1 / Real.sqrt 3 ≤ 1 := by linarith [abs_nonneg (z 0), hz.2.2]
  exact ⟨by nlinarith [sqrt3_pos, div_mul_cancel₀ (z 1) sqrt3_ne_zero],
    by nlinarith [sqrt3_pos, div_mul_cancel₀ (z 1) sqrt3_ne_zero], by linarith⟩
theorem inFaceABC_inBigTriangle {z : EuclideanSpace ℝ (Fin 2)} (hz : inFaceABC z) :
    inBigTriangle z := by
  rw [inFaceABC_iff] at hz; rw [inBigTriangle_iff]
  exact ⟨by linarith [sqrt3_pos], hz.2.1, by linarith [div_nonneg hz.1 sqrt3_pos.le, hz.2.2]⟩

/-- Every orbit $P \in \mathrm{TetraOrbifold}$ has a representative in `inBigTriangle`. -/
theorem exists_inBigTriangle_mk_eq (P : TetraOrbifold) :
    ∃ z, inBigTriangle z ∧ (⟦z⟧ : TetraOrbifold) = P := by
  induction P using Quotient.inductionOn with
  | h z₀ =>
    have hs := sqrt3_pos; have h2s : (0 : ℝ) < 2 * Real.sqrt 3 := by positivity
    let yq := z₀ 1 / (2 * Real.sqrt 3) + 1 / 2; let q₁ : ℤ := ⌊yq⌋
    let p₁ : ℤ := ⌊(z₀ 0 + z₀ 1 / Real.sqrt 3) / 4 + 1 / 4⌋
    let z₁ : EuclideanSpace ℝ (Fin 2) := trans (q₁ - p₁) (-q₁) • z₀
    have hz₁_0 : z₁ 0 = z₀ 0 + 2 * (q₁ : ℝ) - 4 * (p₁ : ℝ) := by
      simp only [z₁, trans_smul, PiLp.add_apply, tetraLatticeVec_apply_zero]; push_cast; ring
    have hz₁_1 : z₁ 1 = z₀ 1 - 2 * (q₁ : ℝ) * Real.sqrt 3 := by
      simp only [z₁, trans_smul, PiLp.add_apply, tetraLatticeVec_apply_one]; push_cast; ring
    have hq_lo := mul_le_mul_of_nonneg_right (Int.floor_le yq) h2s.le
    have hq_hi := mul_lt_mul_of_pos_right (Int.lt_floor_add_one yq) h2s
    rw [add_mul, div_mul_cancel₀ _ h2s.ne'] at hq_lo hq_hi
    have hsum : z₁ 0 + z₁ 1 / Real.sqrt 3 = z₀ 0 + z₀ 1 / Real.sqrt 3 - 4 * (p₁ : ℝ) := by
      rw [hz₁_0, hz₁_1, sub_div, mul_div_cancel_right₀ _ hs.ne']; ring
    have hp_lo := Int.floor_le ((z₀ 0 + z₀ 1 / Real.sqrt 3) / 4 + 1 / 4)
    have hp_hi := Int.lt_floor_add_one ((z₀ 0 + z₀ 1 / Real.sqrt 3) / 4 + 1 / 4)
    by_cases hx1 : z₁ 0 ≤ 1 + z₁ 1 / Real.sqrt 3
    · exact ⟨z₁, (inBigTriangle_iff z₁).mpr ⟨by linarith, by linarith,
        abs_le.mpr ⟨by linarith, hx1⟩⟩, MulAction.orbitRel.Quotient.quotient_smul_eq⟩
    · push Not at hx1; let z₂ := halfTurn 0 0 • z₁
      refine ⟨z₂, (inBigTriangle_iff z₂).mpr ⟨?_, ?_, abs_le.mpr ⟨?_, ?_⟩⟩,
        MulAction.orbitRel.Quotient.quotient_smul_eq.trans
          MulAction.orbitRel.Quotient.quotient_smul_eq⟩ <;> simp [z₂, halfTurn_smul, neg_div] <;>
        linarith

/-- Every point of `inBigTriangle` is carried into `inFaceABC` by some `applyV4Planar v`. -/
theorem exists_v4_inFaceABC_of_inBigTriangle {z : EuclideanSpace ℝ (Fin 2)} (hz : inBigTriangle z) :
    ∃ v : Fin 4, inFaceABC (applyV4Planar v z) := by
  rw [inBigTriangle_iff] at hz; rcases hz with ⟨hy_lo, hy_hi, hx_abs⟩
  rcases abs_le.mp hx_abs with ⟨hx_lo, hx_hi⟩; have hs := sqrt3_pos
  by_cases hy0 : z 1 ≤ 0
  · refine ⟨1, (inFaceABC_iff _).mpr ⟨?_, ?_, abs_le.mpr ⟨?_, ?_⟩⟩⟩ <;>
      simp [applyV4Planar_one, neg_div] <;> linarith
  · push Not at hy0
    by_cases hface : |z 0| ≤ 1 - z 1 / Real.sqrt 3
    · exact ⟨0, (inFaceABC_iff _).mpr ⟨hy0.le, hy_hi, hface⟩⟩
    · push Not at hface
      rcases le_or_gt 0 (z 0) with hx0 | hx0
      · rw [abs_of_nonneg hx0] at hface
        refine ⟨2, (inFaceABC_iff _).mpr ⟨?_, ?_, abs_le.mpr ⟨?_, ?_⟩⟩⟩ <;>
          simp only [applyV4Planar_two, symRot180M_apply, vec2_zero, vec2_one,
            sub_div, div_self hs.ne'] <;> linarith
      · rw [abs_of_neg hx0] at hface
        refine ⟨3, (inFaceABC_iff _).mpr ⟨?_, ?_, abs_le.mpr ⟨?_, ?_⟩⟩⟩ <;>
          simp only [applyV4Planar_three, symRot180AB_apply, vec2_zero, vec2_one,
            sub_div, div_self hs.ne'] <;> linarith

private theorem symRot120C_inFaceABC {z : EuclideanSpace ℝ (Fin 2)} (hz : inFaceABC z) :
    inFaceABC (symRot120C z) := by
  rw [inFaceABC_iff] at hz ⊢; rcases hz with ⟨hy0, hy_hi, hx_abs⟩
  rcases abs_le.mp hx_abs with ⟨hx_lo, hx_hi⟩
  have hs := sqrt3_pos; let t : ℝ := z 1 / Real.sqrt 3
  have hz1 : z 1 = t * Real.sqrt 3 := (div_mul_cancel₀ _ hs.ne').symm
  have ht0 : 0 ≤ t := div_nonneg hy0 hs.le; have ht1 : t ≤ 1 := (div_le_one hs).mpr hy_hi
  have htx_lo : -(1 - t) ≤ z 0 := by simpa [t] using hx_lo
  have htx_hi : z 0 ≤ 1 - t := by simpa [t] using hx_hi
  have hx' : (symRot120C z) 0 = -z 0 / 2 - 3 / 2 * t + 1 / 2 := by
    simp only [symRot120C_apply, vec2_zero, hz1]; ring_nf; simp only [sq_sqrt3]; ring
  have hy' : (symRot120C z) 1 = (z 0 / 2 - t / 2 + 1 / 2) * Real.sqrt 3 := by
    simp only [symRot120C_apply, vec2_one, hz1]; ring
  have hy'_div : (symRot120C z) 1 / Real.sqrt 3 = z 0 / 2 - t / 2 + 1 / 2 := by
    rw [hy', mul_div_cancel_right₀ _ hs.ne']
  refine ⟨by rw [hy']; exact mul_nonneg (by linarith) hs.le, by rw [hy']; nlinarith, abs_le.mpr ?_⟩
  rw [hx', hy'_div]; exact ⟨by linarith, by linarith⟩

private theorem applyC3Planar_inFaceABC (c : Fin 3) {z : EuclideanSpace ℝ (Fin 2)}
    (hz : inFaceABC z) : inFaceABC (applyC3Planar c z) := by
  fin_cases c <;> first | exact hz | exact symRot120C_inFaceABC hz |
    (dsimp [applyC3Planar]; simp only [symRot120C_inFaceABC, hz])
private theorem applyC3Planar2_ptB : applyC3Planar 2 ptB = ptA := by
  rw [applyC3Planar_two, IsometryEquiv.trans_apply, symRot120C_ptB, symRot120C_ptC]
private theorem applyC3Planar2_ptC : applyC3Planar 2 ptC = ptB := by
  rw [applyC3Planar_two, IsometryEquiv.trans_apply, symRot120C_ptC, symRot120C_ptA]
private theorem applyC3Planar2_ptA : applyC3Planar 2 ptA = ptC := by
  rw [applyC3Planar_two, IsometryEquiv.trans_apply, symRot120C_ptA, symRot120C_ptB]

private theorem inClosedKite_of_inFaceABC_of_dist_le {w : EuclideanSpace ℝ (Fin 2)}
    (hw : inFaceABC w) (hAB : dist w ptA ≤ dist w ptB) (hAC : dist w ptA ≤ dist w ptC) :
    inClosedKite w := by
  rw [inFaceABC_iff] at hw; rcases hw with ⟨hy0, hy_hi, hx_abs⟩
  have hs := sqrt3_pos; let t : ℝ := w 1 / Real.sqrt 3
  have hw1 : w 1 = t * Real.sqrt 3 := (div_mul_cancel₀ _ hs.ne').symm
  have hdA : dist w ptA ^ 2 = w 0 ^ 2 + 3 * (t - 1) ^ 2 := by
    rw [dist_sq_eucl, ptA_def, vec2_zero, vec2_one, hw1]; ring_nf; simp only [sq_sqrt3]; ring
  have hdB : dist w ptB ^ 2 = (w 0 + 1) ^ 2 + 3 * t ^ 2 := by
    rw [dist_sq_eucl, ptB_def, vec2_zero, vec2_one, hw1]; ring_nf; simp only [sq_sqrt3]
  have hdC : dist w ptC ^ 2 = (w 0 - 1) ^ 2 + 3 * t ^ 2 := by
    rw [dist_sq_eucl, ptC_def, vec2_zero, vec2_one, hw1]; ring_nf; simp only [sq_sqrt3]
  have hsqB : dist w ptA ^ 2 ≤ dist w ptB ^ 2 := by nlinarith [dist_nonneg (x := w) (y := ptA)]
  have hsqC : dist w ptA ^ 2 ≤ dist w ptC ^ 2 := by nlinarith [dist_nonneg (x := w) (y := ptA)]
  have ht_lo : (1 + |w 0|) / 3 ≤ t := by
    rcases abs_cases (w 0) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith
  exact (inClosedKite_iff w).mpr ⟨by linarith, ht_lo,
    by simpa [t] using (le_sub_iff_add_le.mpr (by linarith))⟩

private theorem inClosedKite_of_cycle (c : Fin 3) {z₁ pA pB pC : EuclideanSpace ℝ (Fin 2)}
    (hz₁ : inFaceABC z₁) (hAB : dist z₁ pA ≤ dist z₁ pB) (hAC : dist z₁ pA ≤ dist z₁ pC)
    (hpA : applyC3Planar c pA = ptA) (hpB : applyC3Planar c pB = ptB)
    (hpC : applyC3Planar c pC = ptC) : inClosedKite (applyC3Planar c z₁) := by
  refine inClosedKite_of_inFaceABC_of_dist_le (applyC3Planar_inFaceABC c hz₁) ?_ ?_ <;>
    simp only [← hpA, ← hpB, ← hpC, IsometryEquiv.dist_eq] <;> assumption

/-- Every orbit $P \in \mathrm{TetraOrbifold}$ has a representative in `inClosedKite` up to an
orientation-preserving symmetry `applyA4 a`. -/
theorem exists_a4_inClosedKite (P : TetraOrbifold) :
    ∃ a : TetraA4, ∃ z, inClosedKite z ∧ applyA4 a ⟦z⟧ = P := by
  obtain ⟨z₀, hz₀, hz₀_mk⟩ := exists_inBigTriangle_mk_eq P
  obtain ⟨v, hz₁⟩ := exists_v4_inFaceABC_of_inBigTriangle hz₀
  let z₁ := applyV4Planar v z₀
  have hv_back : applyV4 v ⟦z₁⟧ = P := by
    rw [← applyV4_apply v z₀]; nth_rw 1 [← applyV4_symm v]
    rw [(applyV4 v).symm_apply_apply, hz₀_mk]
  suffices h : ∃ c : Fin 3, inClosedKite (applyC3Planar c z₁) by
    rcases h with ⟨c, hc⟩; refine ⟨⟨-c, v⟩, applyC3Planar c z₁, hc, ?_⟩
    rw [applyA4_def, IsometryEquiv.trans_apply, ← applyC3_apply c z₁, applyC3_neg_apply, hv_back]
  rcases le_total (dist z₁ ptA) (dist z₁ ptB) with hAB | hBA
  · rcases le_total (dist z₁ ptA) (dist z₁ ptC) with hAC | hCA
    · exact ⟨0, inClosedKite_of_cycle 0 hz₁ hAB hAC rfl rfl rfl⟩
    · exact ⟨1, inClosedKite_of_cycle 1 hz₁ hCA (hCA.trans hAB)
        symRot120C_ptC symRot120C_ptA symRot120C_ptB⟩
  · rcases le_total (dist z₁ ptB) (dist z₁ ptC) with hBC | hCB
    · exact ⟨2, inClosedKite_of_cycle 2 hz₁ hBC hBA
        applyC3Planar2_ptB applyC3Planar2_ptC applyC3Planar2_ptA⟩
    · exact ⟨1, inClosedKite_of_cycle 1 hz₁ (hCB.trans hBA) hCB
        symRot120C_ptC symRot120C_ptA symRot120C_ptB⟩

/-- Every orbit $P \in \mathrm{TetraOrbifold}$ has a representative in `inClosedACM` up to
`applyA4 a` and optional reflection `orbReflY`. -/
theorem exists_a4_refl_inClosedACM (P : TetraOrbifold) :
    ∃ a : TetraA4, ∃ r : Bool, ∃ z, inClosedACM z ∧
      applyA4 a (if r then orbReflY ⟦z⟧ else ⟦z⟧) = P := by
  obtain ⟨a, z, hz_kite, ha⟩ := exists_a4_inClosedKite P
  rw [inClosedKite_iff] at hz_kite
  rcases le_or_gt 0 (z 0) with hx0 | hx0
  · refine ⟨a, false, z, (inClosedACM_iff z).mpr ?_, by simpa using ha⟩
    rw [abs_of_nonneg hx0] at hz_kite; exact ⟨hx0, hz_kite⟩
  · refine ⟨a, true, symReflY z, (inClosedACM_iff _).mpr ?_, ?_⟩
    · rw [abs_of_neg hx0] at hz_kite
      simp only [symReflY_apply, vec2_zero, vec2_one]; exact ⟨by linarith, hz_kite⟩
    · have hinv : symReflY (symReflY z) = z := by ext i; fin_cases i <;> simp
      simp only [↓reduceIte, orbReflY_apply, hinv, ha]

end Papers.arxiv_2306_11059
