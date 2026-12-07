module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joannes Vermant, Klara Stokes, "Structural
   rigidity and flexibility using graphs of groups", arXiv:2305.07588 (v3),
   https://arxiv.org/abs/2305.07588v3. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Projectivization.Collinear
public import Papers.arxiv_2305_07588.EuclideanLieGroup
public import Papers.arxiv_2305_07588.LieRigidity

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Centres of Rotation for Planar Bar-Joint Frameworks

Formalizes Section 4.1.3 (`Centres of rotation`, L1087–1154) of Vermant and Stokes
(`arXiv:2305.07588v3`), establishing the projective correspondence between points of
$\mathbb{R}P^2$ and $1$-dimensional subalgebras of $\mathfrak{e}(2)$, the repaired collinearity
characterization (Erratum #3), its compiling counterexample for equal points, and the centre of
rotation collinearity corollary for planar bar-joint infinitesimal motions.

## Main declarations

* `projPointToPlanarInfMap`: linear isomorphism $(\mathbb{R}^3) \simeq_{\mathbb{R}} \mathcal{R}
  (\mathbb{R}^2)$ sending $(X, Y, Z)$ to the planar infinitesimal rigid motion
  $(x, y) \mapsto (-Z y + Y, Z x - X)$.
* `projPointToPlanarLieMap`: induced linear isomorphism $(\mathbb{R}^3) \simeq_{\mathbb{R}}
  \mathfrak{e}(2)$ into `LeftInvariantDerivation`.
* `centerSubspace`, `centerLieSubspace`, `finrank_centerSubspace`, `centerSubspaceEquiv`: the
  bijection between $\mathbb{R}P^2$ and $1$-dimensional subspaces of $\mathcal{R}(\mathbb{R}^2)$
  (and $\mathfrak{e}(2)$).
* `finiteProjPoint`, `centerSubspace_finiteProjPoint`: finite points $[x, y, 1] \in \mathbb{R}P^2$
  correspond to point-stabilizer Lie subalgebras $\mathfrak{h}_{(x, y)}$.
* `translationProjPoint`, `centerSubspace_translationProjPoint`: points at infinity
  $[-b, a, 0] \in \mathbb{R}P^2$ correspond to one-parameter translation subalgebras.
* `AreProjectivelyCollinear`, `areProjectivelyCollinear_iff_isCollinear`,
  `areProjectivelyCollinear_iff_finrank_centerSubspace_le_two`,
  `areProjectivelyCollinear_iff_finrank_centerSubspace_eq_two`: repaired Lemma (L1107–1109).
* `centres_of_rotation_equal_points_counterexample`: Erratum #3 counterexample showing that
  $x = y = z = [0, 0, 1]$ are collinear while $\dim(\mathfrak{h}_x + \mathfrak{h}_y +
  \mathfrak{h}_z) = 1 \ne 2$.
* `centerOfRotation`, `areProjectivelyCollinear_centerOfRotation_of_sub_mem`: corollary
  (L1149–1153) on centres of rotation of incident bars.

## Source correspondence

Section 4.1.3 (`Centres of rotation`) of `arXiv:2305.07588v3`
(`First_revision27August2024.tex`, L1087–1154):

* Point-stabilizer and translation $1$-dimensional subalgebras (L1090–1106):
  `projPointToPlanarInfMap`, `centerSubspace`, `centerSubspaceEquiv`,
  `centerSubspace_finiteProjPoint`, `centerSubspace_translationProjPoint`.
* Lemma (L1107–1147) and Erratum #3: `AreProjectivelyCollinear`,
  `areProjectivelyCollinear_iff_finrank_centerSubspace_le_two`,
  `areProjectivelyCollinear_iff_finrank_centerSubspace_eq_two`,
  `centres_of_rotation_equal_points_counterexample`.
* Centres of rotation of bars (L1149–1154): `centerOfRotation`, `centerLieOfRotation`,
  `areProjectivelyCollinear_centerOfRotation_of_sub_mem`,
  `areProjectivelyCollinear_centerLieOfRotation_of_sub_mem`.

## Formalization Notes

* Lemma (`arXiv:2305.07588v3`, L1107–1109): the statement claims that $x, y, z \in \mathbb{R}P^2$
  are collinear iff $\dim(\mathfrak{h}_x + \mathfrak{h}_y + \mathfrak{h}_z) = 2$. When
  $x = y = z$, the three points are collinear (they lie on any projective line through $x$) yet
  $\dim(\mathfrak{h}_x + \mathfrak{h}_y + \mathfrak{h}_z) = 1 \ne 2$
  (`centres_of_rotation_equal_points_counterexample`). The unconditional equivalence holds with
  $\dim(\mathfrak{h}_x + \mathfrak{h}_y + \mathfrak{h}_z) \le 2$
  (`areProjectivelyCollinear_iff_finrank_centerSubspace_le_two`), and equality $= 2$ holds
  precisely under the side condition $\neg (x = y \land y = z)$
  (`areProjectivelyCollinear_iff_finrank_centerSubspace_eq_two`).
-/

public section

open scoped InnerProductSpace LinearAlgebra.Projectivization Manifold Matrix
open Matrix

namespace Papers.arxiv_2305_07588

/-! ### Linear isomorphism between $\mathbb{R}^3$ and planar infinitesimal rigid motions -/

section PlanarInfMap

/-- The $2 \times 2$ skew-symmetric matrix $\begin{bmatrix} 0 & -z \\ z & 0 \end{bmatrix}$. -/
def planarSkewMatrix (z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, -z; z, 0]

theorem planarSkewMatrix_def (z : ℝ) :
    planarSkewMatrix z = !![0, -z; z, 0] := by
  rfl

@[simp]
theorem planarSkewMatrix_apply_00 (z : ℝ) : planarSkewMatrix z 0 0 = 0 := by rfl

@[simp]
theorem planarSkewMatrix_apply_01 (z : ℝ) : planarSkewMatrix z 0 1 = -z := by rfl

@[simp]
theorem planarSkewMatrix_apply_10 (z : ℝ) : planarSkewMatrix z 1 0 = z := by rfl

@[simp]
theorem planarSkewMatrix_apply_11 (z : ℝ) : planarSkewMatrix z 1 1 = 0 := by rfl

/-- The planar vector field $(x, y) \mapsto (-v_2 y + v_1, v_2 x - v_0)$ associated to
$v = (v_0, v_1, v_2) \in \mathbb{R}^3$ (matching L1091–1106). -/
def planarInfField (v : Fin 3 → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-v 2 * p 1 + v 1, v 2 * p 0 - v 0]

theorem planarInfField_def (v : Fin 3 → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    planarInfField v p = WithLp.toLp 2 ![-v 2 * p 1 + v 1, v 2 * p 0 - v 0] := by
  rfl

@[simp]
theorem planarInfField_apply_0 (v : Fin 3 → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    planarInfField v p 0 = -v 2 * p 1 + v 1 := by
  rfl

@[simp]
theorem planarInfField_apply_1 (v : Fin 3 → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    planarInfField v p 1 = v 2 * p 0 - v 0 := by
  rfl

/-- Every `planarInfField v` is an infinitesimal rigid motion of $\mathbb{R}^2$. -/
theorem isInfinitesimalRigidMotion_planarInfField (v : Fin 3 → ℝ) :
    EuclideanGeometry.IsInfinitesimalRigidMotion (planarInfField v) := by
  intro p q
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, planarInfField_apply_0,
    planarInfField_apply_1]
  ring

/-- Linear isomorphism $\mathbb{R}^3 \simeq_{\mathbb{R}} \mathcal{R}(\mathbb{R}^2)$ sending
$(X, Y, Z)$ to the planar infinitesimal rigid motion $(x, y) \mapsto (-Z y + Y, Z x - X)$
(corresponding in homogeneous matrix coordinates to
$\begin{bmatrix} 0 & -Z & Y \\ Z & 0 & -X \\ 0 & 0 & 0 \end{bmatrix}$). -/
noncomputable def projPointToPlanarInfMap :
    (Fin 3 → ℝ) ≃ₗ[ℝ]
      EuclideanGeometry.infinitesimalRigidMotionSubmodule (EuclideanSpace ℝ (Fin 2)) where
  toFun v := ⟨planarInfField v, isInfinitesimalRigidMotion_planarInfField v⟩
  map_add' u v := by
    apply Subtype.ext; funext p; ext i; fin_cases i <;> simp <;> ring
  map_smul' c v := by
    apply Subtype.ext; funext p; ext i; fin_cases i <;> simp <;> ring
  invFun w :=
    let A := (EuclideanGeometry.infinitesimalRigidMotionLinearEquiv
      (EuclideanSpace ℝ (Fin 2)) w).1.1
    let b := (EuclideanGeometry.infinitesimalRigidMotionLinearEquiv
      (EuclideanSpace ℝ (Fin 2)) w).2
    ![-b 1, b 0, (A (EuclideanSpace.single 0 1)) 1]
  left_inv v := by
    ext i
    have h0 : (EuclideanGeometry.infinitesimalRigidMotionLinearEquiv
        (EuclideanSpace ℝ (Fin 2)) ⟨planarInfField v,
          isInfinitesimalRigidMotion_planarInfField v⟩).2 = planarInfField v 0 := rfl
    fin_cases i
    · change -(planarInfField v 0 1) = v 0; simp
    · change planarInfField v 0 0 = v 1; simp
    · change (planarInfField v (EuclideanSpace.single 0 1) - planarInfField v 0) 1 = v 2
      simp [EuclideanSpace.single]
  right_inv w := by
    apply Subtype.ext; funext p
    let A := (EuclideanGeometry.infinitesimalRigidMotionLinearEquiv
      (EuclideanSpace ℝ (Fin 2)) w).1
    let b := (EuclideanGeometry.infinitesimalRigidMotionLinearEquiv
      (EuclideanSpace ℝ (Fin 2)) w).2
    have hw : ∀ x : EuclideanSpace ℝ (Fin 2), w.1 x = A.1 x + b := fun x ↦ by
      have h := (EuclideanGeometry.infinitesimalRigidMotionLinearEquiv
        (EuclideanSpace ℝ (Fin 2))).left_inv w
      exact congrFun (congrArg Subtype.val h.symm) x
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    have hp : p = p 0 • e0 + p 1 • e1 := by
      ext i; fin_cases i <;> simp [e0, e1, EuclideanSpace.single]
    have hA00 : A.1 e0 0 = 0 := by
      have h := A.2.inner_self_eq_zero e0
      simpa [e0, EuclideanSpace.inner_single_right] using h
    have hA11 : A.1 e1 1 = 0 := by
      have h := A.2.inner_self_eq_zero e1
      simpa [e1, EuclideanSpace.inner_single_right] using h
    have hA01 : A.1 e1 0 = -(A.1 e0 1) := by
      have h := A.2 e0 e1
      have h1 : ⟪A.1 e0, e1⟫_ℝ = A.1 e0 1 := by
        simp [e1, EuclideanSpace.inner_single_right]
      have h2 : ⟪e0, A.1 e1⟫_ℝ = A.1 e1 0 := by
        simp [e0, EuclideanSpace.inner_single_left]
      linarith
    have hAp : A.1 p = p 0 • A.1 e0 + p 1 • A.1 e1 := by
      conv_lhs => rw [hp]
      rw [map_add, map_smul, map_smul]
    ext i
    rw [hw p, hAp]
    fin_cases i
    · change -(A.1 e0 1) * p 1 + b 0 = (p 0 • A.1 e0 + p 1 • A.1 e1 + b) 0
      simp [hA00, hA01]; ring
    · change (A.1 e0 1) * p 0 - -b 1 = (p 0 • A.1 e0 + p 1 • A.1 e1 + b) 1
      simp [hA11]; ring

@[simp]
theorem projPointToPlanarInfMap_apply_apply (v : Fin 3 → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    (projPointToPlanarInfMap v).1 p = planarInfField v p := by
  rfl

/-- The induced $\mathbb{R}$-linear isomorphism $\mathbb{R}^3 \simeq_{\mathbb{R}} \mathfrak{e}(2)$
into the Lie algebra `LeftInvariantDerivation 𝓘(ℝ, EuclideanLieModel 2)
(HomogeneousEuclideanGroup 2)`. -/
noncomputable def projPointToPlanarLieMap :
    (Fin 3 → ℝ) ≃ₗ[ℝ]
      LeftInvariantDerivation 𝓘(ℝ, EuclideanLieModel 2) (HomogeneousEuclideanGroup 2) :=
  projPointToPlanarInfMap.trans (homogeneousEuclideanInfinitesimalEquiv 2).symm

theorem projPointToPlanarLieMap_def :
    projPointToPlanarLieMap =
      projPointToPlanarInfMap.trans (homogeneousEuclideanInfinitesimalEquiv 2).symm := by
  rfl

@[simp]
theorem homogeneousEuclideanInfinitesimalEquiv_projPointToPlanarLieMap (v : Fin 3 → ℝ) :
    homogeneousEuclideanInfinitesimalEquiv 2 (projPointToPlanarLieMap v) =
      projPointToPlanarInfMap v := by
  simp [projPointToPlanarLieMap_def]

end PlanarInfMap

/-! ### Correspondence between $\mathbb{R}P^2$ and $1$-dimensional subspaces of $\mathfrak{e}(2)$ -/

section CenterSubspace

/-- The $1$-dimensional subspace $\mathfrak{h}_x \le \mathcal{R}(\mathbb{R}^2)$ associated to a
projective point $x \in \mathbb{R}P^2$ (L1090–1106). -/
noncomputable def centerSubspace (x : ℙ ℝ (Fin 3 → ℝ)) :
    Submodule ℝ (EuclideanGeometry.infinitesimalRigidMotionSubmodule (EuclideanSpace ℝ (Fin 2))) :=
  x.submodule.map projPointToPlanarInfMap.toLinearMap

theorem centerSubspace_def (x : ℙ ℝ (Fin 3 → ℝ)) :
    centerSubspace x = x.submodule.map projPointToPlanarInfMap.toLinearMap := by
  rfl

@[simp]
theorem centerSubspace_mk (v : Fin 3 → ℝ) (hv : v ≠ 0) :
    centerSubspace (Projectivization.mk ℝ v hv) =
      ℝ ∙ projPointToPlanarInfMap v := by
  rw [centerSubspace_def, Projectivization.submodule_mk, Submodule.map_span, Set.image_singleton]
  rfl

/-- The $1$-dimensional Lie-algebra subspace $\mathfrak{h}_x \le \mathfrak{e}(2)$ associated to a
projective point $x \in \mathbb{R}P^2$. -/
noncomputable def centerLieSubspace (x : ℙ ℝ (Fin 3 → ℝ)) :
    Submodule ℝ
      (LeftInvariantDerivation 𝓘(ℝ, EuclideanLieModel 2) (HomogeneousEuclideanGroup 2)) :=
  x.submodule.map projPointToPlanarLieMap.toLinearMap

theorem centerLieSubspace_def (x : ℙ ℝ (Fin 3 → ℝ)) :
    centerLieSubspace x = x.submodule.map projPointToPlanarLieMap.toLinearMap := by
  rfl

theorem centerLieSubspace_eq_map (x : ℙ ℝ (Fin 3 → ℝ)) :
    centerLieSubspace x =
      (centerSubspace x).map (homogeneousEuclideanInfinitesimalEquiv 2).symm.toLinearMap := by
  rw [centerLieSubspace_def, centerSubspace_def, projPointToPlanarLieMap_def]
  rw [LinearEquiv.coe_trans, Submodule.map_comp]

@[simp]
theorem centerLieSubspace_mk (v : Fin 3 → ℝ) (hv : v ≠ 0) :
    centerLieSubspace (Projectivization.mk ℝ v hv) =
      ℝ ∙ projPointToPlanarLieMap v := by
  rw [centerLieSubspace_def, Projectivization.submodule_mk, Submodule.map_span, Set.image_singleton]
  rfl

/-- Every projective point $x \in \mathbb{R}P^2$ determines a $1$-dimensional subspace of
$\mathcal{R}(\mathbb{R}^2)$. -/
theorem finrank_centerSubspace (x : ℙ ℝ (Fin 3 → ℝ)) :
    Module.finrank ℝ (centerSubspace x) = 1 := by
  rw [centerSubspace_def, LinearEquiv.finrank_map_eq, x.finrank_submodule]

/-- Every projective point $x \in \mathbb{R}P^2$ determines a $1$-dimensional subspace of
$\mathfrak{e}(2)$. -/
theorem finrank_centerLieSubspace (x : ℙ ℝ (Fin 3 → ℝ)) :
    Module.finrank ℝ (centerLieSubspace x) = 1 := by
  rw [centerLieSubspace_def, LinearEquiv.finrank_map_eq, x.finrank_submodule]

/-- The $1$-to-$1$ correspondence between $\mathbb{R}P^2$ and $1$-dimensional subspaces of
$\mathcal{R}(\mathbb{R}^2)$ (L1106). -/
noncomputable def centerSubspaceEquiv :
    ℙ ℝ (Fin 3 → ℝ) ≃
      { H : Submodule ℝ
          (EuclideanGeometry.infinitesimalRigidMotionSubmodule (EuclideanSpace ℝ (Fin 2))) //
        Module.finrank ℝ H = 1 } where
  toFun x := ⟨centerSubspace x, finrank_centerSubspace x⟩
  invFun H := Projectivization.mk'' (H.1.map projPointToPlanarInfMap.symm.toLinearMap)
    (by rw [LinearEquiv.finrank_map_eq]; exact H.2)
  left_inv x := by
    apply Projectivization.submodule_injective
    dsimp only
    rw [Projectivization.submodule_mk'', centerSubspace_def, ← Submodule.map_comp]
    simp
  right_inv H := by
    apply Subtype.ext
    dsimp only
    rw [centerSubspace_def, Projectivization.submodule_mk'', ← Submodule.map_comp]
    simp

@[simp]
theorem centerSubspaceEquiv_apply_val (x : ℙ ℝ (Fin 3 → ℝ)) :
    (centerSubspaceEquiv x : Submodule ℝ _) = centerSubspace x := by
  rfl

/-- The $1$-to-$1$ correspondence between $\mathbb{R}P^2$ and $1$-dimensional subspaces of
$\mathfrak{e}(2)$ (L1106). -/
noncomputable def centerLieSubspaceEquiv :
    ℙ ℝ (Fin 3 → ℝ) ≃
      { H : Submodule ℝ
          (LeftInvariantDerivation 𝓘(ℝ, EuclideanLieModel 2) (HomogeneousEuclideanGroup 2)) //
        Module.finrank ℝ H = 1 } where
  toFun x := ⟨centerLieSubspace x, finrank_centerLieSubspace x⟩
  invFun H := Projectivization.mk'' (H.1.map projPointToPlanarLieMap.symm.toLinearMap)
    (by rw [LinearEquiv.finrank_map_eq]; exact H.2)
  left_inv x := by
    apply Projectivization.submodule_injective
    dsimp only
    rw [Projectivization.submodule_mk'', centerLieSubspace_def, ← Submodule.map_comp]
    simp
  right_inv H := by
    apply Subtype.ext
    dsimp only
    rw [centerLieSubspace_def, Projectivization.submodule_mk'', ← Submodule.map_comp]
    simp

@[simp]
theorem centerLieSubspaceEquiv_apply_val (x : ℙ ℝ (Fin 3 → ℝ)) :
    (centerLieSubspaceEquiv x : Submodule ℝ _) = centerLieSubspace x := by
  rfl

/-- Embed a finite point $p = (x, y) \in \mathbb{R}^2$ into $\mathbb{R}P^2$ as $[x, y, 1]$. -/
noncomputable def finiteProjPoint (p : EuclideanSpace ℝ (Fin 2)) : ℙ ℝ (Fin 3 → ℝ) :=
  Projectivization.mk ℝ ![p 0, p 1, 1] (fun h ↦ by
    have h2 : (![p 0, p 1, 1] : Fin 3 → ℝ) 2 = (0 : Fin 3 → ℝ) 2 := congrFun h 2
    norm_num at h2)

theorem finiteProjPoint_def (p : EuclideanSpace ℝ (Fin 2)) :
    finiteProjPoint p = Projectivization.mk ℝ ![p 0, p 1, 1] (fun h ↦ by
      have h2 : (![p 0, p 1, 1] : Fin 3 → ℝ) 2 = (0 : Fin 3 → ℝ) 2 := congrFun h 2
      norm_num at h2) := by
  rfl

/-- For any finite point $p \in \mathbb{R}^2$, `centerSubspace (finiteProjPoint p)` equals the
point-stabilizer infinitesimal rigid motion submodule $\{w \in \mathcal{R}(\mathbb{R}^2) \mid
w(p) = 0\}$ (L1090–1097). -/
theorem centerSubspace_finiteProjPoint (p : EuclideanSpace ℝ (Fin 2)) :
    centerSubspace (finiteProjPoint p) =
      infinitesimalStabilizerSubmodule (fun _ : Unit ↦ p) := by
  ext w
  rw [finiteProjPoint_def, centerSubspace_mk, Submodule.mem_span_singleton,
    mem_infinitesimalStabilizerSubmodule_iff]
  constructor
  · rintro ⟨t, rfl⟩ _
    ext i
    fin_cases i
    · change t * (-1 * p 1 + p 1) = 0; ring
    · change t * (1 * p 0 - p 0) = 0; ring
  · intro hw
    have hp0 : w.1 p = 0 := hw ()
    set v : Fin 3 → ℝ := projPointToPlanarInfMap.symm w
    have hvw : projPointToPlanarInfMap v = w := projPointToPlanarInfMap.apply_symm_apply w
    have h0 : -v 2 * p 1 + v 1 = 0 := by
      have := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) hp0
      rw [← hvw, projPointToPlanarInfMap_apply_apply, planarInfField_apply_0] at this
      exact this
    have h1 : v 2 * p 0 - v 0 = 0 := by
      have := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) hp0
      rw [← hvw, projPointToPlanarInfMap_apply_apply, planarInfField_apply_1] at this
      exact this
    refine ⟨v 2, ?_⟩
    rw [← map_smul, ← hvw]
    congr 1
    ext i
    fin_cases i
    · change v 2 * p 0 = v 0; linarith
    · change v 2 * p 1 = v 1; linarith
    · change v 2 * 1 = v 2; ring

/-- For any finite point $p \in \mathbb{R}^2$, `centerLieSubspace (finiteProjPoint p)` is the
Lie subalgebra of $\mathrm{Stab}_{E(2)}(p)$ (L1090–1097). -/
theorem centerLieSubspace_finiteProjPoint (p : EuclideanSpace ℝ (Fin 2)) :
    centerLieSubspace (finiteProjPoint p) =
      (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, EuclideanLieModel 2))
        (MulAction.stabilizer (HomogeneousEuclideanGroup 2) p)).toSubmodule := by
  ext X
  rw [centerLieSubspace_eq_map, centerSubspace_finiteProjPoint, Submodule.mem_map]
  rw [LieSubalgebra.mem_toSubmodule, mem_lieSubalgebra_stabilizer_iff]
  constructor
  · rintro ⟨w, hw, rfl⟩
    simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    exact (mem_infinitesimalStabilizerSubmodule_iff.mp hw) ()
  · intro hX
    refine ⟨homogeneousEuclideanInfinitesimalEquiv 2 X,
      mem_infinitesimalStabilizerSubmodule_iff.mpr (fun _ ↦ hX), ?_⟩
    exact (homogeneousEuclideanInfinitesimalEquiv 2).symm_apply_apply X

/-- Point at infinity $[-b, a, 0] \in \mathbb{R}P^2$ associated to a nonzero translation direction
$u = (a, b) \in \mathbb{R}^2 \setminus \{0\}$ (L1098–1106). -/
noncomputable def translationProjPoint {u : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0) :
    ℙ ℝ (Fin 3 → ℝ) :=
  Projectivization.mk ℝ ![-u 1, u 0, 0] (fun h ↦ hu <| by
    ext i
    fin_cases i
    · have h1 : (![-u 1, u 0, 0] : Fin 3 → ℝ) 1 = (0 : Fin 3 → ℝ) 1 := congrFun h 1
      simpa using h1
    · have h0 : (![-u 1, u 0, 0] : Fin 3 → ℝ) 0 = (0 : Fin 3 → ℝ) 0 := congrFun h 0
      simpa using h0)

theorem translationProjPoint_def {u : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0) :
    translationProjPoint hu = Projectivization.mk ℝ ![-u 1, u 0, 0] (fun h ↦ hu <| by
      ext i
      fin_cases i
      · have h1 : (![-u 1, u 0, 0] : Fin 3 → ℝ) 1 = (0 : Fin 3 → ℝ) 1 := congrFun h 1
        simpa using h1
      · have h0 : (![-u 1, u 0, 0] : Fin 3 → ℝ) 0 = (0 : Fin 3 → ℝ) 0 := congrFun h 0
        simpa using h0) := by
  rfl

/-- For any nonzero $u = (a, b) \in \mathbb{R}^2$, `centerSubspace (translationProjPoint hu)`
consists precisely of constant translation vector fields $x \mapsto t \cdot u$ (L1098–1106). -/
theorem mem_centerSubspace_translationProjPoint_iff {u : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0)
    (w : EuclideanGeometry.infinitesimalRigidMotionSubmodule (EuclideanSpace ℝ (Fin 2))) :
    w ∈ centerSubspace (translationProjPoint hu) ↔ ∃ t : ℝ, ∀ p, w.1 p = t • u := by
  rw [translationProjPoint_def, centerSubspace_mk, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨t, fun p ↦ ?_⟩
    ext i; fin_cases i
    · change t * (-0 * p 1 + u 0) = t * u 0; ring
    · change t * (0 * p 0 - -u 1) = t * u 1; ring
  · rintro ⟨t, ht⟩
    refine ⟨t, Subtype.ext (funext fun p ↦ ?_)⟩
    rw [ht p]
    ext i; fin_cases i
    · change t * (-0 * p 1 + u 0) = t * u 0; ring
    · change t * (0 * p 0 - -u 1) = t * u 1; ring

end CenterSubspace

/-! ### Collinearity lemma (L1107–1147), Erratum #3 counterexample, and bar-centre corollary -/

section Collinearity

/-- Three points $x, y, z \in \mathbb{R}P^2$ are projectively collinear if they lie on a common
projective line $L \subset \mathbb{R}P^2$ (a projective subspace with $\dim L = 2$). -/
def AreProjectivelyCollinear (x y z : ℙ ℝ (Fin 3 → ℝ)) : Prop :=
  ∃ L : Projectivization.Subspace ℝ (Fin 3 → ℝ),
    Module.finrank ℝ L.submodule = 2 ∧ x ∈ L ∧ y ∈ L ∧ z ∈ L

theorem areProjectivelyCollinear_def (x y z : ℙ ℝ (Fin 3 → ℝ)) :
    AreProjectivelyCollinear x y z =
      (∃ L : Projectivization.Subspace ℝ (Fin 3 → ℝ),
        Module.finrank ℝ L.submodule = 2 ∧ x ∈ L ∧ y ∈ L ∧ z ∈ L) := by
  rfl

/-- `AreProjectivelyCollinear x y z` is equivalent to Mathlib's `Projectivization.IsCollinear`
for the set `{x, y, z}`. -/
theorem areProjectivelyCollinear_iff_isCollinear (x y z : ℙ ℝ (Fin 3 → ℝ)) :
    AreProjectivelyCollinear x y z ↔ Projectivization.IsCollinear ({x, y, z} : Set _) := by
  rw [areProjectivelyCollinear_def, Projectivization.IsCollinear_iff]
  constructor
  · rintro ⟨L, hdim, hx, hy, hz⟩
    refine ⟨L, inferInstance, hdim.le, ?_⟩
    intro p hp
    rcases hp with rfl | rfl | rfl <;> assumption
  · rintro ⟨M, _, hdim, hsub⟩
    have hsup_le : x.submodule ⊔ y.submodule ⊔ z.submodule ≤ M.submodule := by
      have hx : x.submodule ≤ M.submodule :=
        (Submodule.mem_projectivization_iff_submodule_le M.submodule x).mp
          (by simpa using hsub (Set.mem_insert x {y, z}))
      have hy : y.submodule ≤ M.submodule :=
        (Submodule.mem_projectivization_iff_submodule_le M.submodule y).mp
          (by simpa using hsub (Set.mem_insert_of_mem x (Set.mem_insert y {z})))
      have hz : z.submodule ≤ M.submodule :=
        (Submodule.mem_projectivization_iff_submodule_le M.submodule z).mp
          (by simpa using hsub (Set.mem_insert_of_mem x (Set.mem_insert_of_mem y rfl)))
      exact sup_le (sup_le hx hy) hz
    have hle2 : Module.finrank ℝ (x.submodule ⊔ y.submodule ⊔ z.submodule : Submodule ℝ _) ≤ 2 :=
      (Submodule.finrank_mono hsup_le).trans hdim
    have hge1 : 1 ≤ Module.finrank ℝ (x.submodule ⊔ y.submodule ⊔ z.submodule : Submodule ℝ _) := by
      rw [← x.finrank_submodule]
      exact Submodule.finrank_mono (le_trans le_sup_left le_sup_left)
    obtain ⟨Lsub, hleL, hLdim⟩ :
        ∃ Lsub : Submodule ℝ (Fin 3 → ℝ),
          x.submodule ⊔ y.submodule ⊔ z.submodule ≤ Lsub ∧ Module.finrank ℝ Lsub = 2 := by
      by_cases h2 : Module.finrank ℝ (x.submodule ⊔ y.submodule ⊔ z.submodule : Submodule ℝ _) = 2
      · exact ⟨_, le_rfl, h2⟩
      · have h1 : Module.finrank ℝ (x.submodule ⊔ y.submodule ⊔ z.submodule : Submodule ℝ _) = 1 :=
          by omega
        have hne_top : (x.submodule ⊔ y.submodule ⊔ z.submodule : Submodule ℝ (Fin 3 → ℝ)) ≠ ⊤ := by
          intro htop
          have hfin : Module.finrank ℝ
              (x.submodule ⊔ y.submodule ⊔ z.submodule : Submodule ℝ (Fin 3 → ℝ)) = 3 := by
            rw [htop, finrank_top, Module.finrank_fin_fun]
          omega
        obtain ⟨u, hu⟩ :
            ∃ u : Fin 3 → ℝ, u ∉ (x.submodule ⊔ y.submodule ⊔ z.submodule : Submodule ℝ _) := by
          by_contra hall
          push Not at hall
          exact hne_top (eq_top_iff.mpr fun v _ ↦ hall v)
        let S : Submodule ℝ (Fin 3 → ℝ) := x.submodule ⊔ y.submodule ⊔ z.submodule
        have hdisj : S ⊓ (ℝ ∙ u) = ⊥ := by
          rw [Submodule.eq_bot_iff]
          intro v ⟨hvS, hvu⟩
          rcases Submodule.mem_span_singleton.mp hvu with ⟨c, rfl⟩
          by_cases hc : c = 0
          · simp [hc]
          · exfalso
            have hu' : u ∈ S := by
              simpa [hc] using S.smul_mem c⁻¹ hvS
            exact hu hu'
        have hdim_sup : Module.finrank ℝ (S ⊔ (ℝ ∙ u) : Submodule ℝ _) = 2 := by
          have hadd := Submodule.finrank_sup_add_finrank_inf_eq S (ℝ ∙ u)
          have hu0 : u ≠ 0 := fun h ↦ hu (h ▸ S.zero_mem)
          rw [hdisj, finrank_bot, add_zero, h1, finrank_span_singleton hu0] at hadd
          exact hadd
        exact ⟨S ⊔ (ℝ ∙ u), le_sup_left, hdim_sup⟩
    refine ⟨Lsub.projectivization, ?_, ?_, ?_, ?_⟩
    · rw [Projectivization.Subspace.submodule.apply_symm_apply]
      exact hLdim
    · rw [Submodule.mem_projectivization_iff_submodule_le]
      exact le_trans (le_trans le_sup_left le_sup_left) hleL
    · rw [Submodule.mem_projectivization_iff_submodule_le]
      exact le_trans (le_trans le_sup_right le_sup_left) hleL
    · rw [Submodule.mem_projectivization_iff_submodule_le]
      exact le_trans le_sup_right hleL

/-- Collinearity of three points in $\mathbb{R}P^2$ is equivalent to the dimension of the span of
their lines in $\mathbb{R}^3$ being at most $2$. -/
theorem areProjectivelyCollinear_iff_finrank_sup_le_two (x y z : ℙ ℝ (Fin 3 → ℝ)) :
    AreProjectivelyCollinear x y z ↔
      Module.finrank ℝ (x.submodule ⊔ y.submodule ⊔ z.submodule : Submodule ℝ _) ≤ 2 := by
  rw [areProjectivelyCollinear_iff_isCollinear, Projectivization.IsCollinear_iff]
  constructor
  · rintro ⟨M, _, hdim, hsub⟩
    have hx : x.submodule ≤ M.submodule :=
      (Submodule.mem_projectivization_iff_submodule_le M.submodule x).mp
        (by simpa using hsub (Set.mem_insert x {y, z}))
    have hy : y.submodule ≤ M.submodule :=
      (Submodule.mem_projectivization_iff_submodule_le M.submodule y).mp
        (by simpa using hsub (Set.mem_insert_of_mem x (Set.mem_insert y {z})))
    have hz : z.submodule ≤ M.submodule :=
      (Submodule.mem_projectivization_iff_submodule_le M.submodule z).mp
        (by simpa using hsub (Set.mem_insert_of_mem x (Set.mem_insert_of_mem y rfl)))
    exact (Submodule.finrank_mono (sup_le (sup_le hx hy) hz)).trans hdim
  · intro hle
    refine ⟨(x.submodule ⊔ y.submodule ⊔ z.submodule).projectivization, inferInstance, ?_, ?_⟩
    · rw [Projectivization.Subspace.submodule.apply_symm_apply]
      exact hle
    · intro p hp
      change p ∈ (x.submodule ⊔ y.submodule ⊔ z.submodule).projectivization
      rw [Submodule.mem_projectivization_iff_submodule_le]
      rcases hp with rfl | rfl | rfl
      · exact le_trans le_sup_left le_sup_left
      · exact le_trans le_sup_right le_sup_left
      · exact le_sup_right

/-- Unconditional repaired Lemma (Section 4.1.3, L1107–1109): three points $x, y, z \in
\mathbb{R}P^2$ are collinear iff $\dim(\mathfrak{h}_x + \mathfrak{h}_y + \mathfrak{h}_z) \le 2$. -/
theorem areProjectivelyCollinear_iff_finrank_centerSubspace_le_two (x y z : ℙ ℝ (Fin 3 → ℝ)) :
    AreProjectivelyCollinear x y z ↔
      Module.finrank ℝ ↥(centerSubspace x ⊔ centerSubspace y ⊔ centerSubspace z) ≤ 2 := by
  have hmap :
      centerSubspace x ⊔ centerSubspace y ⊔ centerSubspace z =
        (x.submodule ⊔ y.submodule ⊔ z.submodule).map projPointToPlanarInfMap.toLinearMap := by
    simp only [centerSubspace_def, Submodule.map_sup]
  rw [hmap, LinearEquiv.finrank_map_eq, areProjectivelyCollinear_iff_finrank_sup_le_two]

/-- Lie-algebra form of the repaired Lemma (Section 4.1.3, L1107–1109). -/
theorem areProjectivelyCollinear_iff_finrank_centerLieSubspace_le_two (x y z : ℙ ℝ (Fin 3 → ℝ)) :
    AreProjectivelyCollinear x y z ↔
      Module.finrank ℝ ↥(centerLieSubspace x ⊔ centerLieSubspace y ⊔ centerLieSubspace z) ≤ 2 := by
  have hmap :
      centerLieSubspace x ⊔ centerLieSubspace y ⊔ centerLieSubspace z =
        (x.submodule ⊔ y.submodule ⊔ z.submodule).map projPointToPlanarLieMap.toLinearMap := by
    simp only [centerLieSubspace_def, Submodule.map_sup]
  rw [hmap, LinearEquiv.finrank_map_eq, areProjectivelyCollinear_iff_finrank_sup_le_two]

private theorem two_le_finrank_sup_of_not_all_eq {x y z : ℙ ℝ (Fin 3 → ℝ)}
    (hne : ¬ (x = y ∧ y = z)) :
    2 ≤ Module.finrank ℝ (x.submodule ⊔ y.submodule ⊔ z.submodule : Submodule ℝ _) := by
  have hpair : ∀ a b : ℙ ℝ (Fin 3 → ℝ), a ≠ b →
      Module.finrank ℝ (a.submodule ⊔ b.submodule : Submodule ℝ _) = 2 := fun a b hab ↦ by
    have hinf : a.submodule ⊓ b.submodule = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro v ⟨hva, hvb⟩
      by_contra hv0
      have ha : a.submodule = ℝ ∙ v :=
        (Submodule.eq_of_le_of_finrank_eq
          ((Submodule.span_singleton_le_iff_mem v a.submodule).mpr hva)
          (by rw [finrank_span_singleton hv0, a.finrank_submodule])).symm
      have hb : b.submodule = ℝ ∙ v :=
        (Submodule.eq_of_le_of_finrank_eq
          ((Submodule.span_singleton_le_iff_mem v b.submodule).mpr hvb)
          (by rw [finrank_span_singleton hv0, b.finrank_submodule])).symm
      exact hab (Projectivization.submodule_injective (ha.trans hb.symm))
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq a.submodule b.submodule
    rw [hinf, finrank_bot, add_zero, a.finrank_submodule, b.finrank_submodule] at hadd
    exact hadd
  by_cases hxy : x = y
  · have hyz : y ≠ z := fun h ↦ hne ⟨hxy, h⟩
    have h2 := hpair y z hyz
    rw [← h2]
    exact Submodule.finrank_mono (sup_le (le_trans le_sup_right le_sup_left) le_sup_right)
  · have h2 := hpair x y hxy
    rw [← h2]
    exact Submodule.finrank_mono le_sup_left

/-- Exact dimension-$2$ version of Lemma (Section 4.1.3, L1107–1109): when $x, y, z$ are not all
equal, they are projectively collinear iff
$\dim(\mathfrak{h}_x + \mathfrak{h}_y + \mathfrak{h}_z) = 2$. -/
theorem areProjectivelyCollinear_iff_finrank_centerSubspace_eq_two {x y z : ℙ ℝ (Fin 3 → ℝ)}
    (hne : ¬ (x = y ∧ y = z)) :
    AreProjectivelyCollinear x y z ↔
      Module.finrank ℝ ↥(centerSubspace x ⊔ centerSubspace y ⊔ centerSubspace z) = 2 := by
  have hmap :
      centerSubspace x ⊔ centerSubspace y ⊔ centerSubspace z =
        (x.submodule ⊔ y.submodule ⊔ z.submodule).map projPointToPlanarInfMap.toLinearMap := by
    simp only [centerSubspace_def, Submodule.map_sup]
  have hge : 2 ≤ Module.finrank ℝ ↥(centerSubspace x ⊔ centerSubspace y ⊔ centerSubspace z) := by
    rw [hmap, LinearEquiv.finrank_map_eq]
    exact two_le_finrank_sup_of_not_all_eq hne
  rw [areProjectivelyCollinear_iff_finrank_centerSubspace_le_two]
  omega

/-- Exact dimension-$2$ Lie-algebra version of Lemma (Section 4.1.3, L1107–1109). -/
theorem areProjectivelyCollinear_iff_finrank_centerLieSubspace_eq_two {x y z : ℙ ℝ (Fin 3 → ℝ)}
    (hne : ¬ (x = y ∧ y = z)) :
    AreProjectivelyCollinear x y z ↔
      Module.finrank ℝ ↥(centerLieSubspace x ⊔ centerLieSubspace y ⊔ centerLieSubspace z) = 2 := by
  have hmap :
      centerLieSubspace x ⊔ centerLieSubspace y ⊔ centerLieSubspace z =
        (x.submodule ⊔ y.submodule ⊔ z.submodule).map projPointToPlanarLieMap.toLinearMap := by
    simp only [centerLieSubspace_def, Submodule.map_sup]
  have hge : 2 ≤ Module.finrank ℝ
      ↥(centerLieSubspace x ⊔ centerLieSubspace y ⊔ centerLieSubspace z) := by
    rw [hmap, LinearEquiv.finrank_map_eq]
    exact two_le_finrank_sup_of_not_all_eq hne
  rw [areProjectivelyCollinear_iff_finrank_centerLieSubspace_le_two]
  omega

/-- Counterexample for Erratum #3 (`arXiv:2305.07588v3`, Section 4.1.3, L1107–1109): for
$x = [0, 0, 1] \in \mathbb{R}P^2$, the triple $(x, x, x)$ is projectively collinear yet
$\dim(\mathfrak{h}_x + \mathfrak{h}_x + \mathfrak{h}_x) = 1 \ne 2$. -/
theorem centres_of_rotation_equal_points_counterexample :
    let x : ℙ ℝ (Fin 3 → ℝ) := finiteProjPoint 0
    AreProjectivelyCollinear x x x ∧
    Module.finrank ℝ ↥(centerSubspace x ⊔ centerSubspace x ⊔ centerSubspace x) = 1 ∧
    Module.finrank ℝ ↥(centerSubspace x ⊔ centerSubspace x ⊔ centerSubspace x) ≠ 2 := by
  intro x
  have hsup : centerSubspace x ⊔ centerSubspace x ⊔ centerSubspace x = centerSubspace x := by
    rw [sup_idem, sup_idem]
  have hdim : Module.finrank ℝ ↥(centerSubspace x ⊔ centerSubspace x ⊔ centerSubspace x) = 1 := by
    rw [hsup]
    exact finrank_centerSubspace x
  refine ⟨(areProjectivelyCollinear_iff_finrank_centerSubspace_le_two x x x).mpr (by omega),
    hdim, by omega⟩

/-- The centre of rotation $x \in \mathbb{R}P^2$ of a nonzero planar infinitesimal rigid motion
$w \in \mathcal{R}(\mathbb{R}^2) \setminus \{0\}$ (L1149–1150). -/
noncomputable def centerOfRotation
    {w : EuclideanGeometry.infinitesimalRigidMotionSubmodule (EuclideanSpace ℝ (Fin 2))}
    (hw : w ≠ 0) : ℙ ℝ (Fin 3 → ℝ) :=
  Projectivization.mk ℝ (projPointToPlanarInfMap.symm w) (by
    intro h
    exact hw (projPointToPlanarInfMap.symm.injective (h.trans (map_zero _).symm)))

theorem centerOfRotation_def
    {w : EuclideanGeometry.infinitesimalRigidMotionSubmodule (EuclideanSpace ℝ (Fin 2))}
    (hw : w ≠ 0) :
    centerOfRotation hw =
      Projectivization.mk ℝ (projPointToPlanarInfMap.symm w) (by
        intro h
        exact hw (projPointToPlanarInfMap.symm.injective (h.trans (map_zero _).symm))) := by
  rfl

@[simp]
theorem centerSubspace_centerOfRotation
    {w : EuclideanGeometry.infinitesimalRigidMotionSubmodule (EuclideanSpace ℝ (Fin 2))}
    (hw : w ≠ 0) :
    centerSubspace (centerOfRotation hw) = ℝ ∙ w := by
  rw [centerOfRotation_def, centerSubspace_mk, LinearEquiv.apply_symm_apply]

/-- The centre of rotation $x \in \mathbb{R}P^2$ of a nonzero Lie algebra element
$X \in \mathfrak{e}(2) \setminus \{0\}$ (L1149–1150). -/
noncomputable def centerLieOfRotation
    {X : LeftInvariantDerivation 𝓘(ℝ, EuclideanLieModel 2) (HomogeneousEuclideanGroup 2)}
    (hX : X ≠ 0) : ℙ ℝ (Fin 3 → ℝ) :=
  Projectivization.mk ℝ (projPointToPlanarLieMap.symm X) (by
    intro h
    exact hX (projPointToPlanarLieMap.symm.injective (h.trans (map_zero _).symm)))

theorem centerLieOfRotation_def
    {X : LeftInvariantDerivation 𝓘(ℝ, EuclideanLieModel 2) (HomogeneousEuclideanGroup 2)}
    (hX : X ≠ 0) :
    centerLieOfRotation hX =
      Projectivization.mk ℝ (projPointToPlanarLieMap.symm X) (by
        intro h
        exact hX (projPointToPlanarLieMap.symm.injective (h.trans (map_zero _).symm))) := by
  rfl

@[simp]
theorem centerLieSubspace_centerLieOfRotation
    {X : LeftInvariantDerivation 𝓘(ℝ, EuclideanLieModel 2) (HomogeneousEuclideanGroup 2)}
    (hX : X ≠ 0) :
    centerLieSubspace (centerLieOfRotation hX) = ℝ ∙ X := by
  rw [centerLieOfRotation_def, centerLieSubspace_mk, LinearEquiv.apply_symm_apply]

/-- Corollary (Section 4.1.3, L1149–1153): if $w_e, w_{e'} \in \mathcal{R}(\mathbb{R}^2)$ are
nonzero and $-w_{e'} + w_e \in \mathfrak{h}_z$, then the centres of rotation of $w_e$ and $w_{e'}$
are projectively collinear with $z$. -/
theorem areProjectivelyCollinear_centerOfRotation_of_sub_mem
    {w₁ w₂ : EuclideanGeometry.infinitesimalRigidMotionSubmodule (EuclideanSpace ℝ (Fin 2))}
    (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0) {z : ℙ ℝ (Fin 3 → ℝ)}
    (hsub : -w₂ + w₁ ∈ centerSubspace z) :
    AreProjectivelyCollinear (centerOfRotation hw₁) (centerOfRotation hw₂) z := by
  have : FiniteDimensional ℝ
      (EuclideanGeometry.infinitesimalRigidMotionSubmodule (EuclideanSpace ℝ (Fin 2))) :=
    Module.Finite.equiv projPointToPlanarInfMap
  rw [areProjectivelyCollinear_iff_finrank_centerSubspace_le_two,
    centerSubspace_centerOfRotation hw₁, centerSubspace_centerOfRotation hw₂]
  have hle : (ℝ ∙ w₁) ⊔ (ℝ ∙ w₂) ⊔ centerSubspace z ≤ (ℝ ∙ w₂) ⊔ centerSubspace z := by
    refine sup_le (sup_le ?_ le_sup_left) le_sup_right
    rw [Submodule.span_singleton_le_iff_mem]
    have hw1 : w₁ = w₂ + (-w₂ + w₁) := by abel
    rw [hw1]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self w₂))
      (Submodule.mem_sup_right hsub)
  have hfin : Module.finrank ℝ ((ℝ ∙ w₂) ⊔ centerSubspace z : Submodule ℝ _) ≤ 2 := by
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq (ℝ ∙ w₂) (centerSubspace z)
    rw [finrank_span_singleton hw₂, finrank_centerSubspace z] at hadd
    omega
  exact (Submodule.finrank_mono hle).trans hfin

/-- Lie-algebra form of the centre-of-rotation corollary (Section 4.1.3, L1149–1153): if
$w_e, w_{e'} \in \mathfrak{e}(2)$ are nonzero and $-w_{e'} + w_e \in \mathfrak{h}_z$, then the
centres of rotation of $w_e$ and $w_{e'}$ are projectively collinear with $z$. In particular, for
$z = \mathrm{finiteProjPoint}(p(v))$ this yields collinearity with the shared joint $p(v)$. -/
theorem areProjectivelyCollinear_centerLieOfRotation_of_sub_mem
    {X₁ X₂ : LeftInvariantDerivation 𝓘(ℝ, EuclideanLieModel 2) (HomogeneousEuclideanGroup 2)}
    (hX₁ : X₁ ≠ 0) (hX₂ : X₂ ≠ 0) {z : ℙ ℝ (Fin 3 → ℝ)}
    (hsub : -X₂ + X₁ ∈ centerLieSubspace z) :
    AreProjectivelyCollinear (centerLieOfRotation hX₁) (centerLieOfRotation hX₂) z := by
  have : FiniteDimensional ℝ
      (LeftInvariantDerivation 𝓘(ℝ, EuclideanLieModel 2) (HomogeneousEuclideanGroup 2)) :=
    Module.Finite.equiv projPointToPlanarLieMap
  rw [areProjectivelyCollinear_iff_finrank_centerLieSubspace_le_two,
    centerLieSubspace_centerLieOfRotation hX₁, centerLieSubspace_centerLieOfRotation hX₂]
  have hle : (ℝ ∙ X₁) ⊔ (ℝ ∙ X₂) ⊔ centerLieSubspace z ≤ (ℝ ∙ X₂) ⊔ centerLieSubspace z := by
    refine sup_le (sup_le ?_ le_sup_left) le_sup_right
    rw [Submodule.span_singleton_le_iff_mem]
    have h1 : X₁ = X₂ + (-X₂ + X₁) := by abel
    rw [h1]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self X₂))
      (Submodule.mem_sup_right hsub)
  have hfin : Module.finrank ℝ ((ℝ ∙ X₂) ⊔ centerLieSubspace z : Submodule ℝ _) ≤ 2 := by
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq (ℝ ∙ X₂) (centerLieSubspace z)
    rw [finrank_span_singleton hX₂, finrank_centerLieSubspace z] at hadd
    omega
  exact (Submodule.finrank_mono hle).trans hfin

end Collinearity

end Papers.arxiv_2305_07588
