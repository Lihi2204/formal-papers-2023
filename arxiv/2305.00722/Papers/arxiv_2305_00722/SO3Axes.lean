module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuel Breuillard, "An exposition of
   Jordan's original proof of his theorem on finite subgroups of $\GL_n(\C)$", arXiv:2305.00722,
   https://arxiv.org/abs/2305.00722. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.GroupTheory.GroupAction.CardCommute
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.IntegralDomain

/-!
# Rotation Axes in $\mathrm{SO}_3(\mathbb{R})$ and Klein's Class Equation

This module formalizes the geometric setup and double-counting class equations for finite
subgroups of $\mathrm{SO}_3(\mathbb{R})$ from Section 5 (part 1) of Emmanuel Breuillard's
`arXiv:2305.00722`.

## Main declarations

- `SO3`: the special orthogonal group `Matrix.specialOrthogonalGroup (Fin 3) ℝ`.
- `RotationAxis`: the space of $1$-dimensional lines through the origin in $\mathbb{R}^3$,
  equipped with the left action of `SO3`.
- `exists_unique_fixed_line_of_ne_one`, `rotationAxis`, `rotationAxis_conj`: existence,
  uniqueness, and conjugation equivariance of the rotation axis of every
  $g \in \mathrm{SO}_3(\mathbb{R}) \setminus \{1\}$.
- `axisSet`, `axisFixSubgroup`, `axisStabilizer`: the finite set $X$ of rotation axes of a
  finite subgroup $G \le \mathrm{SO}_3(\mathbb{R})$, the cyclic pointwise-fix subgroup $G_x$, and
  the axis stabilizer $\mathrm{Stab}_x$ containing $G_x$ as a normal subgroup of index $1$ or $2$.
- `card_eq_one_add_sum_axisSet`, `card_eq_orbit_sum`, `klein_egyptian_equations`,
  `klein_orbit_type_cases`: Klein's class formula, its Egyptian-fraction reformulations, and the
  restriction $(r, s) \in \{(1, 0), (1, 1), (0, 3)\}$ for nontrivial finite subgroups.

## Source correspondence

- `main.tex` (`\label{sec5}`, lines 474–499):
  - `exists_unique_fixed_line_of_ne_one`, `rotationAxis_conj`: line 478.
  - `axisFixSubgroup_normal_axisStabilizer`, `relIndex_axisFixSubgroup_axisStabilizer`,
    `isCyclic_axisFixSubgroup`: lines 478–485.
  - `card_eq_one_add_sum_axisSet`: line 478.
  - `card_eq_orbit_sum`: Eq. `\eqref{eq2}` (line 481).
  - `klein_egyptian_equations`: Eqs. `\eqref{eq3bis}` and `\eqref{eq3}` (lines 487–494).
  - `klein_orbit_type_cases`: orbit-type classification on line 498.
-/

public section

namespace Papers.arxiv_2305_00722

open scoped BigOperators Matrix

/-- The special orthogonal group $\mathrm{SO}_3(\mathbb{R})$ of $3 \times 3$ real orthogonal
matrices of determinant $1$. -/
abbrev SO3 : Type := Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-- The space of $1$-dimensional subspaces (lines through the origin) in $\mathbb{R}^3$,
representing unoriented rotation axes. -/
@[expose] def RotationAxis : Type :=
  {L : Submodule ℝ (Fin 3 → ℝ) // Module.finrank ℝ L = 1}

/-- Two rotation axes are equal if and only if their underlying $1$-dimensional subspaces agree. -/
@[ext]
theorem RotationAxis.ext {x y : RotationAxis} (h : x.1 = y.1) : x = y := Subtype.ext h

private lemma so3_mulVec_mulVec (g h : SO3) (v : Fin 3 → ℝ) :
    (g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ((h : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v) =
      ((g * h : SO3) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v := by
  rw [Submonoid.coe_mul, Matrix.mulVec_mulVec]

private lemma so3_inv_mulVec (g : SO3) (v : Fin 3 → ℝ) :
    ((g⁻¹ : SO3) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ((g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v) = v := by
  rw [so3_mulVec_mulVec, inv_mul_cancel, Submonoid.coe_one, Matrix.one_mulVec]

private lemma so3_mul_inv_mulVec (g : SO3) (v : Fin 3 → ℝ) :
    (g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ (((g⁻¹ : SO3) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v) = v := by
  rw [so3_mulVec_mulVec, mul_inv_cancel, Submonoid.coe_one, Matrix.one_mulVec]

private lemma so3_mulVec_injective (g : SO3) :
    Function.Injective (g : Matrix (Fin 3) (Fin 3) ℝ).mulVecLin := by
  intro u v huv
  have huv' : (g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ u = (g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v := huv
  rw [← so3_inv_mulVec g u, huv', so3_inv_mulVec]

/-- Left action of $\mathrm{SO}_3(\mathbb{R})$ on the space of rotation axes via the linear
action on $\mathbb{R}^3$. -/
instance instMulActionSO3RotationAxis : MulAction SO3 RotationAxis where
  smul g x :=
    ⟨x.1.map (g : Matrix (Fin 3) (Fin 3) ℝ).mulVecLin, by
      rw [← (Submodule.equivMapOfInjective _ (so3_mulVec_injective g) x.1).finrank_eq, x.2]⟩
  one_smul x := RotationAxis.ext <| by
    change x.1.map (1 : Matrix (Fin 3) (Fin 3) ℝ).mulVecLin = x.1
    rw [Matrix.mulVecLin_one, Submodule.map_id]
  mul_smul g h x := RotationAxis.ext <| by
    change x.1.map ((g * h : SO3) : Matrix (Fin 3) (Fin 3) ℝ).mulVecLin =
      (x.1.map (h : Matrix (Fin 3) (Fin 3) ℝ).mulVecLin).map
        (g : Matrix (Fin 3) (Fin 3) ℝ).mulVecLin
    rw [Submonoid.coe_mul, Matrix.mulVecLin_mul, Submodule.map_comp]

/-- The underlying subspace of `g • x` is the image of `x` under `g`. -/
@[simp]
theorem smul_rotationAxis_coe (g : SO3) (x : RotationAxis) :
    (g • x).1 = x.1.map (g : Matrix (Fin 3) (Fin 3) ℝ).mulVecLin := rfl

/-- Membership in the rotated line `g • x` is equivalent to membership of `g⁻¹ *ᵥ v` in `x`. -/
theorem mem_smul_rotationAxis_iff (g : SO3) (x : RotationAxis) (v : Fin 3 → ℝ) :
    v ∈ (g • x).1 ↔ ((g⁻¹ : SO3) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v ∈ x.1 := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    change ((g⁻¹ : SO3) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
      ((g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ u) ∈ x.1
    rwa [so3_inv_mulVec]
  · intro hv; exact ⟨((g⁻¹ : SO3) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v, hv, so3_mul_inv_mulVec g v⟩

private noncomputable def toEuc3 : (Fin 3 → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm

private noncomputable def so3EucMap (g : SO3) :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (toEuc3 : (Fin 3 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) ∘ₗ
    (g : Matrix (Fin 3) (Fin 3) ℝ).mulVecLin ∘ₗ
    (toEuc3.symm : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] (Fin 3 → ℝ))

private lemma so3EucMap_apply (g : SO3) (v : EuclideanSpace ℝ (Fin 3)) :
    so3EucMap g v = toEuc3 ((g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ toEuc3.symm v) := rfl

private lemma so3EucMap_inner (g : SO3) (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (so3EucMap g u) (so3EucMap g v) = inner ℝ u v := by
  have horth : (g : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * (g : Matrix (Fin 3) (Fin 3) ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp g.2.1
  simp only [so3EucMap_apply, toEuc3, WithLp.linearEquiv_symm_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  change ((g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v.ofLp) ⬝ᵥ ((g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ u.ofLp) =
    v.ofLp ⬝ᵥ u.ofLp
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, horth,
    Matrix.one_mulVec]

private lemma so3EucMap_det (g : SO3) : LinearMap.det (so3EucMap g) = 1 := by
  have hdet : LinearMap.det (g : Matrix (Fin 3) (Fin 3) ℝ).mulVecLin =
      (g : Matrix (Fin 3) (Fin 3) ℝ).det := by
    rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 3))]
    congr 1; ext i j; simp [Matrix.mulVec_single]
  rw [so3EucMap, LinearMap.det_conj, hdet]; exact g.2.2

private lemma det_sub_one_eq_zero (g : SO3) :
    ((g : Matrix (Fin 3) (Fin 3) ℝ) - 1).det = 0 := by
  set A : Matrix (Fin 3) (Fin 3) ℝ := (g : Matrix (Fin 3) (Fin 3) ℝ)
  have horth : A * Aᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp g.2.1
  have h1 : (A - 1).det = (A - A * Aᵀ).det := by rw [horth]
  have h2 : A - A * Aᵀ = A * (1 - Aᵀ) := by rw [mul_sub, mul_one]
  have h3 : (1 - Aᵀ).det = (1 - A).det := by
    rw [← Matrix.det_transpose, Matrix.transpose_sub, Matrix.transpose_one,
      Matrix.transpose_transpose]
  have h4 : (1 - A).det = (-(A - 1)).det := by congr 1; abel
  have h5 : (-(A - 1)).det = (-1 : ℝ) ^ Fintype.card (Fin 3) * (A - 1).det :=
    Matrix.det_neg (A - 1)
  have hgdet : A.det = 1 := g.2.2
  have hdet_neg : (A - 1).det = -(A - 1).det := by
    calc (A - 1).det = (-1 : ℝ) ^ 3 * (A - 1).det := by
          conv_lhs => rw [h1, h2, Matrix.det_mul, hgdet, one_mul, h3, h4, h5]
          simp only [Fintype.card_fin]
      _ = -(A - 1).det := by ring
  linarith

private lemma finrank_fixed_eq_one_of_ne_one {g : SO3} (hg : g ≠ 1) :
    Module.finrank ℝ (LinearMap.ker ((g : Matrix (Fin 3) (Fin 3) ℝ) - 1).mulVecLin) = 1 := by
  set A : Matrix (Fin 3) (Fin 3) ℝ := (g : Matrix (Fin 3) (Fin 3) ℝ)
  set K : Submodule ℝ (Fin 3 → ℝ) := LinearMap.ker (A - 1).mulVecLin
  have hK_mem : ∀ v : Fin 3 → ℝ, v ∈ K ↔ A *ᵥ v = v := fun v => by
    simp only [K, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
      Matrix.one_mulVec, sub_eq_zero]
  have hpos : 1 ≤ Module.finrank ℝ K := by
    obtain ⟨v₀, hv₀_ne, hv₀⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (det_sub_one_eq_zero g)
    have hv₀K : v₀ ∈ K := (hK_mem v₀).mpr (by simpa [Matrix.sub_mulVec, sub_eq_zero] using hv₀)
    have _ : Nontrivial K := ⟨⟨⟨v₀, hv₀K⟩, 0, Subtype.coe_ne_coe.mp hv₀_ne⟩⟩
    exact Nat.succ_le_of_lt (Module.finrank_pos (R := ℝ) (M := K))
  have hle3 : Module.finrank ℝ K ≤ 3 := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_le K
  by_contra hne1
  have hnot3 : Module.finrank ℝ K ≠ 3 := by
    intro h3
    have htop : K = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by simpa [Module.finrank_fin_fun] using h3)
    apply hg; apply Subtype.ext; ext i j
    have hcol : (g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Pi.single j (1 : ℝ) = Pi.single j (1 : ℝ) :=
      (hK_mem _).mp (htop ▸ Submodule.mem_top)
    simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply, eq_comm] using congr_fun hcol i
  have hfin2 : Module.finrank ℝ K = 2 := by omega
  let KE : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := K.map toEuc3.toLinearMap
  have hKE_fin : Module.finrank ℝ KE = 2 := by rw [LinearEquiv.finrank_map_eq, hfin2]
  have horth_sum : Module.finrank ℝ KE + Module.finrank ℝ KEᗮ = 3 := by
    simpa [finrank_euclideanSpace_fin] using Submodule.finrank_add_finrank_orthogonal KE
  have hKE_orth_fin : Module.finrank ℝ KEᗮ = 1 := by omega
  have hT_fix : ∀ w ∈ KE, so3EucMap g w = w := by
    rintro _ ⟨v, hv, rfl⟩
    simp only [so3EucMap_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    exact congr_arg toEuc3 ((hK_mem v).mp hv)
  have hT_orth : ∀ w ∈ KEᗮ, so3EucMap g w ∈ KEᗮ := fun w hw u hu => by
    rw [← hT_fix u hu, so3EucMap_inner, hw u hu]
  obtain ⟨e₃, he₃_ne, he₃_mem⟩ : ∃ e₃ : EuclideanSpace ℝ (Fin 3), e₃ ≠ 0 ∧ e₃ ∈ KEᗮ := by
    have _ : Nontrivial KEᗮ := Module.finrank_pos_iff.mp (by rw [hKE_orth_fin]; exact zero_lt_one)
    obtain ⟨⟨e₃, he₃_mem⟩, he₃_ne⟩ := exists_ne (0 : KEᗮ)
    exact ⟨e₃, Subtype.coe_ne_coe.mpr he₃_ne, he₃_mem⟩
  have hspan : Submodule.span ℝ ({e₃} : Set (EuclideanSpace ℝ (Fin 3))) = KEᗮ :=
    Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr he₃_mem))
      (by rw [finrank_span_singleton he₃_ne, hKE_orth_fin])
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hspan ▸ hT_orth e₃ he₃_mem)
  let e := KE.prodEquivOfIsCompl KEᗮ KE.isCompl_orthogonal
  have hconj : so3EucMap g =
      (e : KE × KEᗮ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) ∘ₗ
        (LinearMap.id.prodMap (c • LinearMap.id)) ∘ₗ
        (e.symm : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] KE × KEᗮ) := by
    refine LinearMap.ext fun w => ?_
    obtain ⟨⟨u, v⟩, rfl⟩ := e.surjective w
    have hv_smul : so3EucMap g v.1 = c • v.1 := by
      have hv_span : v.1 ∈ Submodule.span ℝ ({e₃} : Set (EuclideanSpace ℝ (Fin 3))) := by
        rw [hspan]; exact v.2
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hv_span
      rw [← hr, map_smul, ← hc, smul_smul, mul_comm, ← smul_smul]
    simp [e, Submodule.coe_prodEquivOfIsCompl, hT_fix u.1 u.2, hv_smul]
  have hdet_c : LinearMap.det (so3EucMap g) = c := by
    rw [hconj, LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_id, one_mul,
      LinearMap.det_smul, LinearMap.det_id, mul_one, hKE_orth_fin, pow_one]
  rw [so3EucMap_det] at hdet_c
  have he₃K : toEuc3.symm e₃ ∈ K := by
    rw [hK_mem]; exact toEuc3.injective (by simpa [so3EucMap_apply, hdet_c.symm] using hc.symm)
  have hbot : e₃ ∈ KE ⊓ KEᗮ :=
    ⟨⟨toEuc3.symm e₃, he₃K, toEuc3.apply_symm_apply e₃⟩, he₃_mem⟩
  rw [KE.isCompl_orthogonal.inf_eq_bot, Submodule.mem_bot] at hbot
  exact he₃_ne hbot

/-- Every non-identity element $g \in \mathrm{SO}_3(\mathbb{R})$ fixes a unique $1$-dimensional
axis $x \in \mathrm{RotationAxis}$ pointwise. -/
theorem exists_unique_fixed_line_of_ne_one {g : SO3} (hg : g ≠ 1) :
    ∃! x : RotationAxis, ∀ v ∈ x.1, (g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v = v := by
  let x₀ : RotationAxis :=
    ⟨LinearMap.ker ((g : Matrix (Fin 3) (Fin 3) ℝ) - 1).mulVecLin,
      finrank_fixed_eq_one_of_ne_one hg⟩
  refine ⟨x₀, fun v hv => ?_, fun x hx => RotationAxis.ext ?_⟩
  · simp only [x₀, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
      Matrix.one_mulVec, sub_eq_zero] at hv; exact hv
  · refine Submodule.eq_of_le_of_finrank_eq (fun v hv => ?_) (x.2.trans x₀.2.symm)
    simp only [x₀, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
      Matrix.one_mulVec, sub_eq_zero]; exact hx v hv

/-- The unique rotation axis fixed pointwise by a non-identity element
$g \in \mathrm{SO}_3(\mathbb{R})$. -/
noncomputable def rotationAxis {g : SO3} (hg : g ≠ 1) : RotationAxis :=
  Classical.choose (exists_unique_fixed_line_of_ne_one hg)

/-- Uniqueness characterization of `rotationAxis`: any line fixed pointwise by $g \ne 1$ equals
`rotationAxis hg`. -/
theorem eq_rotationAxis_of_fixed {g : SO3} (hg : g ≠ 1) {x : RotationAxis}
    (hx : ∀ v ∈ x.1, (g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v = v) :
    x = rotationAxis hg :=
  (Classical.choose_spec (exists_unique_fixed_line_of_ne_one hg)).2 x hx

/-- A vector lies on the rotation axis of $g \ne 1$ if and only if $g$ fixes it. -/
@[simp]
theorem mem_rotationAxis_iff {g : SO3} (hg : g ≠ 1) (v : Fin 3 → ℝ) :
    v ∈ (rotationAxis hg).1 ↔ (g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v = v := by
  have hker :
      (⟨LinearMap.ker ((g : Matrix (Fin 3) (Fin 3) ℝ) - 1).mulVecLin,
        finrank_fixed_eq_one_of_ne_one hg⟩ : RotationAxis) = rotationAxis hg := by
    refine eq_rotationAxis_of_fixed hg fun u hu => ?_
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
      Matrix.one_mulVec, sub_eq_zero] at hu; exact hu
  rw [← congr_arg Subtype.val hker]; simp [sub_eq_zero]

/-- Conjugating a non-identity element $g \in \mathrm{SO}_3(\mathbb{R})$ by $h$ yields a
non-identity element. -/
theorem conj_ne_one (h : SO3) {g : SO3} (hg : g ≠ 1) : h * g * h⁻¹ ≠ 1 := fun heq =>
  hg (by calc g = h⁻¹ * (h * g * h⁻¹) * h := by group
    _ = 1 := by rw [heq]; group)

/-- Conjugation equivariance of rotation axes: the axis of $h g h^{-1}$ is $h \cdot x_g$. -/
theorem rotationAxis_conj (h : SO3) {g : SO3} (hg : g ≠ 1) :
    rotationAxis (conj_ne_one h hg) = h • rotationAxis hg := by
  symm
  refine eq_rotationAxis_of_fixed (conj_ne_one h hg) fun v hv => ?_
  rw [mem_smul_rotationAxis_iff, mem_rotationAxis_iff] at hv
  rw [← so3_mulVec_mulVec, ← so3_mulVec_mulVec, hv, so3_mul_inv_mulVec]

/-- The finite set $X$ of rotation axes of all non-identity elements of a finite subgroup
$G \le \mathrm{SO}_3(\mathbb{R})$. -/
noncomputable def axisSet (G : Subgroup SO3) [Finite G] : Finset RotationAxis := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  exact Finset.univ.biUnion fun g : G => if hg : (g : SO3) = 1 then ∅ else {rotationAxis hg}

/-- Membership in `axisSet G`: $x \in X$ if and only if $x$ is the axis of some
$g \in G \setminus \{1\}$. -/
theorem mem_axisSet_iff {G : Subgroup SO3} [Finite G] {x : RotationAxis} :
    x ∈ axisSet G ↔ ∃ (g : G) (hg : (g : SO3) ≠ 1), rotationAxis hg = x := by
  classical
  simp only [axisSet, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨g, hg⟩; split_ifs at hg with h1
    · simp at hg
    · exact ⟨g, h1, (Finset.mem_singleton.mp hg).symm⟩
  · rintro ⟨g, hg, rfl⟩; exact ⟨g, by simp [hg]⟩

/-- The finite subgroup $G \le \mathrm{SO}_3(\mathbb{R})$ permutes its axis set `axisSet G`. -/
theorem smul_mem_axisSet {G : Subgroup SO3} [Finite G] (g : G) {x : RotationAxis}
    (hx : x ∈ axisSet G) : (g : SO3) • x ∈ axisSet G := by
  obtain ⟨h, hh, rfl⟩ := mem_axisSet_iff.mp hx
  rw [← rotationAxis_conj (g : SO3) hh, mem_axisSet_iff]
  exact ⟨g * h * g⁻¹, conj_ne_one (g : SO3) hh, rfl⟩

/-- The subgroup $G_x \le G$ of elements fixing the axis $x$ pointwise (equivalently, rotations
around $x$ together with the identity). -/
@[expose] def axisFixSubgroup (G : Subgroup SO3) (x : RotationAxis) : Subgroup G where
  carrier := {g : G | ∀ v ∈ x.1, ((g : SO3) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v = v}
  one_mem' v _ := Matrix.one_mulVec v
  mul_mem' {a b} ha hb v hv := by
    change ((a : SO3) * (b : SO3) : SO3).1 *ᵥ v = v
    rw [← so3_mulVec_mulVec, hb v hv, ha v hv]
  inv_mem' {a} ha v hv := by
    change (((a⁻¹ : G) : SO3) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v = v
    calc
      (((a⁻¹ : G) : SO3) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v
        = ((a : SO3)⁻¹ : SO3).1 *ᵥ ((a : SO3).1 *ᵥ v) := by rw [ha v hv]; rfl
      _ = v := so3_inv_mulVec (a : SO3) v

/-- Characterization of membership in `axisFixSubgroup G x`. -/
theorem mem_axisFixSubgroup_iff {G : Subgroup SO3} {x : RotationAxis} {g : G} :
    g ∈ axisFixSubgroup G x ↔ ∀ v ∈ x.1, ((g : SO3) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v = v :=
  Iff.rfl

/-- The stabilizer $\mathrm{Stab}_x \le G$ of elements preserving the axis $x$ setwise. -/
@[expose] def axisStabilizer (G : Subgroup SO3) (x : RotationAxis) : Subgroup G where
  carrier := {g : G | (g : SO3) • x = x}
  one_mem' := one_smul SO3 x
  mul_mem' {a b} ha hb := by change ((a : SO3) * (b : SO3)) • x = x; rw [mul_smul, hb, ha]
  inv_mem' {a} ha := by change (a : SO3)⁻¹ • x = x; rw [inv_smul_eq_iff, ha]

/-- Characterization of membership in `axisStabilizer G x`. -/
@[simp]
theorem mem_axisStabilizer_iff {G : Subgroup SO3} {x : RotationAxis} {g : G} :
    g ∈ axisStabilizer G x ↔ (g : SO3) • x = x := Iff.rfl

/-- Every element fixing $x$ pointwise stabilizes $x$ setwise: $G_x \le \mathrm{Stab}_x$. -/
theorem axisFixSubgroup_le_axisStabilizer (G : Subgroup SO3) (x : RotationAxis) :
    axisFixSubgroup G x ≤ axisStabilizer G x := by
  intro g hg
  rw [mem_axisFixSubgroup_iff] at hg; rw [mem_axisStabilizer_iff]
  apply RotationAxis.ext
  refine Submodule.eq_of_le_of_finrank_eq (fun v hv => ?_) (((g : SO3) • x).2.trans x.2.symm)
  rcases hv with ⟨u, hu, rfl⟩
  change ((g : SO3) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ u ∈ x.1; rwa [hg u hu]

private noncomputable def axisGenVec (x : RotationAxis) : x.1 := by
  have _ : Nontrivial x.1 := Module.finrank_pos_iff.mp (by rw [x.2]; exact zero_lt_one)
  exact Classical.choose (exists_ne (0 : x.1))

private lemma axisGenVec_ne_zero (x : RotationAxis) : (axisGenVec x : Fin 3 → ℝ) ≠ 0 := by
  have _ : Nontrivial x.1 := Module.finrank_pos_iff.mp (by rw [x.2]; exact zero_lt_one)
  exact Subtype.coe_ne_coe.mpr (Classical.choose_spec (exists_ne (0 : x.1)))

private lemma span_axisGenVec (x : RotationAxis) :
    Submodule.span ℝ ({(axisGenVec x : Fin 3 → ℝ)} : Set (Fin 3 → ℝ)) = x.1 :=
  Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (axisGenVec x).2))
    (by rw [finrank_span_singleton (axisGenVec_ne_zero x), x.2])

private noncomputable def axisSignHom (G : Subgroup SO3) (x : RotationAxis) :
    axisStabilizer G x →* ℤˣ := by
  classical
  let v₀ := axisGenVec x
  have hv₀ := axisGenVec_ne_zero x
  have hact : ∀ g : axisStabilizer G x,
      ∃ c : ℝ, (c = 1 ∨ c = -1) ∧
        ((g.1 : SO3) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ (v₀ : Fin 3 → ℝ) = c • (v₀ : Fin 3 → ℝ) := by
    intro g
    have hmem' : ((g.1 : SO3) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ (v₀ : Fin 3 → ℝ) ∈
        ((g.1 : SO3) • x).1 := ⟨v₀.1, v₀.2, rfl⟩
    have hmem : ((g.1 : SO3) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ (v₀ : Fin 3 → ℝ) ∈ x.1 := by
      convert hmem' using 1; exact (congr_arg Subtype.val g.2).symm
    have hmem_span : ((g.1 : SO3) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ (v₀ : Fin 3 → ℝ) ∈
        Submodule.span ℝ ({(v₀ : Fin 3 → ℝ)} : Set (Fin 3 → ℝ)) := by
      rw [span_axisGenVec]; exact hmem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem_span
    have hnorm : ‖toEuc3 (((g.1 : SO3) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ (v₀ : Fin 3 → ℝ))‖ =
        ‖toEuc3 (v₀ : Fin 3 → ℝ)‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq]
      simpa [so3EucMap_apply] using so3EucMap_inner (g.1 : SO3) (toEuc3 v₀.1) (toEuc3 v₀.1)
    rw [← hc, map_smul, norm_smul, Real.norm_eq_abs] at hnorm
    have hv₀E : toEuc3 (v₀ : Fin 3 → ℝ) ≠ 0 := fun h => hv₀ (toEuc3.injective h)
    have hc_abs : |c| = 1 :=
      mul_right_cancel₀ (norm_ne_zero_iff.mpr hv₀E) (by simpa using hnorm)
    exact ⟨c, abs_eq (by norm_num) |>.mp hc_abs, hc.symm⟩
  refine
    { toFun := fun g =>
        if ((g.1 : SO3) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ (v₀ : Fin 3 → ℝ) = (v₀ : Fin 3 → ℝ)
        then 1 else -1
      map_one' := by simp [Matrix.one_mulVec]
      map_mul' := fun a b => by
        obtain ⟨ca, hca, ha⟩ := hact a; obtain ⟨cb, hcb, hb⟩ := hact b
        have hab : (((a * b).1 : SO3) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ (v₀ : Fin 3 → ℝ) =
            (ca * cb) • (v₀ : Fin 3 → ℝ) := by
          change ((a.1 : SO3) * (b.1 : SO3)).1 *ᵥ v₀.1 = _
          rw [← so3_mulVec_mulVec, hb, Matrix.mulVec_smul, ha, smul_smul, mul_comm cb ca]
        have hneg : (-v₀.1 : Fin 3 → ℝ) ≠ v₀.1 := fun h => hv₀ <| by
          have h2 : (2 : ℝ) • v₀.1 = 0 := by
            rw [two_smul]; nth_rw 1 [← h]; exact neg_add_cancel v₀.1
          exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
        rcases hca with rfl | rfl <;> rcases hcb with rfl | rfl
        · simp only [one_mul, one_smul] at ha hb hab; rw [hab]; simp [ha, hb]
        · simp only [mul_neg, mul_one, neg_smul, one_smul] at ha hb hab
          rw [hab]; simp [ha, hb, hneg]
        · simp only [neg_mul, one_mul, neg_smul, one_smul] at ha hb hab
          rw [hab]; simp [ha, hb, hneg]
        · simp only [neg_mul, mul_neg, neg_neg, one_mul, one_smul] at ha hb hab
          rw [hab]; simp [ha, hb, hneg] }

private lemma axisFixSubgroup_subgroupOf_eq_ker (G : Subgroup SO3) (x : RotationAxis) :
    (axisFixSubgroup G x).subgroupOf (axisStabilizer G x) = (axisSignHom G x).ker := by
  classical
  let v₀ := axisGenVec x
  ext g
  simp only [Subgroup.mem_subgroupOf, mem_axisFixSubgroup_iff, MonoidHom.mem_ker, axisSignHom,
    MonoidHom.coe_mk, OneHom.coe_mk, ite_eq_left_iff]
  refine ⟨fun hg hne => absurd (hg v₀.1 v₀.2) hne, fun h v hv => ?_⟩
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp ((span_axisGenVec x).symm ▸ hv)
  have hv₀_fix :
      ((g.1 : SO3) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ (v₀ : Fin 3 → ℝ) = (v₀ : Fin 3 → ℝ) := by
    by_contra hne; exact absurd (h hne) (by decide)
  rw [Matrix.mulVec_smul, hv₀_fix]

/-- The pointwise-fix subgroup $G_x$ is normal in the axis stabilizer $\mathrm{Stab}_x$. -/
theorem axisFixSubgroup_normal_axisStabilizer (G : Subgroup SO3) (x : RotationAxis) :
    ((axisFixSubgroup G x).subgroupOf (axisStabilizer G x)).Normal := by
  rw [axisFixSubgroup_subgroupOf_eq_ker]; exact (axisSignHom G x).normal_ker

/-- The index $[\mathrm{Stab}_x : G_x]$ is either $1$ or $2$. -/
theorem relIndex_axisFixSubgroup_axisStabilizer (G : Subgroup SO3) (x : RotationAxis) :
    (axisFixSubgroup G x).relIndex (axisStabilizer G x) ∈ ({1, 2} : Set ℕ) := by
  have hdvd : (axisFixSubgroup G x).relIndex (axisStabilizer G x) ∣ 2 := by
    have hker : (axisSignHom G x).ker = (⊥ : Subgroup ℤˣ).comap (axisSignHom G x) := rfl
    rw [Subgroup.relIndex, axisFixSubgroup_subgroupOf_eq_ker, hker, Subgroup.index_comap]
    have hcard : Nat.card (ℤˣ) = 2 := by rw [Nat.card_eq_fintype_card]; decide
    rw [← hcard]
    exact dvd_trans (Subgroup.relIndex_dvd_card (⊥ : Subgroup ℤˣ) (axisSignHom G x).range)
      (Subgroup.card_subgroup_dvd_card _)
  rw [Nat.dvd_prime Nat.prime_two] at hdvd; simpa using hdvd

private noncomputable def axisLineEuc (x : RotationAxis) :
    Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
  x.1.map toEuc3.toLinearMap

private lemma finrank_axisOrthEuc (x : RotationAxis) :
    Module.finrank ℝ (axisLineEuc x)ᗮ = 2 := by
  have hsum : Module.finrank ℝ (axisLineEuc x) + Module.finrank ℝ (axisLineEuc x)ᗮ = 3 := by
    simpa [finrank_euclideanSpace_fin] using
      Submodule.finrank_add_finrank_orthogonal (axisLineEuc x)
  have h1 : Module.finrank ℝ (axisLineEuc x) = 1 := by
    rw [axisLineEuc, LinearEquiv.finrank_map_eq, x.2]
  omega

private noncomputable def axisOrthBasis (x : RotationAxis) :
    OrthonormalBasis (Fin 2) ℝ (axisLineEuc x)ᗮ :=
  (stdOrthonormalBasis ℝ (axisLineEuc x)ᗮ).reindex (finCongr (finrank_axisOrthEuc x))

private lemma axisFix_euc_line {G : Subgroup SO3} {x : RotationAxis}
    (g : axisFixSubgroup G x) {w : EuclideanSpace ℝ (Fin 3)} (hw : w ∈ axisLineEuc x) :
    so3EucMap g.1.1 w = w := by
  rcases hw with ⟨v, hv, rfl⟩
  simp only [so3EucMap_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  exact congr_arg toEuc3 ((mem_axisFixSubgroup_iff.mp g.2) v hv)

private lemma axisFix_euc_orth {G : Subgroup SO3} {x : RotationAxis}
    (g : axisFixSubgroup G x) {w : EuclideanSpace ℝ (Fin 3)} (hw : w ∈ (axisLineEuc x)ᗮ) :
    so3EucMap g.1.1 w ∈ (axisLineEuc x)ᗮ := fun u hu => by
  rw [← axisFix_euc_line g hu, so3EucMap_inner, hw u hu]

private noncomputable def axisOrthRes {G : Subgroup SO3} {x : RotationAxis}
    (g : axisFixSubgroup G x) : (axisLineEuc x)ᗮ →ₗ[ℝ] (axisLineEuc x)ᗮ where
  toFun w := ⟨so3EucMap g.1.1 w.1, axisFix_euc_orth g w.2⟩
  map_add' u v := Subtype.ext (map_add _ u.1 v.1)
  map_smul' r u := Subtype.ext (map_smul _ r u.1)

private noncomputable def axisOrthHom (G : Subgroup SO3) (x : RotationAxis) :
    axisFixSubgroup G x →* Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
  let e := axisOrthBasis x
  let mat : axisFixSubgroup G x → Matrix (Fin 2) (Fin 2) ℝ := fun g =>
    LinearMap.toMatrix e.toBasis e.toBasis (axisOrthRes g)
  have hmat_so2 : ∀ g : axisFixSubgroup G x,
      mat g ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
    intro g
    refine ⟨(Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mpr ?_, ?_⟩
    · ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, mat,
        LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.repr_apply_apply]
      have hinner : inner ℝ (axisOrthRes g (e i)) (axisOrthRes g (e j)) = inner ℝ (e i) (e j) :=
        so3EucMap_inner g.1.1 (e i).1 (e j).1
      rw [← e.sum_repr (axisOrthRes g (e i)), ← e.sum_repr (axisOrthRes g (e j))] at hinner
      simp only [OrthonormalBasis.repr_apply_apply, inner_sum, sum_inner, inner_smul_left,
        inner_smul_right, conj_trivial, e.inner_eq_ite] at hinner
      simpa [Finset.sum_ite_eq', mul_comm] using hinner
    · change (mat g).det = 1
      let ec := (axisLineEuc x).prodEquivOfIsCompl (axisLineEuc x)ᗮ
        (axisLineEuc x).isCompl_orthogonal
      have hconj : so3EucMap g.1.1 =
          (ec : axisLineEuc x × (axisLineEuc x)ᗮ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) ∘ₗ
            (LinearMap.id.prodMap (axisOrthRes g)) ∘ₗ
            (ec.symm : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] axisLineEuc x × (axisLineEuc x)ᗮ) := by
        refine LinearMap.ext fun w => ?_
        obtain ⟨⟨u, v⟩, rfl⟩ := ec.surjective w
        simp [ec, Submodule.coe_prodEquivOfIsCompl, axisFix_euc_line g u.2, axisOrthRes]
      have hdet_eq : LinearMap.det (so3EucMap g.1.1) = (mat g).det := by
        rw [hconj, LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_id, one_mul,
          LinearMap.det_toMatrix]
      rw [← hdet_eq, so3EucMap_det]
  refine
    { toFun := fun g => ⟨mat g, hmat_so2 g⟩
      map_one' := Subtype.ext <| by
        have h1 : axisOrthRes (1 : axisFixSubgroup G x) = LinearMap.id := by
          ext w; simp [axisOrthRes, so3EucMap_apply]
        ext i j
        simp [mat, h1, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, Matrix.one_apply]
      map_mul' := fun a b => Subtype.ext <| by
        have hmul : axisOrthRes (a * b) = (axisOrthRes a).comp (axisOrthRes b) := by
          ext w; simp [axisOrthRes, so3EucMap_apply, ← Matrix.mulVec_mulVec]
        simp [mat, hmul, LinearMap.toMatrix_comp e.toBasis e.toBasis e.toBasis] }

private lemma axisOrthHom_injective (G : Subgroup SO3) (x : RotationAxis) :
    Function.Injective (axisOrthHom G x) := by
  let e := axisOrthBasis x
  let ec := (axisLineEuc x).prodEquivOfIsCompl (axisLineEuc x)ᗮ
    (axisLineEuc x).isCompl_orthogonal
  intro a b hab
  have hres_eq : axisOrthRes a = axisOrthRes b :=
    (LinearMap.toMatrix e.toBasis e.toBasis).injective (congr_arg Subtype.val hab)
  have hT_eq : so3EucMap a.1.1 = so3EucMap b.1.1 := by
    refine LinearMap.ext fun w => ?_
    obtain ⟨⟨u, v⟩, rfl⟩ := ec.surjective w
    change so3EucMap a.1.1 ((u : EuclideanSpace ℝ (Fin 3)) + v) =
      so3EucMap b.1.1 ((u : EuclideanSpace ℝ (Fin 3)) + v)
    rw [map_add, map_add, axisFix_euc_line a u.2, axisFix_euc_line b u.2]
    congr 1; exact congr_arg Subtype.val (LinearMap.congr_fun hres_eq v)
  apply Subtype.ext; apply Subtype.ext; ext i j
  have hcol := congr_arg toEuc3.symm (LinearMap.congr_fun hT_eq (toEuc3 (Pi.single j (1 : ℝ))))
  simp only [so3EucMap_apply, LinearEquiv.symm_apply_apply] at hcol
  simpa [Matrix.mulVec_single] using congr_fun hcol i

private def so2ToComplex : Matrix.specialOrthogonalGroup (Fin 2) ℝ →* ℂ where
  toFun M := ⟨(M : Matrix (Fin 2) (Fin 2) ℝ) 0 0, (M : Matrix (Fin 2) (Fin 2) ℝ) 1 0⟩
  map_one' := by rw [Complex.ext_iff]; simp
  map_mul' A B := by
    obtain ⟨hA_diag, hA_anti, _⟩ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp A.2
    obtain ⟨hB_diag, _, _⟩ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp B.2
    rw [Complex.ext_iff]
    exact ⟨by simp only [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_re]
              rw [hA_anti]; ring,
           by simp only [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_im]
              rw [hB_diag, hA_diag]; ring⟩

private lemma so2ToComplex_injective : Function.Injective so2ToComplex := by
  intro A B hAB
  obtain ⟨hA_diag, hA_anti, _⟩ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp A.2
  obtain ⟨hB_diag, hB_anti, _⟩ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp B.2
  have h00 : (A : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = (B : Matrix (Fin 2) (Fin 2) ℝ) 0 0 :=
    congr_arg Complex.re hAB
  have h10 : (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = (B : Matrix (Fin 2) (Fin 2) ℝ) 1 0 :=
    congr_arg Complex.im hAB
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp_all

/-- The pointwise-fix subgroup $G_x$ is cyclic for every finite subgroup
$G \le \mathrm{SO}_3(\mathbb{R})$ and every axis $x$. -/
theorem isCyclic_axisFixSubgroup (G : Subgroup SO3) [Finite G] (x : RotationAxis) :
    IsCyclic (axisFixSubgroup G x) :=
  isCyclic_of_injective_ringHom (so2ToComplex.comp (axisOrthHom G x))
    (so2ToComplex_injective.comp (axisOrthHom_injective G x))

/-- Every axis $x \in \mathrm{axisSet}\, G$ is fixed pointwise by at least two elements of $G$
(the identity and at least one non-identity rotation around $x$). -/
theorem two_le_card_axisFixSubgroup_of_mem_axisSet {G : Subgroup SO3} [Finite G]
    {x : RotationAxis} (hx : x ∈ axisSet G) :
    2 ≤ Nat.card (axisFixSubgroup G x) := by
  obtain ⟨g, hg, rfl⟩ := mem_axisSet_iff.mp hx
  let _ : Fintype (axisFixSubgroup G (rotationAxis hg)) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  have hg_mem : g ∈ axisFixSubgroup G (rotationAxis hg) :=
    mem_axisFixSubgroup_iff.mpr fun v hv => (mem_rotationAxis_iff hg v).mp hv
  have hne : (⟨g, hg_mem⟩ : axisFixSubgroup G (rotationAxis hg)) ≠ 1 := fun h =>
    hg (congr_arg Subtype.val (congr_arg Subtype.val h))
  exact Finset.one_lt_card.mpr ⟨⟨g, hg_mem⟩, Finset.mem_univ _, 1, Finset.mem_univ _, hne⟩

/-- Klein's first double-counting formula (`line 478`): partitioning $G \setminus \{1\}$ by
rotation axes yields $|G| = 1 + \sum_{x \in X} (|G_x| - 1)$. -/
theorem card_eq_one_add_sum_axisSet (G : Subgroup SO3) [Finite G] :
    Nat.card G = 1 + ∑ x ∈ axisSet G, (Nat.card (axisFixSubgroup G x) - 1) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card]
  let S : Finset {g : G // (g : SO3) ≠ 1} :=
    (Finset.univ.filter (fun g : G => (g : SO3) ≠ 1)).subtype _
  have hcard_G : Fintype.card G = 1 + S.card := by
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset G)) (p := fun g : G => (g : SO3) = 1)
    have h1 : (Finset.univ.filter (fun g : G => (g : SO3) = 1)).card = 1 := by
      have : Finset.univ.filter (fun g : G => (g : SO3) = 1) = ({1} : Finset G) := by
        ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Subtype.ext_iff]; rfl
      rw [this, Finset.card_singleton]
    have hS : S.card = (Finset.univ.filter (fun g : G => ¬(g : SO3) = 1)).card := by
      simp only [S, Finset.card_subtype, Finset.filter_filter, and_self]
    rw [Finset.card_univ] at hsplit; omega
  rw [hcard_G]; congr 1
  rw [Finset.card_eq_sum_card_fiberwise (fun g _ => mem_axisSet_iff.mpr ⟨g.1, g.2, rfl⟩)]
  refine Finset.sum_congr rfl fun x _ => ?_
  let _ : Fintype (axisFixSubgroup G x) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  have hfib : (S.filter (fun g : {g : G // (g : SO3) ≠ 1} => rotationAxis g.2 = x)).card =
      (Finset.univ.filter (fun h : axisFixSubgroup G x => h ≠ 1)).card := by
    refine Finset.card_bij
      (fun g hg => ⟨g.1, mem_axisFixSubgroup_iff.mpr fun v hv => by
        rw [← (Finset.mem_filter.mp hg).2] at hv; exact (mem_rotationAxis_iff g.2 v).mp hv⟩)
      (fun g _ => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
        exact fun h => g.2 (congr_arg Subtype.val (congr_arg Subtype.val h)))
      (fun _ _ _ _ h => Subtype.ext (congr_arg (Subtype.val : axisFixSubgroup G x → G) h))
      (fun h hh => by
        have hh1 : (h.1 : SO3) ≠ 1 := fun h1 =>
          (Finset.mem_filter.mp hh).2 (Subtype.ext (Subtype.ext h1))
        refine ⟨⟨h.1, hh1⟩, Finset.mem_filter.mpr ⟨Finset.mem_subtype.mpr
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh1⟩), ?_⟩, Subtype.ext rfl⟩
        exact (eq_rotationAxis_of_fixed hh1 (mem_axisFixSubgroup_iff.mp h.2)).symm)
  rw [hfib]
  have hsplit_x := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (axisFixSubgroup G x))) (p := fun h : axisFixSubgroup G x => h = 1)
  have h1_x : (Finset.univ.filter (fun h : axisFixSubgroup G x => h = 1)).card = 1 := by
    have : Finset.univ.filter (fun h : axisFixSubgroup G x => h = 1) = ({1} : Finset _) := by
      ext h; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rw [this, Finset.card_singleton]
  have hcard_x : Fintype.card (axisFixSubgroup G x) =
      1 + (Finset.univ.filter (fun h : axisFixSubgroup G x => ¬h = 1)).card := by
    rw [Finset.card_univ, h1_x] at hsplit_x; exact hsplit_x.symm
  rw [hcard_x, Nat.add_sub_cancel_left]

/-- Action of a finite subgroup $G \le \mathrm{SO}_3(\mathbb{R})$ on its axis set `axisSet G`. -/
instance instMulActionAxisSet (G : Subgroup SO3) [Finite G] :
    MulAction G (axisSet G) where
  smul g x := ⟨(g : SO3) • x.1, smul_mem_axisSet g x.2⟩
  one_smul x := Subtype.ext (one_smul SO3 x.1)
  mul_smul g h x := Subtype.ext (mul_smul (g : SO3) (h : SO3) x.1)

private lemma stabilizer_axisSet_eq (G : Subgroup SO3) [Finite G] (x : axisSet G) :
    MulAction.stabilizer G x = axisStabilizer G x.1 := by
  ext g
  simp only [MulAction.mem_stabilizer_iff, Subtype.ext_iff, mem_axisStabilizer_iff]
  rfl

private lemma card_axisFixSubgroup_smul (G : Subgroup SO3) (g : G) (x : RotationAxis) :
    Nat.card (axisFixSubgroup G ((g : SO3) • x)) = Nat.card (axisFixSubgroup G x) := by
  refine Nat.card_congr
    { toFun := fun h => ⟨g⁻¹ * h.1 * g, mem_axisFixSubgroup_iff.mpr fun v hv => by
        have hgv : ((g : SO3) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v ∈ ((g : SO3) • x).1 :=
          ⟨v, hv, rfl⟩
        have hfix := mem_axisFixSubgroup_iff.mp h.2 _ hgv
        change ((g : SO3)⁻¹ * (h.1 : SO3) * (g : SO3)).1 *ᵥ v = v
        rw [← so3_mulVec_mulVec, ← so3_mulVec_mulVec, hfix, so3_inv_mulVec]⟩
      invFun := fun h => ⟨g * h.1 * g⁻¹, mem_axisFixSubgroup_iff.mpr fun v hv => by
        rw [mem_smul_rotationAxis_iff] at hv
        have hfix := mem_axisFixSubgroup_iff.mp h.2 _ hv
        change ((g : SO3) * (h.1 : SO3) * (g : SO3)⁻¹).1 *ᵥ v = v
        rw [← so3_mulVec_mulVec, ← so3_mulVec_mulVec, hfix, so3_mul_inv_mulVec]⟩
      left_inv := fun _ => Subtype.ext (by group)
      right_inv := fun _ => Subtype.ext (by group) }

/-- Canonical `Fintype` structure on the finite quotient of rotation axes of `G` by the
`G`-action. -/
noncomputable scoped instance instFintypeAxisOrbitQuotient (G : Subgroup SO3) [Finite G] :
    Fintype (Quotient (MulAction.orbitRel G (axisSet G))) :=
  Fintype.ofFinite _

/-- Klein's orbit class formula (`Eq. (\ref{eq2})`, line 481): grouping $X$ into $G$-orbits yields
$|G| = 1 + \sum_{[x] \in X/G} \frac{|G|}{|\mathrm{Stab}_x|}(|G_x| - 1)$. -/
theorem card_eq_orbit_sum (G : Subgroup SO3) [Finite G] :
    Nat.card G = 1 + ∑ c : Quotient (MulAction.orbitRel G (axisSet G)),
      (Nat.card G / Nat.card (axisStabilizer G c.out.1)) *
        (Nat.card (axisFixSubgroup G c.out.1) - 1) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  conv_lhs => rw [card_eq_one_add_sum_axisSet]
  congr 1
  have hattach :
      ∑ x ∈ axisSet G, (Nat.card (axisFixSubgroup G x) - 1) =
        ∑ x : axisSet G, (Nat.card (axisFixSubgroup G x.1) - 1) :=
    (Finset.sum_attach (axisSet G) (fun x => Nat.card (axisFixSubgroup G x) - 1)).symm
  rw [hattach, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
    (g := fun x : axisSet G => (Quotient.mk'' x : Quotient (MulAction.orbitRel G (axisSet G))))
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hconst : ∀ x ∈ Finset.univ.filter (fun x : axisSet G => Quotient.mk'' x = c),
      Nat.card (axisFixSubgroup G x.1) - 1 = Nat.card (axisFixSubgroup G c.out.1) - 1 := by
    intro x hx
    obtain ⟨g, hg⟩ := Quotient.exact'
      ((Finset.mem_filter.mp hx).2.trans (Quotient.out_eq' c).symm)
    rw [← congr_arg Subtype.val hg]
    change Nat.card (axisFixSubgroup G ((g : SO3) • c.out.1)) - 1 = _
    rw [card_axisFixSubgroup_smul]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]; congr 1
  have horb : (Finset.univ.filter (fun x : axisSet G => Quotient.mk'' x = c)).card =
      Nat.card (MulAction.orbit G c.out) := by
    rw [Nat.card_eq_fintype_card]
    refine Finset.card_bij
      (fun x hx =>
        ⟨x, Quotient.exact' ((Finset.mem_filter.mp hx).2.trans (Quotient.out_eq' c).symm)⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congr_arg Subtype.val h)
      (fun y _ => ⟨y.1, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Quotient.sound' y.2).trans (Quotient.out_eq' c)⟩, Subtype.ext rfl⟩)
  rw [horb, Nat.card_congr (MulAction.orbitEquivQuotientStabilizer G c.out),
    stabilizer_axisSet_eq]
  let _ : Fintype (axisStabilizer G c.out.1) := Fintype.ofFinite _
  rw [← Subgroup.index_eq_card, Subgroup.index_eq_card_div]

private lemma card_axisStabilizer_of_relIndex {G : Subgroup SO3} {x : RotationAxis} {k : ℕ}
    (hk : (axisFixSubgroup G x).relIndex (axisStabilizer G x) = k) :
    Nat.card (axisStabilizer G x) = k * Nat.card (axisFixSubgroup G x) := by
  have hmul := Subgroup.relIndex_mul_card (axisFixSubgroup G x) (axisStabilizer G x)
  rw [inf_of_le_left (axisFixSubgroup_le_axisStabilizer G x), hk] at hmul; exact hmul.symm

private lemma eq3bis_to_eq3 (G_card r s : ℕ) (g g' : ℕ → ℕ)
    (heq3bis : (1 : ℚ) = 1 / (G_card : ℚ) +
      ∑ i ∈ Finset.range r, (1 - 1 / (g i : ℚ)) +
      (1 / 2 : ℚ) * ∑ j ∈ Finset.range s, (1 - 1 / (g' j : ℚ))) :
    (1 : ℚ) / (G_card : ℚ) =
      (∑ k ∈ Finset.range (r + s),
        (1 : ℚ) / ((if k < r then g k else 2 * g' (k - r) : ℕ) : ℚ)) -
        ((r : ℚ) + (s : ℚ) / 2 - 1) := by
  let n : ℕ → ℕ := fun k => if k < r then g k else 2 * g' (k - r)
  have hsum_split :
      ∑ k ∈ Finset.range (r + s), (1 : ℚ) / (n k : ℚ) =
        ∑ i ∈ Finset.range r, (1 : ℚ) / (g i : ℚ) +
          ∑ j ∈ Finset.range s, (1 : ℚ) / (2 * (g' j : ℚ)) := by
    rw [Finset.sum_range_add]; congr 1
    · refine Finset.sum_congr rfl fun i hi => by simp [n, Finset.mem_range.mp hi]
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hnot : ¬ (r + j < r) := by omega
      simp [n, hnot]
  have hsum1 : ∑ i ∈ Finset.range r, (1 - 1 / (g i : ℚ)) =
      (r : ℚ) - ∑ i ∈ Finset.range r, (1 : ℚ) / (g i : ℚ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hsum2 : (1 / 2 : ℚ) * ∑ j ∈ Finset.range s, (1 - 1 / (g' j : ℚ)) =
      (s : ℚ) / 2 - ∑ j ∈ Finset.range s, (1 : ℚ) / (2 * (g' j : ℚ)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      mul_sub, Finset.mul_sum]
    congr 1; · ring
    · refine Finset.sum_congr rfl fun j _ => by ring
  change (1 : ℚ) / (G_card : ℚ) =
    (∑ k ∈ Finset.range (r + s), (1 : ℚ) / (n k : ℚ)) - ((r : ℚ) + (s : ℚ) / 2 - 1)
  rw [hsum_split]
  have h1 :
      (1 : ℚ) = 1 / (G_card : ℚ) +
        ((r : ℚ) - ∑ i ∈ Finset.range r, (1 : ℚ) / (g i : ℚ)) +
        ((s : ℚ) / 2 - ∑ j ∈ Finset.range s, (1 : ℚ) / (2 * (g' j : ℚ))) := by
    rw [← hsum1, ← hsum2]; exact heq3bis
  calc
    (1 : ℚ) / (G_card : ℚ)
      = (1 / (G_card : ℚ) +
          ((r : ℚ) - ∑ i ∈ Finset.range r, (1 : ℚ) / (g i : ℚ)) +
          ((s : ℚ) / 2 - ∑ j ∈ Finset.range s, (1 : ℚ) / (2 * (g' j : ℚ)))) +
          (∑ i ∈ Finset.range r, (1 : ℚ) / (g i : ℚ) +
            ∑ j ∈ Finset.range s, (1 : ℚ) / (2 * (g' j : ℚ))) -
          ((r : ℚ) + (s : ℚ) / 2) := by ring
    _ = 1 +
          (∑ i ∈ Finset.range r, (1 : ℚ) / (g i : ℚ) +
            ∑ j ∈ Finset.range s, (1 : ℚ) / (2 * (g' j : ℚ))) -
          ((r : ℚ) + (s : ℚ) / 2) := by rw [← h1]
    _ = ∑ i ∈ Finset.range r, (1 : ℚ) / (g i : ℚ) +
          ∑ j ∈ Finset.range s, (1 : ℚ) / (2 * (g' j : ℚ)) -
          ((r : ℚ) + (s : ℚ) / 2 - 1) := by ring

/-- Klein's Egyptian-fraction equations (`Eqs. (\ref{eq3bis})` and `(\ref{eq3})`, lines 487–494):
splitting the $G$-orbits of axes into $r$ orbits with $[\mathrm{Stab}_{x_i} : G_{x_i}] = 1$ and
$s$ orbits with $[\mathrm{Stab}_{x_j} : G_{x_j}] = 2$ yields both reformulations of the class
equation together with divisibility $n_k \mid |G|$. -/
theorem klein_egyptian_equations (G : Subgroup SO3) [Finite G] :
    ∃ (r s : ℕ) (x : Fin r → axisSet G) (y : Fin s → axisSet G),
      Function.Bijective
        (Sum.elim
          (fun i : Fin r => Quotient.mk (MulAction.orbitRel G (axisSet G)) (x i))
          (fun j : Fin s => Quotient.mk (MulAction.orbitRel G (axisSet G)) (y j))) ∧
      (∀ i : Fin r, (axisFixSubgroup G (x i).1).relIndex (axisStabilizer G (x i).1) = 1) ∧
      (∀ j : Fin s, (axisFixSubgroup G (y j).1).relIndex (axisStabilizer G (y j).1) = 2) ∧
      (let g : ℕ → ℕ :=
         fun i => if hi : i < r then Nat.card (axisFixSubgroup G (x ⟨i, hi⟩).1) else 0
       let g' : ℕ → ℕ :=
         fun j => if hj : j < s then Nat.card (axisFixSubgroup G (y ⟨j, hj⟩).1) else 0
       let n : ℕ → ℕ := fun k => if k < r then g k else 2 * g' (k - r)
       (∀ i < r, 2 ≤ g i) ∧
       (∀ j < s, 2 ≤ g' j) ∧
       (∀ k < r + s, n k ∣ Nat.card G) ∧
       (1 : ℚ) = 1 / (Nat.card G : ℚ) +
         ∑ i ∈ Finset.range r, (1 - 1 / (g i : ℚ)) +
         (1 / 2 : ℚ) * ∑ j ∈ Finset.range s, (1 - 1 / (g' j : ℚ)) ∧
       (1 : ℚ) / (Nat.card G : ℚ) =
         (∑ k ∈ Finset.range (r + s), (1 : ℚ) / (n k : ℚ)) -
           ((r : ℚ) + (s : ℚ) / 2 - 1)) := by
  classical
  let Ω := Quotient (MulAction.orbitRel G (axisSet G))
  let _ : Fintype G := Fintype.ofFinite G
  let Ω₁ := {c : Ω // (axisFixSubgroup G c.out.1).relIndex (axisStabilizer G c.out.1) = 1}
  let Ω₂ := {c : Ω // (axisFixSubgroup G c.out.1).relIndex (axisStabilizer G c.out.1) = 2}
  let e₁ : Ω₁ ≃ Fin (Fintype.card Ω₁) := Fintype.equivFin Ω₁
  let e₂ : Ω₂ ≃ Fin (Fintype.card Ω₂) := Fintype.equivFin Ω₂
  let r := Fintype.card Ω₁
  let s := Fintype.card Ω₂
  let x : Fin r → axisSet G := fun i => (e₁.symm i).1.out
  let y : Fin s → axisSet G := fun j => (e₂.symm j).1.out
  have hbij : Function.Bijective
      (Sum.elim
        (fun i : Fin r => Quotient.mk (MulAction.orbitRel G (axisSet G)) (x i))
        (fun j : Fin s => Quotient.mk (MulAction.orbitRel G (axisSet G)) (y j))) := by
    refine ⟨?_, ?_⟩
    · intro a b hab
      cases a with
      | inl i₁ =>
        cases b with
        | inl i₂ =>
          have hq : (e₁.symm i₁).1 = (e₁.symm i₂).1 := by
            simpa [x, Quotient.out_eq] using hab
          exact congr_arg Sum.inl (e₁.symm.injective (Subtype.ext hq))
        | inr j₂ =>
          have hq : (e₁.symm i₁).1 = (e₂.symm j₂).1 := by
            simpa [x, y, Quotient.out_eq] using hab
          have h1 := (e₁.symm i₁).2
          have h2 := (e₂.symm j₂).2
          rw [hq] at h1
          exact absurd (h1.symm.trans h2) (by decide)
      | inr j₁ =>
        cases b with
        | inl i₂ =>
          have hq : (e₂.symm j₁).1 = (e₁.symm i₂).1 := by
            simpa [x, y, Quotient.out_eq] using hab
          have h1 := (e₁.symm i₂).2
          have h2 := (e₂.symm j₁).2
          rw [← hq] at h1
          exact absurd (h1.symm.trans h2) (by decide)
        | inr j₂ =>
          have hq : (e₂.symm j₁).1 = (e₂.symm j₂).1 := by
            simpa [y, Quotient.out_eq] using hab
          exact congr_arg Sum.inr (e₂.symm.injective (Subtype.ext hq))
    · intro c
      have hmem := relIndex_axisFixSubgroup_axisStabilizer G c.out.1
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with h1 | h2
      · refine ⟨Sum.inl (e₁ ⟨c, h1⟩), ?_⟩
        simp [x, Quotient.out_eq]
      · refine ⟨Sum.inr (e₂ ⟨c, h2⟩), ?_⟩
        simp [y, Quotient.out_eq]
  have hx_rel :
      ∀ i : Fin r, (axisFixSubgroup G (x i).1).relIndex (axisStabilizer G (x i).1) = 1 :=
    fun i => (e₁.symm i).2
  have hy_rel :
      ∀ j : Fin s, (axisFixSubgroup G (y j).1).relIndex (axisStabilizer G (y j).1) = 2 :=
    fun j => (e₂.symm j).2
  let g : ℕ → ℕ :=
    fun i => if hi : i < r then Nat.card (axisFixSubgroup G (x ⟨i, hi⟩).1) else 0
  let g' : ℕ → ℕ :=
    fun j => if hj : j < s then Nat.card (axisFixSubgroup G (y ⟨j, hj⟩).1) else 0
  have hg : ∀ i < r, 2 ≤ g i := fun i hi => by
    simp only [g, hi, ↓reduceDIte]
    exact two_le_card_axisFixSubgroup_of_mem_axisSet (x ⟨i, hi⟩).2
  have hg' : ∀ j < s, 2 ≤ g' j := fun j hj => by
    simp only [g', hj, ↓reduceDIte]
    exact two_le_card_axisFixSubgroup_of_mem_axisSet (y ⟨j, hj⟩).2
  refine ⟨r, s, x, y, hbij, hx_rel, hy_rel, ?_⟩
  dsimp only
  set n : ℕ → ℕ := fun k => if k < r then g k else 2 * g' (k - r)
  have hdvd : ∀ k < r + s, n k ∣ Nat.card G := by
    intro k hk; by_cases hkr : k < r
    · simp only [n, hkr, ↓reduceIte, g, ↓reduceDIte, x]
      have h1 := card_axisStabilizer_of_relIndex (e₁.symm ⟨k, hkr⟩).2
      rw [one_mul] at h1; rw [← h1]; exact Subgroup.card_subgroup_dvd_card _
    · have hks : k - r < s := by omega
      simp only [n, hkr, ↓reduceIte, g', hks, ↓reduceDIte, y]
      rw [← card_axisStabilizer_of_relIndex (e₂.symm ⟨k - r, hks⟩).2]
      exact Subgroup.card_subgroup_dvd_card _
  have hG_pos : (0 : ℚ) < (Nat.card G : ℚ) := Nat.cast_pos.mpr Nat.card_pos
  have horb_nat : Nat.card G = 1 +
      ∑ c : Ω₁, (Nat.card G / Nat.card (axisStabilizer G c.1.out.1)) *
        (Nat.card (axisFixSubgroup G c.1.out.1) - 1) +
      ∑ c : Ω₂, (Nat.card G / Nat.card (axisStabilizer G c.1.out.1)) *
        (Nat.card (axisFixSubgroup G c.1.out.1) - 1) := by
    conv_lhs => rw [card_eq_orbit_sum G]
    rw [add_assoc]; congr 1
    let p : Ω → Prop := fun c =>
      (axisFixSubgroup G c.out.1).relIndex (axisStabilizer G c.out.1) = 1
    let f : Ω → ℕ := fun c =>
      (Nat.card G / Nat.card (axisStabilizer G c.out.1)) *
        (Nat.card (axisFixSubgroup G c.out.1) - 1)
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := p) (f := f)]; congr 1
    · refine Finset.sum_bij (fun c hc => (⟨c, (Finset.mem_filter.mp hc).2⟩ : Ω₁))
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congr_arg Subtype.val h)
        (fun c _ => ⟨c.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2⟩, rfl⟩) (fun _ _ => rfl)
    · refine Finset.sum_bij
        (fun c hc => (⟨c, by
          have hmem := relIndex_axisFixSubgroup_axisStabilizer G c.out.1
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
          exact hmem.resolve_left (Finset.mem_filter.mp hc).2⟩ : Ω₂))
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congr_arg Subtype.val h)
        (fun c _ => ⟨c.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have := c.2; omega⟩, rfl⟩) (fun _ _ => rfl)
  have horb_q : (Nat.card G : ℚ) = 1 +
      ∑ i ∈ Finset.range r, ((Nat.card G : ℚ) / (g i : ℚ)) * ((g i : ℚ) - 1) +
      ∑ j ∈ Finset.range s, ((Nat.card G : ℚ) / (2 * (g' j : ℚ))) * ((g' j : ℚ) - 1) := by
    have hcast : (Nat.card G : ℚ) =
        ((1 + ∑ c : Ω₁, (Nat.card G / Nat.card (axisStabilizer G c.1.out.1)) *
            (Nat.card (axisFixSubgroup G c.1.out.1) - 1) +
          ∑ c : Ω₂, (Nat.card G / Nat.card (axisStabilizer G c.1.out.1)) *
            (Nat.card (axisFixSubgroup G c.1.out.1) - 1) : ℕ) : ℚ) := by
      exact_mod_cast horb_nat
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_sum, Nat.cast_mul] at hcast
    conv_lhs => rw [hcast]
    refine congr_arg₂ (· + ·) (congr_arg₂ (· + ·) rfl ?_) ?_
    · rw [Finset.sum_range (fun i : ℕ => ((Nat.card G : ℚ) / (g i : ℚ)) * ((g i : ℚ) - 1))]
      refine Eq.trans ?_
        (Equiv.sum_comp e₁ (fun i : Fin r => ((Nat.card G : ℚ) / (g i : ℚ)) * ((g i : ℚ) - 1)))
      refine Finset.sum_congr rfl fun c _ => ?_
      have hi : (e₁ c).1 < r := (e₁ c).2
      have h1 := card_axisStabilizer_of_relIndex c.2; rw [one_mul] at h1
      rw [Nat.cast_div (Subgroup.card_subgroup_dvd_card _)
        (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp Nat.card_pos)),
        Nat.cast_sub Nat.card_pos, h1]
      simp [g, hi, x]
    · rw [Finset.sum_range
        (fun j : ℕ => ((Nat.card G : ℚ) / (2 * (g' j : ℚ))) * ((g' j : ℚ) - 1))]
      refine Eq.trans ?_ (Equiv.sum_comp e₂
        (fun j : Fin s => ((Nat.card G : ℚ) / (2 * (g' j : ℚ))) * ((g' j : ℚ) - 1)))
      refine Finset.sum_congr rfl fun c _ => ?_
      have hj : (e₂ c).1 < s := (e₂ c).2
      rw [Nat.cast_div (Subgroup.card_subgroup_dvd_card _)
        (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp Nat.card_pos)),
        Nat.cast_sub Nat.card_pos, card_axisStabilizer_of_relIndex c.2]
      simp [g', hj, y]
  have heq3bis : (1 : ℚ) = 1 / (Nat.card G : ℚ) +
      ∑ i ∈ Finset.range r, (1 - 1 / (g i : ℚ)) +
      (1 / 2 : ℚ) * ∑ j ∈ Finset.range s, (1 - 1 / (g' j : ℚ)) := by
    have hdiv := congr_arg (fun z : ℚ => z / (Nat.card G : ℚ)) horb_q
    rw [div_self (ne_of_gt hG_pos)] at hdiv
    conv_lhs => rw [hdiv]
    rw [add_div, add_div, Finset.sum_div, Finset.sum_div, Finset.mul_sum]
    have hG_ne : (Nat.card G : ℚ) ≠ 0 := ne_of_gt hG_pos
    refine congr_arg₂ (· + ·) (congr_arg₂ (· + ·) rfl ?_) ?_
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hgi : (g i : ℚ) ≠ 0 := by have := hg i (Finset.mem_range.mp hi); positivity
      field_simp
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hg'j : (g' j : ℚ) ≠ 0 := by have := hg' j (Finset.mem_range.mp hj); positivity
      field_simp
  exact ⟨hg, hg', hdvd, heq3bis, eq3bis_to_eq3 (Nat.card G) r s g g' heq3bis⟩

private lemma sum_one_sub_inv_ge {m : ℕ} {f : ℕ → ℕ} (hf : ∀ i < m, 2 ≤ f i) :
    (m : ℚ) / 2 ≤ ∑ i ∈ Finset.range m, (1 - 1 / (f i : ℚ)) := by
  calc
    (m : ℚ) / 2 = ∑ _ ∈ Finset.range m, (1 / 2 : ℚ) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ ∑ i ∈ Finset.range m, (1 - 1 / (f i : ℚ)) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hfi : (2 : ℚ) ≤ (f i : ℚ) := Nat.ofNat_le_cast.mpr (hf i (Finset.mem_range.mp hi))
      have : 1 / (f i : ℚ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hfi
      linarith

/-- Orbit-type classification (`line 498`): for any nontrivial finite subgroup
$G \le \mathrm{SO}_3(\mathbb{R})$ ($|G| \ge 2$), the pair $(r, s)$ of orbit counts in Klein's
equation satisfies $(r, s) \in \{(1, 0), (1, 1), (0, 3)\}$. -/
theorem klein_orbit_type_cases {G : Subgroup SO3} (hG : 2 ≤ Nat.card G)
    {r s : ℕ} {g g' : ℕ → ℕ}
    (hg : ∀ i < r, 2 ≤ g i) (hg' : ∀ j < s, 2 ≤ g' j)
    (hdvd : ∀ k < r + s, (if k < r then g k else 2 * g' (k - r)) ∣ Nat.card G)
    (heq : (1 : ℚ) = 1 / (Nat.card G : ℚ) +
      ∑ i ∈ Finset.range r, (1 - 1 / (g i : ℚ)) +
      (1 / 2 : ℚ) * ∑ j ∈ Finset.range s, (1 - 1 / (g' j : ℚ))) :
    (r, s) = (1, 0) ∨ (r, s) = (1, 1) ∨ (r, s) = (0, 3) := by
  have hG_q : (2 : ℚ) ≤ (Nat.card G : ℚ) := Nat.ofNat_le_cast.mpr hG
  have hG_pos : (0 : ℚ) < 1 / (Nat.card G : ℚ) := by positivity
  have hG_le : 1 / (Nat.card G : ℚ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hG_q
  have hr_bound := sum_one_sub_inv_ge hg
  have hs_bound := sum_one_sub_inv_ge hg'
  have h2rs : 2 * r + s ≤ 3 := by
    have hlt : (r : ℚ) / 2 + (s : ℚ) / 4 < 1 := by linarith
    have hq : ((2 * r + s : ℕ) : ℚ) < 4 := by push_cast; linarith
    exact Nat.lt_succ_iff.mp (Nat.cast_lt.mp hq)
  rcases r with _ | _ | r <;> rcases s with _ | _ | _ | _ | s
  · exfalso; simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero] at heq
    linarith [hG_le]
  · exfalso; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      add_zero, zero_add] at heq
    have hg'0 : (0 : ℚ) < (g' 0 : ℚ) := by have := hg' 0 (by omega); positivity
    have : (0 : ℚ) < 1 / (g' 0 : ℚ) := by positivity
    linarith [hG_le]
  · exfalso; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      add_zero, zero_add] at heq
    have hle0_nat : 2 * g' 0 ≤ Nat.card G :=
      Nat.le_of_dvd (by omega) (by simpa using hdvd 0 (by omega))
    have hle0 : 2 * (g' 0 : ℚ) ≤ (Nat.card G : ℚ) := by exact_mod_cast hle0_nat
    have hpos0 : (0 : ℚ) < 2 * (g' 0 : ℚ) := by have := hg' 0 (by omega); positivity
    have hpos1 : (0 : ℚ) < 2 * (g' 1 : ℚ) := by have := hg' 1 (by omega); positivity
    have hinv0 : 1 / (Nat.card G : ℚ) ≤ 1 / (2 * (g' 0 : ℚ)) :=
      one_div_le_one_div_of_le hpos0 hle0
    have hinv1 : (0 : ℚ) < 1 / (2 * (g' 1 : ℚ)) := by positivity
    have hhalf0 : (1 / 2 : ℚ) * (1 / (g' 0 : ℚ)) = 1 / (2 * (g' 0 : ℚ)) := by ring
    have hhalf1 : (1 / 2 : ℚ) * (1 / (g' 1 : ℚ)) = 1 / (2 * (g' 1 : ℚ)) := by ring
    linarith [hinv0, hinv1, hhalf0, hhalf1]
  · exact Or.inr (Or.inr rfl)
  · omega
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  all_goals omega

end Papers.arxiv_2305_00722
