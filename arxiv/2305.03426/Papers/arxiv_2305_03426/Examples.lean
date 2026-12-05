module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Viet Hung, Mai The Duy, and
   Vu Thi Hong Thanh, "The R-IFSs and their attractors", arXiv:2305.03426 (2023-05-05),
   https://arxiv.org/abs/2305.03426v1. Original paper copyright (c) 2023 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement
   by the original authors is implied. See README.md. -/

public import Papers.arxiv_2305_03426.Semiattractor
public import TauCeti.Geometry.Euclidean.Circle

/-!
# Concrete R-IFS Examples: Sierpinski Gasket, Fractal $n$-Gons, and Unit Interval

Formalization of Examples 1–2 and a concrete $\mathbb{R}^1$ witness of Remark 2 from
Nguyen Viet Hung, Mai The Duy, and Vu Thi Hong Thanh, *The R-IFSs and their attractors*
(`arXiv:2305.03426`, 2023-05-05).

## Main declarations

- **Planar complex identification and rotations**: `Papers.arxiv_2305_03426.e2EquivComplex`,
  `Papers.arxiv_2305_03426.planarRot`, `Papers.arxiv_2305_03426.isometry_planarRot`,
  `Papers.arxiv_2305_03426.planarRot_iterate`,
  `Papers.arxiv_2305_03426.planarRot_two_pi_mul_int`.
- **Example 1 (Sierpinski gasket)**: `Papers.arxiv_2305_03426.sierpinskiR`,
  `Papers.arxiv_2305_03426.sierpinskiF`,
  `Papers.arxiv_2305_03426.sierpinskiIFS`, `Papers.arxiv_2305_03426.isRIFS_sierpinski`,
  `Papers.arxiv_2305_03426.isometryWordRange_sierpinski_eq`,
  `Papers.arxiv_2305_03426.isContractionIFS_sierpinskiIFS`,
  `Papers.arxiv_2305_03426.sierpinski_minimalInvariantSet_eq_attractor`,
  `Papers.arxiv_2305_03426.sierpinski_minimalInvariantSet_eq_standard_gasket`,
  `Papers.arxiv_2305_03426.sierpinskiVertex`,
  `Papers.arxiv_2305_03426.sierpinskiVertex_mem_minimalInvariantSet`,
  `Papers.arxiv_2305_03426.sierpinski_minimalInvariantSet_subset_convexHull`.
- **Example 2 (Fractal $n$-gon)**: `Papers.arxiv_2305_03426.ngonRot`,
  `Papers.arxiv_2305_03426.ngonBaseF`,
  `Papers.arxiv_2305_03426.ngonIFS`, `Papers.arxiv_2305_03426.ngonRotatedIFS`,
  `Papers.arxiv_2305_03426.isRIFS_ngon`,
  `Papers.arxiv_2305_03426.isometryWordRange_ngon_eq`,
  `Papers.arxiv_2305_03426.isContractionIFS_ngonIFS`,
  `Papers.arxiv_2305_03426.isContractionIFS_ngonRotatedIFS`,
  `Papers.arxiv_2305_03426.ngon_minimalInvariantSet_eq_rotated_attractor`,
  `Papers.arxiv_2305_03426.ngon_attractor_rot_invariant`,
  `Papers.arxiv_2305_03426.ngon_minimalInvariantSet_eq_attractor`,
  `Papers.arxiv_2305_03426.ngon_minimalInvariantSet_eq_of_isHutchinsonAttractor`.
- **Remark 2 concrete witness**: `Papers.arxiv_2305_03426.unitIntervalIFS`,
  `Papers.arxiv_2305_03426.isContractionIFS_unitIntervalIFS`,
  `Papers.arxiv_2305_03426.isHutchinsonAttractor_unitIntervalIFS`,
  `Papers.arxiv_2305_03426.minimalInvariantSet_adjoin_id_unitIntervalIFS_eq`.

## Source correspondence

- Example 1 (`The_RIFS_paper.tex`, lines 222–236): `sierpinskiR`, `sierpinskiF`,
  `sierpinskiIFS`, `isRIFS_sierpinski`, `isometryWordRange_sierpinski_eq`,
  `isContractionIFS_sierpinskiIFS`, `sierpinski_minimalInvariantSet_eq_attractor`,
  `sierpinski_minimalInvariantSet_eq_standard_gasket`, `sierpinskiVertex`,
  `sierpinskiVertex_mem_minimalInvariantSet`, `sierpinski_minimalInvariantSet_subset_convexHull`.
- Example 2 (`The_RIFS_paper.tex`, lines 238–242): `ngonRot`, `ngonBaseF`, `ngonIFS`,
  `ngonRotatedIFS`, `isRIFS_ngon`, `isometryWordRange_ngon_eq`,
  `isContractionIFS_ngonIFS`, `isContractionIFS_ngonRotatedIFS`,
  `ngon_minimalInvariantSet_eq_rotated_attractor`, `ngon_attractor_rot_invariant`,
  `ngon_minimalInvariantSet_eq_attractor`,
  `ngon_minimalInvariantSet_eq_of_isHutchinsonAttractor`.
- Remark 2 witness (`The_RIFS_paper.tex`, lines 218–220): `unitIntervalIFS`,
  `isContractionIFS_unitIntervalIFS`, `isHutchinsonAttractor_unitIntervalIFS`,
  `minimalInvariantSet_adjoin_id_unitIntervalIFS_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_03426

open Filter Set Topology

section PlanarRotations

/-- Standard real linear isometry equivalence identifying $\mathbb{R}^2$ with $\mathbb{C}$ via
the orthonormal basis `![1, I]`. -/
noncomputable def e2EquivComplex : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm

/-- Definitional equality for `Papers.arxiv_2305_03426.e2EquivComplex`. -/
lemma e2EquivComplex_def : e2EquivComplex = Complex.orthonormalBasisOneI.repr.symm := rfl

/-- Evaluation of `Papers.arxiv_2305_03426.e2EquivComplex` on `z` yields `z 0 + z 1 * I`. -/
@[simp, grind =]
lemma e2EquivComplex_apply (z : EuclideanSpace ℝ (Fin 2)) :
    e2EquivComplex z = (z 0 : ℂ) + (z 1 : ℂ) * Complex.I := rfl

/-- Evaluation of `Papers.arxiv_2305_03426.e2EquivComplex.symm` on `w` yields `!₂[w.re, w.im]`. -/
@[simp, grind =]
lemma e2EquivComplex_symm_apply (w : ℂ) : e2EquivComplex.symm w = !₂[w.re, w.im] := by
  ext i; fin_cases i <;> rfl

/-- `Papers.arxiv_2305_03426.e2EquivComplex` preserves distances. -/
lemma e2EquivComplex_dist_eq (x y : EuclideanSpace ℝ (Fin 2)) :
    dist (e2EquivComplex x) (e2EquivComplex y) = dist x y := e2EquivComplex.isometry.dist_eq x y

/-- `Papers.arxiv_2305_03426.e2EquivComplex.symm` preserves distances. -/
lemma e2EquivComplex_symm_dist_eq (z w : ℂ) :
    dist (e2EquivComplex.symm z) (e2EquivComplex.symm w) = dist z w :=
  e2EquivComplex.symm.isometry.dist_eq z w

/-- `Papers.arxiv_2305_03426.e2EquivComplex` preserves norms. -/
lemma e2EquivComplex_norm_eq (x : EuclideanSpace ℝ (Fin 2)) : ‖e2EquivComplex x‖ = ‖x‖ :=
  e2EquivComplex.norm_map x

/-- `Papers.arxiv_2305_03426.e2EquivComplex.symm` preserves norms. -/
lemma e2EquivComplex_symm_norm_eq (w : ℂ) : ‖e2EquivComplex.symm w‖ = ‖w‖ :=
  e2EquivComplex.symm.norm_map w

/-- The `0`-th coordinate of `Papers.arxiv_2305_03426.e2EquivComplex.symm w` equals `w.re`. -/
lemma e2EquivComplex_apply_zero (w : ℂ) : (e2EquivComplex.symm w) 0 = w.re := by simp

/-- The `1`-st coordinate of `Papers.arxiv_2305_03426.e2EquivComplex.symm w` equals `w.im`. -/
lemma e2EquivComplex_apply_one (w : ℂ) : (e2EquivComplex.symm w) 1 = w.im := by simp

/-- `Papers.arxiv_2305_03426.e2EquivComplex.symm` maps `(r : ℂ)` to `EuclideanSpace.single 0 r`.
-/
lemma e2EquivComplex_symm_ofReal (r : ℝ) :
    e2EquivComplex.symm (r : ℂ) = EuclideanSpace.single 0 r := by
  ext i; fin_cases i <;> simp

/-- `Papers.arxiv_2305_03426.e2EquivComplex.symm` preserves complex addition. -/
lemma e2EquivComplex_symm_add (z w : ℂ) :
    e2EquivComplex.symm (z + w) = e2EquivComplex.symm z + e2EquivComplex.symm w :=
  e2EquivComplex.symm.map_add z w

/-- `Papers.arxiv_2305_03426.e2EquivComplex.symm` preserves real scalar multiplication. -/
lemma e2EquivComplex_symm_smul (c : ℝ) (w : ℂ) :
    e2EquivComplex.symm (c • w) = c • e2EquivComplex.symm w :=
  e2EquivComplex.symm.map_smul c w

/-- Counterclockwise planar rotation by angle $\theta \in \mathbb{R}$ around the origin. -/
noncomputable def planarRot (θ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  e2EquivComplex.symm (Complex.exp (θ * Complex.I) * e2EquivComplex z)

/-- Definitional equality for `Papers.arxiv_2305_03426.planarRot`. -/
lemma planarRot_def (θ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    planarRot θ z = e2EquivComplex.symm (Complex.exp (θ * Complex.I) * e2EquivComplex z) := rfl

/-- Applying `e2EquivComplex` turns `planarRot θ` into multiplication by $e^{i\theta}$. -/
lemma e2EquivComplex_planarRot (θ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    e2EquivComplex (planarRot θ z) = Complex.exp ((θ : ℂ) * Complex.I) * e2EquivComplex z :=
  e2EquivComplex.apply_symm_apply _

/-- Planar rotation by any angle $\theta \in \mathbb{R}$ is an isometry of $\mathbb{R}^2$. -/
theorem isometry_planarRot (θ : ℝ) : Isometry (planarRot θ) := by
  refine Isometry.of_dist_eq fun x y ↦ ?_
  rw [← e2EquivComplex_dist_eq (planarRot θ x) (planarRot θ y), e2EquivComplex_planarRot,
    e2EquivComplex_planarRot, dist_eq_norm, ← mul_sub, norm_mul,
    Complex.norm_exp_ofReal_mul_I, one_mul, ← dist_eq_norm, e2EquivComplex_dist_eq]

/-- Rotation by angle $0$ is the identity on $\mathbb{R}^2$. -/
@[simp] lemma planarRot_zero (z : EuclideanSpace ℝ (Fin 2)) : planarRot 0 z = z := by
  apply e2EquivComplex.injective; rw [e2EquivComplex_planarRot]; simp

/-- Every planar rotation fixes the origin $0 \in \mathbb{R}^2$. -/
@[simp] lemma planarRot_map_zero (θ : ℝ) : planarRot θ 0 = 0 := by
  apply e2EquivComplex.injective; rw [e2EquivComplex_planarRot]; simp

/-- Planar rotations compose additively in the rotation angle. -/
lemma planarRot_add (θ₁ θ₂ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    planarRot (θ₁ + θ₂) z = planarRot θ₁ (planarRot θ₂ z) := by
  apply e2EquivComplex.injective
  simp only [e2EquivComplex_planarRot, Complex.ofReal_add, add_mul, Complex.exp_add, mul_assoc]

/-- The $k$-th iterate of `Papers.arxiv_2305_03426.planarRot θ` is rotation by $k \theta$. -/
theorem planarRot_iterate (θ : ℝ) (k : ℕ) (z : EuclideanSpace ℝ (Fin 2)) :
    (planarRot θ)^[k] z = planarRot (k * θ) z := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih, ← planarRot_add]; congr 1; push_cast; ring

/-- Planar rotations preserve Euclidean norms. -/
@[simp] lemma norm_planarRot (θ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : ‖planarRot θ z‖ = ‖z‖ := by
  rw [← e2EquivComplex_norm_eq, e2EquivComplex_planarRot, norm_mul,
    Complex.norm_exp_ofReal_mul_I, one_mul, e2EquivComplex_norm_eq]

/-- Rotating by any integer multiple of $2\pi$ acts as the identity. -/
theorem planarRot_two_pi_mul_int (k : ℤ) (z : EuclideanSpace ℝ (Fin 2)) :
    planarRot (2 * Real.pi * k) z = z := by
  apply e2EquivComplex.injective; rw [e2EquivComplex_planarRot]
  have hexp : Complex.exp (((2 * Real.pi * k : ℝ) : ℂ) * Complex.I) = 1 := by
    push_cast; rw [show (2 : ℂ) * Real.pi * k * Complex.I = k * (2 * Real.pi * Complex.I) by ring]
    exact Complex.exp_int_mul_two_pi_mul_I k
  rw [hexp, one_mul]

/-- First coordinate formula for `Papers.arxiv_2305_03426.planarRot θ z`. -/
lemma planarRot_apply_zero (θ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    (planarRot θ z) 0 = Real.cos θ * z 0 - Real.sin θ * z 1 := by
  rw [planarRot_def, e2EquivComplex_apply_zero, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, e2EquivComplex_apply]
  simp [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]

/-- Second coordinate formula for `Papers.arxiv_2305_03426.planarRot θ z`. -/
lemma planarRot_apply_one (θ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    (planarRot θ z) 1 = Real.sin θ * z 0 + Real.cos θ * z 1 := by
  rw [planarRot_def, e2EquivComplex_apply_one, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, e2EquivComplex_apply]
  simp [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma isLinearMap_planarRot (θ : ℝ) : IsLinearMap ℝ (planarRot θ) where
  map_add x y := by
    apply e2EquivComplex.injective; simp only [map_add, e2EquivComplex_planarRot, mul_add]
  map_smul c x := by
    apply e2EquivComplex.injective
    simp only [map_smul, e2EquivComplex_planarRot, Complex.real_smul]; ring

private noncomputable def isometryEquivPlanarRot (θ : ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2) where
  toFun := planarRot θ
  invFun := planarRot (-θ)
  left_inv z := by rw [← planarRot_add, neg_add_cancel, planarRot_zero]
  right_inv z := by rw [← planarRot_add, add_neg_cancel, planarRot_zero]
  isometry_toFun := isometry_planarRot θ

end PlanarRotations

section Helpers

private lemma iterate_eq_iterate_mod {X : Type*} {g : X → X} {n : ℕ}
    (hgn : g^[n] = id) (m : ℕ) : g^[m] = g^[m % n] := by
  have hmul : ∀ q : ℕ, g^[n * q] = id := fun q ↦ by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, Function.iterate_add, ih, hgn]; rfl
  nth_rw 1 [← Nat.div_add_mod m n]
  rw [add_comm, Function.iterate_add, hmul (m / n), Function.comp_id]

private lemma isometryWordEval_replicate_zero {X : Type*} (R : Fin 1 → X → X) (m : ℕ) :
    isometryWordEval R (List.replicate m 0) = (R 0)^[m] := by
  induction m with | zero => simp | succ m ih =>
    rw [List.replicate_succ, isometryWordEval_cons, ih, Function.iterate_succ']

private lemma isometryWordEval_finOne_eq_iterate {X : Type*} (R : Fin 1 → X → X)
    (u : List (Fin 1)) : isometryWordEval R u = (R 0)^[u.length] := by
  induction u with | nil => simp | cons i u ih =>
    rw [Fin.fin_one_eq_zero i, isometryWordEval_cons, ih, List.length_cons,
      Function.iterate_succ']

private def finProdFinOneEquiv (n : ℕ) : Fin n ≃ Fin n × Fin 1 where
  toFun k := (k, 0)
  invFun p := p.1
  left_inv _ := rfl
  right_inv p := Prod.ext rfl (Subsingleton.elim 0 p.2)

private lemma isContractionIFS_congr_equiv {ι ι' X : Type*} [PseudoMetricSpace X]
    (e : ι' ≃ ι) {w : ι → X → X} {w' : ι' → X → X} (hw' : ∀ j, w' j = w (e j))
    (hw : IsContractionIFS w) : IsContractionIFS w' := by
  have hfin : Finite ι := hw.finite; have hne : Nonempty ι := hw.nonempty
  refine isContractionIFS_iff.mpr ⟨Finite.of_equiv ι e.symm, ⟨e.symm hne.some⟩, fun j ↦ ?_⟩
  rw [hw' j]; exact hw.isBanachContraction (e j)

private lemma setHutchinsonOp_congr_equiv {ι ι' X : Type*} (e : ι' ≃ ι)
    {w : ι → X → X} {w' : ι' → X → X} (hw' : ∀ j, w' j = w (e j)) (S : Set X) :
    Dynamics.setHutchinsonOp w' S = Dynamics.setHutchinsonOp w S := by
  rw [Dynamics.setHutchinsonOp_apply, Dynamics.setHutchinsonOp_apply]
  have hcongr : (⋃ j : ι', w' j '' S) = ⋃ j : ι', w (e j) '' S :=
    iUnion_congr fun j ↦ by rw [hw' j]
  rw [hcongr]; exact e.surjective.iUnion_comp fun i ↦ w i '' S

private lemma isHutchinsonAttractor_congr_equiv {ι ι' X : Type*} [PseudoMetricSpace X]
    (e : ι' ≃ ι) {w : ι → X → X} {w' : ι' → X → X} (hw' : ∀ j, w' j = w (e j))
    {A : Set X} (hA : IsHutchinsonAttractor w A) : IsHutchinsonAttractor w' A := by
  refine isHutchinsonAttractor_iff.mpr ⟨hA.nonempty, hA.isClosed, hA.isBounded,
    fun S hSne hScl hSbdd ↦ ?_⟩
  have hiter : ∀ n : ℕ,
      (Dynamics.setHutchinsonOp w')^[n] S = (Dynamics.setHutchinsonOp w)^[n] S := fun n ↦ by
    induction n with | zero => rfl | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        setHutchinsonOp_congr_equiv e hw']
  simpa only [hiter] using hA.tendsto_hausdorffEDist hSne hScl hSbdd

private lemma fixedPoint_mem_of_isHutchinsonAttractor {ι X : Type*} [MetricSpace X]
    {w : ι → X → X} {A : Set X} (hA : IsHutchinsonAttractor w A) (i₀ : ι) {x₀ : X}
    (hx₀ : w i₀ x₀ = x₀) : x₀ ∈ A := by
  have hmem : ∀ n : ℕ, x₀ ∈ (Dynamics.setHutchinsonOp w)^[n] {x₀} := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact Dynamics.image_subset_setHutchinsonOp w _ i₀ ⟨x₀, ih, hx₀⟩
  have htend := hA.tendsto_hausdorffEDist (singleton_nonempty x₀)
    isClosed_singleton Bornology.isBounded_singleton
  rw [Metric.mem_iff_infEDist_zero_of_closed hA.isClosed]
  refine le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun n ↦ ?_) zero_le
  exact Metric.infEDist_le_hausdorffEDist_of_mem (hmem n)

private lemma isBanachContractionWith_complexAffine {lam : ℂ} (hlam : ‖lam‖ < 1) (c : ℂ) :
    IsBanachContractionWith ‖lam‖
      (fun z ↦ e2EquivComplex.symm (lam * e2EquivComplex z + c)) := by
  refine isBanachContractionWith_iff.mpr ⟨norm_nonneg lam, hlam, fun x y ↦ ?_⟩
  rw [e2EquivComplex_symm_dist_eq, dist_eq_norm, add_sub_add_right_eq_sub, ← mul_sub,
    norm_mul, ← dist_eq_norm, ← e2EquivComplex_dist_eq]

end Helpers

section Example1

/-- The single zero-fixing rotation $f_1(z) = e^{2\pi i/3} z$ of the Sierpinski R-IFS. -/
noncomputable def sierpinskiR : Fin 1 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  fun _ ↦ planarRot (2 * Real.pi / 3)

/-- Definitional equality for `Papers.arxiv_2305_03426.sierpinskiR`. -/
lemma sierpinskiR_def : sierpinskiR = fun _ ↦ planarRot (2 * Real.pi / 3) := rfl

/-- Evaluation of `Papers.arxiv_2305_03426.sierpinskiR`. -/
@[simp, grind =]
lemma sierpinskiR_apply (i : Fin 1) (z : EuclideanSpace ℝ (Fin 2)) :
    sierpinskiR i z = planarRot (2 * Real.pi / 3) z := rfl

/-- The single contraction $f_2(z) = z/2 + 1$ of the Sierpinski R-IFS. -/
noncomputable def sierpinskiF : Fin 1 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  fun _ z ↦ e2EquivComplex.symm (e2EquivComplex z / 2 + 1)

/-- Definitional equality for `Papers.arxiv_2305_03426.sierpinskiF`. -/
lemma sierpinskiF_def :
    sierpinskiF = fun _ z ↦ e2EquivComplex.symm (e2EquivComplex z / 2 + 1) := rfl

/-- Evaluation of `Papers.arxiv_2305_03426.sierpinskiF`. -/
@[simp, grind =]
lemma sierpinskiF_apply (j : Fin 1) (z : EuclideanSpace ℝ (Fin 2)) :
    sierpinskiF j z = e2EquivComplex.symm (e2EquivComplex z / 2 + 1) := rfl

/-- The three-map Sierpinski IFS $\{f_2, f_1 \circ f_2, f_1 \circ f_1 \circ f_2\}$ associated
with `Papers.arxiv_2305_03426.sierpinskiR` and `Papers.arxiv_2305_03426.sierpinskiF`. -/
noncomputable def sierpinskiIFS :
    Fin 3 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)
  | 0 => sierpinskiF 0
  | 1 => sierpinskiR 0 ∘ sierpinskiF 0
  | 2 => sierpinskiR 0 ∘ sierpinskiR 0 ∘ sierpinskiF 0

/-- Evaluation of `Papers.arxiv_2305_03426.sierpinskiIFS` at branch `0`. -/
@[simp] lemma sierpinskiIFS_zero : sierpinskiIFS 0 = sierpinskiF 0 := rfl

/-- Evaluation of `Papers.arxiv_2305_03426.sierpinskiIFS` at branch `1`. -/
@[simp] lemma sierpinskiIFS_one : sierpinskiIFS 1 = sierpinskiR 0 ∘ sierpinskiF 0 := rfl

/-- Evaluation of `Papers.arxiv_2305_03426.sierpinskiIFS` at branch `2`. -/
@[simp] lemma sierpinskiIFS_two :
    sierpinskiIFS 2 = sierpinskiR 0 ∘ sierpinskiR 0 ∘ sierpinskiF 0 := rfl

/-- Unified formula `sierpinskiIFS k = (sierpinskiR 0)^[k.1] ∘ sierpinskiF 0` for `k : Fin 3`. -/
lemma sierpinskiIFS_apply (k : Fin 3) :
    sierpinskiIFS k = (sierpinskiR 0)^[k.1] ∘ sierpinskiF 0 := by fin_cases k <;> rfl

/-- The pair `(sierpinskiR, sierpinskiF)` forms a valid R-IFS on $\mathbb{R}^2$. -/
theorem isRIFS_sierpinski : IsRIFS sierpinskiR sierpinskiF := by
  refine isRIFS_iff.mpr ⟨by omega, inferInstance, inferInstance, inferInstance, inferInstance,
    fun _ ↦ ⟨isometry_planarRot _, planarRot_map_zero _⟩, fun j ↦ ?_⟩
  have heq : sierpinskiF 0 =
      fun z ↦ e2EquivComplex.symm ((1 / 2 : ℂ) * e2EquivComplex z + 1) := by
    funext z; simp only [sierpinskiF_apply]; ring_nf
  have hnorm : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  rw [Fin.fin_one_eq_zero j, heq]
  exact (isBanachContractionWith_complexAffine hnorm 1).isBanachContraction

private lemma sierpinskiR_cube : (sierpinskiR 0)^[3] = id := by
  funext z; change (planarRot (2 * Real.pi / 3))^[3] z = z
  rw [planarRot_iterate, show (3 : ℕ) * (2 * Real.pi / 3) = 2 * Real.pi * (1 : ℤ) by
    push_cast; ring, planarRot_two_pi_mul_int]

/-- The isometry-word range generated by `Papers.arxiv_2305_03426.sierpinskiR` equals the cyclic
three-element group $\{ \mathrm{id}, R_0, R_0^2 \}$. -/
theorem isometryWordRange_sierpinski_eq :
    isometryWordRange sierpinskiR = Set.range (fun k : Fin 3 ↦ (sierpinskiR 0)^[k.1]) := by
  ext g; rw [mem_isometryWordRange_iff, mem_range]; constructor
  · rintro ⟨u, rfl⟩
    rw [isometryWordEval_finOne_eq_iterate, iterate_eq_iterate_mod sierpinskiR_cube]
    exact ⟨⟨u.length % 3, Nat.mod_lt _ (by omega)⟩, rfl⟩
  · rintro ⟨k, rfl⟩
    exact ⟨List.replicate k.1 0, isometryWordEval_replicate_zero sierpinskiR k.1⟩

/-- `Papers.arxiv_2305_03426.sierpinskiIFS` is a contraction IFS on $\mathbb{R}^2$. -/
theorem isContractionIFS_sierpinskiIFS : IsContractionIFS sierpinskiIFS := by
  have hmain := (isHutchinsonAttractor_minimalInvariantSet_of_range_eq isRIFS_sierpinski
    (fun k : Fin 3 ↦ (sierpinskiR 0)^[k.1]) isometryWordRange_sierpinski_eq.symm).1
  exact isContractionIFS_congr_equiv (finProdFinOneEquiv 3)
    (w := fun p : Fin 3 × Fin 1 ↦ (sierpinskiR 0)^[p.1.1] ∘ sierpinskiF p.2)
    sierpinskiIFS_apply hmain

/-- The minimal invariant set of the two-map Sierpinski R-IFS coincides with the Hutchinson
attractor of `Papers.arxiv_2305_03426.sierpinskiIFS` (the Sierpinski gasket). -/
theorem sierpinski_minimalInvariantSet_eq_attractor :
    IsHutchinsonAttractor sierpinskiIFS (minimalInvariantSet sierpinskiR sierpinskiF) := by
  have hmain := (isHutchinsonAttractor_minimalInvariantSet_of_range_eq isRIFS_sierpinski
    (fun k : Fin 3 ↦ (sierpinskiR 0)^[k.1]) isometryWordRange_sierpinski_eq.symm).2
  exact isHutchinsonAttractor_congr_equiv (finProdFinOneEquiv 3)
    (w := fun p : Fin 3 × Fin 1 ↦ (sierpinskiR 0)^[p.1.1] ∘ sierpinskiF p.2)
    sierpinskiIFS_apply hmain

/-- The three vertices $2 e^{2\pi i k / 3}$ ($k \in \mathrm{Fin}\,3$) of the Sierpinski
equilateral triangle in $\mathbb{R}^2$. -/
noncomputable def sierpinskiVertex (k : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  e2EquivComplex.symm (2 * Complex.exp (k * (2 * Real.pi / 3) * Complex.I))

/-- Definitional equality for `Papers.arxiv_2305_03426.sierpinskiVertex`. -/
lemma sierpinskiVertex_def (k : Fin 3) :
    sierpinskiVertex k =
      e2EquivComplex.symm (2 * Complex.exp (k * (2 * Real.pi / 3) * Complex.I)) := rfl

private lemma sierpinskiVertex_zero_eq : sierpinskiVertex 0 = e2EquivComplex.symm 2 := by
  simp [sierpinskiVertex_def]

private lemma sierpinskiR_sierpinskiVertex (k : Fin 3) :
    sierpinskiR 0 (sierpinskiVertex k) =
      e2EquivComplex.symm
        (2 * Complex.exp (((k.1 + 1 : ℕ) : ℂ) * (2 * Real.pi / 3) * Complex.I)) := by
  apply e2EquivComplex.injective
  rw [sierpinskiR_apply, sierpinskiVertex_def, e2EquivComplex_planarRot,
    e2EquivComplex.apply_symm_apply, e2EquivComplex.apply_symm_apply, mul_left_comm,
    ← Complex.exp_add]
  congr 3; push_cast; ring

/-- Each equilateral vertex `Papers.arxiv_2305_03426.sierpinskiVertex k` belongs to the minimal
invariant
set of `(sierpinskiR, sierpinskiF)`. -/
theorem sierpinskiVertex_mem_minimalInvariantSet (k : Fin 3) :
    sierpinskiVertex k ∈ minimalInvariantSet sierpinskiR sierpinskiF := by
  have hv0_fix : sierpinskiIFS 0 (sierpinskiVertex 0) = sierpinskiVertex 0 := by
    apply e2EquivComplex.injective
    simp only [sierpinskiIFS_zero, sierpinskiF_apply, sierpinskiVertex_zero_eq,
      e2EquivComplex.apply_symm_apply]; norm_num
  have hv0 := fixedPoint_mem_of_isHutchinsonAttractor
    sierpinski_minimalInvariantSet_eq_attractor 0 hv0_fix
  have hinv := isInvariantSet_minimalInvariantSet isRIFS_sierpinski
  have hR_mem : ∀ z ∈ minimalInvariantSet sierpinskiR sierpinskiF,
      sierpinskiR 0 z ∈ minimalInvariantSet sierpinskiR sierpinskiF := fun z hz ↦ by
    rw [← hinv.setHutchinsonOp_eq]
    exact Dynamics.image_subset_setHutchinsonOp _ _ (Sum.inl 0) ⟨z, hz, rfl⟩
  have hv1 : sierpinskiVertex 1 ∈ minimalInvariantSet sierpinskiR sierpinskiF := by
    have h1 : sierpinskiVertex 1 = sierpinskiR 0 (sierpinskiVertex 0) := by
      simpa [sierpinskiVertex_def] using (sierpinskiR_sierpinskiVertex 0).symm
    exact h1 ▸ hR_mem _ hv0
  have hv2 : sierpinskiVertex 2 ∈ minimalInvariantSet sierpinskiR sierpinskiF := by
    have h2 : sierpinskiVertex 2 = sierpinskiR 0 (sierpinskiVertex 1) := by
      simpa [sierpinskiVertex_def] using (sierpinskiR_sierpinskiVertex 1).symm
    exact h2 ▸ hR_mem _ hv1
  fin_cases k <;> [exact hv0; exact hv1; exact hv2]

private lemma sierpinskiR_sierpinskiVertex_range (k : Fin 3) :
    sierpinskiR 0 (sierpinskiVertex k) ∈ Set.range sierpinskiVertex := by
  rw [sierpinskiR_sierpinskiVertex]
  fin_cases k
  · exact ⟨1, by simp [sierpinskiVertex_def]⟩
  · exact ⟨2, by simp [sierpinskiVertex_def]⟩
  · refine ⟨0, e2EquivComplex.injective ?_⟩
    simp only [sierpinskiVertex_def, e2EquivComplex.apply_symm_apply]
    have h3 : (3 : ℂ) * (2 * Real.pi / 3) * Complex.I = (1 : ℤ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    simp [h3]

/-- The Sierpinski gasket `minimalInvariantSet sierpinskiR sierpinskiF` is contained in the
convex hull of its three equilateral vertices. -/
theorem sierpinski_minimalInvariantSet_subset_convexHull :
    minimalInvariantSet sierpinskiR sierpinskiF ⊆ convexHull ℝ (Set.range sierpinskiVertex) := by
  let T : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ (Set.range sierpinskiVertex)
  have hTne : T.Nonempty := ⟨sierpinskiVertex 0, subset_convexHull ℝ _ ⟨0, rfl⟩⟩
  have hTcl : IsClosed T := (Set.finite_range sierpinskiVertex).isClosed_convexHull ℝ
  have hTconv : Convex ℝ T := convex_convexHull ℝ _
  refine minimalInvariantSet_subset_of_closed_mapsTo isRIFS_sierpinski hTne hTcl ?_ ?_
  · intro i z hz; rw [Fin.fin_one_eq_zero i]
    refine convexHull_min ?_ (hTconv.is_linear_preimage (isLinearMap_planarRot _)) hz
    rintro _ ⟨k, rfl⟩
    exact subset_convexHull ℝ _ (sierpinskiR_sierpinskiVertex_range k)
  · intro j z hz
    have hmid : sierpinskiF 0 z = (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • sierpinskiVertex 0 := by
      apply e2EquivComplex.injective
      simp only [sierpinskiF_apply, sierpinskiVertex_zero_eq, map_add, map_smul,
        e2EquivComplex.apply_symm_apply, Complex.real_smul]; push_cast; ring
    rw [Fin.fin_one_eq_zero j, hmid]
    exact hTconv hz (subset_convexHull ℝ _ ⟨0, rfl⟩) (by norm_num) (by norm_num) (by norm_num)

end Example1

section Example2

/-- The single rotation $g(z) = e^{2\pi i / n} z$ generating the $n$-gon symmetry group. -/
noncomputable def ngonRot (n : ℕ) :
    Fin 1 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  fun _ ↦ planarRot (2 * Real.pi / n)

/-- Definitional equality for `Papers.arxiv_2305_03426.ngonRot`. -/
lemma ngonRot_def (n : ℕ) : ngonRot n = fun _ ↦ planarRot (2 * Real.pi / n) := rfl

/-- Evaluation of `Papers.arxiv_2305_03426.ngonRot`. -/
@[simp, grind =]
lemma ngonRot_apply (n : ℕ) (i : Fin 1) (z : EuclideanSpace ℝ (Fin 2)) :
    ngonRot n i z = planarRot (2 * Real.pi / n) z := rfl

/-- The base contraction $f_1(z) = \lambda z + 1$ of the fractal $n$-gon R-IFS. -/
noncomputable def ngonBaseF (lam : ℂ) :
    Fin 1 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  fun _ z ↦ e2EquivComplex.symm (lam * e2EquivComplex z + 1)

/-- Definitional equality for `Papers.arxiv_2305_03426.ngonBaseF`. -/
lemma ngonBaseF_def (lam : ℂ) :
    ngonBaseF lam = fun _ z ↦ e2EquivComplex.symm (lam * e2EquivComplex z + 1) := rfl

/-- Evaluation of `Papers.arxiv_2305_03426.ngonBaseF`. -/
@[simp, grind =]
lemma ngonBaseF_apply (lam : ℂ) (j : Fin 1) (z : EuclideanSpace ℝ (Fin 2)) :
    ngonBaseF lam j z = e2EquivComplex.symm (lam * e2EquivComplex z + 1) := rfl

/-- The canonical fractal $n$-gon IFS $\{ f_k(z) = \lambda z + b^k : k = 1, \dots, n \}$
with $b = e^{2\pi i / n}$. -/
noncomputable def ngonIFS (n : ℕ) (lam : ℂ) :
    Fin n → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun k z ↦
  e2EquivComplex.symm
    (lam * e2EquivComplex z + Complex.exp (2 * Real.pi * Complex.I / n) ^ (k.1 + 1))

/-- Definitional equality for `Papers.arxiv_2305_03426.ngonIFS`. -/
lemma ngonIFS_def (n : ℕ) (lam : ℂ) :
    ngonIFS n lam = fun k z ↦ e2EquivComplex.symm
      (lam * e2EquivComplex z + Complex.exp (2 * Real.pi * Complex.I / n) ^ (k.1 + 1)) := rfl

/-- Evaluation of `Papers.arxiv_2305_03426.ngonIFS`. -/
@[simp, grind =]
lemma ngonIFS_apply (n : ℕ) (lam : ℂ) (k : Fin n) (z : EuclideanSpace ℝ (Fin 2)) :
    ngonIFS n lam k z = e2EquivComplex.symm
      (lam * e2EquivComplex z + Complex.exp (2 * Real.pi * Complex.I / n) ^ (k.1 + 1)) := rfl

/-- The rotated $n$-gon IFS $\{ g_k(z) = b^k \lambda z + b^k : k = 1, \dots, n \}$ with
$b = e^{2\pi i / n}$, obtained from the word-composition reduction of the $n$-gon R-IFS. -/
noncomputable def ngonRotatedIFS (n : ℕ) (lam : ℂ) :
    Fin n → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun k z ↦
  e2EquivComplex.symm (Complex.exp (2 * Real.pi * Complex.I / n) ^ (k.1 + 1) * lam *
    e2EquivComplex z + Complex.exp (2 * Real.pi * Complex.I / n) ^ (k.1 + 1))

/-- Definitional equality for `Papers.arxiv_2305_03426.ngonRotatedIFS`. -/
lemma ngonRotatedIFS_def (n : ℕ) (lam : ℂ) :
    ngonRotatedIFS n lam = fun k z ↦ e2EquivComplex.symm
      (Complex.exp (2 * Real.pi * Complex.I / n) ^ (k.1 + 1) * lam * e2EquivComplex z +
        Complex.exp (2 * Real.pi * Complex.I / n) ^ (k.1 + 1)) := rfl

/-- Evaluation of `Papers.arxiv_2305_03426.ngonRotatedIFS`. -/
@[simp, grind =]
lemma ngonRotatedIFS_apply (n : ℕ) (lam : ℂ) (k : Fin n) (z : EuclideanSpace ℝ (Fin 2)) :
    ngonRotatedIFS n lam k z = e2EquivComplex.symm
      (Complex.exp (2 * Real.pi * Complex.I / n) ^ (k.1 + 1) * lam * e2EquivComplex z +
        Complex.exp (2 * Real.pi * Complex.I / n) ^ (k.1 + 1)) := rfl

/-- For every $n \in \mathbb{N}$ and $\lambda \in \mathbb{C}$ with $\|\lambda\| < 1$,
`(ngonRot n, ngonBaseF lam)` forms an R-IFS on $\mathbb{R}^2$. -/
theorem isRIFS_ngon (n : ℕ) (lam : ℂ) (hlam : ‖lam‖ < 1) :
    IsRIFS (ngonRot n) (ngonBaseF lam) := by
  refine isRIFS_iff.mpr ⟨by omega, inferInstance, inferInstance, inferInstance, inferInstance,
    fun _ ↦ ⟨isometry_planarRot _, planarRot_map_zero _⟩, fun _ ↦ ?_⟩
  simpa only [ngonBaseF_def] using
    (isBanachContractionWith_complexAffine hlam 1).isBanachContraction

private lemma ngonRot_pow_n (n : ℕ) (hn : 0 < n) : (ngonRot n 0)^[n] = id := by
  funext z; change (planarRot (2 * Real.pi / n))^[n] z = z
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [planarRot_iterate, show (n : ℝ) * (2 * Real.pi / n) = 2 * Real.pi * (1 : ℤ) by
    field_simp [hn0]; norm_num, planarRot_two_pi_mul_int]

/-- For $n > 0$, the isometry-word range generated by `Papers.arxiv_2305_03426.ngonRot n` equals
the
cyclic $n$-element group $\{ R_0^{k+1} : k \in \mathrm{Fin}\,n \}$. -/
theorem isometryWordRange_ngon_eq (n : ℕ) (hn : 0 < n) :
    isometryWordRange (ngonRot n) = Set.range (fun k : Fin n ↦ (ngonRot n 0)^[k.1 + 1]) := by
  ext g; rw [mem_isometryWordRange_iff, mem_range]; constructor
  · rintro ⟨u, rfl⟩
    rw [isometryWordEval_finOne_eq_iterate, iterate_eq_iterate_mod (ngonRot_pow_n n hn)]
    have hlt : u.length % n < n := Nat.mod_lt _ hn
    rcases Nat.eq_zero_or_pos (u.length % n) with hzero | hpos
    · refine ⟨⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩, ?_⟩
      rw [hzero, Function.iterate_zero, Nat.sub_add_cancel hn, ngonRot_pow_n n hn]
    · refine ⟨⟨u.length % n - 1, by omega⟩, ?_⟩
      rw [Nat.sub_add_cancel hpos]
  · rintro ⟨k, rfl⟩
    exact ⟨List.replicate (k.1 + 1) 0, isometryWordEval_replicate_zero (ngonRot n) (k.1 + 1)⟩

/-- For $n > 0$ and $\|\lambda\| < 1$, `Papers.arxiv_2305_03426.ngonIFS n lam` is a contraction
IFS. -/
theorem isContractionIFS_ngonIFS (n : ℕ) (hn : 0 < n) (lam : ℂ) (hlam : ‖lam‖ < 1) :
    IsContractionIFS (ngonIFS n lam) := by
  have : NeZero n := ⟨hn.ne'⟩
  exact isContractionIFS_iff.mpr ⟨inferInstance, inferInstance, fun k ↦
    (isBanachContractionWith_complexAffine hlam
      (Complex.exp (2 * Real.pi * Complex.I / n) ^ (k.1 + 1))).isBanachContraction⟩

private lemma ngonRot_iterate_eq_exp_mul (n m : ℕ) (z : EuclideanSpace ℝ (Fin 2)) :
    e2EquivComplex ((ngonRot n 0)^[m] z) =
      Complex.exp (2 * Real.pi * Complex.I / n) ^ m * e2EquivComplex z := by
  change e2EquivComplex ((planarRot (2 * Real.pi / n))^[m] z) = _
  rw [planarRot_iterate, e2EquivComplex_planarRot, ← Complex.exp_nat_mul]
  congr 2; push_cast; ring

private lemma ngonRotatedIFS_eq_comp (n : ℕ) (lam : ℂ) (k : Fin n) :
    ngonRotatedIFS n lam k = (ngonRot n 0)^[k.1 + 1] ∘ ngonBaseF lam 0 := by
  funext z; apply e2EquivComplex.injective
  simp only [ngonRotatedIFS_apply, Function.comp_apply, ngonRot_iterate_eq_exp_mul,
    ngonBaseF_apply, e2EquivComplex.apply_symm_apply]; ring

/-- For $n > 0$ and $\|\lambda\| < 1$, `Papers.arxiv_2305_03426.ngonRotatedIFS n lam` is a
contraction IFS. -/
theorem isContractionIFS_ngonRotatedIFS (n : ℕ) (hn : 0 < n) (lam : ℂ) (hlam : ‖lam‖ < 1) :
    IsContractionIFS (ngonRotatedIFS n lam) := by
  have : NeZero n := ⟨hn.ne'⟩
  refine isContractionIFS_iff.mpr ⟨inferInstance, inferInstance, fun k ↦ ?_⟩
  have hexp : ‖Complex.exp (2 * Real.pi * Complex.I / n)‖ = 1 := by
    rw [show 2 * Real.pi * Complex.I / n = ((2 * Real.pi / n : ℝ) : ℂ) * Complex.I by
      push_cast; ring]; exact Complex.norm_exp_ofReal_mul_I _
  have hmul : ‖Complex.exp (2 * Real.pi * Complex.I / n) ^ (k.1 + 1) * lam‖ < 1 := by
    simpa [norm_mul, norm_pow, hexp] using hlam
  simpa only [ngonRotatedIFS_def, mul_assoc] using
    (isBanachContractionWith_complexAffine hmul _).isBanachContraction

/-- The minimal invariant set of `(ngonRot n, ngonBaseF lam)` is the Hutchinson attractor of
the rotated IFS `Papers.arxiv_2305_03426.ngonRotatedIFS n lam`. -/
theorem ngon_minimalInvariantSet_eq_rotated_attractor (n : ℕ) (hn : 0 < n) (lam : ℂ)
    (hlam : ‖lam‖ < 1) :
    IsHutchinsonAttractor (ngonRotatedIFS n lam)
      (minimalInvariantSet (ngonRot n) (ngonBaseF lam)) := by
  have : NeZero n := ⟨hn.ne'⟩
  have hmain := (isHutchinsonAttractor_minimalInvariantSet_of_range_eq
    (isRIFS_ngon n lam hlam) (fun k : Fin n ↦ (ngonRot n 0)^[k.1 + 1])
    (isometryWordRange_ngon_eq n hn).symm).2
  refine isHutchinsonAttractor_congr_equiv (finProdFinOneEquiv n)
    (w := fun p : Fin n × Fin 1 ↦ (ngonRot n 0)^[p.1.1 + 1] ∘ ngonBaseF lam p.2)
    (fun k ↦ ngonRotatedIFS_eq_comp n lam k) hmain

private lemma ngon_exp_pow_n (n : ℕ) (hn : 0 < n) :
    Complex.exp (2 * Real.pi * Complex.I / n) ^ n = 1 := by
  rw [← Complex.exp_nat_mul]
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [show (n : ℂ) * (2 * Real.pi * Complex.I / n) = (1 : ℤ) * (2 * Real.pi * Complex.I) by
    field_simp [hn0]; norm_num, Complex.exp_int_mul_two_pi_mul_I]

private def finSuccMod (n : ℕ) (hn : 0 < n) : Fin n ≃ Fin n where
  toFun k := ⟨(k.1 + 1) % n, Nat.mod_lt _ hn⟩
  invFun k := ⟨(k.1 + (n - 1)) % n, Nat.mod_lt _ hn⟩
  left_inv k := by
    ext; dsimp; rw [Nat.mod_add_mod, show k.1 + 1 + (n - 1) = k.1 + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
  right_inv k := by
    ext; dsimp; rw [Nat.mod_add_mod, show k.1 + (n - 1) + 1 = k.1 + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]

private lemma ngonIFS_succ_ngonRot (n : ℕ) (hn : 0 < n) (lam : ℂ) (k : Fin n)
    (z : EuclideanSpace ℝ (Fin 2)) :
    ngonIFS n lam (finSuccMod n hn k) (ngonRot n 0 z) = ngonRot n 0 (ngonIFS n lam k z) := by
  apply e2EquivComplex.injective
  have hrot : ∀ w, e2EquivComplex (ngonRot n 0 w) =
      Complex.exp (2 * Real.pi * Complex.I / n) * e2EquivComplex w := fun w ↦ by
    simpa only [Function.iterate_one, pow_one] using ngonRot_iterate_eq_exp_mul n 1 w
  rw [ngonIFS_apply, hrot, hrot, ngonIFS_apply, e2EquivComplex.apply_symm_apply,
    e2EquivComplex.apply_symm_apply]
  have hbpow : Complex.exp (2 * Real.pi * Complex.I / n) ^ ((finSuccMod n hn k).1 + 1) =
      Complex.exp (2 * Real.pi * Complex.I / n) *
        Complex.exp (2 * Real.pi * Complex.I / n) ^ (k.1 + 1) := by
    have hpow_mod : ∀ m : ℕ,
        Complex.exp (2 * Real.pi * Complex.I / n) ^ (m % n) =
          Complex.exp (2 * Real.pi * Complex.I / n) ^ m := fun m ↦ by
      nth_rw 2 [← Nat.div_add_mod m n]
      rw [pow_add, pow_mul, ngon_exp_pow_n n hn, one_pow, one_mul]
    rw [pow_succ', show (finSuccMod n hn k).1 = (k.1 + 1) % n from rfl, hpow_mod, pow_succ']
  rw [hbpow]; ring

/-- Every Hutchinson attractor of `Papers.arxiv_2305_03426.ngonIFS n lam` is invariant under the
generating planar rotation `Papers.arxiv_2305_03426.ngonRot n 0`. -/
theorem ngon_attractor_rot_invariant (n : ℕ) (hn : 0 < n) (lam : ℂ) (hlam : ‖lam‖ < 1)
    {A : Set (EuclideanSpace ℝ (Fin 2))} (hA : IsHutchinsonAttractor (ngonIFS n lam) A) :
    (ngonRot n 0) '' A = A := by
  have hifs := isContractionIFS_ngonIFS n hn lam hlam
  have hA_inv := isInvariantSet_of_isHutchinsonAttractor hifs hA
  have hB_inv : IsInvariantSet (ngonIFS n lam) ((ngonRot n 0) '' A) := by
    refine ⟨hA.nonempty.image _,
      (isometryEquivPlanarRot (2 * Real.pi / n)).toHomeomorph.isClosed_image.mpr hA.isClosed, ?_⟩
    rw [Dynamics.setHutchinsonOp_apply,
      ((finSuccMod n hn).surjective.iUnion_comp fun k ↦
        ngonIFS n lam k '' ((ngonRot n 0) '' A)).symm]
    have hstep : ∀ k : Fin n,
        ngonIFS n lam (finSuccMod n hn k) '' ((ngonRot n 0) '' A) =
          (ngonRot n 0) '' (ngonIFS n lam k '' A) := fun k ↦ by
      ext y; simp only [Set.image_image, Set.mem_image]
      exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, hx, h ▸ (ngonIFS_succ_ngonRot n hn lam k x).symm⟩,
        fun ⟨x, hx, h⟩ ↦ ⟨x, hx, h ▸ ngonIFS_succ_ngonRot n hn lam k x⟩⟩
    simp_rw [hstep]
    rw [← Set.image_iUnion, ← Dynamics.setHutchinsonOp_apply, hA_inv.setHutchinsonOp_eq]
  have hB_bdd : Bornology.IsBounded ((ngonRot n 0) '' A) :=
    (isometry_planarRot (2 * Real.pi / n)).lipschitzWith.isBounded_image hA.isBounded
  exact eq_of_isHutchinsonAttractor_of_isInvariantSet hA hB_inv hB_bdd

/-- The minimal invariant set of the fractal $n$-gon R-IFS `(ngonRot n, ngonBaseF lam)` coincides
with the Hutchinson attractor of `Papers.arxiv_2305_03426.ngonIFS n lam`. -/
theorem ngon_minimalInvariantSet_eq_attractor (n : ℕ) (hn : 0 < n) (lam : ℂ)
    (hlam : ‖lam‖ < 1) :
    IsHutchinsonAttractor (ngonIFS n lam) (minimalInvariantSet (ngonRot n) (ngonBaseF lam)) := by
  obtain ⟨A, hA, _⟩ :=
    existsUnique_isHutchinsonAttractor_of_isContractionIFS (isContractionIFS_ngonIFS n hn lam hlam)
  have hA_inv := isInvariantSet_of_isHutchinsonAttractor (isContractionIFS_ngonIFS n hn lam hlam) hA
  have hrot : (ngonRot n 0) '' A = A := ngon_attractor_rot_invariant n hn lam hlam hA
  have hrot_iter : ∀ m : ℕ, (ngonRot n 0)^[m] '' A = A := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [Function.iterate_succ', Set.image_comp, ih, hrot]
  have hrotated_eq : ∀ k : Fin n,
      ngonRotatedIFS n lam k '' A = ngonIFS n lam k '' A := fun k ↦ by
    have hcomp : ngonRotatedIFS n lam k = ngonIFS n lam k ∘ (ngonRot n 0)^[k.1 + 1] := by
      funext z; apply e2EquivComplex.injective
      simp only [ngonRotatedIFS_apply, Function.comp_apply, ngonIFS_apply,
        ngonRot_iterate_eq_exp_mul, e2EquivComplex.apply_symm_apply]; ring
    rw [hcomp, Set.image_comp, hrot_iter]
  have hA_rot_inv : IsInvariantSet (ngonRotatedIFS n lam) A := by
    refine ⟨hA.nonempty, hA.isClosed, ?_⟩
    rw [Dynamics.setHutchinsonOp_apply]; simp_rw [hrotated_eq]
    rw [← Dynamics.setHutchinsonOp_apply, hA_inv.setHutchinsonOp_eq]
  have hA_rot_att := isHutchinsonAttractor_of_isInvariantSet_of_isBounded
    (isContractionIFS_ngonRotatedIFS n hn lam hlam) hA_rot_inv hA.isBounded
  rwa [isHutchinsonAttractor_unique (ngon_minimalInvariantSet_eq_rotated_attractor n hn lam hlam)
    hA_rot_att]

/-- Any Hutchinson attractor of `Papers.arxiv_2305_03426.ngonIFS n lam` equals the minimal
invariant set
of `(ngonRot n, ngonBaseF lam)`. -/
theorem ngon_minimalInvariantSet_eq_of_isHutchinsonAttractor (n : ℕ) (hn : 0 < n) (lam : ℂ)
    (hlam : ‖lam‖ < 1) {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsHutchinsonAttractor (ngonIFS n lam) A) :
    minimalInvariantSet (ngonRot n) (ngonBaseF lam) = A :=
  isHutchinsonAttractor_unique (ngon_minimalInvariantSet_eq_attractor n hn lam hlam) hA

/-- Example 1's minimal invariant set coincides with the Hutchinson attractor of the standard
three-homothety Sierpinski gasket IFS `ngonIFS 3 (1 / 2)`. -/
theorem sierpinski_minimalInvariantSet_eq_standard_gasket :
    IsHutchinsonAttractor (ngonIFS 3 (1 / 2))
      (minimalInvariantSet sierpinskiR sierpinskiF) := by
  have hR : sierpinskiR = ngonRot 3 := by
    funext i z; simp [sierpinskiR_apply, ngonRot_apply]
  have hF : sierpinskiF = ngonBaseF (1 / 2) := by
    funext j z
    simp only [sierpinskiF_apply, ngonBaseF_apply]
    congr 1; ring
  rw [hR, hF]
  exact ngon_minimalInvariantSet_eq_attractor 3 (by omega) (1 / 2) (by norm_num)

end Example2

section Remark2Witness

/-- Concrete two-branch affine IFS on $\mathbb{R}^1$ generating the unit interval $[0, 1]$,
given by $w_i(z) = \frac{1}{2} z + \frac{i}{2} e_0$ for $i \in \mathrm{Fin}\,2$. -/
noncomputable def unitIntervalIFS :
    Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
  fun i z ↦ (1 / 2 : ℝ) • z + ((i : ℝ) / 2) • EuclideanSpace.single 0 1

/-- Definitional equality for `Papers.arxiv_2305_03426.unitIntervalIFS`. -/
lemma unitIntervalIFS_def :
    unitIntervalIFS =
      fun (i : Fin 2) (z : EuclideanSpace ℝ (Fin 1)) ↦
        (1 / 2 : ℝ) • z + ((i : ℝ) / 2) • EuclideanSpace.single 0 1 := rfl

/-- Evaluation of `Papers.arxiv_2305_03426.unitIntervalIFS`. -/
@[simp, grind =]
lemma unitIntervalIFS_apply (i : Fin 2) (z : EuclideanSpace ℝ (Fin 1)) :
    unitIntervalIFS i z = (1 / 2 : ℝ) • z + ((i : ℝ) / 2) • EuclideanSpace.single 0 1 := rfl

/-- `Papers.arxiv_2305_03426.unitIntervalIFS` is a contraction IFS on $\mathbb{R}^1$. -/
theorem isContractionIFS_unitIntervalIFS : IsContractionIFS unitIntervalIFS := by
  refine isContractionIFS_iff.mpr ⟨inferInstance, inferInstance, fun i ↦ ?_⟩
  refine ⟨1 / 2, isBanachContractionWith_iff.mpr ⟨by norm_num, by norm_num, fun x y ↦ ?_⟩⟩
  simp only [unitIntervalIFS_apply, dist_eq_norm, add_sub_add_right_eq_sub, ← smul_sub,
    norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  exact le_rfl

/-- The unit interval $\{z \in \mathbb{R}^1 : z_0 \in [0, 1]\}$ is the Hutchinson attractor of
`Papers.arxiv_2305_03426.unitIntervalIFS`. -/
theorem isHutchinsonAttractor_unitIntervalIFS :
    IsHutchinsonAttractor unitIntervalIFS
      {z : EuclideanSpace ℝ (Fin 1) | z 0 ∈ Set.Icc 0 1} := by
  let I₁ : Set (EuclideanSpace ℝ (Fin 1)) := {z | z 0 ∈ Set.Icc 0 1}
  have hIne : I₁.Nonempty := ⟨0, by simp [I₁]⟩
  have hIcl : IsClosed I₁ :=
    isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)
  have hIbdd : Bornology.IsBounded I₁ := by
    refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 1))) (r := 1)).subset ?_
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_one,
      Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs, abs_le]
    exact ⟨by linarith [hz.1], hz.2⟩
  have hIinv : Dynamics.setHutchinsonOp unitIntervalIFS I₁ = I₁ := by
    refine Subset.antisymm ?_ ?_
    · refine Dynamics.setHutchinsonOp_subset_of_mapsTo fun i z hz ↦ ?_
      change (unitIntervalIFS i z) 0 ∈ Set.Icc 0 1
      simp only [unitIntervalIFS_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.single_apply, ite_true, mul_one]
      fin_cases i <;> [simp only [CharP.cast_eq_zero, zero_div, add_zero];
        simp only [Nat.cast_one]] <;> constructor <;> linarith [hz.1, hz.2]
    · intro w hw
      by_cases hw_half : w 0 ≤ 1 / 2
      · refine Dynamics.image_subset_setHutchinsonOp unitIntervalIFS I₁ 0 ⟨(2 : ℝ) • w, ?_, ?_⟩
        · change ((2 : ℝ) • w) 0 ∈ Set.Icc 0 1
          simp only [PiLp.smul_apply, smul_eq_mul]; constructor <;> linarith [hw.1, hw_half]
        · ext j; rw [Fin.fin_one_eq_zero j]; simp [unitIntervalIFS_apply]
      · let z : EuclideanSpace ℝ (Fin 1) := (2 : ℝ) • w - EuclideanSpace.single 0 1
        refine Dynamics.image_subset_setHutchinsonOp unitIntervalIFS I₁ 1 ⟨z, ?_, ?_⟩
        · change z 0 ∈ Set.Icc 0 1
          simp only [z, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ite_true]
          constructor <;> linarith [hw_half, hw.2]
        · ext j; rw [Fin.fin_one_eq_zero j]; simp [z, unitIntervalIFS_apply]; ring
  exact isHutchinsonAttractor_of_isInvariantSet_of_isBounded isContractionIFS_unitIntervalIFS
    ⟨hIne, hIcl, hIinv⟩ hIbdd

/-- Concrete Remark 2 witness on $\mathbb{R}^1$: adjoining the identity map to
`Papers.arxiv_2305_03426.unitIntervalIFS` produces an R-IFS whose minimal invariant set is the
unit
interval $\{z \in \mathbb{R}^1 : z_0 \in [0, 1]\}$. -/
theorem minimalInvariantSet_adjoin_id_unitIntervalIFS_eq :
    minimalInvariantSet (fun _ : Unit ↦ (id : EuclideanSpace ℝ (Fin 1) → _))
      unitIntervalIFS = {z : EuclideanSpace ℝ (Fin 1) | z 0 ∈ Set.Icc 0 1} :=
  minimalInvariantSet_adjoin_id_eq_attractor Nat.one_pos
    isContractionIFS_unitIntervalIFS isHutchinsonAttractor_unitIntervalIFS

end Remark2Witness

end Papers.arxiv_2305_03426
