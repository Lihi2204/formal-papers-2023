module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Hafemann, Boris Vertman, "Extremals of
   determinants for Laplacians on discrete surfaces", arXiv:2312.01782,
   https://arxiv.org/abs/2312.01782. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_01782.DiscreteGeometry
public import PaperLib.Geometry.Euclidean.TetrahedronCayleyMenger.Basic
public import PaperLib.Geometry.Metric.MengerEmbedding.Embedding

import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Cayley--Menger Euclidean Realizability of Tetrahedra

Characterization of Euclidean realizability for discrete metrics on the tetrahedron
(`DiscreteConformal.tetrahedronSurface`) via the $5 \times 5$ Cayley--Menger determinant,
concrete unit-edge regular tetrahedron witness in $\mathbb{R}^3$, closed-form determinant
evaluations for bordered constant-base matrices, and local realizability persistence under small
edge-length variations (Section 7) for Paul Hafemann and Boris Vertman, *Extremals of determinants
for Laplacians on discrete surfaces* (`arXiv:2312.01782`).

## Main declarations

* `tetraCayleyMengerMatrix`, `tetraCayleyMengerMatrix_def`
* `borderMatrix5ConstBase`, `borderMatrix5ConstBase_def`, `det_borderMatrix5ConstBase`,
  `det_tetraCayleyMenger_constBase`
* `regularTetrahedronVertices`, `regularTetrahedronSimplex`, `regularTetrahedronSimplex_dist`
* `tetraCayleyMengerMatrix_det_eq_simplex`, `exists_tetrahedronSimplex_iff_cayleyMengerDet_pos`
* `tetraCayleyMengerDet_const_one`, `tetraCayleyMengerDet_pos_near_one`,
  `realizable_tetrahedron_near_one`, `realizable_tetrahedronSimplex_near_one`

## Source correspondence (`HafVer-final.tex`)

* Section 7, Euclidean realizability of perturbed tetrahedra: `tetraCayleyMengerMatrix`,
  `exists_tetrahedronSimplex_iff_cayleyMengerDet_pos`, `tetraCayleyMengerDet_const_one`,
  `realizable_tetrahedronSimplex_near_one`.

## Formalization Notes

None for the statements in this module. (The Section 7 counterexample showing that omitting squares
on edge lengths in the Cayley--Menger matrix fails to detect non-realizability appears in
`SourceErrata.lean` using `det_borderMatrix5ConstBase` and `det_tetraCayleyMenger_constBase`.)
-/

public section

namespace Papers.arxiv_2312_01782

open Filter Set Topology

/-! ### Euclidean Realizability via Cayley--Menger Determinant (Section 7) -/

section CayleyMengerRealizability

/-- The $5 \times 5$ Cayley--Menger matrix of a tetrahedron on `Fin 4` with edge lengths
`l : Sym2 (Fin 4) → ℝ`, using squared inter-vertex distances `(l s(i, j)) ^ 2`. -/
def tetraCayleyMengerMatrix (l : Sym2 (Fin 4) → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦
    Fin.cases
      (Fin.cases 0 (fun _ ↦ 1) j)
      (fun i' ↦ Fin.cases 1 (fun j' ↦ if i' = j' then 0 else l s(i', j') ^ 2) j)
      i

/-- Definitional unfolding of `tetraCayleyMengerMatrix`. -/
lemma tetraCayleyMengerMatrix_def (l : Sym2 (Fin 4) → ℝ) :
    tetraCayleyMengerMatrix l = Matrix.of (fun i j ↦
      Fin.cases
        (Fin.cases 0 (fun _ ↦ 1) j)
        (fun i' ↦ Fin.cases 1 (fun j' ↦ if i' = j' then 0 else l s(i', j') ^ 2) j)
        i) := by
  rfl

/-- Bordered $5 \times 5$ symmetric matrix with zero diagonal, unit border, off-diagonal entry `b`
on the fourth-vertex row and column, and `1` on remaining off-diagonal entries. -/
def borderMatrix5ConstBase (b : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 0 else 1)
    else if j = 0 then 1
    else if i = j then 0
    else if i = 4 ∨ j = 4 then b else 1

/-- Definitional unfolding of `borderMatrix5ConstBase`. -/
lemma borderMatrix5ConstBase_def (b : ℝ) :
    borderMatrix5ConstBase b = Matrix.of (fun i j ↦
      if i = 0 then (if j = 0 then 0 else 1)
      else if j = 0 then 1
      else if i = j then 0
      else if i = 4 ∨ j = 4 then b else 1) := by
  rfl

private lemma fin4_succAbove_apply (p : Fin 4) (i : Fin 3) :
    p.succAbove i = ![1, 2, 3, 0, 2, 3, 0, 1, 3, 0, 1, 2] ⟨3 * p.1 + i.1, by omega⟩ := by
  fin_cases p <;> fin_cases i <;> rfl

private lemma fin5_succAbove_apply (p : Fin 5) (i : Fin 4) :
    p.succAbove i =
      ![1, 2, 3, 4, 0, 2, 3, 4, 0, 1, 3, 4, 0, 1, 2, 4, 0, 1, 2, 3]
        ⟨4 * p.1 + i.1, by omega⟩ := by
  fin_cases p <;> fin_cases i <;> rfl

/-- Closed-form determinant of `borderMatrix5ConstBase b`: `(borderMatrix5ConstBase b).det =
6 * b - 2`. -/
theorem det_borderMatrix5ConstBase (b : ℝ) :
    (borderMatrix5ConstBase b).det = 6 * b - 2 := by
  rw [Matrix.det_succ_column_zero (n := 4)]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.det_succ_column_zero (n := 3),
    Matrix.det_fin_three, Matrix.submatrix_apply, fin4_succAbove_apply, fin5_succAbove_apply]
  simp only [borderMatrix5ConstBase, Matrix.of_apply, Fin.isValue]
  norm_num
  ring

/-- Closed-form Cayley--Menger determinant for a tetrahedron with unit base edges and apex edges
of length `b`: `(tetraCayleyMengerMatrix (fun e ↦ if (3 : Fin 4) ∈ e then b else 1)).det =
6 * b ^ 2 - 2`. -/
theorem det_tetraCayleyMenger_constBase (b : ℝ) :
    (tetraCayleyMengerMatrix (fun e ↦ if (3 : Fin 4) ∈ e then b else 1)).det = 6 * b ^ 2 - 2 := by
  have hmat : tetraCayleyMengerMatrix (fun e ↦ if (3 : Fin 4) ∈ e then b else 1) =
      borderMatrix5ConstBase (b ^ 2) := by
    ext i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · rfl
    · rfl
    · rfl
    · simp only [tetraCayleyMengerMatrix_def, borderMatrix5ConstBase_def, Matrix.of_apply,
        Fin.cases_succ]
      fin_cases i' <;> fin_cases j' <;> simp
  rw [hmat, det_borderMatrix5ConstBase]

private def fin5BorderEquiv : Fin 5 ≃ Fin 5 where
  toFun := Fin.cases (Fin.last 4) (fun i ↦ i.castSucc)
  invFun := Fin.lastCases 0 (fun i ↦ i.succ)
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- For any nondegenerate Euclidean tetrahedron `s` in an affine inner product space,
`tetraCayleyMengerMatrix` with edge lengths `dist (s.points i) (s.points j)` has the same
determinant as `s.cayleyMengerDet = 288 * s.volume ^ 2`. -/
theorem tetraCayleyMengerMatrix_det_eq_simplex {V P : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    (s : Affine.Simplex ℝ P 3) (l : Sym2 (Fin 4) → ℝ)
    (hl : ∀ i j : Fin 4, i ≠ j → l s(i, j) = dist (s.points i) (s.points j)) :
    (tetraCayleyMengerMatrix l).det = s.cayleyMengerDet := by
  have hmat : tetraCayleyMengerMatrix l =
      s.cayleyMengerMatrix.submatrix fin5BorderEquiv fin5BorderEquiv := by
    ext i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp only [tetraCayleyMengerMatrix, Matrix.of_apply, Fin.cases_zero, Matrix.submatrix_apply,
        fin5BorderEquiv, Equiv.coe_fn_mk]
      exact (Affine.Simplex.cayleyMengerMatrix_last_last s).symm
    · simp only [tetraCayleyMengerMatrix, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
        Matrix.submatrix_apply, fin5BorderEquiv, Equiv.coe_fn_mk]
      exact (Affine.Simplex.cayleyMengerMatrix_last_castSucc s j').symm
    · simp only [tetraCayleyMengerMatrix, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
        Matrix.submatrix_apply, fin5BorderEquiv, Equiv.coe_fn_mk]
      exact (Affine.Simplex.cayleyMengerMatrix_castSucc_last s i').symm
    · by_cases hij : i' = j'
      · subst hij
        simp only [tetraCayleyMengerMatrix, Matrix.of_apply, Fin.cases_succ, ↓reduceIte,
          Matrix.submatrix_apply, fin5BorderEquiv, Equiv.coe_fn_mk]
        exact (Affine.Simplex.cayleyMengerMatrix_castSucc_self s i').symm
      · simp [tetraCayleyMengerMatrix, fin5BorderEquiv, hij, hl i' j' hij,
          Affine.Simplex.cayleyMengerMatrix_castSucc_castSucc]
  rw [hmat, Matrix.det_submatrix_equiv_self, Affine.Simplex.cayleyMengerDet_def]

/-- Vertices of a concrete unit-edge regular tetrahedron in $\mathbb{R}^3$. -/
noncomputable def regularTetrahedronVertices : Fin 4 → EuclideanSpace ℝ (Fin 3)
  | 0 => 0
  | 1 => WithLp.toLp 2 ![0, (Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹]
  | 2 => WithLp.toLp 2 ![(Real.sqrt 2)⁻¹, 0, (Real.sqrt 2)⁻¹]
  | 3 => WithLp.toLp 2 ![(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹, 0]

private lemma linearIndependent_regularTetrahedronVertices :
    LinearIndependent ℝ
      (fun i : Fin 3 ↦ regularTetrahedronVertices i.succ - regularTetrahedronVertices 0) := by
  refine Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_
  have hc : (Real.sqrt 2)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hg
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hg
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hg
  simp only [Fin.sum_univ_three, regularTetrahedronVertices, sub_zero, PiLp.add_apply,
    PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, Fin.isValue] at h0 h1 h2
  norm_num at h0 h1 h2
  have hs0 : g 1 + g 2 = 0 := mul_right_cancel₀ hc (by linarith)
  have hs1 : g 0 + g 2 = 0 := mul_right_cancel₀ hc (by linarith)
  have hs2 : g 0 + g 1 = 0 := mul_right_cancel₀ hc (by linarith)
  fin_cases i <;> (dsimp; linarith)

/-- Concrete unit-edge regular tetrahedron simplex in $\mathbb{R}^3$. -/
noncomputable def regularTetrahedronSimplex : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3 :=
  Affine.Simplex.ofLinearIndependentSubZero regularTetrahedronVertices
    linearIndependent_regularTetrahedronVertices

/-- Every pair of distinct vertices in `regularTetrahedronSimplex` has Euclidean distance `1`. -/
theorem regularTetrahedronSimplex_dist {i j : Fin 4} (hij : i ≠ j) :
    dist (regularTetrahedronSimplex.points i) (regularTetrahedronSimplex.points j) = 1 := by
  change dist (regularTetrahedronVertices i) (regularTetrahedronVertices j) = 1
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hij
    | (simp [regularTetrahedronVertices]; ring_nf)

private lemma tetraCayleyMengerMatrix_det_eq_cayleyMengerDetFinset (l : Sym2 (Fin 4) → ℝ) :
    (tetraCayleyMengerMatrix l).det =
      PaperLib.EuclideanGeometry.cayleyMengerDetFinset
        (fun i j : Fin 4 ↦ if i = j then 0 else l s(i, j)) Finset.univ := by
  let ρ : Fin 4 → Fin 4 → ℝ := fun i j ↦ if i = j then 0 else l s(i, j)
  let e_univ : Fin 4 ≃ ↥(Finset.univ : Finset (Fin 4)) :=
    { toFun := fun i ↦ ⟨i, Finset.mem_univ i⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e_opt : Fin 5 ≃ Option (Fin 4) :=
    { toFun := Fin.cases none some
      invFun := Option.rec 0 Fin.succ
      left_inv := fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
      right_inv := fun a ↦ Option.rec rfl (fun _ ↦ rfl) a }
  change (tetraCayleyMengerMatrix l).det =
    PaperLib.EuclideanGeometry.cayleyMengerDetFinset ρ Finset.univ
  rw [PaperLib.EuclideanGeometry.cayleyMengerDetFinset_def,
    ← PaperLib.EuclideanGeometry.abstractCayleyMengerDet_comp_equiv _ e_univ]
  change (tetraCayleyMengerMatrix l).det =
    PaperLib.EuclideanGeometry.abstractCayleyMengerDet (fun i j : Fin 4 ↦ ρ i j ^ 2)
  rw [PaperLib.EuclideanGeometry.abstractCayleyMengerDet_def]
  have hsub : (PaperLib.EuclideanGeometry.abstractCayleyMengerMatrix
      (fun i j : Fin 4 ↦ ρ i j ^ 2)).submatrix e_opt e_opt = tetraCayleyMengerMatrix l := by
    ext i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp [e_opt, tetraCayleyMengerMatrix]
    · simp [e_opt, tetraCayleyMengerMatrix]
    · simp [e_opt, tetraCayleyMengerMatrix]
    · by_cases hij : i' = j'
      · subst hij; simp [e_opt, tetraCayleyMengerMatrix]
      · simp [e_opt, tetraCayleyMengerMatrix, ρ, hij]
  rw [← hsub, Matrix.det_submatrix_equiv_self]

private lemma cayleyMengerDetFinset_triple_eq_neg_four_triHeronSq (l : Sym2 (Fin 4) → ℝ)
    {a b c : Fin 4} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    PaperLib.EuclideanGeometry.cayleyMengerDetFinset
        (fun i j : Fin 4 ↦ if i = j then 0 else l s(i, j)) {a, b, c} =
      -4 * triHeronSq (l s(a, b)) (l s(a, c)) (l s(b, c)) := by
  let ρ : Fin 4 → Fin 4 → ℝ := fun i j ↦ if i = j then 0 else l s(i, j)
  let e : Fin 3 ≃ ↥({a, b, c} : Finset (Fin 4)) :=
    { toFun := ![⟨a, by simp⟩, ⟨b, by simp⟩, ⟨c, by simp⟩]
      invFun := fun x ↦ if x.1 = a then 0 else if x.1 = b then 1 else 2
      left_inv := fun i ↦ by fin_cases i <;> simp [hab.symm, hac.symm, hbc.symm]
      right_inv := fun x ↦ by
        by_cases hxa : x.1 = a
        · exact Subtype.ext (by simp [hxa])
        · by_cases hxb : x.1 = b
          · exact Subtype.ext (by simp [hxb, hab.symm])
          · have hxc : x.1 = c := by
              rcases Finset.mem_insert.mp x.2 with h | h
              · exact absurd h hxa
              · rcases Finset.mem_insert.mp h with h | h
                · exact absurd h hxb
                · exact Finset.mem_singleton.mp h
            exact Subtype.ext (by simp [hxc, hac.symm, hbc.symm]) }
  let e₂ : Fin 2 ≃ {i : Fin 3 // i ≠ 0} :=
    { toFun := Fin.cases ⟨1, by decide⟩ (fun _ ↦ ⟨2, by decide⟩)
      invFun := fun i ↦ if i.1 = 1 then 0 else 1
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun ⟨i, hi⟩ ↦ by
        fin_cases i
        · exact absurd rfl hi
        · rfl
        · rfl }
  let z₃ : Fin 3 → Fin 3 → ℝ := fun i j ↦ ρ (e i).1 (e j).1 ^ 2
  have hz₃_diag : ∀ i, z₃ i i = 0 := fun i ↦ by simp [z₃, ρ]
  have hz₃_symm : ∀ i j, z₃ i j = z₃ j i := fun i j ↦ by
    dsimp only [z₃, ρ]
    by_cases h : (e i).1 = (e j).1
    · simp [h]
    · have h' : (e j).1 ≠ (e i).1 := Ne.symm h
      simp [h, h', @Sym2.eq_swap _ (e i).1 (e j).1]
  have hcm := PaperLib.EuclideanGeometry.abstractCayleyMengerDet_eq_centeredGramMatrix_det
    hz₃_diag hz₃_symm 0 (k := 2) (by simp)
  rw [PaperLib.EuclideanGeometry.cayleyMengerDetFinset_def,
    ← PaperLib.EuclideanGeometry.abstractCayleyMengerDet_comp_equiv _ e]
  change PaperLib.EuclideanGeometry.abstractCayleyMengerDet z₃ = _
  rw [hcm, ← Matrix.det_submatrix_equiv_self e₂, Matrix.det_fin_two]
  have he₂0 : (e₂ 0).1 = 1 := rfl
  have he₂1 : (e₂ 1).1 = 2 := rfl
  have h01 : z₃ 0 1 = l s(a, b) ^ 2 := by change ρ a b ^ 2 = _; simp [ρ, hab]
  have h02 : z₃ 0 2 = l s(a, c) ^ 2 := by change ρ a c ^ 2 = _; simp [ρ, hac]
  have h12 : z₃ 1 2 = l s(b, c) ^ 2 := by change ρ b c ^ 2 = _; simp [ρ, hbc]
  have h21 : z₃ 2 1 = l s(b, c) ^ 2 := by rw [hz₃_symm, h12]
  simp only [Matrix.submatrix_apply, PaperLib.EuclideanGeometry.centeredGramMatrix_apply,
    he₂0, he₂1, h01, h02, h12, h21, hz₃_diag 1, hz₃_diag 2, triHeronSq_def]
  ring

private lemma strict_dist_triangle_of_simplex
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)
    {i j k : Fin 4} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    dist (s.points i) (s.points j) <
      dist (s.points j) (s.points k) + dist (s.points k) (s.points i) := by
  have hex_m : ∃ m : Fin 4, m ≠ i ∧ m ≠ j ∧ m ≠ k := by
    revert i j k hij hjk hik; decide
  obtain ⟨m, hm_prop⟩ := hex_m
  let t : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 2 := s.faceOpposite m
  have hex : ∀ y x : Fin 4, x ≠ y → ∃ a : Fin 3, y.succAbove a = x := by decide
  obtain ⟨ai, hai⟩ := hex m i hm_prop.1.symm
  obtain ⟨aj, haj⟩ := hex m j hm_prop.2.1.symm
  obtain ⟨ak, hak⟩ := hex m k hm_prop.2.2.symm
  have hai_pt : t.points ai = s.points i := by
    simp [t, Affine.Simplex.faceOpposite_point_eq_point_succAbove, hai]
  have haj_pt : t.points aj = s.points j := by
    simp [t, Affine.Simplex.faceOpposite_point_eq_point_succAbove, haj]
  have hak_pt : t.points ak = s.points k := by
    simp [t, Affine.Simplex.faceOpposite_point_eq_point_succAbove, hak]
  have haij : ai ≠ aj := fun h ↦ hij (hai ▸ haj ▸ congrArg m.succAbove h)
  have hajk : aj ≠ ak := fun h ↦ hjk (haj ▸ hak ▸ congrArg m.succAbove h)
  have haik : ai ≠ ak := fun h ↦ hik (hai ▸ hak ▸ congrArg m.succAbove h)
  have hdet_neg : t.cayleyMengerDet < 0 := by
    simpa [Affine.Simplex.cayleyMengerFaceMinor_eq_faceOpposite_det] using
      Affine.Simplex.cayleyMengerFaceMinor_neg s m
  let l₀ : Sym2 (Fin 4) → ℝ := fun e ↦
    Sym2.lift ⟨fun u v ↦ dist (s.points u) (s.points v), fun u v ↦ dist_comm _ _⟩ e
  let ρ : Fin 4 → Fin 4 → ℝ := fun u v ↦ if u = v then 0 else l₀ s(u, v)
  have hρ_dist : ∀ u v : Fin 4, ρ u v = dist (s.points u) (s.points v) := fun u v ↦ by
    dsimp [ρ, l₀]
    split_ifs with huv
    · subst huv; simp
    · rfl
  have hmap_face : (Finset.univ.map ⟨t.points, t.independent.injective⟩) =
      ({i, j, k} : Finset (Fin 4)).map ⟨s.points, s.independent.injective⟩ := by
    have hset : ({ai, aj, ak} : Finset (Fin 3)) = Finset.univ :=
      Finset.eq_univ_of_card _ (by
        rw [Finset.card_insert_of_notMem (by simp [haij, haik]), Finset.card_pair hajk]; rfl)
    rw [← hset]
    ext p
    simp [hai_pt, haj_pt, hak_pt]
  have hcm_eq :
      PaperLib.EuclideanGeometry.cayleyMengerDetFinset ρ {i, j, k} = t.cayleyMengerDet := by
    have h1 := PaperLib.EuclideanGeometry.cayleyMengerDetFinset_eq_cayleyMengerDet t
    rw [hmap_face, PaperLib.EuclideanGeometry.cayleyMengerDetFinset_map] at h1
    have hρ_eq : ρ = fun u v : Fin 4 ↦ dist (s.points u) (s.points v) :=
      funext fun u ↦ funext fun v ↦ hρ_dist u v
    rwa [hρ_eq]
  have hheron_pos : 0 < triHeronSq (l₀ s(i, j)) (l₀ s(i, k)) (l₀ s(j, k)) := by
    have h2 := cayleyMengerDetFinset_triple_eq_neg_four_triHeronSq l₀ hij hik hjk
    change PaperLib.EuclideanGeometry.cayleyMengerDetFinset ρ {i, j, k} = _ at h2
    linarith
  rw [triHeronSq_eq_mul] at hheron_pos
  have hl_ij : l₀ s(i, j) = dist (s.points i) (s.points j) := rfl
  have hl_jk : l₀ s(j, k) = dist (s.points j) (s.points k) := rfl
  have hl_ik : l₀ s(i, k) = dist (s.points k) (s.points i) := dist_comm (s.points i) (s.points k)
  rw [hl_ij, hl_jk, hl_ik] at hheron_pos
  rcases lt_or_eq_of_le (dist_triangle (s.points i) (s.points k) (s.points j)) with hlt | heq
  · linarith [dist_comm (s.points i) (s.points k), dist_comm (s.points k) (s.points j)]
  · exfalso
    have hzero : dist (s.points k) (s.points i) + dist (s.points j) (s.points k) -
        dist (s.points i) (s.points j) = 0 := by
      linarith [dist_comm (s.points i) (s.points k), dist_comm (s.points k) (s.points j)]
    rw [hzero] at hheron_pos
    norm_num at hheron_pos

/-- **Wirth--Dreiding / Menger Euclidean tetrahedron realizability theorem**:
an edge-length assignment `l : Sym2 (Fin 4) → ℝ` is realized by the inter-vertex Euclidean
distances of a nondegenerate 3-simplex `s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3` in
$\mathbb{R}^3$ if and only if `l` is a discrete metric on `DiscreteConformal.tetrahedronSurface`
(positive edge lengths satisfying all face strict triangle inequalities) and its $5 \times 5$
Cayley--Menger determinant `(tetraCayleyMengerMatrix l).det` is strictly positive. -/
theorem exists_tetrahedronSimplex_iff_cayleyMengerDet_pos (l : Sym2 (Fin 4) → ℝ) :
    (∃ s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3,
      ∀ i j : Fin 4, i ≠ j → dist (s.points i) (s.points j) = l s(i, j)) ↔
      IsDiscreteMetric DiscreteConformal.tetrahedronSurface l ∧
        0 < (tetraCayleyMengerMatrix l).det := by
  constructor
  · rintro ⟨s, hs⟩
    have hl_symm : ∀ i j : Fin 4, i ≠ j → l s(i, j) = dist (s.points i) (s.points j) :=
      fun i j hij ↦ (hs i j hij).symm
    have hpos : ∀ e ∈ DiscreteConformal.tetrahedronSurface.edges, 0 < l e := by
      intro e he
      induction e using Sym2.ind with
      | _ i j =>
        have hij : i ≠ j := DiscreteConformal.tetrahedronSurface.ne_of_mem_edges he
        rw [hl_symm i j hij]
        exact dist_pos.mpr (s.independent.injective.ne hij)
    have htri : ∀ f ∈ DiscreteConformal.tetrahedronSurface.faces,
        ∀ i ∈ f, ∀ j ∈ f, ∀ k ∈ f, i ≠ j → j ≠ k → i ≠ k →
          l s(i, j) < l s(j, k) + l s(k, i) := by
      intro _ _ i _ j _ k _ hij hjk hik
      rw [hl_symm i j hij, hl_symm j k hjk, hl_symm k i hik.symm]
      exact strict_dist_triangle_of_simplex s hij hjk hik
    refine ⟨isDiscreteMetric_iff.mpr ⟨hpos, htri⟩, ?_⟩
    rw [tetraCayleyMengerMatrix_det_eq_simplex s l hl_symm]
    exact Affine.Simplex.cayleyMengerDet_three_pos s
  · rintro ⟨hl, hdet⟩
    let ρ : Fin 4 → Fin 4 → ℝ := fun i j ↦ if i = j then 0 else l s(i, j)
    have hmem_edge : ∀ i j : Fin 4, i ≠ j → s(i, j) ∈ DiscreteConformal.tetrahedronSurface.edges :=
      by decide
    have hmem_face : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
        ({a, b, c} : Finset (Fin 4)) ∈ DiscreteConformal.tetrahedronSurface.faces := by
      intro a b c hab hac hbc; revert a b c hab hac hbc; decide
    have hρ : Metric.IsSemimetric ρ := by
      rw [Metric.isSemimetric_iff]
      refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
      · dsimp [ρ]; split_ifs with hij
        · exact le_rfl
        · exact (hl.edge_pos (hmem_edge i j hij)).le
      · dsimp [ρ]; split_ifs with hij
        · simp [hij]
        · exact ⟨fun h0 ↦ absurd h0 (hl.edge_pos (hmem_edge i j hij)).ne', fun h ↦ absurd h hij⟩
      · dsimp [ρ]
        by_cases hij : i = j
        · simp [hij]
        · have hji : j ≠ i := Ne.symm hij
          simp [hij, hji, @Sym2.eq_swap _ i j]
    have hdet_univ : 0 < (-1 : ℝ) ^ (3 + 1) *
        PaperLib.EuclideanGeometry.cayleyMengerDetFinset ρ Finset.univ := by
      rw [← tetraCayleyMengerMatrix_det_eq_cayleyMengerDetFinset l]
      norm_num
      exact hdet
    have hminor : ∀ s : Finset (Fin 4), s.card ≤ 3 + 1 →
        0 ≤ (-1 : ℝ) ^ s.card * PaperLib.EuclideanGeometry.cayleyMengerDetFinset ρ s := by
      intro s hs
      interval_cases hcard : s.card
      · rw [Finset.card_eq_zero.mp hcard,
          PaperLib.EuclideanGeometry.cayleyMengerDetFinset_empty]
        norm_num
      · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
        subst hx; rw [PaperLib.EuclideanGeometry.cayleyMengerDetFinset_singleton]; norm_num
      · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hcard
        rw [PaperLib.EuclideanGeometry.cayleyMengerDetFinset_pair ρ hxy]
        have hp : 0 ≤ ρ x y ^ 2 + ρ y x ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
        linarith
      · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard
        rw [cayleyMengerDetFinset_triple_eq_neg_four_triHeronSq l hab hac hbc]
        have hf := hmem_face a b c hab hac hbc
        have ht1 : l s(a, b) < l s(a, c) + l s(b, c) := by
          have h := hl.tri_ineq hf (i := a) (j := b) (k := c)
            (by simp) (by simp) (by simp) hab hbc hac
          rw [@Sym2.eq_swap _ c a] at h; linarith
        have ht2 : l s(a, c) < l s(b, c) + l s(a, b) := by
          have h := hl.tri_ineq hf (i := a) (j := c) (k := b)
            (by simp) (by simp) (by simp) hac hbc.symm hab
          rw [@Sym2.eq_swap _ c b, @Sym2.eq_swap _ b a] at h; linarith
        have ht3 : l s(b, c) < l s(a, b) + l s(a, c) := by
          have h := hl.tri_ineq hf (i := b) (j := c) (k := a)
            (by simp) (by simp) (by simp) hbc hac.symm hab.symm
          rw [@Sym2.eq_swap _ c a] at h; linarith
        have hheron := triHeronSq_pos
          (hl.edge_pos (hmem_edge a b hab))
          (hl.edge_pos (hmem_edge a c hac))
          (hl.edge_pos (hmem_edge b c hbc))
          ht1 ht2 ht3
        linarith
      · have huniv : s = Finset.univ := Finset.eq_univ_of_card s (by simpa using hcard)
        subst huniv
        exact hdet_univ.le
    have hsimplex : ∃ s₀ : Finset (Fin 4), s₀.card = 3 + 1 ∧
        0 < (-1 : ℝ) ^ (3 + 1) * PaperLib.EuclideanGeometry.cayleyMengerDetFinset ρ s₀ :=
      ⟨Finset.univ, by decide, hdet_univ⟩
    have hflat : ∀ s : Finset (Fin 4), s.card = 3 + 2 ∨ s.card = 3 + 3 →
        PaperLib.EuclideanGeometry.cayleyMengerDetFinset ρ s = 0 := by
      intro s hs
      have hle : s.card ≤ Fintype.card (Fin 4) := Finset.card_le_univ s
      rw [Fintype.card_fin] at hle; omega
    obtain ⟨f, hspan, hdist⟩ :=
      (PaperLib.EuclideanGeometry.exists_isometry_euclideanSpace_iff_cayleyMenger
        hρ (by decide : 1 ≤ 3)).mpr ⟨hminor, hsimplex, hflat⟩
    have hind : AffineIndependent ℝ f := by
      obtain ⟨t, ht_sub, ht_span, ht_ind⟩ :=
        exists_affineIndependent ℝ (EuclideanSpace ℝ (Fin 3)) (Set.range f)
      have ht_top : affineSpan ℝ t = ⊤ := ht_span.trans hspan
      have hvec_top : vectorSpan ℝ (Set.range ((↑) : t → EuclideanSpace ℝ (Fin 3))) = ⊤ := by
        rw [Subtype.range_coe]
        exact AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top
          ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) ht_top
      have hfd : FiniteDimensional ℝ
          (vectorSpan ℝ (Set.range ((↑) : t → EuclideanSpace ℝ (Fin 3)))) := by
        rw [hvec_top]; infer_instance
      let _ft : Fintype t := (finiteDimensional_iff_setFinite ℝ ht_ind).mp hfd |>.fintype
      have ht_card : Fintype.card t = 4 := by
        have h1 := (ht_ind.affineSpan_eq_top_iff_card_eq_finrank_add_one).mp (by simpa using ht_top)
        simpa [finrank_euclideanSpace_fin] using h1
      let _ : DecidableEq (EuclideanSpace ℝ (Fin 3)) := Classical.decEq _
      have hsub_fin : t.toFinset ⊆ Finset.univ.image f := by
        intro x hx
        obtain ⟨i, rfl⟩ := ht_sub (Set.mem_toFinset.mp hx)
        exact Finset.mem_image_of_mem f (Finset.mem_univ i)
      have hcard_range : (Finset.univ.image f).card = 4 := by
        have hle1 : 4 ≤ (Finset.univ.image f).card := by
          have hc : t.toFinset.card = 4 := (Set.toFinset_card t).trans ht_card
          have hle := Finset.card_le_card hsub_fin
          omega
        have hle2 : (Finset.univ.image f).card ≤ 4 :=
          (Finset.card_image_le).trans (by simp)
        omega
      have hinj : Function.Injective f := by
        have hbij := Finset.card_image_iff.mp
          (hcard_range.trans (by simp : 4 = (Finset.univ : Finset (Fin 4)).card))
        exact fun i j hij ↦ hbij (Finset.mem_univ i) (Finset.mem_univ j) hij
      have hrange_eq : Set.range f = t := by
        have heq_fin : t.toFinset = Finset.univ.image f :=
          Finset.eq_of_subset_of_card_le hsub_fin
            (by rw [hcard_range, Set.toFinset_card, ht_card])
        ext x
        simpa [Set.mem_toFinset] using (Finset.ext_iff.mp heq_fin x).symm
      let emb : Fin 4 ↪ t :=
        { toFun := fun i ↦ ⟨f i, hrange_eq ▸ Set.mem_range_self i⟩
          inj' := fun i j hij ↦ hinj (congrArg Subtype.val hij) }
      exact ht_ind.comp_embedding emb
    exact ⟨⟨f, hind⟩, fun i j hij ↦ by simpa [ρ, hij] using hdist i j⟩

/-- Exact Cayley--Menger determinant evaluation at uniform unit edge lengths: when
$l_{ij} \equiv 1$, the $5 \times 5$ Cayley--Menger determinant
`(tetraCayleyMengerMatrix (fun _ ↦ 1)).det` equals $4$. -/
theorem tetraCayleyMengerDet_const_one :
    (tetraCayleyMengerMatrix (fun _ ↦ 1)).det = 4 := by
  have heq : tetraCayleyMengerMatrix (fun _ ↦ 1) = borderMatrix5ConstBase 1 := by
    ext i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · rfl
    · rfl
    · rfl
    · simp only [tetraCayleyMengerMatrix, borderMatrix5ConstBase, Matrix.of_apply, Fin.cases_succ]
      fin_cases i' <;> fin_cases j' <;> simp
  rw [heq, det_borderMatrix5ConstBase]; norm_num

/-- Continuity-based persistence of Cayley--Menger positivity near uniform unit edge lengths: for
any family `l : ℝ → Sym2 (Fin 4) → ℝ` continuous at `0` on
`DiscreteConformal.tetrahedronSurface.edges` with `l 0 e = 1` on edges, strict positivity
`0 < (tetraCayleyMengerMatrix (l ε)).det` holds for all sufficiently small `ε`. -/
theorem tetraCayleyMengerDet_pos_near_one (l : ℝ → Sym2 (Fin 4) → ℝ)
    (hl_cont : ∀ e ∈ DiscreteConformal.tetrahedronSurface.edges, ContinuousAt (fun ε ↦ l ε e) 0)
    (hl0 : ∀ e ∈ DiscreteConformal.tetrahedronSurface.edges, l 0 e = 1) :
    ∀ᶠ ε : ℝ in 𝓝 0, 0 < (tetraCayleyMengerMatrix (l ε)).det := by
  have hmem_edge : ∀ i j : Fin 4, i ≠ j →
      s(i, j) ∈ DiscreteConformal.tetrahedronSurface.edges := by decide
  have hcont_mat : ContinuousAt (fun ε ↦ tetraCayleyMengerMatrix (l ε)) 0 := by
    refine continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦ ?_
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · exact continuousAt_const
    · exact continuousAt_const
    · exact continuousAt_const
    · by_cases hij : i' = j'
      · subst hij; simpa [tetraCayleyMengerMatrix] using continuousAt_const
      · simp only [tetraCayleyMengerMatrix, Matrix.of_apply, Fin.cases_succ, hij, ↓reduceIte]
        exact (hl_cont s(i', j') (hmem_edge i' j' hij)).pow 2
  have hcont_det : ContinuousAt (fun ε ↦ (tetraCayleyMengerMatrix (l ε)).det) 0 := by fun_prop
  have hmat0 : tetraCayleyMengerMatrix (l 0) = tetraCayleyMengerMatrix (fun _ ↦ 1) := by
    ext i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · rfl
    · rfl
    · rfl
    · by_cases hij : i' = j'
      · subst hij; simp [tetraCayleyMengerMatrix]
      · simp [tetraCayleyMengerMatrix, hij, hl0 s(i', j') (hmem_edge i' j' hij)]
  have hdet0 : (fun ε ↦ (tetraCayleyMengerMatrix (l ε)).det) 0 = 4 := by
    dsimp; rw [hmat0, tetraCayleyMengerDet_const_one]
  exact hcont_det.eventually (lt_mem_nhds (by rw [hdet0]; norm_num))

/-- Near uniform unit edge lengths `l 0 e = 1` on `DiscreteConformal.tetrahedronSurface.edges`,
any family continuous at `0` on `DiscreteConformal.tetrahedronSurface.edges` remains both a
discrete metric on `DiscreteConformal.tetrahedronSurface` and Cayley--Menger positive. -/
theorem realizable_tetrahedron_near_one (l : ℝ → Sym2 (Fin 4) → ℝ)
    (hl_cont : ∀ e ∈ DiscreteConformal.tetrahedronSurface.edges, ContinuousAt (fun ε ↦ l ε e) 0)
    (hl0 : ∀ e ∈ DiscreteConformal.tetrahedronSurface.edges, l 0 e = 1) :
    ∀ᶠ ε : ℝ in 𝓝 0,
      IsDiscreteMetric DiscreteConformal.tetrahedronSurface (l ε) ∧
        0 < (tetraCayleyMengerMatrix (l ε)).det := by
  let l' : ℝ → Sym2 (Fin 4) → ℝ := fun ε e ↦
    if e ∈ DiscreteConformal.tetrahedronSurface.edges then l ε e else 1
  have hcont : ContinuousAt l' 0 := continuousAt_pi.mpr fun e ↦ by
    by_cases he : e ∈ DiscreteConformal.tetrahedronSurface.edges
    · simp only [l', he, ↓reduceIte]; exact hl_cont e he
    · simp only [l', he, ↓reduceIte]; exact continuousAt_const
  have hl'0_eq : l' 0 = fun _ ↦ 1 := by
    ext e
    by_cases he : e ∈ DiscreteConformal.tetrahedronSurface.edges
    · simp [l', he, hl0 e he]
    · simp [l', he]
  have hl'0_met : IsDiscreteMetric DiscreteConformal.tetrahedronSurface (l' 0) :=
    hl'0_eq ▸ isDiscreteMetric_const DiscreteConformal.tetrahedronSurface zero_lt_one
  have hev_met : ∀ᶠ ε : ℝ in 𝓝 0,
      IsDiscreteMetric DiscreteConformal.tetrahedronSurface (l ε) := by
    refine (hcont.eventually ((isOpen_isDiscreteMetric _).mem_nhds hl'0_met)).mono fun ε hε ↦ ?_
    rw [isDiscreteMetric_iff] at hε ⊢
    refine ⟨fun e he ↦ by simpa [l', he] using hε.1 e he,
      fun f hf i hi j hj k hk hij hjk hik ↦ ?_⟩
    have htri := hε.2 f hf i hi j hj k hk hij hjk hik
    simpa [l', DiscreteConformal.tetrahedronSurface.edge_mem_of_face f hf i hi j hj hij,
      DiscreteConformal.tetrahedronSurface.edge_mem_of_face f hf j hj k hk hjk,
      DiscreteConformal.tetrahedronSurface.edge_mem_of_face f hf k hk i hi hik.symm] using htri
  exact hev_met.and (tetraCayleyMengerDet_pos_near_one l hl_cont hl0)

/-- Local Euclidean tetrahedron realization near uniform unit edge lengths: for any family
`l : ℝ → Sym2 (Fin 4) → ℝ` continuous at `0` on `DiscreteConformal.tetrahedronSurface.edges`
with `l 0 e = 1` on edges, all sufficiently small variations `l ε` are realized as nondegenerate
Euclidean tetrahedra `Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3` in $\mathbb{R}^3$. -/
theorem realizable_tetrahedronSimplex_near_one (l : ℝ → Sym2 (Fin 4) → ℝ)
    (hl_cont : ∀ e ∈ DiscreteConformal.tetrahedronSurface.edges, ContinuousAt (fun ε ↦ l ε e) 0)
    (hl0 : ∀ e ∈ DiscreteConformal.tetrahedronSurface.edges, l 0 e = 1) :
    ∀ᶠ ε : ℝ in 𝓝 0,
      ∃ s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3,
        ∀ i j : Fin 4, i ≠ j → dist (s.points i) (s.points j) = l ε s(i, j) :=
  (realizable_tetrahedron_near_one l hl_cont hl0).mono fun ε hε ↦
    (exists_tetrahedronSimplex_iff_cayleyMengerDet_pos (l ε)).mpr hε

end CayleyMengerRealizability

end Papers.arxiv_2312_01782
