module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommaso Flaminio, Sara Ugolini, "Encoding
   de Finetti's coherence within Lukasiewicz logic and MV-algebras", arXiv:2303.06963,
   https://arxiv.org/abs/2303.06963. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Star
public import Papers.arxiv_2303_06963.FareyUnimodular

import PaperLib.Topology.Maps.ClosedCover
import Mathlib.LinearAlgebra.Matrix.Adjugate
import TauCeti.Analysis.Convex.SimplicialComplex.Carrier

/-!
# Section 5.1: Cabrer–Mundici Projectivity Theorems

Formalizes the Cabrer–Mundici projectivity characterizations stated in Theorem 5.2 of Flaminio and
Ugolini (*Encoding de Finetti's coherence within Łukasiewicz logic and MV-algebras*,
`arXiv:2303.06963`):
- `thmCabMund1`: a finitely generated MV-algebra `A` is projective iff `A ≃_MV Free(n) / P` for
  some `ℤ`-retract `P ⊆ [0, 1]^n`.
- `isZRetract_of_starConvex_booleanPole` and `thmCabMund2`: every star-shaped rational polyhedron
  `P ⊆ [0, 1]^n` with a Boolean pole `p ∈ {0, 1}^n` is a `ℤ`-retract, and `Free(n) / P` is a
  projective MV-algebra, proved by piecewise-linear vertex interpolation on the unimodular full
  rational triangulation from `FareyUnimodular`.

## Main declarations

- `Papers.arxiv_2303_06963.cubeToReal`
- `Papers.arxiv_2303_06963.thmCabMund1`
- `Papers.arxiv_2303_06963.isZRetract_of_starConvex_booleanPole`
- `Papers.arxiv_2303_06963.thmCabMund2`
- `Papers.arxiv_2303_06963.thmCabMund2_witness_lshape`

## Source correspondence

- Section 5.1 preliminaries (a)–(c) (`main.tex:833-841`) — `ℤ`-retracts, `ℤ`-homeomorphisms, and
  star-shaped subsets (`cubeToReal`, `StarConvex`)
- Theorem 5.2 (1) (, `main.tex:844-845`) — `thmCabMund1`
- Theorem 5.2 (2) (, `main.tex:844, 847-848`) —
  `isZRetract_of_starConvex_booleanPole`, `thmCabMund2`, `thmCabMund2_witness_lshape`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_06963

section CabrerMundici

open Geometry McNaughton

/-- Real unit-cube image `(unitCubeEquiv '' P) : Set (Fin n → ℝ)` of a unit-cube subset
`P : Set (Fin n → unitInterval)`. -/
def cubeToReal {n : ℕ} (P : Set (Fin n → unitInterval)) : Set (Fin n → ℝ) :=
  (fun x : Fin n → unitInterval ↦ (unitCubeEquiv x : Fin n → ℝ)) '' P

/-- Definitional unfolding of `cubeToReal`. -/
theorem cubeToReal_def {n : ℕ} (P : Set (Fin n → unitInterval)) :
    cubeToReal P = (fun x : Fin n → unitInterval ↦ (unitCubeEquiv x : Fin n → ℝ)) '' P := rfl

@[simp] theorem mem_cubeToReal_iff {n : ℕ} {P : Set (Fin n → unitInterval)}
    {x : Fin n → unitInterval} :
    (fun i ↦ (x i : ℝ)) ∈ cubeToReal P ↔ x ∈ P := by
  refine ⟨?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
  rintro ⟨y, hy, hyx⟩
  have hxy : y = x := funext fun i ↦ Subtype.ext (congrFun hyx i)
  exact hxy ▸ hy

/-- A finitely generated MV-algebra `A` is projective if and only if `A` is MV-isomorphic to
`Free(n) / P` for some `ℤ`-retract `P ⊆ [0, 1]^n`. -/
theorem thmCabMund1 {A : Type*} [MVAlgebra A]
    (hfg : ∃ (n : ℕ) (π : MVHom (MVAlgebra.FreeMVAlgebra (Fin n)) A), Function.Surjective π) :
    MVAlgebra.IsProjectiveMV A ↔ ∃ (n : ℕ) (P : Set (Fin n → unitInterval)),
      IsZRetract P ∧ Nonempty (MVEquiv A (MVAlgebra.FreeMVAlgebra.polyFilter P).Quotient) :=
  MVAlgebra.isProjectiveMV_iff_mvEquiv_polyQuotient_isZRetract hfg

private lemma evalReal_finset_sum_smul {n : ℕ} (h : IntAffineForm n) (s : Finset (Fin n → ℝ))
    (w : (Fin n → ℝ) → ℝ) (hw1 : ∑ y ∈ s, w y = 1) :
    h.evalReal (∑ y ∈ s, w y • y) = ∑ y ∈ s, w y * h.evalReal y := by
  simp only [IntAffineForm.evalReal_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hsum : ∑ i : Fin n, (h.coeffs i : ℝ) * ∑ y ∈ s, w y * y i =
      ∑ y ∈ s, w y * ∑ i : Fin n, (h.coeffs i : ℝ) * y i := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum]
  symm
  calc ∑ y ∈ s, w y * ((h.const : ℝ) + ∑ i : Fin n, (h.coeffs i : ℝ) * y i)
      = ∑ y ∈ s, (w y * (h.const : ℝ) + w y * ∑ i : Fin n, (h.coeffs i : ℝ) * y i) :=
          Finset.sum_congr rfl fun y _ ↦ mul_add _ _ _
    _ = (∑ y ∈ s, w y) * (h.const : ℝ) + ∑ y ∈ s, w y * ∑ i : Fin n, (h.coeffs i : ℝ) * y i := by
          rw [Finset.sum_add_distrib, Finset.sum_mul]
    _ = (h.const : ℝ) + ∑ y ∈ s, w y * ∑ i : Fin n, (h.coeffs i : ℝ) * y i := by
          rw [hw1, one_mul]

private lemma exists_intAffineForm_of_unimodular_simplex {n : ℕ}
    {σ : Finset (Fin n → ℝ)} (hcard : σ.card = n + 1)
    (hrat : ∀ v ∈ σ, v ∈ Set.range (ratToRealVec (n := n)))
    (hdet1 : simplexDet σ = 1) (PReal : Set (Fin n → ℝ)) [DecidablePred (· ∈ PReal)]
    {pReal : Fin n → ℝ} (hpBool : ∀ k : Fin n, pReal k = 0 ∨ pReal k = 1) (j : Fin n) :
    ∃ h : IntAffineForm n, ∀ v ∈ σ, h.evalReal v = (if v ∈ PReal then v else pReal) j := by
  classical
  let e : Fin (n + 1) ≃ σ := (σ.equivFin.trans (finCongr hcard)).symm
  let u : Fin (n + 1) → Fin n → ℚ := fun i ↦ (hrat (e i).1 (e i).2).choose
  have hu_spec (i : Fin (n + 1)) : ratToRealVec (u i) = (e i).1 :=
    (hrat (e i).1 (e i).2).choose_spec
  have hu_inj : Function.Injective u := fun a b hab ↦
    e.injective (Subtype.ext ((hu_spec a).symm.trans (hab ▸ hu_spec b)))
  have hσ_eq : Finset.univ.image (ratToRealVec ∘ u) = σ := by
    ext v; simp only [Finset.mem_image, Finset.mem_univ, Function.comp_apply, true_and]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ hu_spec i ▸ (e i).2, fun hv ↦ ⟨e.symm ⟨v, hv⟩, by
      rw [hu_spec]; simp⟩⟩
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := Matrix.of fun i k ↦ homogVec (u i) k
  have hM_abs : M.det.natAbs = 1 := by
    rw [← simplexDet_eq_natAbs_det hu_inj, hσ_eq]; exact hdet1
  have hM_sq : M.det * M.det = 1 := by
    have hpm : M.det = 1 ∨ M.det = -1 := by omega
    rcases hpm with h | h <;> simp [h]
  let b : Fin (n + 1) → ℤ := fun i ↦
    if ratToRealVec (u i) ∈ PReal then homogVec (u i) j.castSucc
    else if pReal j = 1 then homogVec (u i) (Fin.last n) else 0
  let c : Fin (n + 1) → ℤ := M.det • M.adjugate.mulVec b
  have hMc (i : Fin (n + 1)) : M.mulVec c i = b i := by
    have hvec : M.mulVec c = b := by
      dsimp only [c]
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
        Matrix.one_mulVec, smul_smul, hM_sq, one_smul]
    exact congrFun hvec i
  refine ⟨⟨c (Fin.last n), fun k ↦ c k.castSucc⟩, fun v hv ↦ ?_⟩
  let i : Fin (n + 1) := e.symm ⟨v, hv⟩
  have hvi : ratToRealVec (u i) = v := by rw [hu_spec i]; simp [i]
  have hMc_i := congrArg (Int.cast (R := ℝ)) (hMc i)
  have hsum_cast : (M.mulVec c i : ℝ) =
      ∑ k : Fin n, (homogVec (u i) k.castSucc : ℝ) * (c k.castSucc : ℝ) +
        (homogVec (u i) (Fin.last n) : ℝ) * (c (Fin.last n) : ℝ) := by
    have h0 : M.mulVec c i = ∑ k : Fin (n + 1), homogVec (u i) k * c k := rfl
    rw [h0, Fin.sum_univ_castSucc]
    push_cast; rfl
  have hb_real : (b i : ℝ) =
      (homogVec (u i) (Fin.last n) : ℝ) * ((if v ∈ PReal then v else pReal) j) := by
    dsimp only [b]; rw [hvi]
    split_ifs with hvP hp1
    · have hdiv := congrArg (Rat.cast (K := ℝ)) (homogVec_castSucc_div (u i) j)
      push_cast at hdiv
      have hne : (homogVec (u i) (Fin.last n) : ℝ) ≠ 0 :=
        (Int.cast_pos.mpr (homogVec_last_pos (u i))).ne'
      rw [div_eq_iff hne] at hdiv
      have hvk : (u i j : ℝ) = v j := by rw [← hvi, ratToRealVec_apply]
      rw [← hvk, hdiv, mul_comm]
    · simp [hp1]
    · have hp0 : pReal j = 0 := (hpBool j).resolve_right hp1
      simp [hp0]
  have hcoord (k : Fin n) :
      (homogVec (u i) k.castSucc : ℝ) = (homogVec (u i) (Fin.last n) : ℝ) * v k := by
    have hdiv := congrArg (Rat.cast (K := ℝ)) (homogVec_castSucc_div (u i) k)
    push_cast at hdiv
    have hne : (homogVec (u i) (Fin.last n) : ℝ) ≠ 0 :=
      (Int.cast_pos.mpr (homogVec_last_pos (u i))).ne'
    rw [div_eq_iff hne] at hdiv
    have hvk : (u i k : ℝ) = v k := by rw [← hvi, ratToRealVec_apply]
    rw [hvk] at hdiv
    rw [hdiv, mul_comm]
  rw [hsum_cast, hb_real] at hMc_i
  have hfac : (homogVec (u i) (Fin.last n) : ℝ) *
      ({ const := c (Fin.last n), coeffs := fun k ↦ c k.castSucc } : IntAffineForm n).evalReal v =
      (homogVec (u i) (Fin.last n) : ℝ) * ((if v ∈ PReal then v else pReal) j) := by
    rw [← hMc_i]
    simp only [IntAffineForm.evalReal_def]
    simp_rw [hcoord, mul_add, Finset.mul_sum]
    have hs : ∑ k : Fin n, (homogVec (u i) (Fin.last n) : ℝ) * ((c k.castSucc : ℝ) * v k) =
        ∑ k : Fin n, (homogVec (u i) (Fin.last n) : ℝ) * v k * (c k.castSucc : ℝ) :=
      Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hs]; ring
  exact mul_left_cancel₀ (Int.cast_pos.mpr (homogVec_last_pos (u i))).ne' hfac

/-- Every star-shaped rational polyhedron `P ⊆ [0, 1]^n` with a Boolean pole `p ∈ {0, 1}^n` is
a `ℤ`-retract of `[0, 1]^n`. -/
theorem isZRetract_of_starConvex_booleanPole {n : ℕ} {P : Set (Fin n → unitInterval)}
    (hP_poly : IsRationalPolyhedronCube n P) {pCube : Fin n → unitInterval} (hpCube : pCube ∈ P)
    (hpBool : ∀ j : Fin n, pCube j = MVAlgebra.mvZero ∨ pCube j = MVAlgebra.mvOne)
    (hstar : StarConvex ℝ (fun j ↦ (pCube j : ℝ)) (cubeToReal P)) :
    IsZRetract P := by
  classical
  let PReal : Set (Fin n → ℝ) := cubeToReal P
  let pReal : Fin n → ℝ := fun j ↦ (pCube j : ℝ)
  have hpReal_mem : pReal ∈ PReal := mem_cubeToReal_iff.mpr hpCube
  have hpReal_bool : ∀ j : Fin n, pReal j = 0 ∨ pReal j = 1 := fun j ↦
    (hpBool j).elim (fun h0 ↦ Or.inl (by simp [pReal, h0, coe_mvZero_icc]))
      (fun h1 ↦ Or.inr (by simp [pReal, h1, coe_mvOne_icc]))
  have hpReal_cube : pReal ∈ unitCube n := fun j ↦ (pCube j).2
  have hPReal_cube : PReal ⊆ unitCube n := by
    rintro _ ⟨x, _, rfl⟩ j; exact (x j).2
  have hPReal_poly : IsRationalPolyhedron n PReal := isRationalPolyhedronCube_iff.mp hP_poly
  obtain ⟨C, hC_eq⟩ := isRationalPolyhedron_iff_exists_finset_polyhedronOfForms.mp hPReal_poly
  obtain ⟨L, hL_fin, hL_space, hL_rat, hL_pure, hL_det1, -, hL_full⟩ :=
    exists_unimodular_full_rat_subdivision (fun S : C ↦ S.1)
  have hUnion_eq : (⋃ S ∈ (Set.univ : Set C), PolyhedronOfForms S.1) = PReal := by
    rw [hC_eq]; ext x
    simp only [Set.mem_iUnion, Set.mem_univ, true_and, Subtype.exists, exists_prop]
  obtain ⟨hL_full_face, hL_full_cov⟩ := hL_full (Set.univ : Set C)
  rw [hUnion_eq] at hL_full_face hL_full_cov
  let F : Finset (Finset (Fin n → ℝ)) := hL_fin.toFinset.filter fun σ ↦ σ.card = n + 1
  have mem_F {σ : Finset (Fin n → ℝ)} : σ ∈ F ↔ σ ∈ L.faces ∧ σ.card = n + 1 := by simp [F]
  have hF_cov : ∀ x ∈ unitCube n, ∃ σ ∈ F, x ∈ convexHull ℝ (σ : Set (Fin n → ℝ)) := by
    intro x hx
    have hxL : x ∈ L.space := hL_space.symm ▸ hx
    rw [SimplicialComplex.mem_space_iff] at hxL
    obtain ⟨τ, hτ, hxτ⟩ := hxL
    obtain ⟨σ, hσ, hτσ, hσ_card⟩ := hL_pure τ hτ
    exact ⟨σ, mem_F.mpr ⟨hσ, hσ_card⟩, convexHull_mono (Finset.coe_subset.mpr hτσ) hxτ⟩
  have hF_form : ∀ (σ : Finset (Fin n → ℝ)) (hσ : σ ∈ F) (j : Fin n),
      ∃ h : IntAffineForm n, ∀ v ∈ σ, h.evalReal v = (if v ∈ PReal then v else pReal) j := by
    intro σ hσ j
    obtain ⟨hσ_faces, hσ_card⟩ := mem_F.mp hσ
    have hσ_rat : ∀ v ∈ σ, v ∈ Set.range (ratToRealVec (n := n)) := fun v hv ↦
      hL_rat (L.down_closed hσ_faces (Finset.singleton_subset_iff.mpr hv)
        (Finset.singleton_nonempty v))
    exact exists_intAffineForm_of_unimodular_simplex hσ_card hσ_rat
      (hL_det1 σ hσ_faces hσ_card) PReal hpReal_bool j
  let hOf (σ : Finset (Fin n → ℝ)) (j : Fin n) : IntAffineForm n :=
    if h : σ ∈ F then (hF_form σ h j).choose else IntAffineForm.zero
  have hhOf_spec {σ : Finset (Fin n → ℝ)} (hσ : σ ∈ F) (j : Fin n) {v : Fin n → ℝ}
      (hv : v ∈ σ) :
      (hOf σ j).evalReal v = (if v ∈ PReal then v else pReal) j := by
    dsimp only [hOf]
    simp only [hσ, ↓reduceDIte]
    exact (hF_form σ hσ j).choose_spec v hv
  let ηReal (x : Fin n → ℝ) (j : Fin n) : ℝ :=
    if hx : x ∈ unitCube n then (hOf (hF_cov x hx).choose j).evalReal x else 0
  have hηReal_simplex {σ : Finset (Fin n → ℝ)} (hσ : σ ∈ F) {x : Fin n → ℝ}
      (hxσ : x ∈ convexHull ℝ (σ : Set (Fin n → ℝ))) (j : Fin n) :
      ηReal x j = (hOf σ j).evalReal x := by
    have hx_cube : x ∈ unitCube n := by
      rw [← hL_space]
      exact SimplicialComplex.convexHull_subset_space (mem_F.mp hσ).1 hxσ
    dsimp only [ηReal]
    simp only [hx_cube, ↓reduceDIte]
    let σ₀ := (hF_cov x hx_cube).choose
    have hσ₀ : σ₀ ∈ F := (hF_cov x hx_cube).choose_spec.1
    have hxσ₀ : x ∈ convexHull ℝ (σ₀ : Set (Fin n → ℝ)) :=
      (hF_cov x hx_cube).choose_spec.2
    have hinter := L.inter_subset_convexHull (mem_F.mp hσ₀).1 (mem_F.mp hσ).1 ⟨hxσ₀, hxσ⟩
    rw [← Finset.coe_inter] at hinter
    obtain ⟨w, _, hw_supp, hw_sum, hw_comb⟩ := mem_convexHull_finset_iff.mp hinter
    change (hOf σ₀ j).evalReal x = (hOf σ j).evalReal x
    rw [← hw_comb, evalReal_finset_sum_smul _ _ _ hw_sum,
      evalReal_finset_sum_smul _ _ _ hw_sum]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hv_inter := Finset.mem_inter.mp hv
    rw [hhOf_spec hσ₀ j hv_inter.1, hhOf_spec hσ j hv_inter.2]
  have hηReal_face {t : Finset (Fin n → ℝ)} (ht : t ∈ L.faces) {x : Fin n → ℝ}
      (hxt : x ∈ convexHull ℝ (t : Set (Fin n → ℝ)))
      {w : (Fin n → ℝ) → ℝ} (hw_sum : ∑ v ∈ t, w v = 1) (hw_comb : ∑ v ∈ t, w v • v = x) :
      ηReal x = ∑ v ∈ t, w v • (if v ∈ PReal then v else pReal) := by
    obtain ⟨σ, hσ, htσ, hσ_card⟩ := hL_pure t ht
    have hσF : σ ∈ F := mem_F.mpr ⟨hσ, hσ_card⟩
    have hxσ : x ∈ convexHull ℝ (σ : Set (Fin n → ℝ)) :=
      convexHull_mono (Finset.coe_subset.mpr htσ) hxt
    ext j
    rw [hηReal_simplex hσF hxσ j, ← hw_comb, evalReal_finset_sum_smul _ _ _ hw_sum]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [hhOf_spec hσF j (htσ hv)]
  have hηReal_mapsTo : ∀ x ∈ unitCube n, ηReal x ∈ PReal := by
    intro x hx
    obtain ⟨σ, hσF, hxσ⟩ := hF_cov x hx
    obtain ⟨w, hw0, _, hw_sum, hw_comb⟩ := mem_convexHull_finset_iff.mp hxσ
    rw [hηReal_face (mem_F.mp hσF).1 hxσ hw_sum hw_comb]
    let σ_in := σ.filter fun v ↦ v ∈ PReal
    let σ_out := σ.filter fun v ↦ v ∉ PReal
    let α : ℝ := ∑ v ∈ σ_in, w v
    let β : ℝ := ∑ v ∈ σ_out, w v
    have hα0 : 0 ≤ α := Finset.sum_nonneg fun v _ ↦ hw0 v
    have hβ0 : 0 ≤ β := Finset.sum_nonneg fun v _ ↦ hw0 v
    have hαβ : α + β = 1 := by
      dsimp only [α, β, σ_in, σ_out]
      rw [Finset.sum_filter_add_sum_filter_not, hw_sum]
    have hsplit : ∑ v ∈ σ, w v • (if v ∈ PReal then v else pReal) =
        (∑ v ∈ σ_in, w v • v) + β • pReal := by
      have h1 : ∑ v ∈ σ, w v • (if v ∈ PReal then v else pReal) =
          (∑ v ∈ σ_in, w v • (if v ∈ PReal then v else pReal)) +
            (∑ v ∈ σ_out, w v • (if v ∈ PReal then v else pReal)) :=
        (Finset.sum_filter_add_sum_filter_not σ (fun v ↦ v ∈ PReal) _).symm
      rw [h1]
      congr 1
      · refine Finset.sum_congr rfl fun v hv ↦ ?_
        simp [(Finset.mem_filter.mp hv).2]
      · calc ∑ v ∈ σ_out, w v • (if v ∈ PReal then v else pReal)
            = ∑ v ∈ σ_out, w v • pReal := Finset.sum_congr rfl fun v hv ↦ by
                simp [(Finset.mem_filter.mp hv).2]
          _ = β • pReal := Finset.sum_smul.symm
    rw [hsplit]
    by_cases hα_pos : 0 < α
    · have hσ_in_ne : σ_in.Nonempty := by
        by_contra hne
        rw [Finset.not_nonempty_iff_eq_empty] at hne
        simp [α, hne] at hα_pos
      let y : Fin n → ℝ := α⁻¹ • ∑ v ∈ σ_in, w v • v
      have hy_hull : y ∈ convexHull ℝ ((σ : Set (Fin n → ℝ)) ∩ PReal) := by
        rw [show ((σ : Set (Fin n → ℝ)) ∩ PReal) = (σ_in : Set (Fin n → ℝ)) from by
          ext v; simp [σ_in]]
        rw [mem_convexHull_finset_iff]
        refine ⟨fun v ↦ if v ∈ σ_in then α⁻¹ * w v else 0, fun v ↦ ?_, fun v hv ↦ by simp [hv],
          ?_, ?_⟩
        · by_cases hv : v ∈ σ_in
          · simp only [hv, ↓reduceIte]; exact mul_nonneg (inv_nonneg.mpr hα0) (hw0 v)
          · simp [hv]
        · calc ∑ v ∈ σ_in, (if v ∈ σ_in then α⁻¹ * w v else 0)
              = ∑ v ∈ σ_in, α⁻¹ * w v := Finset.sum_congr rfl fun v hv ↦ by simp [hv]
            _ = α⁻¹ * ∑ v ∈ σ_in, w v := (Finset.mul_sum _ _ _).symm
            _ = α⁻¹ * α := rfl
            _ = 1 := inv_mul_cancel₀ hα_pos.ne'
        · calc ∑ v ∈ σ_in, (if v ∈ σ_in then α⁻¹ * w v else 0) • v
              = ∑ v ∈ σ_in, (α⁻¹ * w v) • v := Finset.sum_congr rfl fun v hv ↦ by simp [hv]
            _ = ∑ v ∈ σ_in, α⁻¹ • (w v • v) := Finset.sum_congr rfl fun v _ ↦ mul_smul _ _ _
            _ = α⁻¹ • ∑ v ∈ σ_in, w v • v := (Finset.smul_sum).symm
      have hy_PReal : y ∈ PReal := hL_full_face σ (mem_F.mp hσF).1 hy_hull
      have hxy : (∑ v ∈ σ_in, w v • v) + β • pReal = β • pReal + α • y := by
        dsimp only [y]
        rw [smul_smul, mul_inv_cancel₀ hα_pos.ne', one_smul, add_comm]
      rw [hxy]
      exact hstar hy_PReal hβ0 hα0 (by linarith)
    · have hα0_eq : α = 0 := le_antisymm (not_lt.mp hα_pos) hα0
      have hw_zero : ∀ v ∈ σ_in, w v = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦ hw0 v).mp hα0_eq
      have hsum_zero : ∑ v ∈ σ_in, w v • v = 0 :=
        Finset.sum_eq_zero fun v hv ↦ by rw [hw_zero v hv, zero_smul]
      have hβ1 : β = 1 := by linarith
      rw [hsum_zero, zero_add, hβ1, one_smul]
      exact hpReal_mem
  have hηReal_fix : ∀ x ∈ PReal, ηReal x = x := by
    intro x hxP
    obtain ⟨t, htL, hxt, htP⟩ := hL_full_cov x hxP
    obtain ⟨w, _, _, hw_sum, hw_comb⟩ := mem_convexHull_finset_iff.mp hxt
    rw [hηReal_face htL hxt hw_sum hw_comb]
    calc ∑ v ∈ t, w v • (if v ∈ PReal then v else pReal)
        = ∑ v ∈ t, w v • v := Finset.sum_congr rfl fun v hv ↦ by
            have hvP : v ∈ PReal := htP (subset_convexHull ℝ (t : Set (Fin n → ℝ)) hv)
            simp [hvP]
      _ = x := hw_comb
  have hcube_cov : unitCube n = ⋃ σ ∈ F, convexHull ℝ (σ : Set (Fin n → ℝ)) := by
    ext x; constructor
    · intro hx; obtain ⟨σ, hσ, hxσ⟩ := hF_cov x hx; exact Set.mem_biUnion hσ hxσ
    · intro hx
      obtain ⟨σ, hσ, hxσ⟩ := Set.mem_iUnion₂.mp hx
      rw [← hL_space]
      exact SimplicialComplex.convexHull_subset_space (mem_F.mp hσ).1 hxσ
  have hηReal_cont (j : Fin n) : ContinuousOn (fun x ↦ ηReal x j) (unitCube n) := by
    rw [hcube_cov, PaperLib.Finset.continuousOn_biUnion_iff_of_isClosed fun σ _ ↦
      σ.finite_toSet.isClosed_convexHull ℝ]
    intro σ hσ
    exact ((hOf σ j).continuous_evalReal.continuousOn).congr fun x hx ↦
      hηReal_simplex hσ hx j
  have hη_mcNaughton (j : Fin n) :
      IsMcNaughtonWithConstituents (F.image fun σ ↦ hOf σ j) (fun x ↦ ηReal x j) := by
    refine ⟨hηReal_cont j, fun x hx ↦ hPReal_cube (hηReal_mapsTo x hx) j, fun x hx ↦ ?_⟩
    obtain ⟨σ, hσF, hxσ⟩ := hF_cov x hx
    exact ⟨hOf σ j, Finset.mem_image_of_mem _ hσF, hηReal_simplex hσF hxσ j⟩
  let η : ZMap n n :=
    ⟨fun j ↦
      { toFun := fun x ↦ ⟨ηReal (fun i ↦ (x i : ℝ)) j,
          hPReal_cube (hηReal_mapsTo _ fun i ↦ (x i).2) j⟩
        isMcNaughton' := ⟨fun y ↦ ηReal y j, ⟨_, hη_mcNaughton j⟩, fun _ ↦ rfl⟩ }⟩
  have hη_mem (x : Fin n → unitInterval) : η x ∈ P := by
    rw [← mem_cubeToReal_iff]
    exact hηReal_mapsTo _ fun i ↦ (x i).2
  have hη_fix (x : Fin n → unitInterval) (hx : x ∈ P) : η x = x := by
    have hfix := hηReal_fix _ (mem_cubeToReal_iff.mpr hx)
    ext j
    exact congrFun hfix j
  exact ⟨η, fun x ↦ hη_fix (η x) (hη_mem x), by
    ext y; exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ hη_mem x, fun hy ↦ ⟨y, hη_fix y hy⟩⟩⟩

/-- If `P ⊆ [0, 1]^n` is a star-shaped rational polyhedron with a Boolean pole `p ∈ {0, 1}^n`,
then `Free(n) / P` is a projective MV-algebra. -/
theorem thmCabMund2 {n : ℕ} {P : Set (Fin n → unitInterval)}
    (hP_poly : IsRationalPolyhedronCube n P) {pCube : Fin n → unitInterval} (hpCube : pCube ∈ P)
    (hpBool : ∀ j : Fin n, pCube j = MVAlgebra.mvZero ∨ pCube j = MVAlgebra.mvOne)
    (hstar : StarConvex ℝ (fun j ↦ (pCube j : ℝ)) (cubeToReal P)) :
    MVAlgebra.IsProjectiveMV (MVAlgebra.FreeMVAlgebra.polyFilter P).Quotient :=
  MVAlgebra.FreeMVAlgebra.isProjectiveMV_polyQuotient_of_isZRetract
    (isZRetract_of_starConvex_booleanPole hP_poly hpCube hpBool hstar)

/-- Positive non-convex witness for `thmCabMund2`: the L-shaped polyhedron
`{(x₀, x₁) ∈ [0, 1]^2 | x₀ ≤ 1/2 ∨ x₁ ≤ 1/2}` is star-shaped at `(0, 0)` and its quotient
MV-algebra is projective. -/
theorem thmCabMund2_witness_lshape :
    let L : Set (Fin 2 → unitInterval) := {x | (x 0 : ℝ) ≤ 1 / 2 ∨ (x 1 : ℝ) ≤ 1 / 2}
    MVAlgebra.IsProjectiveMV (MVAlgebra.FreeMVAlgebra.polyFilter L).Quotient := by
  intro L
  let S₀ : Finset (IntAffineForm 2) := {⟨-1, ![2, 0]⟩}
  let S₁ : Finset (IntAffineForm 2) := {⟨-1, ![0, 2]⟩}
  have hS₀ : PolyhedronOfForms S₀ = {x ∈ unitCube 2 | x 0 ≤ 1 / 2} := by
    ext x; simp only [mem_polyhedronOfForms_iff, S₀, Finset.mem_singleton, forall_eq,
      IntAffineForm.evalReal_def, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_ofPred_eq]
    constructor <;> rintro ⟨hx, hle⟩ <;> exact ⟨hx, by norm_num at hle ⊢; linarith⟩
  have hS₁ : PolyhedronOfForms S₁ = {x ∈ unitCube 2 | x 1 ≤ 1 / 2} := by
    ext x; simp only [mem_polyhedronOfForms_iff, S₁, Finset.mem_singleton, forall_eq,
      IntAffineForm.evalReal_def, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_ofPred_eq]
    constructor <;> rintro ⟨hx, hle⟩ <;> exact ⟨hx, by norm_num at hle ⊢; linarith⟩
  have hcube : cubeToReal L = PolyhedronOfForms S₀ ∪ PolyhedronOfForms S₁ := by
    rw [hS₀, hS₁]; ext y
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hx, rfl⟩
      rcases hx with h0 | h1
      · exact Or.inl ⟨fun i ↦ (x i).2, h0⟩
      · exact Or.inr ⟨fun i ↦ (x i).2, h1⟩
    · rintro (⟨hy, h0⟩ | ⟨hy, h1⟩)
      · exact ⟨fun i ↦ ⟨y i, hy i⟩, Or.inl h0, rfl⟩
      · exact ⟨fun i ↦ ⟨y i, hy i⟩, Or.inr h1, rfl⟩
  have hpoly : IsRationalPolyhedronCube 2 L := by
    rw [isRationalPolyhedronCube_iff, isRationalPolyhedron_iff_exists_finset_polyhedronOfForms]
    refine ⟨{S₀, S₁}, ?_⟩
    change cubeToReal L = ⋃ S ∈ ({S₀, S₁} : Finset (Finset (IntAffineForm 2))), PolyhedronOfForms S
    rw [hcube]
    ext y; simp
  let p0 : Fin 2 → unitInterval := fun _ ↦ MVAlgebra.mvZero
  have hp0_mem : p0 ∈ L := Or.inl (by
    change ((MVAlgebra.mvZero : unitInterval) : ℝ) ≤ 1 / 2; rw [coe_mvZero_icc]; norm_num)
  apply thmCabMund2 hpoly hp0_mem (fun _ ↦ Or.inl rfl)
  rw [starConvex_iff_segment_subset]
  rintro y hy z ⟨a, b, ha, hb, hab, rfl⟩
  rcases hy with ⟨x, hxL, rfl⟩
  have hp0 : (fun j : Fin 2 ↦ (p0 j : ℝ)) = 0 := by
    ext j; simp [p0, coe_mvZero_icc]
  rw [hp0, smul_zero, zero_add]
  have hzcube : b • (fun j : Fin 2 ↦ (x j : ℝ)) ∈ unitCube 2 := fun j ↦
    ⟨mul_nonneg hb (x j).2.1, by
      have h1 : b ≤ 1 := by linarith
      calc b * (x j : ℝ) ≤ 1 * 1 := mul_le_mul h1 (x j).2.2 (x j).2.1 zero_le_one
        _ = 1 := one_mul 1⟩
  have hb1 : b ≤ 1 := by linarith
  rcases hxL with h0 | h1
  · refine ⟨fun j ↦ ⟨(b • fun i ↦ (x i : ℝ)) j, (hzcube j).1, (hzcube j).2⟩, Or.inl ?_, rfl⟩
    change b * (x 0 : ℝ) ≤ 1 / 2
    nlinarith [(x 0).2.1]
  · refine ⟨fun j ↦ ⟨(b • fun i ↦ (x i : ℝ)) j, (hzcube j).1, (hzcube j).2⟩, Or.inr ?_, rfl⟩
    change b * (x 1 : ℝ) ≤ 1 / 2
    nlinarith [(x 1).2.1]

end CabrerMundici

end Papers.arxiv_2303_06963
