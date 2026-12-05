module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maritza Sirvent, Tatyana Sorokina, Nelly
   Villamizar, Beihui Yuan, "Multivariate polynomial splines on generalized oranges",
   arXiv:2307.09627, https://arxiv.org/abs/2307.09627v1, DOI:
   https://doi.org/10.1016/j.jat.2024.106016. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SimplexSpline.BernsteinSimplex
public import Papers.arxiv_2307_09627.CofactorsHilbert

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Standard Lifted Oranges and Bernstein--Bézier Layer Decomposition

Formalizes Section 5 of Maritza Sirvent, Tatyana Sorokina, Nelly Villamizar, and Beihui Yuan,
*Multivariate polynomial splines on generalized oranges* (`arXiv:2307.09627v1`), proved under
standard Lean axioms: coordinate embeddings `embedProj`/`embedMedial`, joined simplices
`joinSimplex`, multi-index splitting `joinMultiIndexEquiv`, standard lifted `(k, i)`-orange
`IsMedialAligned.liftedOrange` ($\mathcal{O}' = \mathcal{C} * \tau$), Bernstein factorization, and
graded Bernstein--Bézier layer isomorphism `IsMedialAligned.liftedSplineLayerEquiv`
$$S^r_d(\mathcal{O}') \simeq_{\mathbb{R}}
  \prod_{\beta \in \Delta^d_{k-i}} S^r_{\beta_0}(\mathcal{C}).$$

## Main declarations

- `Papers.arxiv_2307_09627.embedProj`, `Papers.arxiv_2307_09627.embedMedial`,
  `Papers.arxiv_2307_09627.joinSimplex`, `Papers.arxiv_2307_09627.joinMultiIndexEquiv`,
  `Papers.arxiv_2307_09627.multinomial_joinMultiIndexEquiv_symm`: coordinate embeddings,
  joined simplices, and multi-index splitting.
- `Papers.arxiv_2307_09627.IsMedialAligned.liftedOrange`,
  `Papers.arxiv_2307_09627.IsMedialAligned.isOrange_liftedOrange`,
  `Papers.arxiv_2307_09627.IsMedialAligned.isMedialAligned_liftedOrange`,
  `Papers.arxiv_2307_09627.IsMedialAligned.projectedOrange_liftedOrange`,
  `Papers.arxiv_2307_09627.IsMedialAligned.splineSpaceEquivLiftedOrange`: standard lifted
  orange $\mathcal{O}' = \mathcal{C} * \tau$ and spline space equivalence with $\mathcal{O}$.
- `Papers.arxiv_2307_09627.bernsteinPoly_joinSimplex_scale`,
  `Papers.arxiv_2307_09627.IsMedialAligned.liftedSplineLayerEquiv`,
  `Papers.arxiv_2307_09627.IsMedialAligned.bernsteinCoeff_facetPoly_liftedSplineLayerEquiv`:
  Bernstein factorization and layer decomposition of $S^r_d(\mathcal{O}')$.

## Source correspondence

- `\label{standard_orange}`, `\label{sec:BB}` (`arXiv:2307.09627v1`,
  `oranges.tex:528-540, 607-662`) — `IsMedialAligned.liftedOrange`,
  `IsMedialAligned.isOrange_liftedOrange`, `IsMedialAligned.projectedOrange_liftedOrange`,
  `IsMedialAligned.splineSpaceEquivLiftedOrange`
- `\label{detset}`, `\label{mds}` (`arXiv:2307.09627v1`, Lemma 5.1 & Thm. 5.2 proof,
  `oranges.tex:641-754`) — `joinSimplex`, `joinMultiIndexEquiv`, `bernsteinPoly_joinSimplex_scale`,
  `IsMedialAligned.liftedSplineLayerEquiv`,
  `IsMedialAligned.bernsteinCoeff_facetPoly_liftedSplineLayerEquiv`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_09627

open Finset Set Geometry Geometry.SimplicialComplex SimplexSpline

/-! ### 1. Orthogonal Coordinate Embeddings (`embedProj` & `embedMedial`) -/

section CoordinateEmbeddings

/-- Continuous linear embedding `ℝ^i →L[ℝ] ℝ^k` into the first `i` coordinates (`x ↦ (x, 0)`). -/
noncomputable def embedProj {k i : ℕ} (hik : i ≤ k) :
    EuclideanSpace ℝ (Fin i) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
  ((orangeSplitEquiv hik).symm : _ →L[ℝ] _).comp
    (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin i)) (EuclideanSpace ℝ (Fin (k - i))))

theorem embedProj_def {k i : ℕ} (hik : i ≤ k) : embedProj hik =
    ((orangeSplitEquiv hik).symm : _ →L[ℝ] _).comp
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin i)) (EuclideanSpace ℝ (Fin (k - i)))) := by
  rfl

@[grind =] theorem embedProj_apply {k i : ℕ} (hik : i ≤ k) (x : EuclideanSpace ℝ (Fin i)) :
    embedProj hik x = (orangeSplitEquiv hik).symm (x, 0) := by rfl

/-- Continuous linear embedding `ℝ^(k - i) →L[ℝ] ℝ^k` into the last `k - i` coordinates. -/
noncomputable def embedMedial {k i : ℕ} (hik : i ≤ k) :
    EuclideanSpace ℝ (Fin (k - i)) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
  ((orangeSplitEquiv hik).symm : _ →L[ℝ] _).comp
    (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin i)) (EuclideanSpace ℝ (Fin (k - i))))

theorem embedMedial_def {k i : ℕ} (hik : i ≤ k) : embedMedial hik =
    ((orangeSplitEquiv hik).symm : _ →L[ℝ] _).comp
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin i)) (EuclideanSpace ℝ (Fin (k - i)))) := by
  rfl

@[grind =] theorem embedMedial_apply {k i : ℕ} (hik : i ≤ k)
    (y : EuclideanSpace ℝ (Fin (k - i))) :
    embedMedial hik y = (orangeSplitEquiv hik).symm (0, y) := by rfl

@[simp, grind =] theorem orangeProj_embedProj {k i : ℕ} (hik : i ≤ k)
    (x : EuclideanSpace ℝ (Fin i)) : orangeProj hik (embedProj hik x) = x :=
  orangeProj_orangeSplitEquiv_symm hik (x, 0)

@[simp, grind =] theorem medialProj_embedProj {k i : ℕ} (hik : i ≤ k)
    (x : EuclideanSpace ℝ (Fin i)) : medialProj hik (embedProj hik x) = 0 :=
  medialProj_orangeSplitEquiv_symm hik (x, 0)

@[simp, grind =] theorem orangeProj_embedMedial {k i : ℕ} (hik : i ≤ k)
    (y : EuclideanSpace ℝ (Fin (k - i))) : orangeProj hik (embedMedial hik y) = 0 :=
  orangeProj_orangeSplitEquiv_symm hik (0, y)

@[simp, grind =] theorem medialProj_embedMedial {k i : ℕ} (hik : i ≤ k)
    (y : EuclideanSpace ℝ (Fin (k - i))) : medialProj hik (embedMedial hik y) = y :=
  medialProj_orangeSplitEquiv_symm hik (0, y)

@[simp, grind =] theorem embedProj_orangeProj_add_embedMedial_medialProj {k i : ℕ} (hik : i ≤ k)
    (z : EuclideanSpace ℝ (Fin k)) :
    embedProj hik (orangeProj hik z) + embedMedial hik (medialProj hik z) = z := by
  rw [embedProj_apply, embedMedial_apply, ← map_add]
  rw [show (orangeProj hik z, (0 : EuclideanSpace ℝ (Fin (k - i)))) +
      ((0 : EuclideanSpace ℝ (Fin i)), medialProj hik z) = orangeSplitEquiv hik z from by
    rw [orangeSplitEquiv_apply]; ext <;> simp, (orangeSplitEquiv hik).symm_apply_apply]

theorem embedProj_injective {k i : ℕ} (hik : i ≤ k) : Function.Injective (embedProj hik) :=
  Function.LeftInverse.injective (orangeProj_embedProj hik)

theorem embedMedial_injective {k i : ℕ} (hik : i ≤ k) : Function.Injective (embedMedial hik) :=
  Function.LeftInverse.injective (medialProj_embedMedial hik)

/-- For every vertex `z ∈ hO.medialSimplex`, `embedMedial hO.le (medialProj hO.le z) = z`. -/
theorem IsMedialAligned.embedMedial_medialProj {k i : ℕ}
    {O : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin k))} {hO : IsOrange O k i}
    (halign : IsMedialAligned hO) {z : EuclideanSpace ℝ (Fin k)} (hz : z ∈ hO.medialSimplex) :
    embedMedial hO.le (medialProj hO.le z) = z :=
  halign.orangeSplitEquiv_symm_zero_medialProj hz

end CoordinateEmbeddings

/-! ### 2. Joined Simplices, Barycentric Coordinates & Multi-Index Splitting -/

section JoinedSimplex

/-- Index `s + 1` in `Fin (k + 1)` corresponding to the `s`-th nonzero vertex of `Sω`. -/
def joinProjIdx {k i : ℕ} (hik : i ≤ k) (s : Fin i) : Fin (k + 1) :=
  Fin.castLE (Nat.succ_le_succ hik) s.succ

theorem joinProjIdx_def {k i : ℕ} (hik : i ≤ k) (s : Fin i) :
    joinProjIdx hik s = Fin.castLE (Nat.succ_le_succ hik) s.succ := by rfl

@[simp, grind =] theorem val_joinProjIdx {k i : ℕ} (hik : i ≤ k) (s : Fin i) :
    (joinProjIdx hik s : ℕ) = (s : ℕ) + 1 := by rfl

/-- Index `i + 1 + t` in `Fin (k + 1)` corresponding to the `t`-th nonzero vertex of `Sτ`. -/
def joinMedialIdx {k i : ℕ} (hik : i ≤ k) (t : Fin (k - i)) : Fin (k + 1) :=
  Fin.cast (by omega : (i + 1) + (k - i) = k + 1) (Fin.natAdd (i + 1) t)

theorem joinMedialIdx_def {k i : ℕ} (hik : i ≤ k) (t : Fin (k - i)) :
    joinMedialIdx hik t = Fin.cast (by omega) (Fin.natAdd (i + 1) t) := by rfl

@[simp, grind =] theorem val_joinMedialIdx {k i : ℕ} (hik : i ≤ k) (t : Fin (k - i)) :
    (joinMedialIdx hik t : ℕ) = (i + 1) + (t : ℕ) := by simp [joinMedialIdx]

private def joinIdxEquiv {k i : ℕ} (hik : i ≤ k) : Fin (i + 1) ⊕ Fin (k - i) ≃ Fin (k + 1) :=
  finSumFinEquiv.trans (finCongr (by omega : (i + 1) + (k - i) = k + 1))

private lemma joinIdxEquiv_inl_zero {k i : ℕ} (hik : i ≤ k) :
    joinIdxEquiv hik (Sum.inl 0) = 0 := Fin.ext (by simp [joinIdxEquiv])
private lemma joinIdxEquiv_inl_succ {k i : ℕ} (hik : i ≤ k) (s : Fin i) :
    joinIdxEquiv hik (Sum.inl s.succ) = joinProjIdx hik s := Fin.ext (by simp [joinIdxEquiv])
private lemma joinIdxEquiv_inr {k i : ℕ} (hik : i ≤ k) (t : Fin (k - i)) :
    joinIdxEquiv hik (Sum.inr t) = joinMedialIdx hik t := Fin.ext (by simp [joinIdxEquiv])
private lemma joinIdxEquiv_symm_zero {k i : ℕ} (hik : i ≤ k) :
    (joinIdxEquiv hik).symm 0 = Sum.inl 0 :=
  (joinIdxEquiv hik).symm_apply_eq.mpr (joinIdxEquiv_inl_zero hik).symm
private lemma joinIdxEquiv_symm_proj {k i : ℕ} (hik : i ≤ k) (s : Fin i) :
    (joinIdxEquiv hik).symm (joinProjIdx hik s) = Sum.inl s.succ :=
  (joinIdxEquiv hik).symm_apply_eq.mpr (joinIdxEquiv_inl_succ hik s).symm
private lemma joinIdxEquiv_symm_medial {k i : ℕ} (hik : i ≤ k) (t : Fin (k - i)) :
    (joinIdxEquiv hik).symm (joinMedialIdx hik t) = Sum.inr t :=
  (joinIdxEquiv hik).symm_apply_eq.mpr (joinIdxEquiv_inr hik t).symm

private lemma sum_joinIdxEquiv {M : Type*} [AddCommMonoid M] {k i : ℕ} (hik : i ≤ k)
    (f : Fin (k + 1) → M) : ∑ c : Fin (k + 1), f c =
      f 0 + (∑ s : Fin i, f (joinProjIdx hik s)) + ∑ t : Fin (k - i), f (joinMedialIdx hik t) := by
  rw [← Equiv.sum_comp (joinIdxEquiv hik) f, Fintype.sum_sum_type, Fin.sum_univ_succ,
    joinIdxEquiv_inl_zero]
  simp only [joinIdxEquiv_inl_succ, joinIdxEquiv_inr, add_assoc]

private lemma prod_joinIdxEquiv {M : Type*} [CommMonoid M] {k i : ℕ} (hik : i ≤ k)
    (f : Fin (k + 1) → M) : ∏ c : Fin (k + 1), f c =
      f 0 * (∏ s : Fin i, f (joinProjIdx hik s)) * ∏ t : Fin (k - i), f (joinMedialIdx hik t) := by
  rw [← Equiv.prod_comp (joinIdxEquiv hik) f, Fintype.prod_sum_type, Fin.prod_univ_succ,
    joinIdxEquiv_inl_zero]
  simp only [joinIdxEquiv_inl_succ, joinIdxEquiv_inr, mul_assoc]

private lemma linearIndependent_succ_of_points_zero_eq_zero {m : ℕ}
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin m)) m) (h0 : S.points 0 = 0) :
    LinearIndependent ℝ (fun s : Fin m ↦ S.points s.succ) := by
  have hind := (affineIndependent_iff_linearIndependent_vsub ℝ S.points 0).mp S.independent
  rwa [← linearIndependent_equiv (finSuccAboveEquiv (0 : Fin (m + 1))),
    show (fun p : {x : Fin (m + 1) // x ≠ 0} ↦ S.points p.1 -ᵥ S.points 0) ∘
        finSuccAboveEquiv (0 : Fin (m + 1)) = fun s : Fin m ↦ S.points s.succ from
      funext fun s ↦ by simp [h0, vsub_eq_sub, finSuccAboveEquiv_apply]] at hind

private lemma exists_simplex_points_zero_eq_zero {m : ℕ}
    {s : Finset (EuclideanSpace ℝ (Fin m))} (h0 : (0 : EuclideanSpace ℝ (Fin m)) ∈ s)
    (hcard : s.card = m + 1) (hind : AffineIndependent ℝ ((↑) : s → EuclideanSpace ℝ (Fin m))) :
    ∃ S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin m)) m,
      S.points 0 = 0 ∧ Set.range S.points = (s : Set _) := by
  let e : Fin m ≃ (s.erase 0) := Fintype.equivOfCardEq (by
    rw [Fintype.card_coe, Finset.card_erase_of_mem h0, hcard, Fintype.card_fin]; omega)
  let pts : Fin (m + 1) → EuclideanSpace ℝ (Fin m) := Fin.cons 0 (fun t : Fin m ↦ (e t).1)
  have hpts_ind : AffineIndependent ℝ pts := by
    let emb : Fin m ↪ {x : s // x ≠ ⟨0, h0⟩} :=
      ⟨fun t ↦ ⟨⟨(e t).1, Finset.mem_of_mem_erase (e t).2⟩,
          Subtype.coe_ne_coe.mp (Finset.ne_of_mem_erase (e t).2)⟩,
        fun _ _ h ↦ e.injective (Subtype.ext (congrArg (fun q ↦ q.1.1) h))⟩
    have he_li : LinearIndependent ℝ (fun t : Fin m ↦ (e t).1) :=
      ((funext fun t ↦ by change (e t).1 = (e t).1 -ᵥ 0; simp [vsub_eq_sub]) :
        (fun t ↦ (e t).1) = (fun q : {x : s // x ≠ ⟨0, h0⟩} ↦ q.1.1 -ᵥ 0) ∘ emb) ▸
        ((affineIndependent_iff_linearIndependent_vsub ℝ
          ((↑) : s → EuclideanSpace ℝ (Fin m)) ⟨0, h0⟩).mp hind).comp emb emb.injective
    rw [affineIndependent_iff_linearIndependent_vsub ℝ pts 0,
      ← linearIndependent_equiv (finSuccAboveEquiv (0 : Fin (m + 1)))]
    rwa [show (fun p : {x : Fin (m + 1) // x ≠ 0} ↦ pts p.1 -ᵥ pts 0) ∘
        finSuccAboveEquiv (0 : Fin (m + 1)) = fun t : Fin m ↦ (e t).1 from
      funext fun t ↦ by simp [pts, vsub_eq_sub, finSuccAboveEquiv_apply]]
  refine ⟨⟨pts, hpts_ind⟩, rfl, Set.ext fun x ↦ ⟨fun ⟨a, hax⟩ ↦ hax ▸ Fin.cases (by simpa [pts])
    (fun t ↦ Finset.mem_of_mem_erase (e t).2) a, fun hxs ↦ ?_⟩⟩
  by_cases hx0 : x = 0
  · exact ⟨0, hx0 ▸ rfl⟩
  · exact ⟨(e.symm ⟨x, Finset.mem_erase.mpr ⟨hx0, hxs⟩⟩).succ, by simp [pts, e.apply_symm_apply]⟩

/-- Joined `k`-simplex in `EuclideanSpace ℝ (Fin k)` formed from an `i`-simplex `Sω` in `ℝ^i` with
`Sω.points 0 = 0` and a `(k - i)`-simplex `Sτ` in `ℝ^(k - i)` with `Sτ.points 0 = 0`. -/
noncomputable def joinSimplex {k i : ℕ} (hik : i ≤ k)
    (Sω : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin i)) i) (hSω0 : Sω.points 0 = 0)
    (Sτ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (k - i))) (k - i)) (hSτ0 : Sτ.points 0 = 0) :
    Affine.Simplex ℝ (EuclideanSpace ℝ (Fin k)) k :=
  let pts : Fin (k + 1) → EuclideanSpace ℝ (Fin k) :=
    Sum.elim (fun a ↦ embedProj hik (Sω.points a))
      (fun t ↦ embedMedial hik (Sτ.points t.succ)) ∘ (joinIdxEquiv hik).symm
  { points := pts
    independent := by
      have hpts0 : pts 0 = 0 := by simp [pts, joinIdxEquiv_symm_zero, hSω0]
      rw [affineIndependent_iff_linearIndependent_vsub ℝ pts 0, Fintype.linearIndependent_iff]
      intro c hc
      let cExt : Fin (k + 1) → ℝ := fun u ↦ if hu : u ≠ 0 then c ⟨u, hu⟩ else 0
      have hsum_all : ∑ u : Fin (k + 1), cExt u • (pts u -ᵥ pts 0) = 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (k + 1))), vsub_self, smul_zero,
          zero_add, ← Finset.sum_coe_sort (Finset.univ.erase (0 : Fin (k + 1)))]
        exact (Fintype.sum_equiv ⟨fun q ↦ ⟨q.1, (Finset.mem_erase.mp q.2).1⟩,
            fun p ↦ ⟨p.1, Finset.mem_erase.mpr ⟨p.2, Finset.mem_univ _⟩⟩,
            fun _ ↦ rfl, fun _ ↦ rfl⟩ _ (fun p ↦ c p • (pts p.1 -ᵥ pts 0))
          fun q ↦ by simp [cExt, (Finset.mem_erase.mp q.2).1]).trans hc
      rw [sum_joinIdxEquiv hik, vsub_self, smul_zero, zero_add] at hsum_all
      have hs_ev : ∀ s : Fin i, pts (joinProjIdx hik s) -ᵥ pts 0 =
          embedProj hik (Sω.points s.succ) := fun s ↦ by
        rw [vsub_eq_sub, hpts0, sub_zero]; simp [pts, joinIdxEquiv_symm_proj]
      have ht_ev : ∀ t : Fin (k - i), pts (joinMedialIdx hik t) -ᵥ pts 0 =
          embedMedial hik (Sτ.points t.succ) := fun t ↦ by
        rw [vsub_eq_sub, hpts0, sub_zero]; simp [pts, joinIdxEquiv_symm_medial]
      simp_rw [hs_ev, ht_ev] at hsum_all
      have hc_proj : ∀ s : Fin i, cExt (joinProjIdx hik s) = 0 :=
        Fintype.linearIndependent_iff.mp (linearIndependent_succ_of_points_zero_eq_zero Sω hSω0) _
          (by simpa [map_add, map_sum, map_smul] using congrArg (orangeProj hik) hsum_all)
      have hc_med : ∀ t : Fin (k - i), cExt (joinMedialIdx hik t) = 0 :=
        Fintype.linearIndependent_iff.mp (linearIndependent_succ_of_points_zero_eq_zero Sτ hSτ0) _
          (by simpa [map_add, map_sum, map_smul] using congrArg (medialProj hik) hsum_all)
      intro p; obtain ⟨x, hx⟩ := (joinIdxEquiv hik).surjective p.1
      rw [show c p = cExt p.1 by simp [cExt, p.2], ← hx]
      rcases x with a | t
      · cases a using Fin.cases with
        | zero => exact (p.2 (by rw [← hx, joinIdxEquiv_inl_zero])).elim
        | succ s => exact joinIdxEquiv_inl_succ hik s ▸ hc_proj s
      · exact joinIdxEquiv_inr hik t ▸ hc_med t }

section JoinSimplexAPI

variable {k i : ℕ} (hik : i ≤ k)
  (Sω : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin i)) i) (hSω0 : Sω.points 0 = 0)
  (Sτ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (k - i))) (k - i)) (hSτ0 : Sτ.points 0 = 0)

@[simp, grind =] theorem points_joinSimplex_zero :
    (joinSimplex hik Sω hSω0 Sτ hSτ0).points 0 = 0 := by
  simp [joinSimplex, joinIdxEquiv_symm_zero, hSω0]

@[simp, grind =] theorem points_joinSimplex_proj (s : Fin i) :
    (joinSimplex hik Sω hSω0 Sτ hSτ0).points (joinProjIdx hik s) =
      embedProj hik (Sω.points s.succ) := by simp [joinSimplex, joinIdxEquiv_symm_proj]

@[simp, grind =] theorem points_joinSimplex_medial (t : Fin (k - i)) :
    (joinSimplex hik Sω hSω0 Sτ hSτ0).points (joinMedialIdx hik t) =
      embedMedial hik (Sτ.points t.succ) := by simp [joinSimplex, joinIdxEquiv_symm_medial]

/-- Vertex range of `joinSimplex`: if `range Sω.points = ω` and `range Sτ.points = medialProj '' τ`
with `0 ∈ τ` and `orangeProj = 0` on `τ`, then `range (joinSimplex ...).points = ω.image embedProj
∪ τ`. -/
theorem range_joinSimplex_points
    {ω : Finset (EuclideanSpace ℝ (Fin i))} (hω : Set.range Sω.points = (ω : Set _))
    {τ : Finset (EuclideanSpace ℝ (Fin k))} (_h0τ : (0 : EuclideanSpace ℝ (Fin k)) ∈ τ)
    (hτ_proj : ∀ z ∈ τ, orangeProj hik z = 0)
    (hτ : Set.range Sτ.points = medialProj hik '' (τ : Set _)) :
    Set.range (joinSimplex hik Sω hSω0 Sτ hSτ0).points =
      ((ω.image (embedProj hik) ∪ τ : Finset _) : Set _) := by
  have hτ_emb : ∀ z ∈ τ, embedMedial hik (medialProj hik z) = z := fun z hz ↦ by
    have hp := embedProj_orangeProj_add_embedMedial_medialProj hik z
    rwa [hτ_proj z hz, map_zero, zero_add] at hp
  ext z
  simp only [Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image, Finset.mem_coe]
  refine ⟨fun ⟨c, hcz⟩ ↦ ?_, fun hz ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := (joinIdxEquiv hik).surjective c
    rcases x with a | t
    · refine Or.inl ⟨Sω.points a, Finset.mem_coe.mp (hω ▸ ⟨a, rfl⟩), ?_⟩
      cases a using Fin.cases with
      | zero => rw [joinIdxEquiv_inl_zero, points_joinSimplex_zero] at hcz; rw [hSω0, map_zero, hcz]
      | succ s => rw [joinIdxEquiv_inl_succ, points_joinSimplex_proj] at hcz; exact hcz
    · obtain ⟨v, hv, hvt⟩ : Sτ.points t.succ ∈ medialProj hik '' (τ : Set _) := hτ ▸ ⟨t.succ, rfl⟩
      rw [joinIdxEquiv_inr, points_joinSimplex_medial, ← hvt, hτ_emb v hv] at hcz
      exact Or.inr (hcz ▸ hv)
  · rcases hz with ⟨u, hu, rfl⟩ | hzτ
    · obtain ⟨a, rfl⟩ : u ∈ Set.range Sω.points := hω.symm ▸ hu
      cases a using Fin.cases with
      | zero => exact ⟨0, by rw [points_joinSimplex_zero, hSω0, map_zero]⟩
      | succ s => exact ⟨joinProjIdx hik s, points_joinSimplex_proj hik Sω hSω0 Sτ hSτ0 s⟩
    · by_cases hz0 : z = 0
      · exact ⟨0, hz0 ▸ points_joinSimplex_zero hik Sω hSω0 Sτ hSτ0⟩
      · obtain ⟨b, hb⟩ : medialProj hik z ∈ Set.range Sτ.points := hτ.symm ▸ ⟨z, hzτ, rfl⟩
        cases b using Fin.cases with
        | zero => exact (hz0 (by rw [← hτ_emb z hzτ, ← hb, hSτ0, map_zero])).elim
        | succ t => exact ⟨joinMedialIdx hik t, by rw [points_joinSimplex_medial, hb, hτ_emb z hzτ]⟩

private lemma barycentricCoordAffine_joinSimplex_all (z : EuclideanSpace ℝ (Fin k)) :
    (joinSimplex hik Sω hSω0 Sτ hSτ0).barycentricCoordAffine finrank_euclideanSpace_fin 0 z =
        Sω.barycentricCoordAffine finrank_euclideanSpace_fin 0 (orangeProj hik z) +
          Sτ.barycentricCoordAffine finrank_euclideanSpace_fin 0 (medialProj hik z) - 1 ∧
      (∀ s : Fin i, (joinSimplex hik Sω hSω0 Sτ hSτ0).barycentricCoordAffine
          finrank_euclideanSpace_fin (joinProjIdx hik s) z =
        Sω.barycentricCoordAffine finrank_euclideanSpace_fin s.succ (orangeProj hik z)) ∧
      ∀ t : Fin (k - i), (joinSimplex hik Sω hSω0 Sτ hSτ0).barycentricCoordAffine
          finrank_euclideanSpace_fin (joinMedialIdx hik t) z =
        Sτ.barycentricCoordAffine finrank_euclideanSpace_fin t.succ (medialProj hik z) := by
  set x := orangeProj hik z; set y := medialProj hik z
  set lam := Sω.barycentricCoordAffine finrank_euclideanSpace_fin
  set mu := Sτ.barycentricCoordAffine finrank_euclideanSpace_fin
  let w : Fin (k + 1) → ℝ := Sum.elim (Fin.cases (lam 0 x + mu 0 y - 1) (fun s ↦ lam s.succ x))
    (fun t ↦ mu t.succ y) ∘ (joinIdxEquiv hik).symm
  have hw0 : w 0 = lam 0 x + mu 0 y - 1 := by simp [w, joinIdxEquiv_symm_zero]
  have hws : ∀ s, w (joinProjIdx hik s) = lam s.succ x := fun s ↦ by
    simp [w, joinIdxEquiv_symm_proj]
  have hwt : ∀ t, w (joinMedialIdx hik t) = mu t.succ y := fun t ↦ by
    simp [w, joinIdxEquiv_symm_medial]
  have hw_sum : ∑ c : Fin (k + 1), w c = 1 := by
    rw [sum_joinIdxEquiv hik, hw0]; simp_rw [hws, hwt]
    have h1 := Sω.sum_barycentricCoordAffine_eq_one finrank_euclideanSpace_fin x
    have h2 := Sτ.sum_barycentricCoordAffine_eq_one finrank_euclideanSpace_fin y
    rw [Fin.sum_univ_succ] at h1 h2; linarith
  have hw_pt : ∑ c : Fin (k + 1), w c • (joinSimplex hik Sω hSω0 Sτ hSτ0).points c = z := by
    rw [sum_joinIdxEquiv hik, points_joinSimplex_zero, smul_zero, zero_add]
    have hx := Sω.sum_barycentricCoordAffine_smul_points finrank_euclideanSpace_fin x
    have hy := Sτ.sum_barycentricCoordAffine_smul_points finrank_euclideanSpace_fin y
    rw [Fin.sum_univ_succ, hSω0, smul_zero, zero_add] at hx
    rw [Fin.sum_univ_succ, hSτ0, smul_zero, zero_add] at hy
    rw [show ∑ s, w (joinProjIdx hik s) • _ = embedProj hik x from by
        rw [← hx, map_sum]; exact Finset.sum_congr rfl fun s _ ↦ by
          rw [hws s, points_joinSimplex_proj, map_smul],
      show ∑ t, w (joinMedialIdx hik t) • _ = embedMedial hik y from by
        rw [← hy, map_sum]; exact Finset.sum_congr rfl fun t _ ↦ by
          rw [hwt t, points_joinSimplex_medial, map_smul],
      embedProj_orangeProj_add_embedMedial_medialProj]
  have heq := (joinSimplex hik Sω hSω0 Sτ hSτ0).eq_barycentricCoordAffine_of_sum_smul_eq
    finrank_euclideanSpace_fin hw_sum hw_pt
  exact ⟨(heq 0).symm.trans hw0, fun s ↦ (heq _).symm.trans (hws s),
    fun t ↦ (heq _).symm.trans (hwt t)⟩

/-- Barycentric coordinate of `joinSimplex` at vertex `0`: `λ̃_0(x) + μ̃_0(y) - 1`. -/
@[simp, grind =] theorem barycentricCoordAffine_joinSimplex_zero (z : EuclideanSpace ℝ (Fin k)) :
    (joinSimplex hik Sω hSω0 Sτ hSτ0).barycentricCoordAffine finrank_euclideanSpace_fin 0 z =
      Sω.barycentricCoordAffine finrank_euclideanSpace_fin 0 (orangeProj hik z) +
        Sτ.barycentricCoordAffine finrank_euclideanSpace_fin 0 (medialProj hik z) - 1 :=
  (barycentricCoordAffine_joinSimplex_all hik Sω hSω0 Sτ hSτ0 z).1

/-- Barycentric coordinate of `joinSimplex` at vertex `0` written as `μ̃_0(y) - ∑ s, λ̃_{s+1}(x)`.
-/
theorem barycentricCoordAffine_joinSimplex_zero_eq_sub_sum (z : EuclideanSpace ℝ (Fin k)) :
    (joinSimplex hik Sω hSω0 Sτ hSτ0).barycentricCoordAffine finrank_euclideanSpace_fin 0 z =
      Sτ.barycentricCoordAffine finrank_euclideanSpace_fin 0 (medialProj hik z) -
        ∑ s : Fin i,
          Sω.barycentricCoordAffine finrank_euclideanSpace_fin s.succ (orangeProj hik z) := by
  rw [barycentricCoordAffine_joinSimplex_zero]
  have hlam := Sω.sum_barycentricCoordAffine_eq_one finrank_euclideanSpace_fin (orangeProj hik z)
  rw [Fin.sum_univ_succ] at hlam; linarith

/-- Barycentric coordinate of `joinSimplex` at `joinProjIdx hik s` equals `λ̃_{s+1}(orangeProj z)`.
-/
@[simp, grind =] theorem barycentricCoordAffine_joinSimplex_proj (s : Fin i)
    (z : EuclideanSpace ℝ (Fin k)) :
    (joinSimplex hik Sω hSω0 Sτ hSτ0).barycentricCoordAffine finrank_euclideanSpace_fin
        (joinProjIdx hik s) z =
      Sω.barycentricCoordAffine finrank_euclideanSpace_fin s.succ (orangeProj hik z) :=
  (barycentricCoordAffine_joinSimplex_all hik Sω hSω0 Sτ hSτ0 z).2.1 s

/-- Barycentric coordinate of `joinSimplex` at `joinMedialIdx hik t` equals
`μ̃_{t+1}(medialProj z)`. -/
@[simp, grind =] theorem barycentricCoordAffine_joinSimplex_medial (t : Fin (k - i))
    (z : EuclideanSpace ℝ (Fin k)) :
    (joinSimplex hik Sω hSω0 Sτ hSτ0).barycentricCoordAffine finrank_euclideanSpace_fin
        (joinMedialIdx hik t) z =
      Sτ.barycentricCoordAffine finrank_euclideanSpace_fin t.succ (medialProj hik z) :=
  (barycentricCoordAffine_joinSimplex_all hik Sω hSω0 Sτ hSτ0 z).2.2 t

end JoinSimplexAPI

private lemma heq_simplexMultiIndex {m a b : ℕ} (h : a = b)
    (x : SimplexMultiIndex m a) (y : SimplexMultiIndex m b) (hxy : x.1 = y.1) : HEq x y := by
  subst h; exact heq_of_eq (Subtype.ext hxy)

/-- Canonical multi-index splitting equivalence
`SimplexMultiIndex k d ≃ Σ β : SimplexMultiIndex (k - i) d, SimplexMultiIndex i (β.1 0)`
matching `γ_0 = ℓ_0`, `(γ_1, …, γ_i) = (ℓ_1, …, ℓ_i)` (`ℓ_0 + … + ℓ_i = β_0`), and
`(γ_{i+1}, …, γ_k) = (β_1, …, β_{k-i})`. -/
def joinMultiIndexEquiv (i k d : ℕ) (hik : i ≤ k) :
    SimplexMultiIndex k d ≃
      Σ β : SimplexMultiIndex (k - i) d, SimplexMultiIndex i (β.1 0) where
  toFun γ := ⟨⟨Fin.cons (γ.1 0 + ∑ s : Fin i, γ.1 (joinProjIdx hik s))
      (fun t ↦ γ.1 (joinMedialIdx hik t)), by
    rw [Fin.sum_univ_succ, Fin.cons_zero]
    simpa only [Fin.cons_succ] using (sum_joinIdxEquiv hik γ.1).symm.trans γ.sum_eq⟩,
    ⟨Fin.cons (γ.1 0) (fun s ↦ γ.1 (joinProjIdx hik s)), by rw [Fin.sum_univ_succ]; rfl⟩⟩
  invFun p := ⟨Sum.elim p.2.1 (fun t : Fin (k - i) ↦ p.1.1 t.succ) ∘ (joinIdxEquiv hik).symm, by
    rw [← Equiv.sum_comp (joinIdxEquiv hik)]
    simp only [Function.comp_apply, Equiv.symm_apply_apply, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr]
    rw [p.2.sum_eq, ← Fin.sum_univ_succ p.1.1, p.1.sum_eq]⟩
  left_inv γ := Subtype.ext <| funext fun c ↦ by
    obtain ⟨x, rfl⟩ := (joinIdxEquiv hik).surjective c
    rcases x with a | t
    · cases a using Fin.cases <;> simp [joinIdxEquiv_inl_zero, joinIdxEquiv_inl_succ,
        joinIdxEquiv_symm_zero, joinIdxEquiv_symm_proj]
    · simp [joinIdxEquiv_inr, joinIdxEquiv_symm_medial]
  right_inv := fun ⟨β, ℓ⟩ ↦ by
    dsimp only
    have hg0 : (Sum.elim ℓ.1 (fun t : Fin (k - i) ↦ β.1 t.succ) ∘ (joinIdxEquiv hik).symm) 0 =
        ℓ.1 0 := by simp [joinIdxEquiv_symm_zero]
    have hgs : ∀ s : Fin i, (Sum.elim ℓ.1 (fun t : Fin (k - i) ↦ β.1 t.succ) ∘
        (joinIdxEquiv hik).symm) (joinProjIdx hik s) = ℓ.1 s.succ := fun s ↦ by
      simp [joinIdxEquiv_symm_proj]
    have hgt : ∀ t : Fin (k - i), (Sum.elim ℓ.1 (fun t : Fin (k - i) ↦ β.1 t.succ) ∘
        (joinIdxEquiv hik).symm) (joinMedialIdx hik t) = β.1 t.succ := fun t ↦ by
      simp [joinIdxEquiv_symm_medial]
    have hsum0 : (Sum.elim ℓ.1 (fun t : Fin (k - i) ↦ β.1 t.succ) ∘ (joinIdxEquiv hik).symm) 0 +
        ∑ s : Fin i, (Sum.elim ℓ.1 (fun t : Fin (k - i) ↦ β.1 t.succ) ∘ (joinIdxEquiv hik).symm)
          (joinProjIdx hik s) = β.1 0 := by
      rw [hg0, Finset.sum_congr rfl fun s _ ↦ hgs s, ← Fin.sum_univ_succ ℓ.1, ℓ.sum_eq]
    apply Sigma.ext
    · apply Subtype.ext; ext b; cases b using Fin.cases
      · simpa only [Fin.cons_zero] using hsum0
      · simpa only [Fin.cons_succ] using hgt _
    · refine heq_simplexMultiIndex (by simpa only [Fin.cons_zero] using hsum0) _ ℓ ?_
      ext a; cases a using Fin.cases
      · simpa only [Fin.cons_zero] using hg0
      · simpa only [Fin.cons_succ] using hgs _

@[simp, grind =] theorem joinMultiIndexEquiv_fst_zero {i k d : ℕ} (hik : i ≤ k)
    (γ : SimplexMultiIndex k d) : ((joinMultiIndexEquiv i k d hik γ).1).1 0 =
      γ.1 0 + ∑ s : Fin i, γ.1 (joinProjIdx hik s) := by rfl

@[simp, grind =] theorem joinMultiIndexEquiv_fst_succ {i k d : ℕ} (hik : i ≤ k)
    (γ : SimplexMultiIndex k d) (t : Fin (k - i)) :
    ((joinMultiIndexEquiv i k d hik γ).1).1 t.succ = γ.1 (joinMedialIdx hik t) := by rfl

@[simp, grind =] theorem joinMultiIndexEquiv_snd_zero {i k d : ℕ} (hik : i ≤ k)
    (γ : SimplexMultiIndex k d) : ((joinMultiIndexEquiv i k d hik γ).2).1 0 = γ.1 0 := by rfl

@[simp, grind =] theorem joinMultiIndexEquiv_snd_succ {i k d : ℕ} (hik : i ≤ k)
    (γ : SimplexMultiIndex k d) (s : Fin i) :
    ((joinMultiIndexEquiv i k d hik γ).2).1 s.succ = γ.1 (joinProjIdx hik s) := by rfl

@[simp, grind =] theorem joinMultiIndexEquiv_symm_zero {i k d : ℕ} (hik : i ≤ k)
    (β : SimplexMultiIndex (k - i) d) (ℓ : SimplexMultiIndex i (β.1 0)) :
    ((joinMultiIndexEquiv i k d hik).symm ⟨β, ℓ⟩).1 0 = ℓ.1 0 := by
  change (Sum.elim ℓ.1 (fun t : Fin (k - i) ↦ β.1 t.succ)) ((joinIdxEquiv hik).symm 0) = ℓ.1 0
  rw [joinIdxEquiv_symm_zero, Sum.elim_inl]

@[simp, grind =] theorem joinMultiIndexEquiv_symm_proj {i k d : ℕ} (hik : i ≤ k)
    (β : SimplexMultiIndex (k - i) d) (ℓ : SimplexMultiIndex i (β.1 0)) (s : Fin i) :
    ((joinMultiIndexEquiv i k d hik).symm ⟨β, ℓ⟩).1 (joinProjIdx hik s) = ℓ.1 s.succ := by
  change (Sum.elim ℓ.1 (fun t : Fin (k - i) ↦ β.1 t.succ))
    ((joinIdxEquiv hik).symm (joinProjIdx hik s)) = ℓ.1 s.succ
  rw [joinIdxEquiv_symm_proj, Sum.elim_inl]

@[simp, grind =] theorem joinMultiIndexEquiv_symm_medial {i k d : ℕ} (hik : i ≤ k)
    (β : SimplexMultiIndex (k - i) d) (ℓ : SimplexMultiIndex i (β.1 0)) (t : Fin (k - i)) :
    ((joinMultiIndexEquiv i k d hik).symm ⟨β, ℓ⟩).1 (joinMedialIdx hik t) = β.1 t.succ := by
  change (Sum.elim ℓ.1 (fun t : Fin (k - i) ↦ β.1 t.succ))
    ((joinIdxEquiv hik).symm (joinMedialIdx hik t)) = β.1 t.succ
  rw [joinIdxEquiv_symm_medial, Sum.elim_inr]

/-- **Exact Multinomial Factorization Identity**: for `γ ↔ ⟨β, ℓ⟩`,
`Nat.multinomial univ γ = Nat.multinomial univ β * Nat.multinomial univ ℓ`. -/
@[simp, grind =] theorem multinomial_joinMultiIndexEquiv_symm {i k d : ℕ} (hik : i ≤ k)
    (β : SimplexMultiIndex (k - i) d) (ℓ : SimplexMultiIndex i (β.1 0)) :
    Nat.multinomial Finset.univ ((joinMultiIndexEquiv i k d hik).symm ⟨β, ℓ⟩).1 =
      Nat.multinomial Finset.univ β.1 * Nat.multinomial Finset.univ ℓ.1 := by
  set γ := (joinMultiIndexEquiv i k d hik).symm ⟨β, ℓ⟩
  have hγ := Nat.multinomial_spec Finset.univ γ.1
  have hβ := Nat.multinomial_spec Finset.univ β.1
  have hℓ := Nat.multinomial_spec Finset.univ ℓ.1
  rw [γ.sum_eq] at hγ; rw [β.sum_eq] at hβ; rw [ℓ.sum_eq] at hℓ
  have hprodγ : ∏ c : Fin (k + 1), (γ.1 c).factorial =
      (∏ a : Fin (i + 1), (ℓ.1 a).factorial) * ∏ t : Fin (k - i), (β.1 t.succ).factorial := by
    rw [prod_joinIdxEquiv hik (fun c ↦ (γ.1 c).factorial),
      Fin.prod_univ_succ (f := fun a ↦ (ℓ.1 a).factorial), joinMultiIndexEquiv_symm_zero]
    congr 1
    · congr 1
      exact Finset.prod_congr rfl fun s _ ↦ by rw [joinMultiIndexEquiv_symm_proj]
    · exact Finset.prod_congr rfl fun t _ ↦ by rw [joinMultiIndexEquiv_symm_medial]
  refine Nat.eq_of_mul_eq_mul_left
    (Finset.prod_pos (s := Finset.univ) fun c _ ↦ Nat.factorial_pos (γ.1 c)) ?_
  rw [hγ, hprodγ, show (∏ a : Fin (i + 1), (ℓ.1 a).factorial) *
        (∏ t : Fin (k - i), (β.1 t.succ).factorial) *
        (Nat.multinomial Finset.univ β.1 * Nat.multinomial Finset.univ ℓ.1) =
      ((∏ a : Fin (i + 1), (ℓ.1 a).factorial) * Nat.multinomial Finset.univ ℓ.1) *
        ((∏ t : Fin (k - i), (β.1 t.succ).factorial) * Nat.multinomial Finset.univ β.1) by ring,
    hℓ, ← mul_assoc (β.1 0).factorial _ _, ← Fin.prod_univ_succ (f := fun b ↦ (β.1 b).factorial)]
  exact hβ.symm

theorem multinomial_joinMultiIndexEquiv {i k d : ℕ} (hik : i ≤ k) (γ : SimplexMultiIndex k d) :
    Nat.multinomial Finset.univ γ.1 =
      Nat.multinomial Finset.univ (joinMultiIndexEquiv i k d hik γ).1.1 *
        Nat.multinomial Finset.univ (joinMultiIndexEquiv i k d hik γ).2.1 := by
  conv_lhs => rw [← (joinMultiIndexEquiv i k d hik).symm_apply_apply γ]
  exact multinomial_joinMultiIndexEquiv_symm hik _ _

/-- Multi-index weighted vertex-sum decomposition on `joinSimplex` (core numerator of Lemma 5.1). -/
theorem sum_natCast_smul_joinSimplex_points {k i d : ℕ} (hik : i ≤ k)
    (Sω : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin i)) i) (hSω0 : Sω.points 0 = 0)
    (Sτ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (k - i))) (k - i)) (hSτ0 : Sτ.points 0 = 0)
    (β : SimplexMultiIndex (k - i) d) (ℓ : SimplexMultiIndex i (β.1 0)) :
    ∑ c : Fin (k + 1), (((joinMultiIndexEquiv i k d hik).symm ⟨β, ℓ⟩).1 c : ℝ) •
        (joinSimplex hik Sω hSω0 Sτ hSτ0).points c =
      embedProj hik (∑ a : Fin (i + 1), (ℓ.1 a : ℝ) • Sω.points a) +
        embedMedial hik (∑ b : Fin (k - i + 1), (β.1 b : ℝ) • Sτ.points b) := by
  rw [sum_joinIdxEquiv hik, points_joinSimplex_zero, smul_zero, zero_add,
    Fin.sum_univ_succ (f := fun a ↦ (ℓ.1 a : ℝ) • Sω.points a), hSω0, smul_zero, zero_add,
    Fin.sum_univ_succ (f := fun b ↦ (β.1 b : ℝ) • Sτ.points b), hSτ0, smul_zero, zero_add,
    map_sum, map_sum]
  simp only [points_joinSimplex_proj, points_joinSimplex_medial, joinMultiIndexEquiv_symm_proj,
    joinMultiIndexEquiv_symm_medial, map_smul]

end JoinedSimplex

/-! ### 3. Lifted Standard Orange `liftedOrange` ($\mathcal{O}' = \mathcal{C} * \tau$) -/

namespace IsMedialAligned

variable {k i : ℕ} {O : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin k))} {hO : IsOrange O k i}

/-- Existence of a medial `(k - i)`-simplex `Sτ` in `ℝ^(k - i)` with `Sτ.points 0 = 0` and vertex
range `medialProj hO.le '' hO.medialSimplex`. -/
theorem exists_medialSimplex_simplex (halign : IsMedialAligned hO)
    (h0 : (0 : EuclideanSpace ℝ (Fin k)) ∈ hO.medialSimplex) :
    ∃ Sτ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (k - i))) (k - i),
      Sτ.points 0 = 0 ∧
        Set.range Sτ.points = medialProj hO.le '' (hO.medialSimplex : Set _) := by
  let s := hO.medialSimplex.image (medialProj hO.le)
  have h0s : (0 : EuclideanSpace ℝ (Fin (k - i))) ∈ s := Finset.mem_image.mpr ⟨0, h0, map_zero _⟩
  have hcard : s.card = (k - i) + 1 := by
    rw [Finset.card_image_of_injOn halign.injOn_medialProj_medialSimplex, hO.card_medialSimplex]
  let emb : s ↪ hO.medialSimplex :=
    ⟨fun y ↦ ⟨(Finset.mem_image.mp y.2).choose, (Finset.mem_image.mp y.2).choose_spec.1⟩,
      fun y₁ y₂ h ↦ Subtype.ext <| by
        rw [← (Finset.mem_image.mp y₁.2).choose_spec.2,
          ← (Finset.mem_image.mp y₂.2).choose_spec.2]
        exact congrArg (fun q : hO.medialSimplex ↦ medialProj hO.le q.1) h⟩
  have hind : AffineIndependent ℝ ((↑) : s → EuclideanSpace ℝ (Fin (k - i))) :=
    ((funext fun y ↦ ((Finset.mem_image.mp y.2).choose_spec.2).symm) :
      ((↑) : s → _) = (fun z : hO.medialSimplex ↦ medialProj hO.le z.1) ∘ emb) ▸
      halign.affineIndependent_medialProj_medialSimplex.comp_embedding emb
  simpa only [s, Finset.coe_image] using exists_simplex_points_zero_eq_zero h0s hcard hind

/-- Existence of a projected facet `i`-simplex `Sω` in `ℝ^i` with `Sω.points 0 = 0` and vertex
range `ω.1`. -/
theorem exists_projectedFacet_simplex (halign : IsMedialAligned hO)
    (ω : halign.projectedOrange.facets) :
    ∃ Sω : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin i)) i,
      Sω.points 0 = 0 ∧ Set.range Sω.points = (ω.1 : Set _) :=
  exists_simplex_points_zero_eq_zero (halign.zero_mem_of_mem_projectedOrange_facets ω.2)
    (halign.mem_projectedOrange_facets_iff_card_eq.mp ω.2).2 (halign.projectedOrange.indep ω.2.1)

private lemma card_liftedFacet_finset (halign : IsMedialAligned hO)
    (h0 : (0 : EuclideanSpace ℝ (Fin k)) ∈ hO.medialSimplex)
    {ω : Finset (EuclideanSpace ℝ (Fin i))} (hω : ω ∈ halign.projectedOrange.facets) :
    (ω.image (embedProj hO.le) ∪ hO.medialSimplex).card = k + 1 := by
  have h0ω := halign.zero_mem_of_mem_projectedOrange_facets hω
  have heq : ω.image (embedProj hO.le) ∪ hO.medialSimplex =
      (ω.erase 0).image (embedProj hO.le) ∪ hO.medialSimplex := by
    conv_lhs => rw [← Finset.insert_erase h0ω, Finset.image_insert, map_zero, Finset.insert_union,
      Finset.insert_eq_of_mem (Finset.mem_union_right _ h0)]
  have hdisj : Disjoint ((ω.erase 0).image (embedProj hO.le)) hO.medialSimplex :=
    Finset.disjoint_left.mpr fun z hz hτ ↦ by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
      exact (Finset.ne_of_mem_erase hu) (by simpa using halign.orangeProj_eq_zero hτ)
  rw [heq, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (embedProj_injective hO.le), Finset.card_erase_of_mem h0ω,
    (halign.mem_projectedOrange_facets_iff_card_eq.mp hω).2, hO.card_medialSimplex]
  have := hO.le; omega

private lemma affineIndependent_lifted_sub (halign : IsMedialAligned hO)
    (h0 : (0 : EuclideanSpace ℝ (Fin k)) ∈ hO.medialSimplex)
    {s : Finset (EuclideanSpace ℝ (Fin k))} {ω : Finset (EuclideanSpace ℝ (Fin i))}
    (hω : ω ∈ halign.projectedOrange.facets)
    (hs : s ⊆ ω.image (embedProj hO.le) ∪ hO.medialSimplex) :
    AffineIndependent ℝ ((↑) : s → EuclideanSpace ℝ (Fin k)) := by
  obtain ⟨Sω, hSω0, hSω_range⟩ := halign.exists_projectedFacet_simplex ⟨ω, hω⟩
  obtain ⟨Sτ, hSτ0, hSτ_range⟩ := halign.exists_medialSimplex_simplex h0
  let J := joinSimplex hO.le Sω hSω0 Sτ hSτ0
  have hrange := range_joinSimplex_points hO.le Sω hSω0 Sτ hSτ0 hSω_range h0
    (fun _ hz ↦ halign.orangeProj_eq_zero hz) hSτ_range
  have hex : ∀ x : s, ∃ c : Fin (k + 1), J.points c = x.1 := fun x ↦ by
    have hmem : x.1 ∈ ((ω.image (embedProj hO.le) ∪ hO.medialSimplex : Finset _) : Set _) := hs x.2
    rwa [← hrange] at hmem
  let emb : s ↪ Fin (k + 1) :=
    ⟨fun x ↦ (hex x).choose, fun x₁ x₂ h ↦ Subtype.ext <| by
      rw [← (hex x₁).choose_spec, ← (hex x₂).choose_spec]; exact congrArg J.points h⟩
  exact ((funext fun x ↦ ((hex x).choose_spec).symm) : ((↑) : s → _) = J.points ∘ emb) ▸
    J.independent.comp_embedding emb

private lemma barycentricCoordAffine_succ_smul {m : ℕ}
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin m)) m) (h0 : S.points 0 = 0)
    (s : Fin m) (μ : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    S.barycentricCoordAffine finrank_euclideanSpace_fin s.succ (μ • x) =
      μ * S.barycentricCoordAffine finrank_euclideanSpace_fin s.succ x := by
  let L := S.barycentricCoordAffine finrank_euclideanSpace_fin s.succ
  have hL0 : L 0 = 0 := by
    have hp := S.barycentricCoordAffine_points finrank_euclideanSpace_fin s.succ 0
    rwa [h0, ite_eq_right_iff.mpr fun h ↦ (Fin.succ_ne_zero s h).elim] at hp
  simpa [L, AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_ring, hL0] using
    L.apply_lineMap (0 : EuclideanSpace ℝ (Fin m)) x μ

private lemma mem_convexHull_sub_simplex_iff {m : ℕ}
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin m)) m) {F s : Finset (EuclideanSpace ℝ (Fin m))}
    (hr : Set.range S.points = (F : Set _)) (hs : s ⊆ F) {z : EuclideanSpace ℝ (Fin m)} :
    z ∈ convexHull ℝ (s : Set _) ↔ s.Nonempty ∧
      (∀ c : Fin (m + 1), 0 ≤ S.barycentricCoordAffine finrank_euclideanSpace_fin c z) ∧
      ∀ c : Fin (m + 1), S.points c ∉ s →
        S.barycentricCoordAffine finrank_euclideanSpace_fin c z = 0 := by
  let K : Finset (Fin (m + 1)) := Finset.univ.filter fun c ↦ S.points c ∈ s
  have hK_img : S.points '' (K : Set _) = (s : Set _) := by
    ext p; simp only [K, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_image]
    exact ⟨fun ⟨_, hcs, hcp⟩ ↦ hcp ▸ hcs, fun hps ↦
      let ⟨c, hc⟩ : p ∈ Set.range S.points := hr.symm ▸ hs hps
      ⟨c, show S.points c ∈ s from hc.symm ▸ hps, hc⟩⟩
  have hk_ne : s.Nonempty → K.Nonempty := fun ⟨p₀, hp₀⟩ ↦
    let ⟨c₀, hc₀⟩ : p₀ ∈ Set.range S.points := hr.symm ▸ hs hp₀
    ⟨c₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc₀ ▸ hp₀⟩⟩
  refine ⟨fun hz ↦ ?_, fun ⟨hne, hnn, hzero⟩ ↦ ?_⟩
  · have hne := Finset.coe_nonempty.mp ((convexHull_nonempty_iff (𝕜 := ℝ)).mp ⟨z, hz⟩)
    obtain ⟨hnn, hzero⟩ := (S.mem_convexHull_image_points_iff finrank_euclideanSpace_fin
      (hk_ne hne)).mp (hK_img.symm ▸ hz)
    exact ⟨hne, hnn, fun c hc ↦ hzero c fun hcK ↦ hc (Finset.mem_filter.mp hcK).2⟩
  · rw [← hK_img]
    exact (S.mem_convexHull_image_points_iff finrank_euclideanSpace_fin (hk_ne hne)).mpr
      ⟨hnn, fun c hcK ↦ hzero c fun hcs ↦ hcK (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcs⟩)⟩

private lemma lifted_slice_filter_mem_projectedOrange (halign : IsMedialAligned hO)
    (Sτ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (k - i))) (k - i)) (hSτ0 : Sτ.points 0 = 0)
    (z : EuclideanSpace ℝ (Fin k))
    (hmu0 : Sτ.barycentricCoordAffine finrank_euclideanSpace_fin 0 (medialProj hO.le z) ≠ 0)
    (hmu0_nn : 0 ≤ Sτ.barycentricCoordAffine finrank_euclideanSpace_fin 0 (medialProj hO.le z))
    (Sω : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin i)) i) (hSω0 : Sω.points 0 = 0)
    {ω : Finset (EuclideanSpace ℝ (Fin i))} (hω : ω ∈ halign.projectedOrange.facets)
    (hSω_r : Set.range Sω.points = (ω : Set _)) {s : Finset (EuclideanSpace ℝ (Fin k))}
    (hnn : ∀ c, 0 ≤ (joinSimplex hO.le Sω hSω0 Sτ hSτ0).barycentricCoordAffine
      finrank_euclideanSpace_fin c z)
    (hzero : ∀ c, (joinSimplex hO.le Sω hSω0 Sτ hSτ0).points c ∉ s →
      (joinSimplex hO.le Sω hSω0 Sτ hSτ0).barycentricCoordAffine
        finrank_euclideanSpace_fin c z = 0) :
    let u := (Sτ.barycentricCoordAffine finrank_euclideanSpace_fin 0 (medialProj hO.le z))⁻¹ •
      orangeProj hO.le z
    (ω.filter fun v ↦ embedProj hO.le v ∈ s) ∈ halign.projectedOrange.faces ∧
      u ∈ convexHull ℝ (((ω.filter fun v ↦ embedProj hO.le v ∈ s) : Finset _) : Set _) := by
  let mu0 := Sτ.barycentricCoordAffine finrank_euclideanSpace_fin 0 (medialProj hO.le z)
  let u := mu0⁻¹ • orangeProj hO.le z
  let J := joinSimplex hO.le Sω hSω0 Sτ hSτ0
  have hsucc : ∀ s' : Fin i, Sω.barycentricCoordAffine finrank_euclideanSpace_fin s'.succ u =
      mu0⁻¹ * J.barycentricCoordAffine finrank_euclideanSpace_fin (joinProjIdx hO.le s') z :=
    fun s' ↦ by
      rw [barycentricCoordAffine_joinSimplex_proj, barycentricCoordAffine_succ_smul Sω hSω0]
  have hzero_u : Sω.barycentricCoordAffine finrank_euclideanSpace_fin 0 u =
      mu0⁻¹ * J.barycentricCoordAffine finrank_euclideanSpace_fin 0 z := by
    have hsum := Sω.sum_barycentricCoordAffine_eq_one finrank_euclideanSpace_fin u
    rw [Fin.sum_univ_succ] at hsum
    rw [show Sω.barycentricCoordAffine finrank_euclideanSpace_fin 0 u = 1 - ∑ s' : Fin i,
        Sω.barycentricCoordAffine finrank_euclideanSpace_fin s'.succ u by linarith,
      Finset.sum_congr rfl fun s' _ ↦ hsucc s', ← Finset.mul_sum,
      Finset.sum_congr rfl fun s' _ ↦
        barycentricCoordAffine_joinSimplex_proj hO.le Sω hSω0 Sτ hSτ0 s' z,
      barycentricCoordAffine_joinSimplex_zero_eq_sub_sum]
    set Ssum := ∑ s' : Fin i,
      Sω.barycentricCoordAffine finrank_euclideanSpace_fin s'.succ (orangeProj hO.le z)
    change 1 - mu0⁻¹ * Ssum = mu0⁻¹ * (mu0 - Ssum); rw [mul_sub, inv_mul_cancel₀ hmu0]
  have hu_nn : ∀ a : Fin (i + 1), 0 ≤ Sω.barycentricCoordAffine finrank_euclideanSpace_fin a u :=
    Fin.cases (hzero_u ▸ mul_nonneg (inv_nonneg.mpr hmu0_nn) (hnn 0))
      (fun s' ↦ hsucc s' ▸ mul_nonneg (inv_nonneg.mpr hmu0_nn) (hnn _))
  have hu_z : ∀ a : Fin (i + 1), Sω.points a ∉ (ω.filter fun v ↦ embedProj hO.le v ∈ s) →
      Sω.barycentricCoordAffine finrank_euclideanSpace_fin a u = 0 := fun a ha ↦ by
    have hnot : embedProj hO.le (Sω.points a) ∉ s := fun hm ↦
      ha (Finset.mem_filter.mpr ⟨Finset.mem_coe.mp (hSω_r ▸ ⟨a, rfl⟩), hm⟩)
    cases a using Fin.cases with
    | zero => rw [hSω0, map_zero] at hnot; rw [hzero_u, hzero 0 (by simpa [J] using hnot), mul_zero]
    | succ s' => rw [hsucc, hzero (joinProjIdx hO.le s') (by simpa [J] using hnot), mul_zero]
  have hU_ne : (ω.filter fun v ↦ embedProj hO.le v ∈ s).Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h1 := Sω.sum_barycentricCoordAffine_eq_one finrank_euclideanSpace_fin u
    have h0_all : ∑ a : Fin (i + 1), Sω.barycentricCoordAffine finrank_euclideanSpace_fin a u = 0 :=
      Finset.sum_eq_zero fun a _ ↦ hu_z a (hempty ▸ Finset.notMem_empty _)
    linarith
  exact ⟨halign.projectedOrange.down_closed hω.1 (Finset.filter_subset _ ω) hU_ne,
    (mem_convexHull_sub_simplex_iff Sω hSω_r (Finset.filter_subset _ ω)).mpr ⟨hU_ne, hu_nn, hu_z⟩⟩

private lemma inter_convexHull_lifted_subset (halign : IsMedialAligned hO)
    (h0 : (0 : EuclideanSpace ℝ (Fin k)) ∈ hO.medialSimplex) {s₁ s₂ ω₁ ω₂}
    (hω₁ : ω₁ ∈ halign.projectedOrange.facets)
    (hs₁ : s₁ ⊆ ω₁.image (embedProj hO.le) ∪ hO.medialSimplex)
    (hω₂ : ω₂ ∈ halign.projectedOrange.facets)
    (hs₂ : s₂ ⊆ ω₂.image (embedProj hO.le) ∪ hO.medialSimplex) :
    convexHull ℝ (s₁ : Set (EuclideanSpace ℝ (Fin k))) ∩
        convexHull ℝ (s₂ : Set (EuclideanSpace ℝ (Fin k))) ⊆
      convexHull ℝ ((s₁ ∩ s₂ : Finset _) : Set (EuclideanSpace ℝ (Fin k))) := by
  obtain ⟨Sτ, hSτ0, hSτ_range⟩ := halign.exists_medialSimplex_simplex h0
  obtain ⟨Sω₁, hSω₁0, hSω₁_range⟩ := halign.exists_projectedFacet_simplex ⟨ω₁, hω₁⟩
  obtain ⟨Sω₂, hSω₂0, hSω₂_range⟩ := halign.exists_projectedFacet_simplex ⟨ω₂, hω₂⟩
  let J₁ := joinSimplex hO.le Sω₁ hSω₁0 Sτ hSτ0
  let J₂ := joinSimplex hO.le Sω₂ hSω₂0 Sτ hSτ0
  have hr₁ := range_joinSimplex_points hO.le Sω₁ hSω₁0 Sτ hSτ0 hSω₁_range h0
    (fun _ hz ↦ halign.orangeProj_eq_zero hz) hSτ_range
  have hr₂ := range_joinSimplex_points hO.le Sω₂ hSω₂0 Sτ hSτ0 hSω₂_range h0
    (fun _ hz ↦ halign.orangeProj_eq_zero hz) hSτ_range
  rintro z ⟨hz₁, hz₂⟩
  obtain ⟨_, hnn₁, hzero₁⟩ := (mem_convexHull_sub_simplex_iff J₁ hr₁ hs₁).mp hz₁
  obtain ⟨_, hnn₂, hzero₂⟩ := (mem_convexHull_sub_simplex_iff J₂ hr₂ hs₂).mp hz₂
  set x := orangeProj hO.le z; set y := medialProj hO.le z
  set mu := Sτ.barycentricCoordAffine finrank_euclideanSpace_fin
  set lam₁ := Sω₁.barycentricCoordAffine finrank_euclideanSpace_fin
  have hlam₁_nn : ∀ s : Fin i, 0 ≤ lam₁ s.succ x := fun s ↦ by
    simpa [J₁, x, lam₁] using hnn₁ (joinProjIdx hO.le s)
  have hmu0_ge : ∑ s : Fin i, lam₁ s.succ x ≤ mu 0 y := by
    have h0' := hnn₁ 0; rw [barycentricCoordAffine_joinSimplex_zero_eq_sub_sum] at h0'; linarith
  have hmu0_nn : 0 ≤ mu 0 y := (Finset.sum_nonneg fun s _ ↦ hlam₁_nn s).trans hmu0_ge
  have hmed_supp : ∀ t : Fin (k - i), mu t.succ y ≠ 0 →
      J₁.points (joinMedialIdx hO.le t) ∈ s₁ ∩ s₂ := fun t hne ↦ Finset.mem_inter.mpr
    ⟨by_contra fun hnot ↦ hne (by simpa [J₁, mu, y] using hzero₁ (joinMedialIdx hO.le t) hnot),
     by_contra fun hnot ↦ hne (by
      rw [show J₁.points (joinMedialIdx hO.le t) = J₂.points (joinMedialIdx hO.le t) by
        simp [J₁, J₂]] at hnot
      simpa [J₂, mu, y] using hzero₂ (joinMedialIdx hO.le t) hnot)⟩
  have hvanish : ∀ c : Fin (k + 1), J₁.points c ∉ s₁ ∩ s₂ →
      J₁.barycentricCoordAffine finrank_euclideanSpace_fin c z = 0 := by
    by_cases hmu0 : mu 0 y = 0
    · have hsum0 : ∑ s : Fin i, lam₁ s.succ x = 0 :=
        le_antisymm (hmu0 ▸ hmu0_ge) (Finset.sum_nonneg fun s _ ↦ hlam₁_nn s)
      have hlam0 := (Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦ hlam₁_nn s).mp hsum0
      intro c hc; obtain ⟨idx, rfl⟩ := (joinIdxEquiv hO.le).surjective c
      rcases idx with a | t
      · cases a using Fin.cases with
        | zero =>
          rw [joinIdxEquiv_inl_zero, barycentricCoordAffine_joinSimplex_zero_eq_sub_sum]
          change mu 0 y - ∑ s : Fin i, lam₁ s.succ x = 0; rw [hmu0, hsum0, sub_self]
        | succ s =>
          rw [joinIdxEquiv_inl_succ, barycentricCoordAffine_joinSimplex_proj]
          exact hlam0 s (Finset.mem_univ s)
      · rw [joinIdxEquiv_inr] at hc ⊢; by_contra hne
        rw [barycentricCoordAffine_joinSimplex_medial] at hne; exact hc (hmed_supp t hne)
    · obtain ⟨hU₁_f, hu₁⟩ := halign.lifted_slice_filter_mem_projectedOrange Sτ hSτ0 z hmu0 hmu0_nn
        Sω₁ hSω₁0 hω₁ hSω₁_range hnn₁ hzero₁
      obtain ⟨hU₂_f, hu₂⟩ := halign.lifted_slice_filter_mem_projectedOrange Sτ hSτ0 z hmu0 hmu0_nn
        Sω₂ hSω₂0 hω₂ hSω₂_range hnn₂ hzero₂
      have hu_inter := halign.projectedOrange.inter_subset_convexHull hU₁_f hU₂_f ⟨hu₁, hu₂⟩
      rw [← Finset.coe_inter] at hu_inter
      obtain ⟨_, _, hu_z12⟩ := (mem_convexHull_sub_simplex_iff Sω₁ hSω₁_range
        (Finset.inter_subset_left.trans (Finset.filter_subset _ ω₁))).mp hu_inter
      set u := (mu 0 y)⁻¹ • x; have hx_u : x = mu 0 y • u := (smul_inv_smul₀ hmu0 x).symm
      intro c hc; obtain ⟨idx, rfl⟩ := (joinIdxEquiv hO.le).surjective c
      rcases idx with a | t
      · have ha_not : Sω₁.points a ∉ (ω₁.filter fun v ↦ embedProj hO.le v ∈ s₁) ∩
            (ω₂.filter fun v ↦ embedProj hO.le v ∈ s₂) := fun hmem ↦ by
          obtain ⟨hm₁, hm₂⟩ := Finset.mem_inter.mp hmem
          have hemb := Finset.mem_inter.mpr
            ⟨(Finset.mem_filter.mp hm₁).2, (Finset.mem_filter.mp hm₂).2⟩
          cases a using Fin.cases with
          | zero =>
            rw [hSω₁0, map_zero] at hemb
            exact hc (by simpa [J₁, joinIdxEquiv_inl_zero] using hemb)
          | succ s' => exact hc (by simpa [J₁, joinIdxEquiv_inl_succ] using hemb)
        have hu_a0 := hu_z12 a ha_not
        cases a using Fin.cases with
        | zero =>
          rw [joinIdxEquiv_inl_zero, barycentricCoordAffine_joinSimplex_zero_eq_sub_sum]
          change mu 0 y - ∑ s' : Fin i, lam₁ s'.succ x = 0
          have hlin : ∑ s' : Fin i, lam₁ s'.succ x = mu 0 y * ∑ s' : Fin i, lam₁ s'.succ u := by
            rw [hx_u, Finset.mul_sum]; exact Finset.sum_congr rfl fun s' _ ↦
              barycentricCoordAffine_succ_smul Sω₁ hSω₁0 s' (mu 0 y) u
          have hsum_u := Sω₁.sum_barycentricCoordAffine_eq_one finrank_euclideanSpace_fin u
          rw [Fin.sum_univ_succ, hu_a0, zero_add] at hsum_u; rw [hlin, hsum_u, mul_one, sub_self]
        | succ s' =>
          rw [joinIdxEquiv_inl_succ, barycentricCoordAffine_joinSimplex_proj]
          change lam₁ s'.succ x = 0
          rw [hx_u, barycentricCoordAffine_succ_smul Sω₁ hSω₁0 s' (mu 0 y) u, hu_a0, mul_zero]
      · rw [joinIdxEquiv_inr] at hc ⊢; by_contra hne
        rw [barycentricCoordAffine_joinSimplex_medial] at hne; exact hc (hmed_supp t hne)
  have hne_inter : (s₁ ∩ s₂).Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h1 := J₁.sum_barycentricCoordAffine_eq_one finrank_euclideanSpace_fin z
    have h0_all : ∑ c : Fin (k + 1), J₁.barycentricCoordAffine finrank_euclideanSpace_fin c z = 0 :=
      Finset.sum_eq_zero fun c _ ↦ hvanish c (hempty ▸ Finset.notMem_empty _)
    linarith
  exact (mem_convexHull_sub_simplex_iff J₁ hr₁ (Finset.inter_subset_left.trans hs₁)).mpr
    ⟨hne_inter, hnn₁, hvanish⟩

/-- **Standard Lifted Orange** ($\mathcal{O}' = \mathcal{C} * \tau$, Section 5): the geometric
simplicial complex in `EuclideanSpace ℝ (Fin k)` whose faces are all nonempty subsets of
`ω.image (embedProj hO.le) ∪ hO.medialSimplex` as `ω` ranges over `halign.projectedOrange.facets`.
-/
noncomputable def liftedOrange (halign : IsMedialAligned hO)
    (h0 : (0 : EuclideanSpace ℝ (Fin k)) ∈ hO.medialSimplex) :
    SimplicialComplex ℝ (EuclideanSpace ℝ (Fin k)) where
  faces := {s : Finset (EuclideanSpace ℝ (Fin k)) |
    s.Nonempty ∧ ∃ ω ∈ halign.projectedOrange.facets,
      s ⊆ ω.image (embedProj hO.le) ∪ hO.medialSimplex}
  isRelLowerSet_faces := fun {_} ⟨hs_ne, ω, hω, hs_sub⟩ ↦
    ⟨hs_ne, fun {_} hsub hne ↦ ⟨hne, ω, hω, hsub.trans hs_sub⟩⟩
  indep := fun {_} ⟨_, _, hω, hs_sub⟩ ↦ halign.affineIndependent_lifted_sub h0 hω hs_sub
  inter_subset_convexHull := fun {_ _} ⟨_, _, hω₁, hs₁⟩ ⟨_, _, hω₂, hs₂⟩ ↦ by
    rw [← Finset.coe_inter]; exact halign.inter_convexHull_lifted_subset h0 hω₁ hs₁ hω₂ hs₂

theorem faces_liftedOrange_def (halign : IsMedialAligned hO)
    (h0 : (0 : EuclideanSpace ℝ (Fin k)) ∈ hO.medialSimplex) :
    (halign.liftedOrange h0).faces = {s : Finset (EuclideanSpace ℝ (Fin k)) |
      s.Nonempty ∧ ∃ ω ∈ halign.projectedOrange.facets,
        s ⊆ ω.image (embedProj hO.le) ∪ hO.medialSimplex} := by rfl

/-- Join characterization of faces of `liftedOrange`:
$\mathcal{O}' = \{\omega * v_1 * \dots * v_{k-i} : \omega \in \mathcal{C}\}$. -/
theorem mem_liftedOrange_faces_iff (halign : IsMedialAligned hO)
    (h0 : (0 : EuclideanSpace ℝ (Fin k)) ∈ hO.medialSimplex)
    {s : Finset (EuclideanSpace ℝ (Fin k))} : s ∈ (halign.liftedOrange h0).faces ↔
      s.Nonempty ∧ ∃ A B, (A = ∅ ∨ A ∈ halign.projectedOrange.faces) ∧
        B ⊆ hO.medialSimplex.erase 0 ∧ s = A.image (embedProj hO.le) ∪ B := by
  rw [faces_liftedOrange_def]
  refine ⟨fun ⟨hs_ne, ω, hω, hs⟩ ↦ ⟨hs_ne, ?_⟩, fun ⟨hs_ne, A, B, hA, hB, hs⟩ ↦ ⟨hs_ne, ?_⟩⟩
  · let A := ω.filter fun u ↦ embedProj hO.le u ∈ s
    let B := s ∩ hO.medialSimplex.erase 0
    refine ⟨A, B, if hAe : A = ∅ then Or.inl hAe else
      Or.inr (halign.projectedOrange.down_closed hω.1 (Finset.filter_subset _ ω)
        (Finset.nonempty_of_ne_empty hAe)), Finset.inter_subset_right, ?_⟩
    ext z; simp only [A, B, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_inter, Finset.mem_erase]
    refine ⟨fun hzs ↦ ?_, fun h ↦ h.elim (fun ⟨_, ⟨_, hus⟩, hz⟩ ↦ hz ▸ hus) (·.1)⟩
    rcases Finset.mem_union.mp (hs hzs) with himg | hτ
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp himg; exact Or.inl ⟨u, ⟨hu, hzs⟩, rfl⟩
    · by_cases hz0 : z = 0
      · subst hz0; exact Or.inl ⟨0, ⟨halign.zero_mem_of_mem_projectedOrange_facets hω,
          by simpa only [map_zero] using hzs⟩, map_zero _⟩
      · exact Or.inr ⟨hzs, hz0, hτ⟩
  · subst hs; have hB_sub : B ⊆ hO.medialSimplex := hB.trans (Finset.erase_subset _ _)
    rcases hA with rfl | hA_face
    · obtain ⟨ω, hω⟩ := halign.isOrange_projectedOrange.facets_nonempty
      exact ⟨ω, hω, by simpa using hB_sub.trans Finset.subset_union_right⟩
    · obtain ⟨ω, hω, hAω⟩ := halign.isOrange_projectedOrange.exists_facet_superset hA_face
      exact ⟨ω, hω, Finset.union_subset ((Finset.image_subset_image hAω).trans
        Finset.subset_union_left) (hB_sub.trans Finset.subset_union_right)⟩

/-- `halign.liftedOrange h0` is pure of dimension `k`. -/
theorem isPure_liftedOrange (halign : IsMedialAligned hO)
    (h0 : (0 : EuclideanSpace ℝ (Fin k)) ∈ hO.medialSimplex) :
    (halign.liftedOrange h0).toPreAbstractSimplicialComplex.IsPure k := by
  rw [PreAbstractSimplicialComplex.isPure_iff]; intro s hs
  change s ∈ (halign.liftedOrange h0).faces at hs; rw [faces_liftedOrange_def] at hs
  obtain ⟨_, ω, hω, hs_sub⟩ := hs
  refine ⟨ω.image (embedProj hO.le) ∪ hO.medialSimplex, ?_, hs_sub,
    halign.card_liftedFacet_finset h0 hω⟩
  change _ ∈ (halign.liftedOrange h0).faces; rw [faces_liftedOrange_def]
  exact ⟨hO.medialSimplex_nonempty.mono Finset.subset_union_right, ω, hω, Finset.Subset.rfl⟩

/-- Facets of `halign.liftedOrange h0` are precisely the joins `ω.image (embedProj hO.le) ∪ τ` for
`ω ∈ halign.projectedOrange.facets`. -/
theorem mem_liftedOrange_facets_iff (halign : IsMedialAligned hO)
    (h0 : (0 : EuclideanSpace ℝ (Fin k)) ∈ hO.medialSimplex)
    {σ : Finset (EuclideanSpace ℝ (Fin k))} : σ ∈ (halign.liftedOrange h0).facets ↔
      ∃ ω ∈ halign.projectedOrange.facets, σ = ω.image (embedProj hO.le) ∪ hO.medialSimplex := by
  rw [(halign.liftedOrange h0).mem_facets_iff_of_isPure (halign.isPure_liftedOrange h0),
    faces_liftedOrange_def]
  refine ⟨fun ⟨⟨_, ω, hω, hsub⟩, hcard⟩ ↦ ⟨ω, hω,
      Finset.eq_of_subset_of_card_le hsub (by rw [halign.card_liftedFacet_finset h0 hω, hcard])⟩,
    fun ⟨ω, hω, hσ⟩ ↦ ⟨hσ ▸ ⟨hO.medialSimplex_nonempty.mono Finset.subset_union_right, ω, hω,
      Finset.Subset.rfl⟩, hσ ▸ halign.card_liftedFacet_finset h0 hω⟩⟩

/-- Canonical lifted facet `ω.1.image (embedProj hO.le) ∪ hO.medialSimplex` of `liftedOrange`. -/
noncomputable def liftedFacet (halign : IsMedialAligned hO)
    (h0 : (0 : EuclideanSpace ℝ (Fin k)) ∈ hO.medialSimplex)
    (ω : halign.projectedOrange.facets) : (halign.liftedOrange h0).facets :=
  ⟨ω.1.image (embedProj hO.le) ∪ hO.medialSimplex,
    (halign.mem_liftedOrange_facets_iff h0).mpr ⟨ω.1, ω.2, rfl⟩⟩

theorem coe_liftedFacet_def (halign : IsMedialAligned hO)
    (h0 : (0 : EuclideanSpace ℝ (Fin k)) ∈ hO.medialSimplex) (ω : halign.projectedOrange.facets) :
    ((halign.liftedFacet h0 ω : (halign.liftedOrange h0).facets) :
      Finset (EuclideanSpace ℝ (Fin k))) = ω.1.image (embedProj hO.le) ∪ hO.medialSimplex := by rfl

@[simp, grind =] theorem coe_liftedFacet (halign : IsMedialAligned hO)
    (h0 : (0 : EuclideanSpace ℝ (Fin k)) ∈ hO.medialSimplex) (ω : halign.projectedOrange.facets) :
    ((halign.liftedFacet h0 ω : (halign.liftedOrange h0).facets) :
      Finset (EuclideanSpace ℝ (Fin k))) = ω.1.image (embedProj hO.le) ∪ hO.medialSimplex := by rfl

/-- `halign.liftedOrange h0` is a `(k, i)`-orange in `EuclideanSpace ℝ (Fin k)`. -/
theorem isOrange_liftedOrange (halign : IsMedialAligned hO)
    (h0 : (0 : EuclideanSpace ℝ (Fin k)) ∈ hO.medialSimplex) :
    IsOrange (halign.liftedOrange h0) k i := by
  rw [isOrange_iff]; refine ⟨hO.le, ?_, halign.isPure_liftedOrange h0, ?_⟩
  · refine (halign.isOrange_projectedOrange.facets_finite.biUnion
      (t := fun ω ↦ ((ω.image (embedProj hO.le) ∪ hO.medialSimplex).powerset :
        Set (Finset (EuclideanSpace ℝ (Fin k)))))
      fun _ _ ↦ Finset.finite_toSet _).subset fun s hs ↦ ?_
    rw [faces_liftedOrange_def] at hs; obtain ⟨_, ω, hω, hsub⟩ := hs
    exact Set.mem_biUnion hω (Finset.mem_coe.mpr (Finset.mem_powerset.mpr hsub))
  · obtain ⟨ω₀, hω₀⟩ := halign.isOrange_projectedOrange.facets_nonempty
    refine ⟨hO.medialSimplex, ⟨(faces_liftedOrange_def halign h0).symm ▸
        ⟨hO.medialSimplex_nonempty, ω₀, hω₀, Finset.subset_union_right⟩,
      hO.card_medialSimplex, fun σ hσ ↦
        let ⟨_, _, h⟩ := (halign.mem_liftedOrange_facets_iff h0).mp hσ
        h ▸ Finset.subset_union_right⟩,
      fun τ' ⟨_, hcard', hsub'⟩ ↦ Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_)
        (hO.card_medialSimplex.trans hcard'.symm).le⟩
    by_contra hzτ
    have hz_all : ∀ ω ∈ halign.projectedOrange.facets, z ∈ ω.image (embedProj hO.le) :=
      fun ω hω ↦ (Finset.mem_union.mp (hsub' _
        ((halign.mem_liftedOrange_facets_iff h0).mpr ⟨ω, hω, rfl⟩) hz)).resolve_right hzτ
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (hz_all ω₀ hω₀)
    have hu0 : u ≠ 0 := fun hu ↦ hzτ (by rw [hu, map_zero]; exact h0)
    have hu_sub : ∀ ω ∈ halign.projectedOrange.facets, {u} ⊆ ω := fun ω hω ↦
      let ⟨_, hu', heq⟩ := Finset.mem_image.mp (hz_all ω hω)
      Finset.singleton_subset_iff.mpr (embedProj_injective hO.le heq ▸ hu')
    have heq_med := halign.isOrange_projectedOrange.eq_medialSimplex_of_subset_facets
      (halign.projectedOrange.down_closed hω₀.1 (hu_sub ω₀ hω₀) (Finset.singleton_nonempty u))
      (by simp) hu_sub
    rw [halign.medialSimplex_projectedOrange] at heq_med
    exact hu0 (Finset.singleton_injective heq_med)

/-- The medial simplex of `halign.liftedOrange h0` equals `hO.medialSimplex`. -/
@[simp] theorem medialSimplex_liftedOrange (halign : IsMedialAligned hO)
    (h0 : (0 : EuclideanSpace ℝ (Fin k)) ∈ hO.medialSimplex) :
    (halign.isOrange_liftedOrange h0).medialSimplex = hO.medialSimplex :=
  ((halign.isOrange_liftedOrange h0).eq_medialSimplex_of_subset_facets (by
      obtain ⟨ω₀, hω₀⟩ := halign.isOrange_projectedOrange.facets_nonempty
      rw [faces_liftedOrange_def]
      exact ⟨hO.medialSimplex_nonempty, ω₀, hω₀, Finset.subset_union_right⟩)
    hO.card_medialSimplex fun σ hσ ↦
      let ⟨_, _, h⟩ := (halign.mem_liftedOrange_facets_iff h0).mp hσ
      h ▸ Finset.subset_union_right).symm

/-- `halign.liftedOrange h0` is medial-aligned. -/
theorem isMedialAligned_liftedOrange (halign : IsMedialAligned hO)
    (h0 : (0 : EuclideanSpace ℝ (Fin k)) ∈ hO.medialSimplex) :
    IsMedialAligned (halign.isOrange_liftedOrange h0) := by
  rw [isMedialAligned_iff, halign.medialSimplex_liftedOrange h0]
  exact fun _ hz ↦ halign.orangeProj_eq_zero hz

/-- The projected orange of `halign.liftedOrange h0` equals `halign.projectedOrange`. -/
@[simp] theorem projectedOrange_liftedOrange (halign : IsMedialAligned hO)
    (h0 : (0 : EuclideanSpace ℝ (Fin k)) ∈ hO.medialSimplex) :
    (halign.isMedialAligned_liftedOrange h0).projectedOrange = halign.projectedOrange := by
  ext ω'
  rw [(halign.isMedialAligned_liftedOrange h0).mem_projectedOrange_faces_iff]
  refine ⟨fun ⟨s, hs, hps⟩ ↦ ?_, fun hω' ↦ ?_⟩
  · subst hps; rw [faces_liftedOrange_def] at hs; obtain ⟨hs_ne, ω, hω, hs_sub⟩ := hs
    have hproj_sub : projFace hO.le s ⊆ ω := (projFace_mono hs_sub).trans <| by
      rw [projFace_union, halign.projFace_medialSimplex]
      refine Finset.union_subset (fun y hy ↦ ?_)
        (Finset.singleton_subset_iff.mpr (halign.zero_mem_of_mem_projectedOrange_facets hω))
      obtain ⟨z, hz, rfl⟩ := mem_projFace_iff.mp hy; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
      rwa [orangeProj_embedProj]
    exact halign.projectedOrange.down_closed hω.1 hproj_sub (projFace_nonempty_iff.mpr hs_ne)
  · obtain ⟨ω, hω, hsub⟩ := halign.isOrange_projectedOrange.exists_facet_superset hω'
    refine ⟨ω'.image (embedProj hO.le), ?_, ?_⟩
    · rw [faces_liftedOrange_def]
      exact ⟨(halign.projectedOrange.nonempty_of_mem_faces hω').image _, ω, hω,
        (Finset.image_subset_image hsub).trans Finset.subset_union_left⟩
    · ext u; rw [mem_projFace_iff]
      exact ⟨fun ⟨_, hz, hzu⟩ ↦ let ⟨v, hv, hvu⟩ := Finset.mem_image.mp hz
        (orangeProj_embedProj hO.le v ▸ hvu ▸ hzu) ▸ hv,
        fun hu ↦ ⟨embedProj hO.le u, Finset.mem_image_of_mem _ hu, orangeProj_embedProj hO.le u⟩⟩

/-- Graded `ℝ`-linear isomorphism `O.splineSpace r d ≃ₗ[ℝ] (halign.liftedOrange h0).splineSpace r d`
induced by Corollary 3.2 (`splineSpaceEquivOfProjectedOrangeEq`). -/
noncomputable def splineSpaceEquivLiftedOrange (halign : IsMedialAligned hO)
    (h0 : (0 : EuclideanSpace ℝ (Fin k)) ∈ hO.medialSimplex) (r d : ℕ) :
    O.splineSpace r d ≃ₗ[ℝ] (halign.liftedOrange h0).splineSpace r d :=
  halign.splineSpaceEquivOfProjectedOrangeEq (halign.isMedialAligned_liftedOrange h0)
    (halign.projectedOrange_liftedOrange h0).symm r d

/-- Equality of graded spline dimensions `dim S^r_d(O) = dim S^r_d(liftedOrange)` (Cor. 3.2). -/
theorem finrank_splineSpace_liftedOrange (halign : IsMedialAligned hO)
    (h0 : (0 : EuclideanSpace ℝ (Fin k)) ∈ hO.medialSimplex) (r d : ℕ) :
    Module.finrank ℝ (O.splineSpace r d) =
      Module.finrank ℝ ((halign.liftedOrange h0).splineSpace r d) :=
  (halign.splineSpaceEquivLiftedOrange h0 r d).finrank_eq

end IsMedialAligned

/-! ### 4. Bernstein--Bézier Layer Decomposition Isomorphism on `liftedOrange` -/

section BernsteinLayerDecomposition

/-- **Bernstein Polynomial Factorization Identity** on `joinSimplex` for `γ ↔ ⟨β, ℓ⟩`. -/
theorem bernsteinPoly_joinSimplex_symm {k i d : ℕ} (hik : i ≤ k)
    (Sω : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin i)) i) (hSω0 : Sω.points 0 = 0)
    (Sτ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (k - i))) (k - i)) (hSτ0 : Sτ.points 0 = 0)
    (β : SimplexMultiIndex (k - i) d) (ℓ : SimplexMultiIndex i (β.1 0))
    (z : EuclideanSpace ℝ (Fin k)) :
    (joinSimplex hik Sω hSω0 Sτ hSτ0).bernsteinPoly finrank_euclideanSpace_fin d
        ((joinMultiIndexEquiv i k d hik).symm ⟨β, ℓ⟩) z =
      ((Nat.multinomial Finset.univ β.1 : ℝ) *
        ∏ t : Fin (k - i),
          Sτ.barycentricCoordAffine finrank_euclideanSpace_fin t.succ (medialProj hik z) ^
            β.1 t.succ) *
      ((Nat.multinomial Finset.univ ℓ.1 : ℝ) *
        (Sτ.barycentricCoordAffine finrank_euclideanSpace_fin 0 (medialProj hik z) -
          ∑ s : Fin i,
            Sω.barycentricCoordAffine finrank_euclideanSpace_fin s.succ (orangeProj hik z)) ^
          ℓ.1 0 *
        ∏ s : Fin i,
          Sω.barycentricCoordAffine finrank_euclideanSpace_fin s.succ (orangeProj hik z) ^
            ℓ.1 s.succ) := by
  rw [Affine.Simplex.bernsteinPoly_def, multinomial_joinMultiIndexEquiv_symm, Nat.cast_mul,
    prod_joinIdxEquiv hik, barycentricCoordAffine_joinSimplex_zero_eq_sub_sum,
    joinMultiIndexEquiv_symm_zero]
  simp_rw [barycentricCoordAffine_joinSimplex_proj, joinMultiIndexEquiv_symm_proj,
    barycentricCoordAffine_joinSimplex_medial, joinMultiIndexEquiv_symm_medial]; ring

/-- **Scaled Slice Bernstein Identity**: evaluating `bernsteinPoly` of `joinSimplex` at
`embedProj (μ̃_0(y) • x) + embedMedial y` factors cleanly as `B^{Sτ}_β(y) * B^{Sω}_ℓ(x)` for all
`x ∈ ℝ^i` and `y ∈ ℝ^(k - i)`. -/
theorem bernsteinPoly_joinSimplex_scale {k i d : ℕ} (hik : i ≤ k)
    (Sω : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin i)) i) (hSω0 : Sω.points 0 = 0)
    (Sτ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (k - i))) (k - i)) (hSτ0 : Sτ.points 0 = 0)
    (β : SimplexMultiIndex (k - i) d) (ℓ : SimplexMultiIndex i (β.1 0))
    (x : EuclideanSpace ℝ (Fin i)) (y : EuclideanSpace ℝ (Fin (k - i))) :
    (joinSimplex hik Sω hSω0 Sτ hSτ0).bernsteinPoly finrank_euclideanSpace_fin d
        ((joinMultiIndexEquiv i k d hik).symm ⟨β, ℓ⟩)
        (embedProj hik
          (Sτ.barycentricCoordAffine finrank_euclideanSpace_fin 0 y • x) + embedMedial hik y) =
      Sτ.bernsteinPoly finrank_euclideanSpace_fin d β y *
        Sω.bernsteinPoly finrank_euclideanSpace_fin (β.1 0) ℓ x := by
  set mu0 := Sτ.barycentricCoordAffine finrank_euclideanSpace_fin 0 y
  have hxz : orangeProj hik (embedProj hik (mu0 • x) + embedMedial hik y) = mu0 • x := by simp
  have hyz : medialProj hik (embedProj hik (mu0 • x) + embedMedial hik y) = y := by simp
  rw [bernsteinPoly_joinSimplex_symm, hxz, hyz]
  simp_rw [IsMedialAligned.barycentricCoordAffine_succ_smul Sω hSω0 _ mu0 x, ← Finset.mul_sum,
    mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hsum := Sω.sum_barycentricCoordAffine_eq_one finrank_euclideanSpace_fin x
  rw [Fin.sum_univ_succ] at hsum
  have hlam0 : mu0 - mu0 * ∑ s : Fin i,
      Sω.barycentricCoordAffine finrank_euclideanSpace_fin s.succ x =
      mu0 * Sω.barycentricCoordAffine finrank_euclideanSpace_fin 0 x := by
    rw [show Sω.barycentricCoordAffine finrank_euclideanSpace_fin 0 x = 1 - ∑ s : Fin i,
      Sω.barycentricCoordAffine finrank_euclideanSpace_fin s.succ x by linarith]; ring
  have hmu_pow : mu0 ^ ℓ.1 0 * mu0 ^ ∑ s : Fin i, ℓ.1 s.succ = mu0 ^ β.1 0 := by
    rw [← pow_add, ← Fin.sum_univ_succ ℓ.1, ℓ.sum_eq]
  rw [hlam0, mul_pow, Affine.Simplex.bernsteinPoly_def, Affine.Simplex.bernsteinPoly_def,
    Fin.prod_univ_succ (f := fun b ↦ Sτ.barycentricCoordAffine finrank_euclideanSpace_fin b y ^
      β.1 b),
    Fin.prod_univ_succ (f := fun a ↦ Sω.barycentricCoordAffine finrank_euclideanSpace_fin a x ^
      ℓ.1 a)]
  change _ = _ * (mu0 ^ β.1 0 * _) * _; rw [← hmu_pow]; ring

private lemma exists_finsupp_sum_bernsteinPoly_eq_ite {m d : ℕ}
    (Sτ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin m)) m) (β : SimplexMultiIndex m d) :
    ∃ w : convexHull ℝ (Set.range Sτ.points) →₀ ℝ, ∀ α : SimplexMultiIndex m d,
      w.sum (fun y c ↦ c * Sτ.bernsteinPoly finrank_euclideanSpace_fin d α y.1) =
        if α = β then 1 else 0 := by
  let K := convexHull ℝ (Set.range Sτ.points)
  let T : K → (SimplexMultiIndex m d → ℝ) := fun y α ↦
    Sτ.bernsteinPoly finrank_euclideanSpace_fin d α y.1
  have hW_top : Submodule.span ℝ (Set.range T) = ⊤ := by
    rw [← Submodule.dualAnnihilator_eq_bot_iff, eq_bot_iff]; intro ψ hψ
    let p : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin m)) d :=
      ∑ α, ψ (Pi.single α 1) • Sτ.bernsteinBasis finrank_euclideanSpace_fin d α
    have hp_zero : Set.EqOn p.1 0
        (convexHull ℝ (Sτ.points '' ((Finset.univ : Finset (Fin (m + 1))) : Set _))) := by
      intro u hu
      have hψT := (Submodule.mem_dualAnnihilator ψ).mp hψ _
        (Submodule.subset_span ⟨⟨u, by simpa [K] using hu⟩, rfl⟩)
      rw [show T ⟨u, by simpa [K] using hu⟩ = ∑ α, T ⟨u, by simpa [K] using hu⟩ α •
          Pi.single α (1 : ℝ) by ext α; simp [Finset.sum_apply, Pi.single_apply], map_sum] at hψT
      simpa [p, T, map_smul, smul_eq_mul, mul_comm, Finset.sum_apply,
        Affine.Simplex.bernsteinBasis_apply] using hψT
    have hcoeff0 := (Sτ.eqOn_zero_convexHull_image_points_iff_bernsteinCoeff_eq_zero
      finrank_euclideanSpace_fin ⟨0, Finset.mem_univ 0⟩ p).mp hp_zero
    ext α; simpa [p, map_sum, map_smul, smul_eq_mul] using
      hcoeff0 α (SimplexMultiIndex.isSupportedOn_univ α)
  obtain ⟨w, hw⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
    (hW_top ▸ Submodule.mem_top : (Pi.single β (1 : ℝ) : SimplexMultiIndex m d → ℝ) ∈ _)
  exact ⟨w, fun α ↦ by simpa [T, Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Pi.single_apply, eq_comm] using congrFun hw α⟩

private noncomputable def sliceWeights {m d : ℕ}
    (Sτ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin m)) m) (β : SimplexMultiIndex m d) :
    convexHull ℝ (Set.range Sτ.points) →₀ ℝ :=
  (exists_finsupp_sum_bernsteinPoly_eq_ite Sτ β).choose

private lemma sliceWeights_spec {m d : ℕ}
    (Sτ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin m)) m) (β α : SimplexMultiIndex m d) :
    (sliceWeights Sτ β).sum (fun y c ↦ c * Sτ.bernsteinPoly finrank_euclideanSpace_fin d α y.1) =
      if α = β then 1 else 0 :=
  (exists_finsupp_sum_bernsteinPoly_eq_ite Sτ β).choose_spec α

private lemma card_fiber_simplexMultiIndex_zero (m d j : ℕ) (hjd : j ≤ d) :
    Fintype.card {β : SimplexMultiIndex m d // β.1 0 = j} = m.multichoose (d - j) := by
  cases m with
  | zero =>
    by_cases h : j = d
    · subst h
      let _ : Unique {β : SimplexMultiIndex 0 j // β.1 0 = j} :=
        ⟨⟨⟨⟨fun _ ↦ j, by simp⟩, rfl⟩⟩, fun q ↦ Subtype.ext <| Subtype.ext <| funext fun a ↦
          by fin_cases a; exact q.2⟩
      rw [Fintype.card_unique, Nat.sub_self, Nat.multichoose_zero_right]
    · have _ : IsEmpty {β : SimplexMultiIndex 0 d // β.1 0 = j} :=
        ⟨fun q ↦ h <| by
          have hs := q.1.sum_eq; rw [Fin.sum_univ_one] at hs; exact q.2.symm.trans hs⟩
      obtain ⟨r₀, hr₀⟩ :=
        Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_of_lt (lt_of_le_of_ne hjd h))
      rw [Fintype.card_eq_zero, hr₀, Nat.multichoose_zero_succ]
  | succ m' =>
    let e : {β : SimplexMultiIndex (m' + 1) d // β.1 0 = j} ≃ SimplexMultiIndex m' (d - j) :=
      { toFun := fun q ↦ ⟨fun t ↦ q.1.1 t.succ, by
          have hs := q.1.sum_eq; rw [Fin.sum_univ_succ, q.2] at hs; exact Nat.eq_sub_of_add_eq' hs⟩
        invFun := fun α ↦ ⟨⟨Fin.cons j α.1, by
          rw [Fin.sum_univ_succ, Fin.cons_zero]
          simpa [α.sum_eq] using Nat.add_sub_of_le hjd⟩, rfl⟩
        left_inv := fun q ↦ Subtype.ext <| Subtype.ext <| funext (Fin.cases q.2.symm fun _ ↦ rfl)
        right_inv := fun _ ↦ Subtype.ext <| funext fun _ ↦ rfl }
    rw [Fintype.card_congr e, card_simplexMultiIndex, Nat.multichoose_eq,
      show m' + 1 + (d - j) - 1 = d - j + m' by omega, Nat.choose_symm_add]

namespace IsMedialAligned

section LayerPrivate

variable {k i : ℕ} {O : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin k))} {hO : IsOrange O k i}
  (halign : IsMedialAligned hO) (h0 : (0 : EuclideanSpace ℝ (Fin k)) ∈ hO.medialSimplex)
  (Sτ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (k - i))) (k - i)) (hSτ0 : Sτ.points 0 = 0)
  (hSτ_range : Set.range Sτ.points = medialProj hO.le '' (hO.medialSimplex : Set _))

include hO in
private noncomputable def slicePt (y : EuclideanSpace ℝ (Fin (k - i)))
    (x : EuclideanSpace ℝ (Fin i)) : EuclideanSpace ℝ (Fin k) :=
  embedProj hO.le (Sτ.barycentricCoordAffine finrank_euclideanSpace_fin 0 y • x) +
    embedMedial hO.le y

include hO in
private lemma contDiff_slicePt (y : EuclideanSpace ℝ (Fin (k - i))) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (slicePt (hO := hO) Sτ y) :=
  ((embedProj hO.le).contDiff.comp
    (contDiff_id.const_smul (Sτ.barycentricCoordAffine finrank_euclideanSpace_fin 0 y))).add
    contDiff_const

include halign h0 hSτ0 hSτ_range in
private lemma sliceMap_mem_liftedOrange_space {y : EuclideanSpace ℝ (Fin (k - i))}
    (hy : y ∈ convexHull ℝ (Set.range Sτ.points)) {ω : Finset (EuclideanSpace ℝ (Fin i))}
    (hω : ω ∈ halign.projectedOrange.facets) {x : EuclideanSpace ℝ (Fin i)}
    (hx : x ∈ convexHull ℝ (ω : Set _)) : slicePt (hO := hO) Sτ y x ∈
      convexHull ℝ ((ω.image (embedProj hO.le) ∪ hO.medialSimplex : Finset _) : Set _) := by
  obtain ⟨Sω, hSω0, hSω_range⟩ := halign.exists_projectedFacet_simplex ⟨ω, hω⟩
  have hrange := range_joinSimplex_points hO.le Sω hSω0 Sτ hSτ0 hSω_range h0
    (fun _ hz ↦ halign.orangeProj_eq_zero hz) hSτ_range
  let J := joinSimplex hO.le Sω hSω0 Sτ hSτ0
  rw [← hrange, J.mem_convexHull_range_points_iff_barycentricCoordAffine_nonneg
    finrank_euclideanSpace_fin]
  have hx_nn := (Sω.mem_convexHull_range_points_iff_barycentricCoordAffine_nonneg
    finrank_euclideanSpace_fin).mp (hSω_range.symm ▸ hx)
  have hy_nn := (Sτ.mem_convexHull_range_points_iff_barycentricCoordAffine_nonneg
    finrank_euclideanSpace_fin).mp hy
  set mu0 := Sτ.barycentricCoordAffine finrank_euclideanSpace_fin 0 y
  have hxz : orangeProj hO.le (slicePt (hO := hO) Sτ y x) = mu0 • x := by simp [slicePt, mu0]
  have hyz : medialProj hO.le (slicePt (hO := hO) Sτ y x) = y := by simp [slicePt]
  intro c; obtain ⟨idx, rfl⟩ := (joinIdxEquiv hO.le).surjective c
  rcases idx with a | t
  · cases a using Fin.cases with
    | zero =>
      rw [joinIdxEquiv_inl_zero, barycentricCoordAffine_joinSimplex_zero_eq_sub_sum, hxz, hyz]
      simp_rw [barycentricCoordAffine_succ_smul Sω hSω0 _ mu0 x, ← Finset.mul_sum]
      have hsum := Sω.sum_barycentricCoordAffine_eq_one finrank_euclideanSpace_fin x
      rw [Fin.sum_univ_succ] at hsum
      have h0eq : mu0 - mu0 * ∑ s : Fin i,
          Sω.barycentricCoordAffine finrank_euclideanSpace_fin s.succ x =
          mu0 * Sω.barycentricCoordAffine finrank_euclideanSpace_fin 0 x := by
        rw [show Sω.barycentricCoordAffine finrank_euclideanSpace_fin 0 x = 1 - ∑ s : Fin i,
          Sω.barycentricCoordAffine finrank_euclideanSpace_fin s.succ x by linarith]; ring
      change mu0 - mu0 * ∑ s : Fin i, _ ≥ 0; rw [h0eq]; exact mul_nonneg (hy_nn 0) (hx_nn 0)
    | succ s =>
      rw [joinIdxEquiv_inl_succ, barycentricCoordAffine_joinSimplex_proj, hxz,
        barycentricCoordAffine_succ_smul Sω hSω0 s mu0 x]
      exact mul_nonneg (hy_nn 0) (hx_nn s.succ)
  · rw [joinIdxEquiv_inr, barycentricCoordAffine_joinSimplex_medial, hyz]; exact hy_nn t.succ

include halign h0 hSτ0 hSτ_range in
private lemma sliceMap_mem_space (y : convexHull ℝ (Set.range Sτ.points))
    {x : EuclideanSpace ℝ (Fin i)} (hx : x ∈ halign.projectedOrange.space) :
    slicePt (hO := hO) Sτ y.1 x ∈ (halign.liftedOrange h0).space := by
  rw [halign.projectedOrange.space_eq_biUnion_facets halign.isPure_projectedOrange,
    Set.mem_iUnion₂] at hx
  obtain ⟨ω, hω, hxω⟩ := hx
  exact (halign.liftedOrange h0).convexHull_subset_space (halign.liftedFacet h0 ⟨ω, hω⟩).2.1
    (sliceMap_mem_liftedOrange_space halign h0 Sτ hSτ0 hSτ_range y.2 hω hxω)

include halign h0 hSτ0 hSτ_range in
private lemma finsupp_slice_eval_eq_bernstein_sum {r d : ℕ}
    (f : (halign.liftedOrange h0).splineSpace r d) (ω : halign.projectedOrange.facets)
    (Sω : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin i)) i) (hSω0 : Sω.points 0 = 0)
    (β : SimplexMultiIndex (k - i) d) (x : halign.projectedOrange.space)
    (hxω : x.1 ∈ convexHull ℝ (ω.1 : Set _)) :
    ((sliceWeights Sτ β).sum fun y c ↦
        c * f.1 ⟨slicePt (hO := hO) Sτ y.1 x.1,
          sliceMap_mem_space halign h0 Sτ hSτ0 hSτ_range y x.2⟩) =
      ∑ ℓ : SimplexMultiIndex i (β.1 0),
        (joinSimplex hO.le Sω hSω0 Sτ hSτ0).bernsteinCoeff finrank_euclideanSpace_fin d
          ((joinMultiIndexEquiv i k d hO.le).symm ⟨β, ℓ⟩)
          ((halign.liftedOrange h0).facetPoly (halign.isOrange_liftedOrange h0).isPure
            finrank_euclideanSpace_fin f (halign.liftedFacet h0 ω)) *
          Sω.bernsteinPoly finrank_euclideanSpace_fin (β.1 0) ℓ x.1 := by
  let Pσ := (halign.liftedOrange h0).facetPoly (halign.isOrange_liftedOrange h0).isPure
    finrank_euclideanSpace_fin f (halign.liftedFacet h0 ω)
  let J := joinSimplex hO.le Sω hSω0 Sτ hSτ0
  have hf_eval : ∀ y : convexHull ℝ (Set.range Sτ.points),
      f.1 ⟨slicePt (hO := hO) Sτ y.1 x.1,
        sliceMap_mem_space halign h0 Sτ hSτ0 hSτ_range y x.2⟩ =
        ∑ α : SimplexMultiIndex (k - i) d,
          Sτ.bernsteinPoly finrank_euclideanSpace_fin d α y.1 *
          ∑ ℓ : SimplexMultiIndex i (α.1 0),
            J.bernsteinCoeff finrank_euclideanSpace_fin d
              ((joinMultiIndexEquiv i k d hO.le).symm ⟨α, ℓ⟩) Pσ *
            Sω.bernsteinPoly finrank_euclideanSpace_fin (α.1 0) ℓ x.1 := fun y ↦ by
    have hmem : slicePt (hO := hO) Sτ y.1 x.1 ∈ convexHull ℝ ((halign.liftedFacet h0 ω :
        (halign.liftedOrange h0).facets) : Set (EuclideanSpace ℝ (Fin k))) :=
      halign.coe_liftedFacet h0 ω ▸
        sliceMap_mem_liftedOrange_space halign h0 Sτ hSτ0 hSτ_range y.2 ω.2 hxω
    rw [← (halign.liftedOrange h0).facetPoly_apply_of_mem_convexHull
        (halign.isOrange_liftedOrange h0).isPure finrank_euclideanSpace_fin f
        (halign.liftedFacet h0 ω) _ hmem,
      J.eq_sum_bernsteinCoeff_mul_bernsteinPoly finrank_euclideanSpace_fin d Pσ,
      ← Equiv.sum_comp (joinMultiIndexEquiv i k d hO.le).symm, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    change _ * J.bernsteinPoly _ d _ (slicePt (hO := hO) Sτ y.1 x.1) = _
    rw [slicePt, bernsteinPoly_joinSimplex_scale hO.le Sω hSω0 Sτ hSτ0 α ℓ x.1 y.1]; ring
  rw [Finsupp.sum, Finset.sum_congr rfl fun y _ ↦ by rw [hf_eval y, Finset.mul_sum],
    Finset.sum_comm]
  simp_rw [← mul_assoc, ← Finset.sum_mul]
  have hsw : ∀ α : SimplexMultiIndex (k - i) d,
      (∑ y ∈ (sliceWeights Sτ β).support,
        sliceWeights Sτ β y * Sτ.bernsteinPoly finrank_euclideanSpace_fin d α y.1) =
        if α = β then 1 else 0 := fun α ↦ sliceWeights_spec Sτ β α
  simp_rw [hsw, ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq' β]; rfl

include halign h0 hSτ0 hSτ_range in
private lemma liftedSplineLayer_mem_splineSpace {r d : ℕ}
    (f : (halign.liftedOrange h0).splineSpace r d) (β : SimplexMultiIndex (k - i) d) :
    (fun x : halign.projectedOrange.space ↦ (sliceWeights Sτ β).sum fun y c ↦
        c * f.1 ⟨slicePt (hO := hO) Sτ y.1 x.1,
          sliceMap_mem_space halign h0 Sτ hSτ0 hSτ_range y x.2⟩) ∈
      halign.projectedOrange.splineSpace r (β.1 0) := by
  obtain ⟨⟨F, hF, hfF⟩, _⟩ := (halign.liftedOrange h0).mem_splineSpace_iff.mp f.2
  refine halign.projectedOrange.mem_splineSpace_iff.mpr ⟨⟨fun x ↦ ∑ y ∈ (sliceWeights Sτ β).support,
      sliceWeights Sτ β y * F (slicePt (hO := hO) Sτ y.1 x),
      ContDiffOn.sum fun y _ ↦ contDiffOn_const.mul <|
        hF.comp ((contDiff_slicePt (hO := hO) Sτ y.1).contDiffOn.of_le le_top)
          fun _ hx' ↦ sliceMap_mem_space halign h0 Sτ hSτ0 hSτ_range y hx',
      fun x ↦ Finset.sum_congr rfl fun y _ ↦ congrArg (sliceWeights Sτ β y * ·)
        (hfF ⟨slicePt (hO := hO) Sτ y.1 x.1,
          sliceMap_mem_space halign h0 Sτ hSτ0 hSτ_range y x.2⟩)⟩, fun ω hω ↦ ?_⟩
  obtain ⟨Sω, hSω0, _⟩ := halign.exists_projectedFacet_simplex ⟨ω, hω⟩
  let Pσ := (halign.liftedOrange h0).facetPoly (halign.isOrange_liftedOrange h0).isPure
    finrank_euclideanSpace_fin f (halign.liftedFacet h0 ⟨ω, hω⟩)
  let q : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin i)) (β.1 0) :=
    ∑ ℓ : SimplexMultiIndex i (β.1 0),
      (joinSimplex hO.le Sω hSω0 Sτ hSτ0).bernsteinCoeff finrank_euclideanSpace_fin d
        ((joinMultiIndexEquiv i k d hO.le).symm ⟨β, ℓ⟩) Pσ •
        Sω.bernsteinBasis finrank_euclideanSpace_fin (β.1 0) ℓ
  refine ⟨q.1, q.2, fun x hxω ↦ ?_⟩
  rw [finsupp_slice_eval_eq_bernstein_sum halign h0 Sτ hSτ0 hSτ_range f ⟨ω, hω⟩ Sω hSω0 β x hxω]
  simp [q, Finset.sum_apply, Affine.Simplex.bernsteinBasis_apply]; rfl

include halign h0 hSτ0 hSτ_range in
private noncomputable def liftedSplineLayerLM (r d : ℕ) :
    (halign.liftedOrange h0).splineSpace r d →ₗ[ℝ]
      ∀ β : SimplexMultiIndex (k - i) d, halign.projectedOrange.splineSpace r (β.1 0) where
  toFun f β := ⟨_, liftedSplineLayer_mem_splineSpace halign h0 Sτ hSτ0 hSτ_range f β⟩
  map_add' f₁ f₂ := funext fun _ ↦ Subtype.ext <| funext fun _ ↦
    (Finset.sum_congr rfl fun _ _ ↦ mul_add _ _ _).trans Finset.sum_add_distrib
  map_smul' c f := funext fun _ ↦ Subtype.ext <| funext fun _ ↦ by
    dsimp only; simp only [Pi.smul_apply, smul_eq_mul, Submodule.coe_smul_of_tower]
    change ∑ y ∈ _, _ * (c * _) = c * ∑ y ∈ _, _
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

include halign h0 hSτ0 hSτ_range in
private lemma bernsteinCoeff_liftedSplineLayerLM_symm_idx {r d : ℕ}
    (f : (halign.liftedOrange h0).splineSpace r d) (ω : halign.projectedOrange.facets)
    (Sω : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin i)) i) (hSω0 : Sω.points 0 = 0)
    (_hSω_range : Set.range Sω.points = (ω.1 : Set _))
    (β : SimplexMultiIndex (k - i) d) (ℓ : SimplexMultiIndex i (β.1 0)) :
    (joinSimplex hO.le Sω hSω0 Sτ hSτ0).bernsteinCoeff finrank_euclideanSpace_fin d
        ((joinMultiIndexEquiv i k d hO.le).symm ⟨β, ℓ⟩)
        ((halign.liftedOrange h0).facetPoly (halign.isOrange_liftedOrange h0).isPure
          finrank_euclideanSpace_fin f (halign.liftedFacet h0 ω)) =
      Sω.bernsteinCoeff finrank_euclideanSpace_fin (β.1 0) ℓ
        (halign.projectedOrange.facetPoly halign.isPure_projectedOrange finrank_euclideanSpace_fin
          (liftedSplineLayerLM halign h0 Sτ hSτ0 hSτ_range r d f β) ω) := by
  let Pσ := (halign.liftedOrange h0).facetPoly (halign.isOrange_liftedOrange h0).isPure
    finrank_euclideanSpace_fin f (halign.liftedFacet h0 ω)
  let q : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin i)) (β.1 0) :=
    ∑ ℓ' : SimplexMultiIndex i (β.1 0),
      (joinSimplex hO.le Sω hSω0 Sτ hSτ0).bernsteinCoeff finrank_euclideanSpace_fin d
        ((joinMultiIndexEquiv i k d hO.le).symm ⟨β, ℓ'⟩) Pσ •
        Sω.bernsteinBasis finrank_euclideanSpace_fin (β.1 0) ℓ'
  have hq_eq : halign.projectedOrange.facetPoly halign.isPure_projectedOrange
      finrank_euclideanSpace_fin (liftedSplineLayerLM halign h0 Sτ hSτ0 hSτ_range r d f β) ω =
      q := (halign.projectedOrange.eq_facetPoly_of_eqOn halign.isPure_projectedOrange
    finrank_euclideanSpace_fin _ ω fun x hxω ↦ by
      change (sliceWeights Sτ β).sum (fun y c ↦ c * f.1 ⟨slicePt (hO := hO) Sτ y.1 x.1,
        sliceMap_mem_space halign h0 Sτ hSτ0 hSτ_range y x.2⟩) = q.1 x
      rw [finsupp_slice_eval_eq_bernstein_sum halign h0 Sτ hSτ0 hSτ_range f ω Sω hSω0 β x hxω]
      simp [q, Finset.sum_apply, Affine.Simplex.bernsteinBasis_apply]; rfl).symm
  rw [hq_eq]; simp [q, map_sum, map_smul, smul_eq_mul]; rfl

include halign h0 hSτ0 hSτ_range in
private lemma liftedSplineLayerLM_injective (r d : ℕ) :
    Function.Injective (liftedSplineLayerLM halign h0 Sτ hSτ0 hSτ_range r d) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro f hf; rw [LinearMap.mem_ker] at hf
  refine (halign.liftedOrange h0).facetPolyLM_injective
    (halign.isOrange_liftedOrange h0).isPure finrank_euclideanSpace_fin r d ?_
  rw [map_zero]; ext σ : 1
  obtain ⟨ω, hω, hσω⟩ := (halign.mem_liftedOrange_facets_iff h0).mp σ.2
  obtain ⟨Sω, hSω0, hSω_range⟩ := halign.exists_projectedFacet_simplex ⟨ω, hω⟩
  rw [show σ = halign.liftedFacet h0 ⟨ω, hω⟩ from Subtype.ext hσω,
    Geometry.SimplicialComplex.facetPolyLM_apply, Pi.zero_apply]
  refine (joinSimplex hO.le Sω hSω0 Sτ hSτ0).ext_bernsteinCoeff
    finrank_euclideanSpace_fin fun γ ↦ ?_
  rw [map_zero, ← (joinMultiIndexEquiv i k d hO.le).symm_apply_apply γ,
    bernsteinCoeff_liftedSplineLayerLM_symm_idx halign h0 Sτ hSτ0 hSτ_range f ⟨ω, hω⟩ Sω hSω0
      hSω_range, congrFun hf _, Pi.zero_apply, halign.projectedOrange.facetPoly_zero, map_zero]

private lemma finrank_pi_projectedOrange_splineSpace (r d : ℕ) :
    Module.finrank ℝ
        (∀ β : SimplexMultiIndex (k - i) d, halign.projectedOrange.splineSpace r (β.1 0)) =
      ∑ j ∈ Finset.range (d + 1),
        (k - i).multichoose (d - j) *
          Module.finrank ℝ (halign.projectedOrange.splineSpace r j) := by
  have _ : ∀ β : SimplexMultiIndex (k - i) d,
      Module.Finite ℝ (halign.projectedOrange.splineSpace r (β.1 0)) := fun β ↦
    halign.projectedOrange.moduleFinite_splineSpace halign.isOrange_projectedOrange.faces_finite
      halign.isPure_projectedOrange finrank_euclideanSpace_fin r (β.1 0)
  rw [Module.finrank_pi_fintype ℝ, ← Finset.sum_fiberwise_of_maps_to
    (fun β _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (β.apply_le 0)))]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  let fib := (Finset.univ : Finset (SimplexMultiIndex (k - i) d)).filter fun β ↦ β.1 0 = j
  change ∑ β ∈ fib, Module.finrank ℝ (halign.projectedOrange.splineSpace r (β.1 0)) = _
  rw [Finset.sum_congr rfl fun β hβ ↦ by rw [(Finset.mem_filter.mp hβ).2], Finset.sum_const,
    smul_eq_mul, show fib.card = Fintype.card {β : SimplexMultiIndex (k - i) d // β.1 0 = j} from
      (Fintype.card_subtype _).symm, card_fiber_simplexMultiIndex_zero (k - i) d j
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]

end LayerPrivate

variable {k i : ℕ} {O : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin k))} {hO : IsOrange O k i}

/-- **Bernstein--Bézier Layer Decomposition Isomorphism** (Section 5, Theorem 5.2): on the standard
lifted `(k, i)`-orange `halign.liftedOrange h0`, the graded spline space `S^r_d(O')` decomposes
`ℝ`-linearly into the product of projected spline layers `S^r_{β_0}(C)` over all simplicial
multi-indices `β : SimplexMultiIndex (k - i) d`. -/
noncomputable def liftedSplineLayerEquiv (halign : IsMedialAligned hO)
    (h0 : (0 : EuclideanSpace ℝ (Fin k)) ∈ hO.medialSimplex)
    (Sτ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (k - i))) (k - i)) (hSτ0 : Sτ.points 0 = 0)
    (hSτ_range : Set.range Sτ.points = medialProj hO.le '' (hO.medialSimplex : Set _)) (r d : ℕ) :
    (halign.liftedOrange h0).splineSpace r d ≃ₗ[ℝ]
      ∀ β : SimplexMultiIndex (k - i) d, halign.projectedOrange.splineSpace r (β.1 0) := by
  have _ := (halign.liftedOrange h0).moduleFinite_splineSpace
    (halign.isOrange_liftedOrange h0).faces_finite (halign.isOrange_liftedOrange h0).isPure
    finrank_euclideanSpace_fin r d
  have _ : ∀ β : SimplexMultiIndex (k - i) d,
      Module.Finite ℝ (halign.projectedOrange.splineSpace r (β.1 0)) := fun β ↦
    halign.projectedOrange.moduleFinite_splineSpace halign.isOrange_projectedOrange.faces_finite
      halign.isPure_projectedOrange finrank_euclideanSpace_fin r (β.1 0)
  have hfinrank : Module.finrank ℝ ((halign.liftedOrange h0).splineSpace r d) = Module.finrank ℝ
      (∀ β : SimplexMultiIndex (k - i) d, halign.projectedOrange.splineSpace r (β.1 0)) := by
    rw [← halign.finrank_splineSpace_liftedOrange h0 r d,
      halign.finrank_splineSpace_eq_sum_multichoose r d,
      finrank_pi_projectedOrange_splineSpace halign r d]
  have hinj := liftedSplineLayerLM_injective halign h0 Sτ hSτ0 hSτ_range r d
  exact LinearEquiv.ofBijective (liftedSplineLayerLM halign h0 Sτ hSτ0 hSτ_range r d)
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfinrank).mp hinj⟩

/-- Exact facet Bernstein--Bézier coefficient compatibility under `liftedSplineLayerEquiv` for
every multi-index `γ : SimplexMultiIndex k d`. -/
theorem bernsteinCoeff_facetPoly_liftedSplineLayerEquiv (halign : IsMedialAligned hO)
    (h0 : (0 : EuclideanSpace ℝ (Fin k)) ∈ hO.medialSimplex)
    (Sτ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (k - i))) (k - i)) (hSτ0 : Sτ.points 0 = 0)
    (hSτ_range : Set.range Sτ.points = medialProj hO.le '' (hO.medialSimplex : Set _))
    {r d : ℕ} (f : (halign.liftedOrange h0).splineSpace r d) (ω : halign.projectedOrange.facets)
    (Sω : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin i)) i)
    (hSω0 : Sω.points 0 = 0) (hSω_range : Set.range Sω.points = (ω.1 : Set _))
    (γ : SimplexSpline.SimplexMultiIndex k d) :
    (joinSimplex hO.le Sω hSω0 Sτ hSτ0).bernsteinCoeff finrank_euclideanSpace_fin d γ
        ((halign.liftedOrange h0).facetPoly (halign.isOrange_liftedOrange h0).isPure
          finrank_euclideanSpace_fin f (halign.liftedFacet h0 ω)) =
      Sω.bernsteinCoeff finrank_euclideanSpace_fin
        ((joinMultiIndexEquiv i k d hO.le γ).1.1 0) (joinMultiIndexEquiv i k d hO.le γ).2
        (halign.projectedOrange.facetPoly halign.isPure_projectedOrange finrank_euclideanSpace_fin
          (halign.liftedSplineLayerEquiv h0 Sτ hSτ0 hSτ_range r d f
            (joinMultiIndexEquiv i k d hO.le γ).1) ω) := by
  conv_lhs => rw [← (joinMultiIndexEquiv i k d hO.le).symm_apply_apply γ]
  exact bernsteinCoeff_liftedSplineLayerLM_symm_idx halign h0 Sτ hSτ0 hSτ_range f ω Sω hSω0
    hSω_range (joinMultiIndexEquiv i k d hO.le γ).1 (joinMultiIndexEquiv i k d hO.le γ).2

/-- Exact facet Bernstein--Bézier coefficient compatibility under `liftedSplineLayerEquiv` for a
split multi-index pair `⟨β, ℓ⟩`. -/
@[simp] theorem bernsteinCoeff_facetPoly_liftedSplineLayerEquiv_symm_idx
    (halign : IsMedialAligned hO) (h0 : (0 : EuclideanSpace ℝ (Fin k)) ∈ hO.medialSimplex)
    (Sτ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (k - i))) (k - i)) (hSτ0 : Sτ.points 0 = 0)
    (hSτ_range : Set.range Sτ.points = medialProj hO.le '' (hO.medialSimplex : Set _))
    {r d : ℕ} (f : (halign.liftedOrange h0).splineSpace r d) (ω : halign.projectedOrange.facets)
    (Sω : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin i)) i)
    (hSω0 : Sω.points 0 = 0) (hSω_range : Set.range Sω.points = (ω.1 : Set _))
    (β : SimplexMultiIndex (k - i) d) (ℓ : SimplexMultiIndex i (β.1 0)) :
    (joinSimplex hO.le Sω hSω0 Sτ hSτ0).bernsteinCoeff finrank_euclideanSpace_fin d
        ((joinMultiIndexEquiv i k d hO.le).symm ⟨β, ℓ⟩)
        ((halign.liftedOrange h0).facetPoly (halign.isOrange_liftedOrange h0).isPure
          finrank_euclideanSpace_fin f (halign.liftedFacet h0 ω)) =
      Sω.bernsteinCoeff finrank_euclideanSpace_fin (β.1 0) ℓ
        (halign.projectedOrange.facetPoly halign.isPure_projectedOrange finrank_euclideanSpace_fin
          (halign.liftedSplineLayerEquiv h0 Sτ hSτ0 hSτ_range r d f β) ω) :=
  bernsteinCoeff_liftedSplineLayerLM_symm_idx halign h0 Sτ hSτ0 hSτ_range f ω Sω hSω0 hSω_range
    β ℓ

/-- Facet Bernstein--Bézier coefficients of the synthesized spline
`(liftedSplineLayerEquiv ...).symm g` equal the Bernstein--Bézier coefficients of each layer
`g β ∈ C.splineSpace r (β.1 0)`. -/
theorem bernsteinCoeff_facetPoly_liftedSplineLayerEquiv_symm
    (halign : IsMedialAligned hO) (h0 : (0 : EuclideanSpace ℝ (Fin k)) ∈ hO.medialSimplex)
    (Sτ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (k - i))) (k - i)) (hSτ0 : Sτ.points 0 = 0)
    (hSτ_range : Set.range Sτ.points = medialProj hO.le '' (hO.medialSimplex : Set _)) {r d : ℕ}
    (g : ∀ β : SimplexMultiIndex (k - i) d, halign.projectedOrange.splineSpace r (β.1 0))
    (ω : halign.projectedOrange.facets) (Sω : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin i)) i)
    (hSω0 : Sω.points 0 = 0) (hSω_range : Set.range Sω.points = (ω.1 : Set _))
    (β : SimplexMultiIndex (k - i) d) (ℓ : SimplexMultiIndex i (β.1 0)) :
    (joinSimplex hO.le Sω hSω0 Sτ hSτ0).bernsteinCoeff finrank_euclideanSpace_fin d
        ((joinMultiIndexEquiv i k d hO.le).symm ⟨β, ℓ⟩)
        ((halign.liftedOrange h0).facetPoly (halign.isOrange_liftedOrange h0).isPure
          finrank_euclideanSpace_fin
          ((halign.liftedSplineLayerEquiv h0 Sτ hSτ0 hSτ_range r d).symm g)
          (halign.liftedFacet h0 ω)) =
      Sω.bernsteinCoeff finrank_euclideanSpace_fin (β.1 0) ℓ
        (halign.projectedOrange.facetPoly halign.isPure_projectedOrange finrank_euclideanSpace_fin
          (g β) ω) := by
  rw [halign.bernsteinCoeff_facetPoly_liftedSplineLayerEquiv_symm_idx h0 Sτ hSτ0 hSτ_range
    ((halign.liftedSplineLayerEquiv h0 Sτ hSτ0 hSτ_range r d).symm g) ω Sω hSω0 hSω_range β ℓ,
    LinearEquiv.apply_symm_apply]

end IsMedialAligned

end BernsteinLayerDecomposition

end Papers.arxiv_2307_09627
