module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satoshi Kamei, "Cheeger type inequalities
   for high dimensional simplicial complexes", arXiv:2309.11785,
   https://arxiv.org/abs/2309.11785. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_11785.Defs

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.Polynomial.Roots

/-!
# Concrete Examples and Non-Vacuity Witnesses

Explicit computations of the simplicial complexes, embedded graphs, adjacency spectra, Cheeger-type
constants, and Theorem 1.2 bounds for Section 4 (`Example 4.1`, `Example 4.2`, `Example 4.3`) of
Satoshi Kamei, *Cheeger type inequalities for high dimensional simplicial complexes*
(`arXiv:2309.11785`), together with a `3`-dimensional non-vacuity witness for Theorem 1.3.

All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2309_11785

open SimpleGraph
open scoped Matrix

/-! ### Orthogonal-Eigenbasis Helper for Adjacency Eigenvalues -/

/-- Entrywise expansion of `G.adjMatrix ℝ *ᵥ v` as a sum over adjacent vertices. -/
theorem adjMatrix_mulVec_eq_sum_filter {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (v : Fin n → ℝ) (i : Fin n) :
    (G.adjMatrix ℝ *ᵥ v) i = ∑ j ∈ Finset.univ.filter (fun j ↦ G.Adj i j), v j := by
  simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp

/-- If `v : Fin n → Fin n → ℝ` is a family of nonzero eigenvectors of `G.adjMatrix ℝ` with
antitone eigenvalues `μ` such that eigenvectors sharing the same eigenvalue are orthogonal, then
the second largest adjacency eigenvalue of `G` equals `μ ⟨1, hn⟩`. -/
theorem adjSecondLargestEigenvalue_eq_of_orthogonal_eigenvectors
    {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n → Fin n → ℝ) (μ : Fin n → ℝ)
    (hanti : Antitone μ)
    (hne : ∀ i, v i ≠ 0)
    (horth_same : ∀ i j, i ≠ j → μ i = μ j → dotProduct (v i) (v j) = 0)
    (heig : ∀ i, G.adjMatrix ℝ *ᵥ v i = μ i • v i) :
    adjSecondLargestEigenvalue G = μ ⟨1, hn⟩ := by
  let A : Matrix (Fin n) (Fin n) ℝ := G.adjMatrix ℝ
  have hsymm : A.IsSymm := G.isSymm_adjMatrix (α := ℝ)
  have hA : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hsymm
  have horth : ∀ i j, i ≠ j → dotProduct (v i) (v j) = 0 := by
    intro i j hij
    by_cases hμ : μ i = μ j
    · exact horth_same i j hij hμ
    · have h1 : dotProduct (A *ᵥ v i) (v j) = μ i * dotProduct (v i) (v j) := by
        rw [heig i, smul_dotProduct, smul_eq_mul]
      have h2 : dotProduct (A *ᵥ v i) (v j) = μ j * dotProduct (v i) (v j) := by
        calc dotProduct (A *ᵥ v i) (v j)
            = dotProduct (v i) (Aᵀ *ᵥ v j) := by
              rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
          _ = dotProduct (v i) (A *ᵥ v j) := by rw [hsymm.eq]
          _ = dotProduct (v i) (μ j • v j) := by rw [heig j]
          _ = μ j * dotProduct (v i) (v j) := by rw [dotProduct_smul, smul_eq_mul]
      have h3 : (μ i - μ j) * dotProduct (v i) (v j) = 0 := by linarith
      exact (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr hμ)
  have hdot_pos : ∀ j, 0 < dotProduct (v j) (v j) := by
    intro j
    have ⟨k, hk⟩ : ∃ k, v j k ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne j (funext hall)
    exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (v j i))
      ⟨k, Finset.mem_univ k, mul_self_pos.mpr hk⟩
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have h0 : dotProduct (∑ i, c i • v i) (v j) = 0 := by rw [hc, zero_dotProduct]
    rw [sum_dotProduct] at h0
    have hsum : ∑ i, dotProduct (c i • v i) (v j) = c j * dotProduct (v j) (v j) := by
      rw [Finset.sum_eq_single j]
      · rw [smul_dotProduct, smul_eq_mul]
      · intro i _ hij
        rw [smul_dotProduct, horth i j hij, smul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hsum] at h0
    exact (mul_eq_zero.mp h0).resolve_right (ne_of_gt (hdot_pos j))
  let b : Module.Basis (Fin n) ℝ (Fin n → ℝ) :=
    basisOfLinearIndependentOfCardEqFinrank' v hli (by simp)
  have hb_coe : ∀ i, b i = v i := fun i ↦
    congr_fun (coe_basisOfLinearIndependentOfCardEqFinrank' v hli (by simp)) i
  have hmat : LinearMap.toMatrix b b (Matrix.toLin' A) = Matrix.diagonal μ := by
    ext i j
    rw [LinearMap.toMatrix_apply, hb_coe j, Matrix.toLin'_apply, heig j, ← hb_coe j,
      map_smul, Finsupp.smul_apply, smul_eq_mul, b.repr_self, Finsupp.single_apply,
      Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  have hchar : A.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (μ i)) := by
    rw [← Matrix.charpoly_toLin' A, ← LinearMap.charpoly_toMatrix (b := b), hmat,
      Matrix.charpoly_diagonal]
  have hroots : A.charpoly.roots.map RCLike.re = Multiset.ofList (List.ofFn μ) := by
    rw [hchar, Polynomial.roots_prod_X_sub_C_map]
    change ((Finset.univ : Finset (Fin n)).val.map μ).map id = Multiset.ofList (List.ofFn μ)
    rw [Multiset.map_id]
    have huniv : (Finset.univ : Finset (Fin n)).val = Multiset.ofList (List.finRange n) := rfl
    rw [huniv, Multiset.map_coe, ← List.ofFn_eq_map]
  have hsorted : (List.ofFn μ).Pairwise (· ≥ ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.length_ofFn] at hi hj
    simp only [List.getElem_ofFn]
    exact hanti (Nat.le_of_lt hij)
  have hsort : (A.charpoly.roots.map RCLike.re).sort (· ≥ ·) = List.ofFn μ := by
    rw [hroots]
    refine List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 ↦ le_antisymm h2 h1)
      (Multiset.pairwise_sort _ _) hsorted ?_
    exact Multiset.coe_eq_coe.mp (Multiset.sort_eq _ (· ≥ ·))
  have hlist : List.ofFn hA.eigenvalues₀ = List.ofFn μ := by
    rw [← hA.sort_roots_charpoly_eq_eigenvalues₀, hsort]
  rw [adjSecondLargestEigenvalue_def G (by simpa using hn)]
  have hget := congr_arg (fun l : List ℝ ↦ l[1]?) hlist
  have h1 : 1 < n := by omega
  have h1' : 1 < Fintype.card (Fin n) := by simpa using h1
  simp only [List.getElem?_ofFn, h1, h1', ↓reduceDIte] at hget
  exact Option.some.inj hget

/-- The second largest adjacency eigenvalue of the complete graph `K_n` (`n ≥ 2`) is `-1`. -/
private theorem adjSecondLargestEigenvalue_top {n : ℕ} (hn : 2 ≤ n) :
    adjSecondLargestEigenvalue (⊤ : SimpleGraph (Fin n)) = -1 := by
  let v : Fin n → Fin n → ℝ := fun i k ↦
    if i.val = 0 then 1
    else if k.val < i.val then 1
    else if k.val = i.val then -(i.val : ℝ)
    else 0
  let μ : Fin n → ℝ := fun i ↦ if i.val = 0 then (n : ℝ) - 1 else -1
  have hv_sum : ∀ i : Fin n, i.val ≠ 0 → ∑ k : Fin n, v i k = 0 := by
    intro i hi
    have hsplit : ∑ k : Fin n, v i k =
        (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.val < i.val), (1 : ℝ)) +
          (-(i.val : ℝ)) := by
      have h1 : ∑ k : Fin n, v i k =
          ∑ k : Fin n, ((if k.val < i.val then (1 : ℝ) else 0) +
            (if k = i then -(i.val : ℝ) else 0)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [v, hi, ↓reduceIte]
        by_cases hlt : k.val < i.val
        · have hne : k ≠ i := fun h ↦ by subst h; omega
          simp [hlt, hne]
        · by_cases heq : k = i
          · subst heq; simp
          · have hne : k.val ≠ i.val := fun h ↦ heq (Fin.ext h)
            simp [hlt, heq, hne]
      rw [h1, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_ite_eq']
      simp
    have hcard : (Finset.univ.filter (fun k : Fin n ↦ k.val < i.val)).card = i.val := by
      let e : Fin i.val ↪ Fin n := ⟨fun j ↦ ⟨j.val, by omega⟩, fun a b h ↦ by
        exact Fin.ext (by simpa using congr_arg Fin.val h)⟩
      have hset : Finset.univ.filter (fun k : Fin n ↦ k.val < i.val) = Finset.univ.map e := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, e]
        exact ⟨fun hk ↦ ⟨⟨k.val, hk⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ by rw [← hj]; exact j.isLt⟩
      rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    rw [hsplit, Finset.sum_const, hcard, nsmul_eq_mul, mul_one, add_neg_cancel]
  have h := adjSecondLargestEigenvalue_eq_of_orthogonal_eigenvectors hn
    (⊤ : SimpleGraph (Fin n)) v μ
    (by
      intro i j hij
      simp only [μ]
      by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
      · simp [hi, hj]
      · simp only [hi, hj, ↓reduceIte]
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      · exact absurd (Nat.eq_zero_of_le_zero (hj ▸ hij)) hi
      · simp [hi, hj])
    (by
      intro i hi
      have h0 := congr_fun hi ⟨0, by omega⟩
      by_cases hi0 : i.val = 0
      · simp [v, hi0] at h0
      · have hlt : (⟨0, by omega⟩ : Fin n) < i := Nat.pos_of_ne_zero hi0
        simp [v, hi0, hlt] at h0)
    (by
      have hlt_orth : ∀ i j : Fin n, i.val ≠ 0 → i.val < j.val → dotProduct (v i) (v j) = 0 := by
        intro i j hi hij
        have hj : j.val ≠ 0 := by omega
        have heq : dotProduct (v i) (v j) = ∑ k : Fin n, v i k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hki : k.val ≤ i.val
          · have hkj : k < j := Nat.lt_of_le_of_lt hki hij
            simp [v, hj, hkj]
          · have hnotlt : ¬ k < i := by exact not_lt.mpr (Nat.le_of_lt (Nat.lt_of_not_ge hki))
            have hne : k.val ≠ i.val := by omega
            simp [v, hi, hnotlt, hne]
        rw [heq, hv_sum i hi]
      intro i j hij hμ
      have hi : i.val ≠ 0 := by
        intro hi0
        by_cases hj0 : j.val = 0
        · exact hij (Fin.ext (by omega))
        · simp only [μ, hi0, hj0, ↓reduceIte] at hμ
          have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
      have hj : j.val ≠ 0 := by
        intro hj0
        simp only [μ, hi, hj0, ↓reduceIte] at hμ
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · exact hlt_orth i j hi hlt
      · rw [dotProduct_comm]; exact hlt_orth j i hj hgt)
    (by
      intro i
      ext k
      rw [adjMatrix_mulVec_eq_sum_filter, Pi.smul_apply, smul_eq_mul]
      have hfilt : Finset.univ.filter (fun j : Fin n ↦ (⊤ : SimpleGraph (Fin n)).Adj k j) =
          Finset.univ.erase k := by
        ext j; simp [SimpleGraph.top_adj, ne_comm]
      rw [hfilt, Finset.sum_erase_eq_sub (Finset.mem_univ k)]
      by_cases hi : i.val = 0
      · simp [v, μ, hi]
      · rw [hv_sum i hi, zero_sub]
        simp [μ, hi])
  simpa [μ] using h

/-! ### Example 4.1: Single `2`-Simplex on `Fin 3` -/

/-- **Example 4.1**: the simplicial complex consisting of a single `2`-simplex on `Fin 3`. -/
def example1Complex : AbstractSimplicialComplex (Fin 3) where
  faces := {σ : Finset (Fin 3) | σ.Nonempty}
  isRelLowerSet_faces := fun _ hσ ↦ ⟨hσ, fun _ _ hτ ↦ hτ⟩
  singleton_mem := fun v ↦ Finset.singleton_nonempty v

/-- Membership characterization for `example1Complex`. -/
@[simp]
theorem mem_example1Complex {σ : Finset (Fin 3)} :
    σ ∈ example1Complex ↔ σ.Nonempty := Iff.rfl

/-- The `1`-skeleton of `example1Complex` is connected. -/
theorem example1Complex_connected : example1Complex.oneSkeleton.Connected := by
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  by_cases huv : u = v
  · subst huv; exact SimpleGraph.Reachable.refl u
  · refine SimpleGraph.Adj.reachable ?_
    rw [AbstractSimplicialComplex.oneSkeleton_adj]
    exact ⟨huv, by simp⟩

/-- `example1Complex` is pure of dimension `2`. -/
theorem example1Complex_isPure : example1Complex.toPreAbstractSimplicialComplex.IsPure 2 := by
  rw [PreAbstractSimplicialComplex.isPure_iff]
  intro σ _
  exact ⟨Finset.univ, Finset.univ_nonempty, Finset.subset_univ σ, by decide⟩

private theorem example1_facesOfDim_one :
    facesOfDim example1Complex 1 = Finset.univ.powersetCard 2 := by
  ext σ
  simp only [mem_facesOfDim, mem_example1Complex, Finset.mem_powersetCard, Finset.subset_univ,
    true_and]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.card_pos.mp (by omega), h⟩⟩

private theorem example1_facesOfDim_two :
    facesOfDim example1Complex 2 = {Finset.univ} := by
  ext σ
  simp only [mem_facesOfDim, mem_example1Complex, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hcard⟩
    exact Finset.eq_univ_of_card σ (by simpa using hcard)
  · rintro rfl
    exact ⟨Finset.univ_nonempty, by decide⟩

/-- Every `1`-face of `example1Complex` has degree `D = 1`. -/
theorem example1Complex_isCodimOneRegular : IsCodimOneRegular example1Complex 2 1 := by
  rw [isCodimOneRegular_iff]
  intro σ hσ
  have hcard : σ.card = 2 := (mem_facesOfDim.mp hσ).2
  rw [faceDegree_def, hcard, example1_facesOfDim_two]
  simp only [Finset.filter_singleton, Finset.subset_univ, ↓reduceIte, Finset.card_singleton]

/-- The embedded graph of `example1Complex` has `3` vertices. -/
theorem example1Complex_card_embeddedVertex :
    Fintype.card (EmbeddedVertex example1Complex 2) = 3 := by
  rw [Fintype.card_coe, example1_facesOfDim_one, Finset.card_powersetCard, Finset.card_univ]
  decide

/-- Every vertex of `example1Complex` lies in `2` edges, so `δ_min = 2`. -/
theorem example1Complex_minVertexCodimOneDegree :
    minVertexCodimOneDegree example1Complex 2 = 2 := by
  have hdeg : ∀ v : Fin 3, vertexCodimOneDegree example1Complex 2 v = 2 := by
    intro v
    rw [vertexCodimOneDegree_def, show (2 - 1 : ℕ) = 1 from rfl, example1_facesOfDim_one]
    fin_cases v <;> decide
  exact le_antisymm
    (le_trans (minVertexCodimOneDegree_le example1Complex 2 0) (by rw [hdeg]))
    (le_minVertexCodimOneDegree example1Complex 2 2 fun v ↦ by rw [hdeg])

/-- **Example 4.1**: `H(example1Complex) = 3 / 2`. -/
theorem example1Complex_cheegerConst : simplicialCheegerConst example1Complex 2 = 3 / 2 := by
  have hratio : ∀ A : Finset (Fin 3), 0 < A.card → A.card < 3 →
      simplicialCutRatio example1Complex 2 A = 3 / 2 := by
    intro A hpos hlt
    have hcross : crossingFaces example1Complex 2 A = {Finset.univ} := by
      ext ρ
      simp only [mem_crossingFaces, example1_facesOfDim_two, Finset.mem_singleton]
      constructor
      · exact fun h ↦ h.1
      · rintro rfl
        refine ⟨rfl, ?_, ?_⟩
        · obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
          exact ⟨u, Finset.mem_univ u, hu⟩
        · have hcompl : 0 < Aᶜ.card := by rw [Finset.card_compl, Fintype.card_fin]; omega
          obtain ⟨v, hv⟩ := Finset.card_pos.mp hcompl
          exact ⟨v, Finset.mem_univ v, Finset.mem_compl.mp hv⟩
    rw [simplicialCutRatio_def, hcross, Finset.card_singleton, Fintype.card_fin,
      Finset.card_compl, Fintype.card_fin]
    have hcases : A.card = 1 ∨ A.card = 2 := by omega
    rcases hcases with hc | hc <;> rw [hc] <;> norm_num
  refine le_antisymm ?_ ?_
  · have h := simplicialCheegerConst_le_simplicialCutRatio example1Complex 2 (A := {0})
      (by simp) (by simp)
    rwa [hratio {0} (by simp) (by simp)] at h
  · exact le_simplicialCheegerConst example1Complex 2 (by simp) fun A h1 h2 ↦ by
      rw [hratio A h1 (by simpa using h2)]

private theorem fin3_erase_missing (s : Finset (Fin 3)) (hs : s ∈ Finset.univ.powersetCard 2) :
    Finset.univ.erase (if (0 : Fin 3) ∉ s then 0 else if (1 : Fin 3) ∉ s then 1 else 2) = s := by
  revert s hs; decide

/-- The embedded graph of `example1Complex` is isomorphic to `K₃`. -/
private def example1_embeddedGraph_iso :
    embeddedGraph example1Complex 2 ≃g (⊤ : SimpleGraph (Fin 3)) where
  toFun σ :=
    if (0 : Fin 3) ∉ σ.1 then 0 else if (1 : Fin 3) ∉ σ.1 then 1 else 2
  invFun i := ⟨Finset.univ.erase i, by
    rw [show (2 - 1 : ℕ) = 1 from rfl, example1_facesOfDim_one, Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, by simp [Finset.card_erase_of_mem]⟩⟩
  left_inv σ := Subtype.ext <| fin3_erase_missing σ.1
    (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (mem_facesOfDim.mp σ.2).2⟩)
  right_inv i := by fin_cases i <;> decide
  map_rel_iff' {σ τ} := by
    simp only [SimpleGraph.top_adj, embeddedGraph_adj, example1_facesOfDim_two,
      Finset.mem_singleton, exists_eq_left, Finset.subset_univ, and_self, and_true]
    constructor
    · intro hne heq; exact hne (by rw [heq])
    · intro hne heq
      dsimp at heq
      have h1 := congr_arg (fun i : Fin 3 ↦ Finset.univ.erase i) heq
      have hσ := fin3_erase_missing σ.1
        (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (mem_facesOfDim.mp σ.2).2⟩)
      have hτ := fin3_erase_missing τ.1
        (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (mem_facesOfDim.mp τ.2).2⟩)
      exact hne (Subtype.ext (by rw [← hσ, ← hτ, h1]))

/-- **Example 4.1**: the second largest adjacency eigenvalue of the embedded graph is `-1`. -/
theorem example1Complex_secondEigenvalue :
    adjSecondLargestEigenvalue (embeddedGraph example1Complex 2) = -1 := by
  rw [adjSecondLargestEigenvalue_eq_of_iso example1_embeddedGraph_iso]
  exact adjSecondLargestEigenvalue_top (by omega)

/-- **Example 4.1**: equality holds in Theorem 1.2 (both sides equal `3 / 2`). -/
theorem example1Complex_equality :
    ((Fintype.card (Fin 3) : ℝ) * (minVertexCodimOneDegree example1Complex 2 : ℝ) *
      (2 * (1 : ℝ) - adjSecondLargestEigenvalue (embeddedGraph example1Complex 2))) /
      (4 * (Fintype.card (EmbeddedVertex example1Complex 2) : ℝ)) =
      simplicialCheegerConst example1Complex 2 := by
  rw [Fintype.card_fin, example1Complex_minVertexCodimOneDegree,
    example1Complex_secondEigenvalue, example1Complex_card_embeddedVertex,
    example1Complex_cheegerConst]
  norm_num

/-! ### Example 4.2: `2`-Skeleton of the `4`-Simplex on `Fin 5` -/

/-- **Example 4.2**: the `2`-skeleton of the `4`-simplex on `Fin 5` (all nonempty subsets of
cardinality at most `3`). -/
def example2Complex : AbstractSimplicialComplex (Fin 5) where
  faces := {σ : Finset (Fin 5) | σ.Nonempty ∧ σ.card ≤ 3}
  isRelLowerSet_faces := fun _ hσ ↦
    ⟨hσ.1, fun _ hsub hτ ↦ ⟨hτ, le_trans (Finset.card_le_card hsub) hσ.2⟩⟩
  singleton_mem := fun v ↦ ⟨Finset.singleton_nonempty v, by simp⟩

/-- Membership characterization for `example2Complex`. -/
@[simp]
theorem mem_example2Complex {σ : Finset (Fin 5)} :
    σ ∈ example2Complex ↔ σ.Nonempty ∧ σ.card ≤ 3 := Iff.rfl

/-- Neighbor list of the `10 × 10` adjacency matrix in Example 4.2. -/
private def example2Nbrs (i : Fin 10) : Finset (Fin 10) :=
  match i.val with
  | 0 => {1, 2, 3, 5, 6, 8} | 1 => {0, 2, 3, 4, 6, 7}
  | 2 => {0, 1, 4, 5, 7, 8} | 3 => {0, 1, 4, 5, 6, 9}
  | 4 => {1, 2, 3, 5, 7, 9} | 5 => {0, 2, 3, 4, 8, 9}
  | 6 => {0, 1, 3, 7, 8, 9} | 7 => {1, 2, 4, 6, 8, 9}
  | 8 => {0, 2, 5, 6, 7, 9} | _ => {3, 4, 5, 6, 7, 8}

/-- The `10`-vertex embedded graph defined by the `10 × 10` adjacency matrix in Example 4.2. -/
def example2PaperGraph : SimpleGraph (Fin 10) where
  Adj i j := j ∈ example2Nbrs i
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private local instance instDecidableRelExample2PaperGraph :
    DecidableRel example2PaperGraph.Adj :=
  fun i j ↦ inferInstanceAs (Decidable (j ∈ example2Nbrs i))

private theorem example2_filter_eq_nbrs (i : Fin 10) :
    Finset.univ.filter (fun j ↦ example2PaperGraph.Adj i j) = example2Nbrs i := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

/-- Bijection between `Fin 10` and the `1`-faces of `example2Complex` matching Example 4.2. -/
private def example2Edge (i : Fin 10) : Finset (Fin 5) :=
  match i.val with
  | 0 => {0, 1} | 1 => {0, 2} | 2 => {1, 2} | 3 => {0, 3} | 4 => {2, 3}
  | 5 => {1, 3} | 6 => {0, 4} | 7 => {2, 4} | 8 => {1, 4} | _ => {3, 4}

private theorem example2_facesOfDim_one :
    facesOfDim example2Complex 1 = Finset.univ.powersetCard 2 := by
  ext σ
  simp only [mem_facesOfDim, mem_example2Complex, Finset.mem_powersetCard, Finset.subset_univ,
    true_and]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨Finset.card_pos.mp (by omega), by omega⟩, h⟩⟩

private theorem example2_facesOfDim_two :
    facesOfDim example2Complex 2 = Finset.univ.powersetCard 3 := by
  ext σ
  simp only [mem_facesOfDim, mem_example2Complex, Finset.mem_powersetCard, Finset.subset_univ,
    true_and]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨Finset.card_pos.mp (by omega), by omega⟩, h⟩⟩

private theorem example2Edge_mem (i : Fin 10) :
    example2Edge i ∈ facesOfDim example2Complex 1 := by
  rw [example2_facesOfDim_one]
  fin_cases i <;> decide

private theorem example2Edge_inj : Function.Injective example2Edge := by
  have h : ∀ i j : Fin 10, example2Edge i = example2Edge j → i = j := by decide
  exact fun _ _ hij ↦ h _ _ hij

private theorem example2Edge_surj :
    ∀ σ ∈ facesOfDim example2Complex 1, ∃ i : Fin 10, example2Edge i = σ := by
  rw [example2_facesOfDim_one]
  decide

/-- Graph isomorphism between `embeddedGraph example2Complex 2` and `example2PaperGraph`. -/
noncomputable def example2_embeddedGraph_iso :
    embeddedGraph example2Complex 2 ≃g example2PaperGraph := by
  let e : Fin 10 ≃ EmbeddedVertex example2Complex 2 :=
    Equiv.ofBijective (fun i ↦ ⟨example2Edge i, example2Edge_mem i⟩)
      ⟨fun i j h ↦ example2Edge_inj (congr_arg Subtype.val h),
       fun ⟨σ, hσ⟩ ↦ by
         obtain ⟨i, hi⟩ := example2Edge_surj σ hσ
         exact ⟨i, Subtype.ext hi⟩⟩
  refine SimpleGraph.Iso.symm { toEquiv := e, map_rel_iff' := ?_ }
  intro i j
  change (embeddedGraph example2Complex 2).Adj ⟨example2Edge i, example2Edge_mem i⟩
    ⟨example2Edge j, example2Edge_mem j⟩ ↔ example2PaperGraph.Adj i j
  rw [embeddedGraph_adj_iff_union_mem (by omega), example2_facesOfDim_two]
  have hne : (⟨example2Edge i, example2Edge_mem i⟩ : EmbeddedVertex example2Complex 2) ≠
      ⟨example2Edge j, example2Edge_mem j⟩ ↔ i ≠ j :=
    ⟨fun h hij ↦ h (by subst hij; rfl),
     fun h heq ↦ h (example2Edge_inj (congr_arg Subtype.val heq))⟩
  rw [hne]
  change (i ≠ j ∧ example2Edge i ∪ example2Edge j ∈ Finset.univ.powersetCard 3) ↔
    j ∈ example2Nbrs i
  revert i j
  decide

/-- The `1`-skeleton of `example2Complex` is connected. -/
theorem example2Complex_connected : example2Complex.oneSkeleton.Connected := by
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  by_cases huv : u = v
  · subst huv; exact SimpleGraph.Reachable.refl u
  · refine SimpleGraph.Adj.reachable ?_
    rw [AbstractSimplicialComplex.oneSkeleton_adj]
    refine ⟨huv, ⟨by simp, ?_⟩⟩
    rw [Finset.card_pair huv]
    omega

/-- `example2Complex` is pure of dimension `2`. -/
theorem example2Complex_isPure : example2Complex.toPreAbstractSimplicialComplex.IsPure 2 := by
  rw [PreAbstractSimplicialComplex.isPure_iff]
  intro σ hσ
  obtain ⟨τ, hστ, hτcard⟩ := Finset.exists_superset_card_eq hσ.2 (by decide)
  exact ⟨τ, ⟨Finset.card_pos.mp (by omega), by omega⟩, hστ, hτcard⟩

/-- Every `1`-face of `example2Complex` has degree `D = 3`. -/
theorem example2Complex_isCodimOneRegular : IsCodimOneRegular example2Complex 2 3 := by
  rw [isCodimOneRegular_iff]
  intro σ hσ
  obtain ⟨i, rfl⟩ := example2Edge_surj σ hσ
  have hcard : (example2Edge i).card = 2 := (mem_facesOfDim.mp (example2Edge_mem i)).2
  rw [faceDegree_def, hcard, example2_facesOfDim_two]
  fin_cases i <;> decide

/-- The embedded graph of `example2Complex` has `10` vertices. -/
theorem example2Complex_card_embeddedVertex :
    Fintype.card (EmbeddedVertex example2Complex 2) = 10 := by
  rw [Fintype.card_coe, example2_facesOfDim_one, Finset.card_powersetCard, Finset.card_univ]
  decide

/-- Every vertex of `example2Complex` lies in `4` edges, so `δ_min = 4`. -/
theorem example2Complex_minVertexCodimOneDegree :
    minVertexCodimOneDegree example2Complex 2 = 4 := by
  have hdeg : ∀ v : Fin 5, vertexCodimOneDegree example2Complex 2 v = 4 := by
    intro v
    rw [vertexCodimOneDegree_def, show (2 - 1 : ℕ) = 1 from rfl, example2_facesOfDim_one]
    fin_cases v <;> decide
  exact le_antisymm
    (le_trans (minVertexCodimOneDegree_le example2Complex 2 0) (by rw [hdeg]))
    (le_minVertexCodimOneDegree example2Complex 2 4 fun v ↦ by rw [hdeg])

/-- **Example 4.2**: the second largest adjacency eigenvalue of the embedded graph is `1`. -/
theorem example2Complex_secondEigenvalue :
    adjSecondLargestEigenvalue (embeddedGraph example2Complex 2) = 1 := by
  rw [adjSecondLargestEigenvalue_eq_of_iso example2_embeddedGraph_iso]
  let v : Fin 10 → Fin 10 → ℝ := ![
    ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    ![0, 1, -1, 1, 0, -1, 1, 0, -1, 0],
    ![2, -1, -1, 1, -2, 1, 1, -2, 1, 0],
    ![2, 2, 2, -2, -2, -2, 1, 1, 1, -3],
    ![2, 2, 2, 2, 2, 2, -3, -3, -3, -3],
    ![1, 0, -1, -1, 1, 0, 0, 0, 0, 0],
    ![-1, 2, -1, -1, -1, 2, 0, 0, 0, 0],
    ![1, 0, -1, 1, -1, 0, -2, 2, 0, 0],
    ![-1, 2, -1, 1, 1, -2, -2, -2, 4, 0],
    ![-1, -1, -1, 1, 1, 1, 1, 1, 1, -3]
  ]
  let μ : Fin 10 → ℝ := ![6, 1, 1, 1, 1, -2, -2, -2, -2, -2]
  have h := adjSecondLargestEigenvalue_eq_of_orthogonal_eigenvectors (n := 10) (by omega)
    example2PaperGraph v μ
    (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [μ] at hij ⊢ <;> norm_num)
    (by
      intro i hi
      fin_cases i
      · have := congr_fun hi 0; norm_num [v] at this
      · have := congr_fun hi 1; norm_num [v] at this
      · have := congr_fun hi 0; norm_num [v] at this
      · have := congr_fun hi 0; norm_num [v] at this
      · have := congr_fun hi 0; norm_num [v] at this
      · have := congr_fun hi 0; norm_num [v] at this
      · have := congr_fun hi 0; norm_num [v] at this
      · have := congr_fun hi 0; norm_num [v] at this
      · have := congr_fun hi 0; norm_num [v] at this
      · have := congr_fun hi 0; norm_num [v] at this)
    (by
      intro i j hij hμ
      fin_cases i <;> fin_cases j <;> first
        | exact absurd rfl hij
        | (norm_num [μ] at hμ; done)
        | (simp only [v, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero]; norm_num))
    (by
      intro i
      ext k
      rw [adjMatrix_mulVec_eq_sum_filter, example2_filter_eq_nbrs]
      fin_cases i <;> fin_cases k <;> simp [v, μ, example2Nbrs] <;> norm_num)
  simpa [μ] using h

/-- **Example 4.2**: the true Cheeger-type constant is `H(example2Complex) = 15 / 2`.
Every nonempty proper subset `A ⊂ Fin 5` has cut ratio `15 / 2`. -/
theorem example2Complex_cheegerConst : simplicialCheegerConst example2Complex 2 = 15 / 2 := by
  have hcross_card : ∀ A : Finset (Fin 5), 0 < A.card → A.card < 5 →
      (crossingFaces example2Complex 2 A).card * 2 = 3 * A.card * Aᶜ.card := by
    have hdec : ∀ A : Finset (Fin 5), 0 < A.card → A.card < 5 →
        ((Finset.univ.powersetCard 3).filter
          fun ρ ↦ (∃ u ∈ ρ, u ∈ A) ∧ (∃ v ∈ ρ, v ∉ A)).card * 2 = 3 * A.card * Aᶜ.card := by
      decide
    intro A h1 h2
    have hcf : crossingFaces example2Complex 2 A =
        (Finset.univ.powersetCard 3).filter
          fun ρ ↦ (∃ u ∈ ρ, u ∈ A) ∧ (∃ v ∈ ρ, v ∉ A) := by
      ext ρ; simp [mem_crossingFaces, example2_facesOfDim_two]
    rw [hcf]
    exact hdec A h1 h2
  have hratio : ∀ A : Finset (Fin 5), 0 < A.card → A.card < 5 →
      simplicialCutRatio example2Complex 2 A = 15 / 2 := by
    intro A h1 h2
    have hmul := hcross_card A h1 h2
    have hAc : 0 < Aᶜ.card := by rw [Finset.card_compl, Fintype.card_fin]; omega
    have hden : (A.card : ℝ) * (Aᶜ.card : ℝ) ≠ 0 := by positivity
    rw [simplicialCutRatio_def, Fintype.card_fin, div_eq_iff hden]
    have hmulR : ((crossingFaces example2Complex 2 A).card : ℝ) * 2 =
        3 * (A.card : ℝ) * (Aᶜ.card : ℝ) := by exact_mod_cast hmul
    linarith
  refine le_antisymm ?_ ?_
  · have h := simplicialCheegerConst_le_simplicialCutRatio example2Complex 2 (A := {0})
      (by simp) (by simp)
    rwa [hratio {0} (by simp) (by simp)] at h
  · exact le_simplicialCheegerConst example2Complex 2 (by simp) fun A h1 h2 ↦ by
      rw [hratio A h1 (by simpa using h2)]

/-- **Example 4.2**: refutes the stated value `H = 5` (which miscounted
`|F(A, V \ A)| = 6` instead of `9` for `|A| = 2`), since `H = 15 / 2`. -/
theorem example2Complex_cheegerConst_ne_five :
    simplicialCheegerConst example2Complex 2 ≠ 5 := by
  rw [example2Complex_cheegerConst]
  norm_num

/-- **Example 4.2**: exact value `5 / 2` of the Theorem 1.2 right-hand side. -/
theorem example2Complex_theorem_1_2_rhs :
    ((Fintype.card (Fin 5) : ℝ) * (minVertexCodimOneDegree example2Complex 2 : ℝ) *
      (2 * (3 : ℝ) - adjSecondLargestEigenvalue (embeddedGraph example2Complex 2))) /
      (4 * (Fintype.card (EmbeddedVertex example2Complex 2) : ℝ)) = 5 / 2 := by
  rw [Fintype.card_fin, example2Complex_minVertexCodimOneDegree,
    example2Complex_secondEigenvalue, example2Complex_card_embeddedVertex]
  norm_num

/-- **Example 4.2**: refutes the stated Theorem 1.2 lower bound `2` (which substituted
`|V| = 4` instead of `|V| = 5`), since the bound evaluates to `5 / 2`. -/
theorem example2Complex_theorem_1_2_rhs_ne_two :
    ((Fintype.card (Fin 5) : ℝ) * (minVertexCodimOneDegree example2Complex 2 : ℝ) *
      (2 * (3 : ℝ) - adjSecondLargestEigenvalue (embeddedGraph example2Complex 2))) /
      (4 * (Fintype.card (EmbeddedVertex example2Complex 2) : ℝ)) ≠ 2 := by
  rw [example2Complex_theorem_1_2_rhs]
  norm_num

/-! ### Non-Vacuity Witness for Theorem 1.3 (`n = 3`): Standard `3`-Simplex on `Fin 4` -/

/-- The standard `3`-simplex `Δ³` on `Fin 4`, serving as a `3`-dimensional non-vacuity witness for
Theorem 1.3. -/
def simplex3Complex : AbstractSimplicialComplex (Fin 4) where
  faces := {σ : Finset (Fin 4) | σ.Nonempty}
  isRelLowerSet_faces := fun _ hσ ↦ ⟨hσ, fun _ _ hτ ↦ hτ⟩
  singleton_mem := fun v ↦ Finset.singleton_nonempty v

/-- Membership characterization for `simplex3Complex`. -/
@[simp]
theorem mem_simplex3Complex {σ : Finset (Fin 4)} :
    σ ∈ simplex3Complex ↔ σ.Nonempty := Iff.rfl

/-- The `1`-skeleton of `simplex3Complex` is connected. -/
theorem simplex3Complex_connected : simplex3Complex.oneSkeleton.Connected := by
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  by_cases huv : u = v
  · subst huv; exact SimpleGraph.Reachable.refl u
  · refine SimpleGraph.Adj.reachable ?_
    rw [AbstractSimplicialComplex.oneSkeleton_adj]
    exact ⟨huv, by simp⟩

/-- `simplex3Complex` is pure of dimension `3`. -/
theorem simplex3Complex_isPure : simplex3Complex.toPreAbstractSimplicialComplex.IsPure 3 := by
  rw [PreAbstractSimplicialComplex.isPure_iff]
  intro σ _
  exact ⟨Finset.univ, Finset.univ_nonempty, Finset.subset_univ σ, by decide⟩

private theorem simplex3_facesOfDim_two :
    facesOfDim simplex3Complex 2 = Finset.univ.powersetCard 3 := by
  ext σ
  simp only [mem_facesOfDim, mem_simplex3Complex, Finset.mem_powersetCard, Finset.subset_univ,
    true_and]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.card_pos.mp (by omega), h⟩⟩

private theorem simplex3_facesOfDim_three :
    facesOfDim simplex3Complex 3 = {Finset.univ} := by
  ext σ
  simp only [mem_facesOfDim, mem_simplex3Complex, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hcard⟩
    exact Finset.eq_univ_of_card σ (by simpa using hcard)
  · rintro rfl
    exact ⟨Finset.univ_nonempty, by decide⟩

/-- Every `2`-face of `simplex3Complex` has degree `D = 1`. -/
theorem simplex3Complex_isCodimOneRegular : IsCodimOneRegular simplex3Complex 3 1 := by
  rw [isCodimOneRegular_iff]
  intro σ hσ
  have hcard : σ.card = 3 := (mem_facesOfDim.mp hσ).2
  rw [faceDegree_def, hcard, simplex3_facesOfDim_three]
  simp only [Finset.filter_singleton, Finset.subset_univ, ↓reduceIte, Finset.card_singleton]

/-- The embedded graph of `simplex3Complex` has `4` vertices. -/
theorem simplex3Complex_card_embeddedVertex :
    Fintype.card (EmbeddedVertex simplex3Complex 3) = 4 := by
  rw [Fintype.card_coe, simplex3_facesOfDim_two, Finset.card_powersetCard, Finset.card_univ]
  decide

/-- Every vertex of `simplex3Complex` lies in `3` codimension-one faces, so `δ_min = 3`. -/
theorem simplex3Complex_minVertexCodimOneDegree :
    minVertexCodimOneDegree simplex3Complex 3 = 3 := by
  have hdeg : ∀ v : Fin 4, vertexCodimOneDegree simplex3Complex 3 v = 3 := by
    intro v
    rw [vertexCodimOneDegree_def, show (3 - 1 : ℕ) = 2 from rfl, simplex3_facesOfDim_two]
    fin_cases v <;> decide
  exact le_antisymm
    (le_trans (minVertexCodimOneDegree_le simplex3Complex 3 0) (by rw [hdeg]))
    (le_minVertexCodimOneDegree simplex3Complex 3 3 fun v ↦ by rw [hdeg])

private theorem fin4_erase_missing (s : Finset (Fin 4)) (hs : s ∈ Finset.univ.powersetCard 3) :
    Finset.univ.erase (if (0 : Fin 4) ∉ s then 0 else if (1 : Fin 4) ∉ s then 1 else
      if (2 : Fin 4) ∉ s then 2 else 3) = s := by
  revert s hs; decide

/-- The embedded graph of `simplex3Complex` is isomorphic to `K₄`. -/
private def simplex3_embeddedGraph_iso :
    embeddedGraph simplex3Complex 3 ≃g (⊤ : SimpleGraph (Fin 4)) where
  toFun σ :=
    if (0 : Fin 4) ∉ σ.1 then 0 else if (1 : Fin 4) ∉ σ.1 then 1 else
      if (2 : Fin 4) ∉ σ.1 then 2 else 3
  invFun i := ⟨Finset.univ.erase i, by
    rw [show (3 - 1 : ℕ) = 2 from rfl, simplex3_facesOfDim_two, Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, by simp [Finset.card_erase_of_mem]⟩⟩
  left_inv σ := Subtype.ext <| fin4_erase_missing σ.1
    (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (mem_facesOfDim.mp σ.2).2⟩)
  right_inv i := by fin_cases i <;> decide
  map_rel_iff' {σ τ} := by
    simp only [SimpleGraph.top_adj, embeddedGraph_adj, simplex3_facesOfDim_three,
      Finset.mem_singleton, exists_eq_left, Finset.subset_univ, and_self, and_true]
    constructor
    · intro hne heq; exact hne (by rw [heq])
    · intro hne heq
      dsimp at heq
      have h1 := congr_arg (fun i : Fin 4 ↦ Finset.univ.erase i) heq
      have hσ := fin4_erase_missing σ.1
        (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (mem_facesOfDim.mp σ.2).2⟩)
      have hτ := fin4_erase_missing τ.1
        (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (mem_facesOfDim.mp τ.2).2⟩)
      exact hne (Subtype.ext (by rw [← hσ, ← hτ, h1]))

/-- The second largest adjacency eigenvalue of `embeddedGraph simplex3Complex 3` is `-1`. -/
theorem simplex3Complex_secondEigenvalue :
    adjSecondLargestEigenvalue (embeddedGraph simplex3Complex 3) = -1 := by
  rw [adjSecondLargestEigenvalue_eq_of_iso simplex3_embeddedGraph_iso]
  exact adjSecondLargestEigenvalue_top (by omega)

end Papers.arxiv_2309_11785
