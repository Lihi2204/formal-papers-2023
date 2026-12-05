module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. -G. Caputo, A. Knippel, "Eigenvectors of
   graph Laplacians: a landscape", arXiv:2301.08369 (v1), https://arxiv.org/abs/2301.08369.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_08369.IntegralityAndSoftness
public import PaperLib.Combinatorics.SpectralGraph.ConnectivityBounds
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Laplacian Spectra and Eigenvectors of Cliques, Stars, and Complete Multipartite Graphs

Formalizes Section 3.1 (`ck.tex:321-340`) and Section 3.2 (`ck.tex:343-376`) of Caputo and
Knippel, *Eigenvectors of graph Laplacians: a landscape* (`arXiv:2301.08369v1`).

## Main declarations

- `cliqueDiffVec`, `isLapEigenvector_cliqueDiffVec`, `isSoftNode_top_of_three_le`,
  `charpoly_lapMatrix_top`, `rootMultiplicity_charpoly_lapMatrix_top_zero`,
  `rootMultiplicity_charpoly_lapMatrix_top_card`: complete graph $K_n$ spectrum and eigenvectors.
- `starLeafDiffVec`, `starTopVec`, `isLapEigenvector_starLeafDiffVec`,
  `isLapEigenvector_starTopVec`, `isLambdaSoftGraph_starGraph_one`, `charpoly_lapMatrix_starGraph`:
  star graph $S_n$ spectrum, eigenvectors, and leaf-difference soft nodes.
- `bipartiteLeftDiffVec`, `bipartiteRightDiffVec`, `bipartiteMaxVec`,
  `lapMatrix_completeBipartiteGraph_apply`, `charpoly_lapMatrix_completeBipartiteGraph`:
  complete bipartite graph $K_{n_1,n_2}$ block Laplacian, eigenvectors, and charpoly.
- `multipartitePartDiffVec`, `multipartitePartConstVec`,
  `isLapEigenvector_multipartitePartDiffVec`, `isLapEigenvector_multipartitePartConstVec`,
  `charpoly_lapMatrix_completeMultipartiteGraph`: complete multipartite graph
  $K_{n_1,\dots,n_p}$ eigenvectors and characteristic polynomial.

## Source correspondence

- `ck.tex:321-330`: Section 3.1 cliques (`cliqueDiffVec`,
  `charpoly_lapMatrix_top`).
- `ck.tex:332-340`: Section 3.1 stars (`starLeafDiffVec`,
  `starTopVec`, `charpoly_lapMatrix_starGraph`).
- `ck.tex:343-369` (`\label{bipart}`): Section 3.2 bipartite
  graphs (`lapMatrix_completeBipartiteGraph_apply`, `bipartiteMaxVec`,
  `charpoly_lapMatrix_completeBipartiteGraph`).
- `ck.tex:371-376`: Section 3.2 multipartite graphs
  (`multipartitePartDiffVec`, `multipartitePartConstVec`,
  `charpoly_lapMatrix_completeMultipartiteGraph`).
-/

public section

open scoped Matrix BigOperators Polynomial SimpleGraph

namespace Papers.arxiv_2301_08369

/-! ### Algebraic Eigenbasis Similarity Helper -/

section EigenbasisSimilarity

private lemma charpoly_eq_prod_of_basis_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (v : V → V → ℝ) (d : V → ℝ)
    (hli : LinearIndependent ℝ v)
    (heig : ∀ j : V, M *ᵥ v j = d j • v j) :
    M.charpoly = ∏ j : V, (Polynomial.X - Polynomial.C (d j)) := by
  let P : Matrix V V ℝ := Matrix.of fun i j ↦ v j i
  have hPcol : P.col = v := by
    ext j i
    rfl
  have hP_inj : Function.Injective P.mulVec := by
    rw [Matrix.mulVec_injective_iff, hPcol]
    exact hli
  have hP_unit : IsUnit P := (Matrix.mulVec_injective_iff_isUnit).mp hP_inj
  let Pu : (Matrix V V ℝ)ˣ := hP_unit.unit
  have hPu_val : (Pu : Matrix V V ℝ) = P := hP_unit.unit_spec
  have hMP : M * P = P * Matrix.diagonal d := by
    ext i j
    have hmul : (M * P) i j = (M *ᵥ P.col j) i := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.col]
    rw [hmul, hPcol, heig j, Pi.smul_apply, smul_eq_mul, Matrix.mul_diagonal]
    simp [P, mul_comm]
  have hconj : Pu.val⁻¹ * M * Pu.val = Matrix.diagonal d := by
    rw [hPu_val]
    calc P⁻¹ * M * P
        = P⁻¹ * (M * P) := Matrix.mul_assoc _ _ _
      _ = P⁻¹ * (P * Matrix.diagonal d) := by rw [hMP]
      _ = (P⁻¹ * P) * Matrix.diagonal d := (Matrix.mul_assoc _ _ _).symm
      _ = Matrix.diagonal d := by
          rw [Matrix.nonsing_inv_mul P ((Matrix.isUnit_iff_isUnit_det P).mp hP_unit),
            Matrix.one_mul]
  rw [← Matrix.charpoly_units_conj' Pu M, hconj, Matrix.charpoly_diagonal]

private lemma linearIndependent_diffBasis_with_const_weight {ι : Type*} [DecidableEq ι]
    (i₀ : ι) (w : ι → ℝ) (hw_pos : ∀ i : ι, 0 < w i) [Finite ι] :
    LinearIndependent ℝ (fun j : ι ↦ if j = i₀ then (1 : ι → ℝ) else
      (1 / w i₀) • Pi.single i₀ (1 : ℝ) - (1 / w j) • Pi.single j (1 : ℝ)) := by
  classical
  let _ := Fintype.ofFinite ι
  let v : ι → ι → ℝ := fun j ↦ if j = i₀ then (1 : ι → ℝ) else
    (1 / w i₀) • Pi.single i₀ (1 : ℝ) - (1 / w j) • Pi.single j (1 : ℝ)
  change LinearIndependent ℝ v
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum_w : ∀ j : ι, j ≠ i₀ → ∑ i : ι, w i * v j i = 0 := by
    intro j hj
    simp only [v, hj, ↓reduceIte, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      mul_sub]
    rw [Finset.sum_sub_distrib]
    have hi₀ : (∑ i : ι, w i * ((1 / w i₀) * (if i = i₀ then (1 : ℝ) else 0))) = 1 := by
      rw [Finset.sum_eq_single i₀]
      · simp [(hw_pos i₀).ne']
      · intro i _ hi
        simp [hi]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    have hj_sum : (∑ i : ι, w i * ((1 / w j) * (if i = j then (1 : ℝ) else 0))) = 1 := by
      rw [Finset.sum_eq_single j]
      · simp [(hw_pos j).ne']
      · intro i _ hi
        simp [hi]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hi₀, hj_sum, sub_self]
  have hW_pos : 0 < ∑ i : ι, w i :=
    Finset.sum_pos (fun i _ ↦ hw_pos i) ⟨i₀, Finset.mem_univ i₀⟩
  have hg_single : ∑ j : ι, g j * ∑ i : ι, w i * v j i = g i₀ * ∑ i : ι, w i * v i₀ i :=
    Finset.sum_eq_single i₀ (fun j _ hj ↦ by rw [hsum_w j hj, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ i₀) h)
  have hg₀ : g i₀ * ∑ i : ι, w i = 0 := by
    calc g i₀ * ∑ i : ι, w i
        = g i₀ * ∑ i : ι, w i * v i₀ i := by simp [v]
      _ = ∑ j : ι, g j * ∑ i : ι, w i * v j i := hg_single.symm
      _ = ∑ j : ι, ∑ i : ι, w i * (g j * v j i) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ i : ι, w i * (∑ j : ι, g j • v j) i := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [Finset.mul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      _ = 0 := by
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            have hgi : (∑ j : ι, g j • v j) i = 0 := congr_fun hg i
            rw [hgi, mul_zero]
  have hgi₀ : g i₀ = 0 := (mul_eq_zero.mp hg₀).resolve_right hW_pos.ne'
  intro j
  by_cases hj : j = i₀
  · simpa [hj] using hgi₀
  · have hcoord := congr_fun hg j
    rw [Finset.sum_apply, Finset.sum_eq_single j] at hcoord
    · have hvjj : v j j = -(1 / w j) := by
        have hj' : j ≠ i₀ := hj
        simp [v, hj']
      rw [Pi.smul_apply, smul_eq_mul, hvjj, Pi.zero_apply] at hcoord
      have hwj : -(1 / w j) ≠ 0 := neg_ne_zero.mpr (one_div_ne_zero (hw_pos j).ne')
      exact (mul_eq_zero.mp hcoord).resolve_right hwj
    · intro k _ hk
      by_cases hki₀ : k = i₀
      · subst hki₀; simp [hgi₀]
      · have hkj : j ≠ k := Ne.symm hk
        have hvkj : v k j = 0 := by simp [v, hki₀, hj, hkj]
        rw [Pi.smul_apply, smul_eq_mul, hvkj, mul_zero]
    · intro h; exact absurd (Finset.mem_univ j) h

private lemma linearIndependent_diffBasis {ι : Type*} [DecidableEq ι] (i₀ : ι) [Finite ι] :
    LinearIndependent ℝ (fun j : ι ↦
      if j = i₀ then (1 : ι → ℝ) else Pi.single i₀ (1 : ℝ) - Pi.single j (1 : ℝ)) := by
  simpa using linearIndependent_diffBasis_with_const_weight i₀ (fun _ ↦ (1 : ℝ)) (fun _ ↦ one_pos)

end EigenbasisSimilarity

/-! ### Section 3.1: Cliques (`K_n`) -/

section Cliques

/-- Laplacian matrix formula for the complete graph `(⊤ : SimpleGraph (Fin n))`:
`L = n I_n - J_n` (`ck.tex:327`). -/
theorem lapMatrix_top_fin (n : ℕ) :
    ((⊤ : SimpleGraph (Fin n)).lapMatrix ℝ) = (n : ℝ) • 1 - Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
  rw [SimpleGraph.lapMatrix_top, Fintype.card_fin]
  ext i j
  by_cases hij : i = j
  · subst hij; simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.natCast_apply]
  · simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.natCast_apply, hij]

/-- Difference vector `e_0 - e_k` on `Fin n` (`ck.tex:326`). -/
def cliqueDiffVec (n : ℕ) (k : Fin n) : Fin n → ℝ :=
  Pi.single ⟨0, k.pos⟩ 1 - Pi.single k 1

theorem cliqueDiffVec_def (n : ℕ) (k : Fin n) :
    cliqueDiffVec n k = Pi.single ⟨0, k.pos⟩ 1 - Pi.single k 1 := by
  unfold cliqueDiffVec; rfl

@[simp]
theorem cliqueDiffVec_apply (n : ℕ) (k j : Fin n) :
    cliqueDiffVec n k j = (if j = ⟨0, k.pos⟩ then (1 : ℝ) else 0) - (if j = k then 1 else 0) := by
  simp [cliqueDiffVec_def, Pi.single_apply]

/-- Polymorphic difference vector `e_{v₀} - e_v` on any vertex type `V` (`ck.tex:326`). -/
def cliqueDiffVecOn {V : Type*} [DecidableEq V] (v₀ v : V) : V → ℝ :=
  Pi.single v₀ 1 - Pi.single v 1

theorem cliqueDiffVecOn_def {V : Type*} [DecidableEq V] (v₀ v : V) :
    cliqueDiffVecOn v₀ v = Pi.single v₀ 1 - Pi.single v 1 := by
  unfold cliqueDiffVecOn; rfl

@[simp]
theorem cliqueDiffVecOn_apply {V : Type*} [DecidableEq V] (v₀ v w : V) :
    cliqueDiffVecOn v₀ v w = (if w = v₀ then (1 : ℝ) else 0) - (if w = v then 1 else 0) := by
  simp [cliqueDiffVecOn_def, Pi.single_apply]

/-- For any `v ≠ v₀` on a finite type `V`, `cliqueDiffVecOn v₀ v` is a Laplacian eigenvector of
`(⊤ : SimpleGraph V)` with eigenvalue `Fintype.card V` (`ck.tex:323-326`). -/
theorem isLapEigenvector_cliqueDiffVecOn {V : Type*} [Fintype V] [DecidableEq V]
    {v₀ v : V} (hv : v ≠ v₀) :
    IsLapEigenvector (⊤ : SimpleGraph V) (Fintype.card V : ℝ) (cliqueDiffVecOn v₀ v) := by
  rw [isLapEigenvector_iff]
  refine ⟨?_, ?_⟩
  · intro h0
    have h := congr_fun h0 v₀
    simp [hv.symm] at h
  · ext w
    rw [SimpleGraph.lapMatrix_top_mulVec_apply, Pi.smul_apply, smul_eq_mul]
    have hsum : ∑ u : V, cliqueDiffVecOn v₀ v u = 0 := by
      simp [cliqueDiffVecOn_apply, Finset.sum_sub_distrib]
    rw [hsum, sub_zero]

/-- For `k.val ≠ 0` on `Fin n`, `cliqueDiffVec n k` is a Laplacian eigenvector of
`(⊤ : SimpleGraph (Fin n))` with eigenvalue `n` (`ck.tex:323-326`). -/
theorem isLapEigenvector_cliqueDiffVec {n : ℕ} {k : Fin n} (hk : k.val ≠ 0) :
    IsLapEigenvector (⊤ : SimpleGraph (Fin n)) (n : ℝ) (cliqueDiffVec n k) := by
  have hne : k ≠ ⟨0, k.pos⟩ := fun h ↦ hk (congrArg Fin.val h)
  simpa [cliqueDiffVec_def, cliqueDiffVecOn_def, Fintype.card_fin] using
    isLapEigenvector_cliqueDiffVecOn hne

/-- The all-ones vector is a Laplacian eigenvector of `(⊤ : SimpleGraph (Fin n))` with eigenvalue
`0` whenever `1 ≤ n` (`ck.tex:324`). -/
theorem isLapEigenvector_top_one_zero {n : ℕ} (hn : 1 ≤ n) :
    IsLapEigenvector (⊤ : SimpleGraph (Fin n)) 0 (1 : Fin n → ℝ) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact isLapEigenvector_one_zero (⊤ : SimpleGraph (Fin n))

/-- Soft-node property on `K_n` (`n ≥ 3`): every vertex outside `{v₀, v}` is a soft node for
eigenvalue `|V|` (`ck.tex:325-326`). -/
theorem isSoftNode_top_of_ne {V : Type*} [Fintype V]
    {v₀ v s : V} (hv : v ≠ v₀) (hs₀ : s ≠ v₀) (hsv : s ≠ v) :
    IsSoftNode (⊤ : SimpleGraph V) (Fintype.card V : ℝ) s := by
  classical
  rw [isSoftNode_iff]
  exact ⟨cliqueDiffVecOn v₀ v, isLapEigenvector_cliqueDiffVecOn hv, by simp [hs₀, hsv]⟩

/-- For `n ≥ 3`, every vertex of `(⊤ : SimpleGraph (Fin n))` is a soft node for eigenvalue `n`. -/
theorem isSoftNode_top_of_three_le {n : ℕ} (hn : 3 ≤ n) (s : Fin n) :
    IsSoftNode (⊤ : SimpleGraph (Fin n)) (n : ℝ) s := by
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : Fin n, s ≠ v₀ := by
    by_cases hs : s.val = 0
    · exact ⟨⟨1, by omega⟩, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h ↦ hs (congrArg Fin.val h)⟩
  obtain ⟨v, hv⟩ : ∃ v : Fin n, v ≠ v₀ ∧ s ≠ v := by
    have hcard : ({v₀, s} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
    have hlt : ({v₀, s} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨v, _, hv_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv_not
    exact ⟨v, hv_not.1, Ne.symm hv_not.2⟩
  simpa using isSoftNode_top_of_ne hv.1 hv₀ hv.2

/-- Characteristic polynomial of `(⊤ : SimpleGraph V).lapMatrix ℝ` on any finite nonempty type `V`:
`χ(X) = X * (X - |V|) ^ (|V| - 1)` (`ck.tex:323-324`). -/
theorem charpoly_lapMatrix_top_on {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] :
    ((⊤ : SimpleGraph V).lapMatrix ℝ).charpoly =
      Polynomial.X * (Polynomial.X - Polynomial.C (Fintype.card V : ℝ)) ^
        (Fintype.card V - 1) := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let b : V → V → ℝ := fun j ↦
    if j = v₀ then (1 : V → ℝ) else cliqueDiffVecOn v₀ j
  let d : V → ℝ := fun j ↦ if j = v₀ then 0 else (Fintype.card V : ℝ)
  have hli : LinearIndependent ℝ b := by
    simpa [b, cliqueDiffVecOn_def] using linearIndependent_diffBasis v₀
  have heig : ∀ j : V, (⊤ : SimpleGraph V).lapMatrix ℝ *ᵥ b j = d j • b j := by
    intro j
    by_cases hj : j = v₀
    · subst hj
      simp only [b, d, ↓reduceIte, zero_smul]
      exact SimpleGraph.lapMatrix_mulVec_one_eq_zero (R := ℝ) (⊤ : SimpleGraph V)
    · simp only [b, d, hj, ↓reduceIte]
      exact (isLapEigenvector_iff _).mp (isLapEigenvector_cliqueDiffVecOn hj) |>.2
  rw [charpoly_eq_prod_of_basis_mulVec _ b d hli heig]
  have hprod : ∏ j : V, (Polynomial.X - Polynomial.C (d j)) =
      (Polynomial.X - Polynomial.C (d v₀)) *
        ∏ j ∈ Finset.univ.erase v₀, (Polynomial.X - Polynomial.C (d j)) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ Polynomial.X - Polynomial.C (d j))
      (Finset.mem_univ v₀)]
  rw [hprod]
  have hv₀ : Polynomial.X - Polynomial.C (d v₀) = Polynomial.X := by
    simp [d]
  have hrest : ∏ j ∈ Finset.univ.erase v₀, (Polynomial.X - Polynomial.C (d j)) =
      (Polynomial.X - Polynomial.C (Fintype.card V : ℝ)) ^ (Fintype.card V - 1) := by
    calc ∏ j ∈ Finset.univ.erase v₀, (Polynomial.X - Polynomial.C (d j))
        = ∏ _j ∈ Finset.univ.erase v₀, (Polynomial.X - Polynomial.C (Fintype.card V : ℝ)) := by
            refine Finset.prod_congr rfl fun j hj ↦ ?_
            have hne : j ≠ v₀ := (Finset.mem_erase.mp hj).1
            simp [d, hne]
      _ = (Polynomial.X - Polynomial.C (Fintype.card V : ℝ)) ^
            (Finset.univ.erase v₀).card := Finset.prod_const _
      _ = (Polynomial.X - Polynomial.C (Fintype.card V : ℝ)) ^ (Fintype.card V - 1) := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ]
  rw [hv₀, hrest]

/-- Characteristic polynomial of `(⊤ : SimpleGraph (Fin n)).lapMatrix ℝ` for `1 ≤ n`:
`χ(X) = X * (X - n) ^ (n - 1)` (`ck.tex:323-324`). -/
theorem charpoly_lapMatrix_top {n : ℕ} (hn : 1 ≤ n) :
    ((⊤ : SimpleGraph (Fin n)).lapMatrix ℝ).charpoly =
      Polynomial.X * (Polynomial.X - Polynomial.C (n : ℝ)) ^ (n - 1) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simpa [Fintype.card_fin] using charpoly_lapMatrix_top_on (V := Fin n)

/-- For `1 ≤ n`, `0` has multiplicity `1` as a root of `(⊤ : SimpleGraph (Fin n)).lapMatrix ℝ`
(`ck.tex:324`). -/
theorem rootMultiplicity_charpoly_lapMatrix_top_zero {n : ℕ} (hn : 1 ≤ n) :
    ((⊤ : SimpleGraph (Fin n)).lapMatrix ℝ).charpoly.rootMultiplicity 0 = 1 := by
  rw [charpoly_lapMatrix_top hn]
  have h0 : (Polynomial.X : ℝ[X]) ≠ 0 := Polynomial.X_ne_zero
  have h1 : (Polynomial.X - Polynomial.C (n : ℝ)) ^ (n - 1) ≠ 0 :=
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero h0 h1)]
  have hm1 : (Polynomial.X : ℝ[X]).rootMultiplicity 0 = 1 := by
    simpa using Polynomial.rootMultiplicity_X_sub_C_pow (0 : ℝ) 1
  have hm2 : ((Polynomial.X - Polynomial.C (n : ℝ)) ^ (n - 1)).rootMultiplicity 0 = 0 := by
    refine Polynomial.rootMultiplicity_eq_zero ?_
    simp [Polynomial.IsRoot.def, Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]
  rw [hm1, hm2, add_zero]

/-- For `2 ≤ n`, `n` has multiplicity `n - 1` as a root of `(⊤ : SimpleGraph (Fin n)).lapMatrix ℝ`
(`ck.tex:323-324`). -/
theorem rootMultiplicity_charpoly_lapMatrix_top_card {n : ℕ} (hn : 2 ≤ n) :
    ((⊤ : SimpleGraph (Fin n)).lapMatrix ℝ).charpoly.rootMultiplicity (n : ℝ) = n - 1 := by
  rw [charpoly_lapMatrix_top (by omega)]
  have h0 : (Polynomial.X : ℝ[X]) ≠ 0 := Polynomial.X_ne_zero
  have h1 : (Polynomial.X - Polynomial.C (n : ℝ)) ^ (n - 1) ≠ 0 :=
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero h0 h1)]
  have hm1 : (Polynomial.X : ℝ[X]).rootMultiplicity (n : ℝ) = 0 := by
    refine Polynomial.rootMultiplicity_eq_zero ?_
    simp [Polynomial.IsRoot.def, Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]
  have hm2 : ((Polynomial.X - Polynomial.C (n : ℝ)) ^ (n - 1)).rootMultiplicity (n : ℝ) = n - 1 :=
    Polynomial.rootMultiplicity_X_sub_C_pow (n : ℝ) (n - 1)
  rw [hm1, hm2, zero_add]

end Cliques

/-! ### Section 3.1: Stars (`S_n`) -/

section Stars

private lemma neighborFinset_starGraph_zero {n : ℕ} (hn : 1 ≤ n) :
    (SimpleGraph.starGraph (⟨0, hn⟩ : Fin n)).neighborFinset ⟨0, hn⟩ =
      Finset.univ.erase ⟨0, hn⟩ := by
  ext v
  simp [SimpleGraph.mem_neighborFinset, SimpleGraph.starGraph_adj, Finset.mem_erase, ne_comm]

private lemma neighborFinset_starGraph_leaf {n : ℕ} (hn : 1 ≤ n) {v : Fin n}
    (hv : v ≠ ⟨0, hn⟩) :
    (SimpleGraph.starGraph (⟨0, hn⟩ : Fin n)).neighborFinset v = {⟨0, hn⟩} := by
  ext u
  simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.starGraph_adj, Finset.mem_singleton]
  constructor
  · rintro ⟨hvu, h0 | h0⟩
    · exact absurd h0 hv
    · exact h0
  · rintro rfl
    exact ⟨hv, Or.inr rfl⟩

/-- Leaf-difference vector `e_1 - e_k` for `SimpleGraph.starGraph ⟨0, hn⟩` (`ck.tex:336`). -/
def starLeafDiffVec (n : ℕ) (k : Fin n) : Fin n → ℝ :=
  if h : 1 < n then Pi.single ⟨1, h⟩ 1 - Pi.single k 1 else 0

theorem starLeafDiffVec_def {n : ℕ} (hn : 2 ≤ n) (k : Fin n) :
    starLeafDiffVec n k = Pi.single ⟨1, by omega⟩ 1 - Pi.single k 1 := by
  unfold starLeafDiffVec
  split_ifs with h
  · rfl
  · omega

@[simp]
theorem starLeafDiffVec_apply {n : ℕ} (hn : 2 ≤ n) (k j : Fin n) :
    starLeafDiffVec n k j =
      (if j = ⟨1, by omega⟩ then (1 : ℝ) else 0) - (if j = k then 1 else 0) := by
  simp [starLeafDiffVec_def hn, Pi.single_apply]

/-- Corrected top eigenvector `(n - 1) e_0 - ∑_{k ≠ 0} e_k` for eigenvalue `n` of
`SimpleGraph.starGraph ⟨0, hn⟩` (repaired from `ck.tex:337`'s `(n + 1) e_1 - ∑_{k ≥ 2} e_k`). -/
def starTopVec (n : ℕ) : Fin n → ℝ :=
  if h : 0 < n then
    ((n - 1 : ℕ) : ℝ) • Pi.single ⟨0, h⟩ (1 : ℝ) - ∑ k ∈ Finset.univ.erase ⟨0, h⟩, Pi.single k 1
  else 0

theorem starTopVec_def {n : ℕ} (hn : 1 ≤ n) :
    starTopVec n = ((n - 1 : ℕ) : ℝ) • Pi.single ⟨0, hn⟩ (1 : ℝ) -
      ∑ k ∈ Finset.univ.erase ⟨0, hn⟩, Pi.single k 1 := by
  unfold starTopVec
  split_ifs with h
  · rfl
  · omega

@[simp]
theorem starTopVec_apply_zero {n : ℕ} (hn : 1 ≤ n) :
    starTopVec n ⟨0, hn⟩ = (n : ℝ) - 1 := by
  rw [starTopVec_def hn]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, ↓reduceIte, mul_one,
    Finset.sum_apply]
  have hzero : (∑ k ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n),
      if (⟨0, hn⟩ : Fin n) = k then (1 : ℝ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hne : (⟨0, hn⟩ : Fin n) ≠ k := (Finset.mem_erase.mp hk).1.symm
    simp [hne]
  rw [hzero, sub_zero, Nat.cast_sub hn, Nat.cast_one]

@[simp]
theorem starTopVec_apply_ne_zero {n : ℕ} (hn : 1 ≤ n) {j : Fin n} (hj : j ≠ ⟨0, hn⟩) :
    starTopVec n j = -1 := by
  rw [starTopVec_def hn]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, hj, ↓reduceIte,
    mul_zero, zero_sub, Finset.sum_apply]
  have hone : (∑ k ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n),
      if j = k then (1 : ℝ) else 0) = 1 := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      simp [hk.symm]
    · intro hmem
      exact absurd (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩) hmem
  rw [hone]

/-- For `2 ≤ k.val`, `starLeafDiffVec n k` is a Laplacian eigenvector of
`SimpleGraph.starGraph ⟨0, k.pos⟩` with eigenvalue `1` (`ck.tex:336`). -/
theorem isLapEigenvector_starLeafDiffVec {n : ℕ} {k : Fin n} (hk : 2 ≤ k.val) :
    IsLapEigenvector (SimpleGraph.starGraph (⟨0, k.pos⟩ : Fin n)) 1 (starLeafDiffVec n k) := by
  classical
  have hn : 2 ≤ n := by have := k.isLt; omega
  have hk0 : k ≠ ⟨0, k.pos⟩ := fun h ↦ by
    have := congrArg Fin.val h
    dsimp at this
    omega
  have hk1 : k ≠ ⟨1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h
    dsimp at this
    omega
  rw [isLapEigenvector_iff]
  refine ⟨?_, ?_⟩
  · intro h0
    have h := congr_fun h0 k
    have h1 : k ≠ ⟨1, by omega⟩ := hk1
    simp [starLeafDiffVec_apply hn, h1] at h
  · ext v
    rw [SimpleGraph.lapMatrix_mulVec_apply', Pi.smul_apply, smul_eq_mul, one_mul]
    by_cases hv0 : v = ⟨0, k.pos⟩
    · subst hv0
      rw [neighborFinset_starGraph_zero k.pos]
      simp only [starLeafDiffVec_apply hn]
      have hv01 : (⟨0, k.pos⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
      have hv0k : (⟨0, k.pos⟩ : Fin n) ≠ k := hk0.symm
      simp only [hv01, hv0k, ↓reduceIte, sub_self, zero_sub, Finset.sum_neg_distrib,
        Finset.sum_sub_distrib]
      have hsum1 : ∑ u ∈ Finset.univ.erase (⟨0, k.pos⟩ : Fin n),
          (if u = (⟨1, by omega⟩ : Fin n) then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_eq_single ⟨1, by omega⟩]
        · simp
        · intro u _ hu; simp [hu]
        · intro hmem
          exact absurd (Finset.mem_erase.mpr ⟨hv01.symm, Finset.mem_univ _⟩) hmem
      have hsumk : ∑ u ∈ Finset.univ.erase (⟨0, k.pos⟩ : Fin n),
          (if u = k then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro u _ hu; simp [hu]
        · intro hmem
          exact absurd (Finset.mem_erase.mpr ⟨hk0, Finset.mem_univ _⟩) hmem
      rw [hsum1, hsumk, sub_self, neg_zero]
    · rw [neighborFinset_starGraph_leaf k.pos hv0, Finset.sum_singleton]
      simp only [starLeafDiffVec_apply hn]
      have h0ne1 : (⟨0, k.pos⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
      have h0nek : (⟨0, k.pos⟩ : Fin n) ≠ k := hk0.symm
      simp [h0ne1, h0nek]

/-- For `3 ≤ n`, `SimpleGraph.starGraph ⟨0, by omega⟩` is `1`-soft, with the center as a soft
node (`ck.tex:336`). -/
theorem isLambdaSoftGraph_starGraph_one {n : ℕ} (hn : 3 ≤ n) :
    IsSoftNode (SimpleGraph.starGraph (⟨0, by omega⟩ : Fin n)) 1 ⟨0, by omega⟩ ∧
      IsLambdaSoftGraph (SimpleGraph.starGraph (⟨0, by omega⟩ : Fin n)) 1 := by
  let k : Fin n := ⟨2, by omega⟩
  have heig : IsLapEigenvector (SimpleGraph.starGraph (⟨0, by omega⟩ : Fin n)) 1
      (starLeafDiffVec n k) :=
    isLapEigenvector_starLeafDiffVec (n := n) (k := k) (by simp [k])
  have hzero : starLeafDiffVec n k ⟨0, by omega⟩ = 0 := by
    have hk1 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    have hkk : (⟨0, by omega⟩ : Fin n) ≠ k := by simp [k, Fin.ext_iff]
    simp [starLeafDiffVec_apply (by omega : 2 ≤ n), hk1, hkk]
  refine ⟨(isSoftNode_iff _).mpr ⟨starLeafDiffVec n k, heig, hzero⟩,
    (isLambdaSoftGraph_iff _).mpr ⟨starLeafDiffVec n k, heig, ⟨0, by omega⟩, hzero⟩⟩

/-- For `2 ≤ n`, `starTopVec n` is a Laplacian eigenvector of `SimpleGraph.starGraph ⟨0, by omega⟩`
with eigenvalue `n` (repaired from `ck.tex:337`). -/
theorem isLapEigenvector_starTopVec {n : ℕ} (hn : 2 ≤ n) :
    IsLapEigenvector (SimpleGraph.starGraph (⟨0, by omega⟩ : Fin n)) (n : ℝ) (starTopVec n) := by
  classical
  have hn1 : 1 ≤ n := by omega
  rw [isLapEigenvector_iff]
  refine ⟨?_, ?_⟩
  · intro h0
    have h := congr_fun h0 ⟨1, by omega⟩
    have h10 : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, hn1⟩ := by simp [Fin.ext_iff]
    rw [starTopVec_apply_ne_zero hn1 h10] at h
    norm_num at h
  · ext v
    rw [SimpleGraph.lapMatrix_mulVec_apply', Pi.smul_apply, smul_eq_mul]
    by_cases hv : v = ⟨0, hn1⟩
    · subst hv
      rw [neighborFinset_starGraph_zero hn1, starTopVec_apply_zero hn1]
      calc ∑ u ∈ Finset.univ.erase (⟨0, hn1⟩ : Fin n), (((n : ℝ) - 1) - starTopVec n u)
          = ∑ _u ∈ Finset.univ.erase (⟨0, hn1⟩ : Fin n), (n : ℝ) := by
              refine Finset.sum_congr rfl fun u hu ↦ ?_
              have hu0 : u ≠ ⟨0, hn1⟩ := (Finset.mem_erase.mp hu).1
              rw [starTopVec_apply_ne_zero hn1 hu0]
              ring
        _ = (n - 1 : ℕ) • (n : ℝ) := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
                Finset.card_univ, Fintype.card_fin]
        _ = (n : ℝ) * ((n : ℝ) - 1) := by
              rw [nsmul_eq_mul, Nat.cast_sub hn1, Nat.cast_one, mul_comm]
    · rw [neighborFinset_starGraph_leaf hn1 hv, Finset.sum_singleton,
        starTopVec_apply_ne_zero hn1 hv, starTopVec_apply_zero hn1]
      ring

/-- Characteristic polynomial of `(SimpleGraph.starGraph ⟨0, by omega⟩).lapMatrix ℝ` for
`2 ≤ n`: `χ(X) = X * (X - 1) ^ (n - 2) * (X - n)` (`ck.tex:335-339`). -/
theorem charpoly_lapMatrix_starGraph {n : ℕ} (hn : 2 ≤ n) :
    ((SimpleGraph.starGraph (⟨0, by omega⟩ : Fin n)).lapMatrix ℝ).charpoly =
      Polynomial.X * (Polynomial.X - 1) ^ (n - 2) * (Polynomial.X - Polynomial.C (n : ℝ)) := by
  classical
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let v : Fin n → Fin n → ℝ := fun j ↦
    if j = i₀ then (1 : Fin n → ℝ)
    else if j = i₁ then starTopVec n
    else starLeafDiffVec n j
  let d : Fin n → ℝ := fun j ↦
    if j = i₀ then 0 else if j = i₁ then (n : ℝ) else 1
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum_vec : ∀ j : Fin n, j ≠ i₀ → ∑ i : Fin n, v j i = 0 := by
      intro j hj
      by_cases hj1 : j = i₁
      · subst hj1
        simp only [v, hj, ↓reduceIte]
        have hsplit := Finset.add_sum_erase Finset.univ (starTopVec n) (Finset.mem_univ i₀)
        rw [← hsplit, starTopVec_apply_zero (by omega)]
        have hrest : ∑ i ∈ Finset.univ.erase i₀, starTopVec n i = -((n : ℝ) - 1) := by
          calc ∑ i ∈ Finset.univ.erase i₀, starTopVec n i
              = ∑ _i ∈ Finset.univ.erase i₀, (-1 : ℝ) := by
                  refine Finset.sum_congr rfl fun i hi ↦ ?_
                  exact starTopVec_apply_ne_zero (by omega) (Finset.mem_erase.mp hi).1
            _ = (n - 1 : ℕ) • (-1 : ℝ) := by
                  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
                    Finset.card_univ, Fintype.card_fin]
            _ = -((n : ℝ) - 1) := by
                  rw [nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
                  ring
        rw [hrest, add_neg_cancel]
      · simp only [v, hj, hj1, ↓reduceIte]
        simp [starLeafDiffVec_apply hn, Finset.sum_sub_distrib]
    have hsum_all : ∑ i : Fin n, (∑ j : Fin n, g j • v j) i = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [congr_fun hg i, Pi.zero_apply]
    have hg_single : ∑ j : Fin n, g j * ∑ i : Fin n, v j i = g i₀ * ∑ i : Fin n, v i₀ i :=
      Finset.sum_eq_single i₀ (fun j _ hj ↦ by rw [hsum_vec j hj, mul_zero])
        (fun h ↦ absurd (Finset.mem_univ i₀) h)
    have hg₀ : g i₀ * (n : ℝ) = 0 := by
      calc g i₀ * (n : ℝ)
          = g i₀ * ∑ i : Fin n, v i₀ i := by simp [v]
        _ = ∑ j : Fin n, g j * ∑ i : Fin n, v j i := hg_single.symm
        _ = ∑ j : Fin n, ∑ i : Fin n, g j * v j i := by
              refine Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
        _ = ∑ i : Fin n, (∑ j : Fin n, g j • v j) i := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ ↦ by simp [Finset.sum_apply, Pi.smul_apply]
        _ = 0 := hsum_all
    have hgi₀ : g i₀ = 0 := (mul_eq_zero.mp hg₀).resolve_right (Nat.cast_ne_zero.mpr (by omega))
    have hcoord0 := congr_fun hg i₀
    rw [Finset.sum_apply, Finset.sum_eq_single i₁] at hcoord0
    · have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
      have hv10 : v i₁ i₀ = (n : ℝ) - 1 := by
        have hst : starTopVec n i₀ = (n : ℝ) - 1 := starTopVec_apply_zero (by omega : 1 ≤ n)
        simp [v, h01.symm, hst]
      simp only [Pi.smul_apply, smul_eq_mul, hv10, Pi.zero_apply] at hcoord0
      have hgi₁ : g i₁ = 0 := (mul_eq_zero.mp hcoord0).resolve_right (by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith)
      intro j
      by_cases hj0 : j = i₀
      · simpa [hj0] using hgi₀
      · by_cases hj1 : j = i₁
        · simpa [hj1] using hgi₁
        · have hcoordj := congr_fun hg j
          rw [Finset.sum_apply, Finset.sum_eq_single j] at hcoordj
          · have hvjj : v j j = -1 := by
              have hjne1 : j ≠ ⟨1, by omega⟩ := fun h ↦ hj1 (by simpa [i₁] using h)
              simp [v, hj0, hj1, starLeafDiffVec_apply hn, hjne1]
            rw [Pi.smul_apply, smul_eq_mul, hvjj, Pi.zero_apply] at hcoordj
            linarith
          · intro k _ hk
            by_cases hk0 : k = i₀
            · subst hk0; simp [hgi₀]
            · by_cases hk1 : k = i₁
              · subst hk1; simp [hgi₁]
              · have hjne1 : j ≠ ⟨1, by omega⟩ := fun h ↦ hj1 (by simpa [i₁] using h)
                simp [v, hk0, hk1, starLeafDiffVec_apply hn, hjne1, hk.symm]
          · intro h; exact absurd (Finset.mem_univ j) h
    · intro k _ hk
      by_cases hk0 : k = i₀
      · subst hk0; simp [hgi₀]
      · have h01 : i₀ ≠ ⟨1, by omega⟩ := by simp [i₀, Fin.ext_iff]
        have h0k : i₀ ≠ k := Ne.symm hk0
        simp [v, hk0, hk, starLeafDiffVec_apply hn, h01, h0k]
    · intro h; exact absurd (Finset.mem_univ i₁) h
  have heig : ∀ j : Fin n,
      (SimpleGraph.starGraph (⟨0, by omega⟩ : Fin n)).lapMatrix ℝ *ᵥ v j = d j • v j := by
    intro j
    by_cases hj0 : j = i₀
    · subst hj0
      simp only [v, d, ↓reduceIte, zero_smul]
      exact SimpleGraph.lapMatrix_mulVec_one_eq_zero (R := ℝ) _
    · by_cases hj1 : j = i₁
      · subst hj1
        simp only [v, d, hj0, ↓reduceIte]
        exact (isLapEigenvector_iff _).mp (isLapEigenvector_starTopVec hn) |>.2
      · have hj2 : 2 ≤ j.val := by
          have hj0' : j.val ≠ 0 := fun h ↦ hj0 (Fin.ext h)
          have hj1' : j.val ≠ 1 := fun h ↦ hj1 (Fin.ext h)
          omega
        simp only [v, d, hj0, hj1, ↓reduceIte]
        exact (isLapEigenvector_iff _).mp (isLapEigenvector_starLeafDiffVec hj2) |>.2
  rw [charpoly_eq_prod_of_basis_mulVec _ v d hli heig]
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ Polynomial.X - Polynomial.C (d j))
    (Finset.mem_univ i₀)]
  rw [← Finset.mul_prod_erase (Finset.univ.erase i₀) (fun j ↦ Polynomial.X - Polynomial.C (d j))
    (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i₁⟩)]
  have hd0 : Polynomial.X - Polynomial.C (d i₀) = Polynomial.X := by simp [d]
  have hd1 : Polynomial.X - Polynomial.C (d i₁) = Polynomial.X - Polynomial.C (n : ℝ) := by
    simp [d, h01.symm]
  have hrest : ∏ j ∈ (Finset.univ.erase i₀).erase i₁, (Polynomial.X - Polynomial.C (d j)) =
      (Polynomial.X - 1) ^ (n - 2) := by
    calc ∏ j ∈ (Finset.univ.erase i₀).erase i₁, (Polynomial.X - Polynomial.C (d j))
        = ∏ _j ∈ (Finset.univ.erase i₀).erase i₁, (Polynomial.X - 1) := by
            refine Finset.prod_congr rfl fun j hj ↦ ?_
            have hj1 : j ≠ i₁ := (Finset.mem_erase.mp hj).1
            have hj0 : j ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
            simp [d, hj0, hj1]
      _ = (Polynomial.X - 1) ^ ((Finset.univ.erase i₀).erase i₁).card := Finset.prod_const _
      _ = (Polynomial.X - 1) ^ (n - 2) := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i₁⟩),
              Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin,
              Nat.sub_sub, show 1 + 1 = 2 by rfl]
  rw [hd0, hd1, hrest]
  ring

end Stars

/-! ### Section 3.2: Complete Bipartite Graphs (`K_{n₁,n₂}`) -/

section CompleteBipartite

private lemma neighborFinset_completeBipartite_inl {n₁ n₂ : ℕ} (i : Fin n₁) :
    let _ := Classical.decRel (completeBipartiteGraph (Fin n₁) (Fin n₂)).Adj
    (completeBipartiteGraph (Fin n₁) (Fin n₂)).neighborFinset (Sum.inl i) =
      Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
  classical
  ext x
  cases x with
  | inl i' => simp
  | inr j => simp

private lemma neighborFinset_completeBipartite_inr {n₁ n₂ : ℕ} (j : Fin n₂) :
    let _ := Classical.decRel (completeBipartiteGraph (Fin n₁) (Fin n₂)).Adj
    (completeBipartiteGraph (Fin n₁) (Fin n₂)).neighborFinset (Sum.inr j) =
      Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
  classical
  ext x
  cases x with
  | inl i => simp
  | inr j' => simp

/-- Explicit block entries of the Laplacian of `completeBipartiteGraph (Fin n₁) (Fin n₂)`
(`\label{bipart}`, `ck.tex:348-358`). -/
theorem lapMatrix_completeBipartiteGraph_apply (n₁ n₂ : ℕ) (u v : Fin n₁ ⊕ Fin n₂) :
    let _ := Classical.decRel (completeBipartiteGraph (Fin n₁) (Fin n₂)).Adj
    (completeBipartiteGraph (Fin n₁) (Fin n₂)).lapMatrix ℝ u v =
      match u, v with
      | Sum.inl i₁, Sum.inl i₂ => if i₁ = i₂ then (n₂ : ℝ) else 0
      | Sum.inl _, Sum.inr _ => -1
      | Sum.inr _, Sum.inl _ => -1
      | Sum.inr j₁, Sum.inr j₂ => if j₁ = j₂ then (n₁ : ℝ) else 0 := by
  classical
  cases u with
  | inl i₁ =>
    have hdeg : (completeBipartiteGraph (Fin n₁) (Fin n₂)).degree (Sum.inl i₁) = n₂ := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      simpa using congrArg Finset.card (neighborFinset_completeBipartite_inl (n₂ := n₂) i₁)
    cases v with
    | inl i₂ =>
      simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
        Matrix.sub_apply, Matrix.diagonal_apply, Matrix.of_apply, Sum.inl.injEq]
      by_cases h : i₁ = i₂
      · subst h; simp [hdeg]
      · simp [h]
    | inr j =>
      simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
        Matrix.sub_apply, Matrix.diagonal_apply, Matrix.of_apply]
      simp [completeBipartiteGraph]
  | inr j₁ =>
    have hdeg : (completeBipartiteGraph (Fin n₁) (Fin n₂)).degree (Sum.inr j₁) = n₁ := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      simpa using congrArg Finset.card (neighborFinset_completeBipartite_inr (n₁ := n₁) j₁)
    cases v with
    | inl i =>
      simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
        Matrix.sub_apply, Matrix.diagonal_apply, Matrix.of_apply]
      simp [completeBipartiteGraph]
    | inr j₂ =>
      simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
        Matrix.sub_apply, Matrix.diagonal_apply, Matrix.of_apply, Sum.inr.injEq]
      by_cases h : j₁ = j₂
      · subst h; simp [hdeg]
      · simp [h]

/-- Left-part difference eigenvector `e_{inl 0} - e_{inl i}` for eigenvalue `n₂` of `K_{n₁,n₂}`
(`ck.tex:363`). -/
def bipartiteLeftDiffVec (n₁ n₂ : ℕ) (i : Fin n₁) : Fin n₁ ⊕ Fin n₂ → ℝ :=
  Pi.single (Sum.inl ⟨0, i.pos⟩) 1 - Pi.single (Sum.inl i) 1

theorem bipartiteLeftDiffVec_def (n₁ n₂ : ℕ) (i : Fin n₁) :
    bipartiteLeftDiffVec n₁ n₂ i =
      Pi.single (Sum.inl ⟨0, i.pos⟩) 1 - Pi.single (Sum.inl i) 1 := by
  unfold bipartiteLeftDiffVec; rfl

@[simp]
theorem bipartiteLeftDiffVec_apply_inl (n₁ n₂ : ℕ) (i x : Fin n₁) :
    bipartiteLeftDiffVec n₁ n₂ i (Sum.inl x) =
      (if x = ⟨0, i.pos⟩ then (1 : ℝ) else 0) - (if x = i then 1 else 0) := by
  simp [bipartiteLeftDiffVec_def, Pi.single_apply]

@[simp]
theorem bipartiteLeftDiffVec_apply_inr (n₁ n₂ : ℕ) (i : Fin n₁) (y : Fin n₂) :
    bipartiteLeftDiffVec n₁ n₂ i (Sum.inr y) = 0 := by
  simp [bipartiteLeftDiffVec_def]

/-- Right-part difference eigenvector `e_{inr 0} - e_{inr j}` for eigenvalue `n₁` of `K_{n₁,n₂}`
(`ck.tex:364-365`). -/
def bipartiteRightDiffVec (n₁ n₂ : ℕ) (j : Fin n₂) : Fin n₁ ⊕ Fin n₂ → ℝ :=
  Pi.single (Sum.inr ⟨0, j.pos⟩) 1 - Pi.single (Sum.inr j) 1

theorem bipartiteRightDiffVec_def (n₁ n₂ : ℕ) (j : Fin n₂) :
    bipartiteRightDiffVec n₁ n₂ j =
      Pi.single (Sum.inr ⟨0, j.pos⟩) 1 - Pi.single (Sum.inr j) 1 := by
  unfold bipartiteRightDiffVec; rfl

@[simp]
theorem bipartiteRightDiffVec_apply_inl (n₁ n₂ : ℕ) (j : Fin n₂) (x : Fin n₁) :
    bipartiteRightDiffVec n₁ n₂ j (Sum.inl x) = 0 := by
  simp [bipartiteRightDiffVec_def]

@[simp]
theorem bipartiteRightDiffVec_apply_inr (n₁ n₂ : ℕ) (j y : Fin n₂) :
    bipartiteRightDiffVec n₁ n₂ j (Sum.inr y) =
      (if y = ⟨0, j.pos⟩ then (1 : ℝ) else 0) - (if y = j then 1 else 0) := by
  simp [bipartiteRightDiffVec_def, Pi.single_apply]

/-- Eigenvector `(1/n₁, …, 1/n₁, -1/n₂, …, -1/n₂)` for the maximum eigenvalue `n₁ + n₂` of
`K_{n₁,n₂}` (`ck.tex:367-368`). -/
noncomputable def bipartiteMaxVec (n₁ n₂ : ℕ) : Fin n₁ ⊕ Fin n₂ → ℝ
  | Sum.inl _ => 1 / (n₁ : ℝ)
  | Sum.inr _ => -1 / (n₂ : ℝ)

theorem bipartiteMaxVec_def (n₁ n₂ : ℕ) :
    bipartiteMaxVec n₁ n₂ =
      fun u ↦ match u with | Sum.inl _ => 1 / (n₁ : ℝ) | Sum.inr _ => -1 / (n₂ : ℝ) := by
  ext u; unfold bipartiteMaxVec; cases u <;> rfl

@[simp]
theorem bipartiteMaxVec_apply_inl (n₁ n₂ : ℕ) (i : Fin n₁) :
    bipartiteMaxVec n₁ n₂ (Sum.inl i) = 1 / (n₁ : ℝ) := by
  simp [bipartiteMaxVec_def]

@[simp]
theorem bipartiteMaxVec_apply_inr (n₁ n₂ : ℕ) (j : Fin n₂) :
    bipartiteMaxVec n₁ n₂ (Sum.inr j) = -1 / (n₂ : ℝ) := by
  simp [bipartiteMaxVec_def]

private lemma lapMatrix_mulVec_completeBipartite_apply (n₁ n₂ : ℕ) (x : Fin n₁ ⊕ Fin n₂ → ℝ) :
    let _ := Classical.decRel (completeBipartiteGraph (Fin n₁) (Fin n₂)).Adj
    (∀ i : Fin n₁, ((completeBipartiteGraph (Fin n₁) (Fin n₂)).lapMatrix ℝ *ᵥ x) (Sum.inl i) =
      (n₂ : ℝ) * x (Sum.inl i) - ∑ j : Fin n₂, x (Sum.inr j)) ∧
    (∀ j : Fin n₂, ((completeBipartiteGraph (Fin n₁) (Fin n₂)).lapMatrix ℝ *ᵥ x) (Sum.inr j) =
      (n₁ : ℝ) * x (Sum.inr j) - ∑ i : Fin n₁, x (Sum.inl i)) := by
  classical
  constructor
  · intro i
    rw [SimpleGraph.lapMatrix_mulVec_apply, neighborFinset_completeBipartite_inl]
    have hdeg : (completeBipartiteGraph (Fin n₁) (Fin n₂)).degree (Sum.inl i) = n₂ := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_completeBipartite_inl]
      simp
    simp [hdeg]
  · intro j
    rw [SimpleGraph.lapMatrix_mulVec_apply, neighborFinset_completeBipartite_inr]
    have hdeg : (completeBipartiteGraph (Fin n₁) (Fin n₂)).degree (Sum.inr j) = n₁ := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_completeBipartite_inr]
      simp
    simp [hdeg]

/-- For `i.val ≠ 0`, `bipartiteLeftDiffVec n₁ n₂ i` is a Laplacian eigenvector of `K_{n₁,n₂}` for
eigenvalue `n₂` (`ck.tex:363`), vanishing on the entire second part. -/
theorem isLapEigenvector_bipartiteLeftDiffVec {n₁ n₂ : ℕ} {i : Fin n₁} (hi : i.val ≠ 0) :
    IsLapEigenvector (completeBipartiteGraph (Fin n₁) (Fin n₂)) (n₂ : ℝ)
      (bipartiteLeftDiffVec n₁ n₂ i) := by
  classical
  have hne : i ≠ ⟨0, i.pos⟩ := fun h ↦ hi (congrArg Fin.val h)
  rw [isLapEigenvector_iff]
  refine ⟨?_, ?_⟩
  · intro h0
    have h := congr_fun h0 (Sum.inl i)
    simp [bipartiteLeftDiffVec_apply_inl, hne] at h
  · ext u
    cases u with
    | inl i' =>
      rw [(lapMatrix_mulVec_completeBipartite_apply n₁ n₂ _).1 i', Pi.smul_apply, smul_eq_mul]
      simp [bipartiteLeftDiffVec_apply_inr]
    | inr j =>
      rw [(lapMatrix_mulVec_completeBipartite_apply n₁ n₂ _).2 j, Pi.smul_apply, smul_eq_mul]
      simp [bipartiteLeftDiffVec_apply_inr, bipartiteLeftDiffVec_apply_inl,
        Finset.sum_sub_distrib]

/-- For `j.val ≠ 0`, `bipartiteRightDiffVec n₁ n₂ j` is a Laplacian eigenvector of `K_{n₁,n₂}` for
eigenvalue `n₁` (`ck.tex:363-365`), vanishing on the entire first part. -/
theorem isLapEigenvector_bipartiteRightDiffVec {n₁ n₂ : ℕ} {j : Fin n₂} (hj : j.val ≠ 0) :
    IsLapEigenvector (completeBipartiteGraph (Fin n₁) (Fin n₂)) (n₁ : ℝ)
      (bipartiteRightDiffVec n₁ n₂ j) := by
  classical
  have hne : j ≠ ⟨0, j.pos⟩ := fun h ↦ hj (congrArg Fin.val h)
  rw [isLapEigenvector_iff]
  refine ⟨?_, ?_⟩
  · intro h0
    have h := congr_fun h0 (Sum.inr j)
    simp [bipartiteRightDiffVec_apply_inr, hne] at h
  · ext u
    cases u with
    | inl i =>
      rw [(lapMatrix_mulVec_completeBipartite_apply n₁ n₂ _).1 i, Pi.smul_apply, smul_eq_mul]
      simp [bipartiteRightDiffVec_apply_inl, bipartiteRightDiffVec_apply_inr,
        Finset.sum_sub_distrib]
    | inr j' =>
      rw [(lapMatrix_mulVec_completeBipartite_apply n₁ n₂ _).2 j', Pi.smul_apply, smul_eq_mul]
      simp [bipartiteRightDiffVec_apply_inl]

/-- For `1 ≤ n₁` and `1 ≤ n₂`, `bipartiteMaxVec n₁ n₂` is a Laplacian eigenvector of `K_{n₁,n₂}`
for the maximum eigenvalue `n₁ + n₂` (`ck.tex:367-368`). -/
theorem isLapEigenvector_bipartiteMaxVec {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) :
    IsLapEigenvector (completeBipartiteGraph (Fin n₁) (Fin n₂)) ((n₁ + n₂ : ℕ) : ℝ)
      (bipartiteMaxVec n₁ n₂) := by
  classical
  have hn₁_ne : (n₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn₂_ne : (n₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [isLapEigenvector_iff]
  refine ⟨?_, ?_⟩
  · intro h0
    have h := congr_fun h0 (Sum.inl ⟨0, hn₁⟩)
    simp [hn₁_ne] at h
  · ext u
    cases u with
    | inl i =>
      rw [(lapMatrix_mulVec_completeBipartite_apply n₁ n₂ _).1 i, Pi.smul_apply, smul_eq_mul]
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hn₁_ne, hn₂_ne]
      ring
    | inr j =>
      rw [(lapMatrix_mulVec_completeBipartite_apply n₁ n₂ _).2 j, Pi.smul_apply, smul_eq_mul]
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hn₁_ne, hn₂_ne]
      ring

end CompleteBipartite

/-! ### Section 3.2: Complete Multipartite Graphs (`K_{s₁,…,s_p}`) and Characteristic Polynomials -/

section CompleteMultipartite

/-- Part-difference eigenvector `e_{⟨i,0⟩} - e_{⟨i,k⟩}` inside part `i` of a complete
multipartite graph (`ck.tex:374-375`). -/
def multipartitePartDiffVec {p : ℕ} (s : Fin p → ℕ) (i : Fin p) (k : Fin (s i)) :
    (Σ j : Fin p, Fin (s j)) → ℝ :=
  Pi.single (⟨i, ⟨0, k.pos⟩⟩ : Σ j : Fin p, Fin (s j)) 1 -
    Pi.single (⟨i, k⟩ : Σ j : Fin p, Fin (s j)) 1

theorem multipartitePartDiffVec_def {p : ℕ} (s : Fin p → ℕ) (i : Fin p) (k : Fin (s i)) :
    multipartitePartDiffVec s i k =
      Pi.single (⟨i, ⟨0, k.pos⟩⟩ : Σ j : Fin p, Fin (s j)) 1 -
        Pi.single (⟨i, k⟩ : Σ j : Fin p, Fin (s j)) 1 := by
  unfold multipartitePartDiffVec; rfl

@[simp]
theorem multipartitePartDiffVec_apply {p : ℕ} (s : Fin p → ℕ) (i : Fin p) (k : Fin (s i))
    (u : Σ j : Fin p, Fin (s j)) :
    multipartitePartDiffVec s i k u =
      (if u = ⟨i, ⟨0, k.pos⟩⟩ then (1 : ℝ) else 0) - (if u = ⟨i, k⟩ then 1 else 0) := by
  simp [multipartitePartDiffVec_def, Pi.single_apply]

/-- Part-constant zero-sum eigenvector `(1 / s 0) 1_{P_0} - (1 / s i) 1_{P_i}` for eigenvalue
`N = ∑ j, s j` on a complete multipartite graph (`ck.tex:373`). -/
noncomputable def multipartitePartConstVec {p : ℕ} (s : Fin p → ℕ) (i : Fin p) :
    (Σ j : Fin p, Fin (s j)) → ℝ :=
  fun u ↦
    (if u.1 = ⟨0, i.pos⟩ then 1 / (s ⟨0, i.pos⟩ : ℝ) else 0) -
      (if u.1 = i then 1 / (s i : ℝ) else 0)

theorem multipartitePartConstVec_def {p : ℕ} (s : Fin p → ℕ) (i : Fin p)
    (u : Σ j : Fin p, Fin (s j)) :
    multipartitePartConstVec s i u =
      (if u.1 = ⟨0, i.pos⟩ then 1 / (s ⟨0, i.pos⟩ : ℝ) else 0) -
        (if u.1 = i then 1 / (s i : ℝ) else 0) := by
  unfold multipartitePartConstVec; rfl

private lemma neighborFinset_completeMultipartite_fin {p : ℕ} (s : Fin p → ℕ)
    (u : Σ j : Fin p, Fin (s j)) :
    (SimpleGraph.completeMultipartiteGraph (fun i : Fin p ↦ Fin (s i))).neighborFinset u =
      (Finset.univ.erase u.1).sigma (fun _ ↦ Finset.univ) := by
  ext v
  simp [SimpleGraph.mem_neighborFinset, SimpleGraph.completeMultipartiteGraph, Finset.mem_sigma,
    Finset.mem_erase, ne_comm]

private lemma degree_completeMultipartite_fin {p : ℕ} (s : Fin p → ℕ)
    (u : Σ j : Fin p, Fin (s j)) :
    (SimpleGraph.completeMultipartiteGraph (fun i : Fin p ↦ Fin (s i))).degree u =
      (∑ j : Fin p, s j) - s u.1 := by
  have hcard : (SimpleGraph.completeMultipartiteGraph (fun i : Fin p ↦ Fin (s i))).degree u =
      ∑ j ∈ Finset.univ.erase u.1, s j := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_completeMultipartite_fin s u,
      Finset.card_sigma]
    simp
  have hsum : s u.1 + ∑ j ∈ Finset.univ.erase u.1, s j = ∑ j : Fin p, s j :=
    Finset.add_sum_erase Finset.univ s (Finset.mem_univ u.1)
  omega

private lemma lapMatrix_mulVec_completeMultipartite_apply {p : ℕ} (s : Fin p → ℕ)
    (x : (Σ j : Fin p, Fin (s j)) → ℝ) (u : Σ j : Fin p, Fin (s j)) :
    ((SimpleGraph.completeMultipartiteGraph (fun i : Fin p ↦ Fin (s i))).lapMatrix ℝ *ᵥ x) u =
      ((∑ j : Fin p, s j) - s u.1 : ℕ) * x u -
        ∑ j ∈ Finset.univ.erase u.1, ∑ k : Fin (s j), x ⟨j, k⟩ := by
  have hL := SimpleGraph.lapMatrix_mulVec_apply
    (SimpleGraph.completeMultipartiteGraph (fun i : Fin p ↦ Fin (s i))) u x
  rw [degree_completeMultipartite_fin s u, neighborFinset_completeMultipartite_fin s u,
    Finset.sum_sigma] at hL
  exact hL

/-- For `k.val ≠ 0`, `multipartitePartDiffVec s i k` is a Laplacian eigenvector of
`K_{s₁,…,s_p}` for eigenvalue `N - s i` (`ck.tex:373-375`). -/
theorem isLapEigenvector_multipartitePartDiffVec {p : ℕ} {s : Fin p → ℕ} {i : Fin p}
    {k : Fin (s i)} (hk : k.val ≠ 0) :
    IsLapEigenvector (SimpleGraph.completeMultipartiteGraph (fun j : Fin p ↦ Fin (s j)))
      (((∑ j : Fin p, s j) - s i : ℕ) : ℝ) (multipartitePartDiffVec s i k) := by
  classical
  have hk0 : k ≠ ⟨0, k.pos⟩ := fun h ↦ hk (congrArg Fin.val h)
  rw [isLapEigenvector_iff]
  refine ⟨?_, ?_⟩
  · intro h0
    have h := congr_fun h0 ⟨i, k⟩
    have hne : (⟨i, k⟩ : Σ j : Fin p, Fin (s j)) ≠ ⟨i, ⟨0, k.pos⟩⟩ := by
      intro heq
      exact hk0 (eq_of_heq (Sigma.ext_iff.mp heq).2)
    simp [multipartitePartDiffVec_apply, hne] at h
  · ext u
    have hL := lapMatrix_mulVec_completeMultipartite_apply s (multipartitePartDiffVec s i k) u
    rw [hL, Pi.smul_apply, smul_eq_mul]
    have hsum_erase : ∑ j ∈ Finset.univ.erase u.1,
        ∑ l : Fin (s j), multipartitePartDiffVec s i k ⟨j, l⟩ = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      by_cases hji : j = i
      · subst hji
        simp only [multipartitePartDiffVec_apply, Finset.sum_sub_distrib]
        have hs0 : (∑ l : Fin (s j),
            if (⟨j, l⟩ : Σ a, Fin (s a)) = ⟨j, ⟨0, k.pos⟩⟩ then (1 : ℝ) else 0) = 1 := by
          rw [Finset.sum_eq_single ⟨0, k.pos⟩]
          · simp
          · intro l _ hl
            rw [ite_eq_right_iff]
            intro h
            exact absurd (eq_of_heq (Sigma.ext_iff.mp h).2) hl
          · intro h; exact absurd (Finset.mem_univ _) h
        have hsk : (∑ l : Fin (s j),
            if (⟨j, l⟩ : Σ a, Fin (s a)) = ⟨j, k⟩ then (1 : ℝ) else 0) = 1 := by
          rw [Finset.sum_eq_single k]
          · simp
          · intro l _ hl
            rw [ite_eq_right_iff]
            intro h
            exact absurd (eq_of_heq (Sigma.ext_iff.mp h).2) hl
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hs0, hsk, sub_self]
      · refine Finset.sum_eq_zero fun l _ ↦ ?_
        have h1 : (⟨j, l⟩ : Σ a, Fin (s a)) ≠ ⟨i, ⟨0, k.pos⟩⟩ := fun h ↦ hji (congrArg Sigma.fst h)
        have h2 : (⟨j, l⟩ : Σ a, Fin (s a)) ≠ ⟨i, k⟩ := fun h ↦ hji (congrArg Sigma.fst h)
        simp [multipartitePartDiffVec_apply, h1, h2]
    rw [hsum_erase, sub_zero]
    by_cases hui : u.1 = i
    · rw [hui]
    · have h1 : u ≠ ⟨i, ⟨0, k.pos⟩⟩ := fun h ↦ hui (congrArg Sigma.fst h)
      have h2 : u ≠ ⟨i, k⟩ := fun h ↦ hui (congrArg Sigma.fst h)
      simp [multipartitePartDiffVec_apply, h1, h2]

/-- Every vertex outside part `i` is a soft node for eigenvalue `N - s i` whenever `2 ≤ s i`
(`ck.tex:374-375`). -/
theorem isSoftNode_completeMultipartite_of_fst_ne {p : ℕ} {s : Fin p → ℕ} {i : Fin p}
    (hsi : 2 ≤ s i) {u : Σ j : Fin p, Fin (s j)} (hu : u.1 ≠ i) :
    IsSoftNode (SimpleGraph.completeMultipartiteGraph (fun j : Fin p ↦ Fin (s j)))
      (((∑ j : Fin p, s j) - s i : ℕ) : ℝ) u := by
  let k : Fin (s i) := ⟨1, by omega⟩
  have hk : k.val ≠ 0 := by simp [k]
  rw [isSoftNode_iff]
  refine ⟨multipartitePartDiffVec s i k, isLapEigenvector_multipartitePartDiffVec hk, ?_⟩
  have h1 : u ≠ ⟨i, ⟨0, k.pos⟩⟩ := fun h ↦ hu (congrArg Sigma.fst h)
  have h2 : u ≠ ⟨i, k⟩ := fun h ↦ hu (congrArg Sigma.fst h)
  simp [multipartitePartDiffVec_apply, h1, h2]

/-- For `i.val ≠ 0` and `∀ j, 1 ≤ s j`, `multipartitePartConstVec s i` is a Laplacian eigenvector
of `K_{s₁,…,s_p}` for the maximum eigenvalue `N = ∑ j, s j` (`ck.tex:373`). -/
theorem isLapEigenvector_multipartitePartConstVec {p : ℕ} {s : Fin p → ℕ}
    (hs : ∀ j : Fin p, 1 ≤ s j) {i : Fin p} (hi : i.val ≠ 0) :
    IsLapEigenvector (SimpleGraph.completeMultipartiteGraph (fun j : Fin p ↦ Fin (s j)))
      ((∑ j : Fin p, s j : ℕ) : ℝ) (multipartitePartConstVec s i) := by
  classical
  let i₀ : Fin p := ⟨0, i.pos⟩
  have hi₀ : i ≠ i₀ := fun h ↦ hi (congrArg Fin.val h)
  rw [isLapEigenvector_iff]
  refine ⟨?_, ?_⟩
  · intro h0
    have h := congr_fun h0 ⟨i, ⟨0, hs i⟩⟩
    rw [multipartitePartConstVec_def] at h
    have hsi : (s i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hs i; omega)
    have hval : (if (⟨i, (⟨0, hs i⟩ : Fin (s i))⟩ : Σ j : Fin p, Fin (s j)).1 = ⟨0, i.pos⟩
        then 1 / (s ⟨0, i.pos⟩ : ℝ) else 0) -
        (if (⟨i, (⟨0, hs i⟩ : Fin (s i))⟩ : Σ j : Fin p, Fin (s j)).1 = i
        then 1 / (s i : ℝ) else 0) = -(1 / (s i : ℝ)) := by
      have hi₀' : i ≠ ⟨0, i.pos⟩ := hi₀
      simp [hi₀']
    rw [hval, Pi.zero_apply] at h
    exact (neg_ne_zero.mpr (one_div_ne_zero hsi)) h
  · ext u
    have hL := lapMatrix_mulVec_completeMultipartite_apply s (multipartitePartConstVec s i) u
    rw [hL, Pi.smul_apply, smul_eq_mul]
    have hpi : (⟨0, i.pos⟩ : Fin p) = i₀ := rfl
    have hpart_sum : ∀ j : Fin p, ∑ l : Fin (s j), multipartitePartConstVec s i ⟨j, l⟩ =
        (if j = i₀ then (1 : ℝ) else 0) - (if j = i then 1 else 0) := by
      intro j
      have hterm : ∀ l : Fin (s j), multipartitePartConstVec s i ⟨j, l⟩ =
          (if j = i₀ then 1 / (s i₀ : ℝ) else 0) - (if j = i then 1 / (s i : ℝ) else 0) :=
        fun _ ↦ by rw [multipartitePartConstVec_def]
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      change (s j : ℝ) * ((if j = i₀ then 1 / (s i₀ : ℝ) else 0) -
        (if j = i then 1 / (s i : ℝ) else 0)) =
        (if j = i₀ then (1 : ℝ) else 0) - (if j = i then 1 else 0)
      have hs0 : (s i₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hs i₀; omega)
      have hsi : (s i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hs i; omega)
      by_cases hj0 : j = i₀
      · subst hj0
        simp [hi₀.symm]
        field_simp [hs0]
      · by_cases hji : j = i
        · subst hji
          simp [hj0]
          field_simp [hsi]
        · simp [hj0, hji]
    have htotal : ∑ j : Fin p, ∑ l : Fin (s j), multipartitePartConstVec s i ⟨j, l⟩ = 0 := by
      simp_rw [hpart_sum, Finset.sum_sub_distrib]
      have h1 : (∑ j : Fin p, if j = i₀ then (1 : ℝ) else 0) = 1 := by simp
      have h2 : (∑ j : Fin p, if j = i then (1 : ℝ) else 0) = 1 := by simp
      rw [h1, h2, sub_self]
    have herase : ∑ j ∈ Finset.univ.erase u.1,
        ∑ l : Fin (s j), multipartitePartConstVec s i ⟨j, l⟩ =
        -(∑ l : Fin (s u.1), multipartitePartConstVec s i ⟨u.1, l⟩) := by
      have hadd := Finset.add_sum_erase Finset.univ
        (fun j : Fin p ↦ ∑ l : Fin (s j), multipartitePartConstVec s i ⟨j, l⟩) (Finset.mem_univ u.1)
      linarith
    rw [herase, hpart_sum u.1, multipartitePartConstVec_def, hpi]
    have hsu_le : s u.1 ≤ ∑ j : Fin p, s j :=
      Finset.single_le_sum (fun j _ ↦ Nat.zero_le (s j)) (Finset.mem_univ u.1)
    rw [Nat.cast_sub hsu_le]
    have hs0 : (s i₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hs i₀; omega)
    have hsi : (s i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hs i; omega)
    by_cases hu0 : u.1 = i₀
    · rw [hu0]
      simp [hi₀.symm]
      field_simp [hs0]
      ring
    · by_cases hui : u.1 = i
      · rw [hui]
        simp [hi₀]
        field_simp [hsi]
        ring
      · simp [hu0, hui]

/-- Characteristic polynomial of the Laplacian of `K_{s₁,…,s_p}` for `1 ≤ p` and `∀ i, 1 ≤ s i`:
`χ(X) = X * (X - N) ^ (p - 1) * ∏ i, (X - (N - s i)) ^ (s i - 1)` where `N = ∑ i, s i`
(repaired from `ck.tex:373`'s `n^p` to `n^(p - 1)`). -/
theorem charpoly_lapMatrix_completeMultipartiteGraph {p : ℕ} (hp : 1 ≤ p)
    (s : Fin p → ℕ) (hs : ∀ i : Fin p, 1 ≤ s i) :
    ((SimpleGraph.completeMultipartiteGraph (fun i : Fin p ↦ Fin (s i))).lapMatrix ℝ).charpoly =
      Polynomial.X * (Polynomial.X - Polynomial.C ((∑ i : Fin p, s i : ℕ) : ℝ)) ^ (p - 1) *
        ∏ i : Fin p, (Polynomial.X - Polynomial.C (((∑ j : Fin p, s j) - s i : ℕ) : ℝ)) ^
          (s i - 1) := by
  classical
  let V := Σ i : Fin p, Fin (s i)
  let G := SimpleGraph.completeMultipartiteGraph (fun i : Fin p ↦ Fin (s i))
  let i₀ : Fin p := ⟨0, hp⟩
  let v : V → V → ℝ := fun u ↦
    if u.2 = ⟨0, hs u.1⟩ then
      if u.1 = i₀ then (1 : V → ℝ) else multipartitePartConstVec s u.1
    else multipartitePartDiffVec s u.1 u.2
  let N : ℕ := ∑ i : Fin p, s i
  let d : V → ℝ := fun u ↦
    if u.2 = ⟨0, hs u.1⟩ then
      if u.1 = i₀ then 0 else (N : ℝ)
    else ((N - s u.1 : ℕ) : ℝ)
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let bPart : Fin p → Fin p → ℝ := fun j ↦
      if j = i₀ then (1 : Fin p → ℝ)
      else (1 / (s i₀ : ℝ)) • Pi.single i₀ (1 : ℝ) - (1 / (s j : ℝ)) • Pi.single j (1 : ℝ)
    have hbPart_li : LinearIndependent ℝ bPart :=
      linearIndependent_diffBasis_with_const_weight i₀ (fun j ↦ (s j : ℝ))
        (fun j ↦ Nat.cast_pos.mpr (hs j))
    have hpart_sum : ∀ i : Fin p, ∑ l : Fin (s i), (∑ u : V, g u • v u) ⟨i, l⟩ =
        ∑ j : Fin p, (g ⟨j, ⟨0, hs j⟩⟩ * (s i : ℝ)) * bPart j i := by
      intro i
      simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      calc ∑ u : V, ∑ l : Fin (s i), g u * v u ⟨i, l⟩
          = ∑ u : V, g u * ∑ l : Fin (s i), v u ⟨i, l⟩ := by
              refine Finset.sum_congr rfl fun u _ ↦ (Finset.mul_sum _ _ _).symm
        _ = ∑ j : Fin p, ∑ k : Fin (s j), g ⟨j, k⟩ * ∑ l : Fin (s i), v ⟨j, k⟩ ⟨i, l⟩ :=
              Fintype.sum_sigma _
        _ = ∑ j : Fin p, g ⟨j, ⟨0, hs j⟩⟩ * ∑ l : Fin (s i), v ⟨j, ⟨0, hs j⟩⟩ ⟨i, l⟩ := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.sum_eq_single ⟨0, hs j⟩]
              · intro k _ hk
                have hsum0 : ∑ l : Fin (s i), v ⟨j, k⟩ ⟨i, l⟩ = 0 := by
                  simp only [v, hk, ↓reduceIte]
                  by_cases hji : j = i
                  · subst hji
                    simp only [multipartitePartDiffVec_apply, Finset.sum_sub_distrib]
                    have ha : (∑ l : Fin (s j),
                        if (⟨j, l⟩ : V) = ⟨j, ⟨0, k.pos⟩⟩ then (1 : ℝ) else 0) = 1 := by
                      rw [Finset.sum_eq_single ⟨0, k.pos⟩]
                      · simp
                      · intro l _ hl
                        rw [ite_eq_right_iff]
                        intro h
                        exact absurd (eq_of_heq (Sigma.ext_iff.mp h).2) hl
                      · intro h; exact absurd (Finset.mem_univ _) h
                    have hb : (∑ l : Fin (s j),
                        if (⟨j, l⟩ : V) = ⟨j, k⟩ then (1 : ℝ) else 0) = 1 := by
                      rw [Finset.sum_eq_single k]
                      · simp
                      · intro l _ hl
                        rw [ite_eq_right_iff]
                        intro h
                        exact absurd (eq_of_heq (Sigma.ext_iff.mp h).2) hl
                      · intro h; exact absurd (Finset.mem_univ _) h
                    rw [ha, hb, sub_self]
                  · refine Finset.sum_eq_zero fun l _ ↦ ?_
                    have h1 : (⟨i, l⟩ : V) ≠ ⟨j, ⟨0, k.pos⟩⟩ :=
                      fun h ↦ hji (congrArg Sigma.fst h).symm
                    have h2 : (⟨i, l⟩ : V) ≠ ⟨j, k⟩ := fun h ↦ hji (congrArg Sigma.fst h).symm
                    simp [multipartitePartDiffVec_apply, h1, h2]
                rw [hsum0, mul_zero]
              · intro h; exact absurd (Finset.mem_univ _) h
        _ = ∑ j : Fin p, (g ⟨j, ⟨0, hs j⟩⟩ * (s i : ℝ)) * bPart j i := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              by_cases hj0 : j = i₀
              · subst hj0
                simp only [v, ↓reduceIte, bPart, Pi.one_apply, mul_one]
                simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                  mul_comm]
              · have hconst_sum : ∑ _l : Fin (s i), multipartitePartConstVec s j ⟨i, _l⟩ =
                    (s i : ℝ) * ((if i = i₀ then (1 / (s i₀ : ℝ)) else 0) -
                      (if i = j then (1 / (s j : ℝ)) else 0)) := by
                  have hterm : ∀ _l : Fin (s i), multipartitePartConstVec s j ⟨i, _l⟩ =
                      (if i = i₀ then (1 / (s i₀ : ℝ)) else 0) -
                        (if i = j then (1 / (s j : ℝ)) else 0) :=
                    fun _ ↦ by rw [multipartitePartConstVec_def]
                  simp_rw [hterm]
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                have hbpart_eq : bPart j i =
                    (if i = i₀ then 1 / (s i₀ : ℝ) else 0) -
                      (if i = j then 1 / (s j : ℝ) else 0) := by
                  simp [bPart, hj0, Pi.single_apply]
                simp only [v, ↓reduceIte, hj0]
                rw [hconst_sum, hbpart_eq]
                ring
    have hg_top : ∀ j : Fin p, g ⟨j, ⟨0, hs j⟩⟩ = 0 := by
      have hsi_ne : ∀ i : Fin p, (s i : ℝ) ≠ 0 := fun i ↦
        Nat.cast_ne_zero.mpr (by have := hs i; omega)
      have hlin0 : ∑ j : Fin p, g ⟨j, ⟨0, hs j⟩⟩ • bPart j = 0 := by
        ext i
        have hsum_zero : ∑ l : Fin (s i), (∑ u : V, g u • v u) ⟨i, l⟩ = 0 := by
          refine Finset.sum_eq_zero fun l _ ↦ ?_
          rw [congr_fun hg ⟨i, l⟩, Pi.zero_apply]
        rw [hpart_sum i] at hsum_zero
        have hfact : ∑ j : Fin p, (g ⟨j, ⟨0, hs j⟩⟩ * (s i : ℝ)) * bPart j i =
            (s i : ℝ) * (∑ j : Fin p, g ⟨j, ⟨0, hs j⟩⟩ * bPart j i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hfact] at hsum_zero
        have hres := (mul_eq_zero.mp hsum_zero).resolve_left (hsi_ne i)
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hres
      exact (Fintype.linearIndependent_iff.mp hbPart_li) _ hlin0
    intro u
    by_cases hu : u.2 = ⟨0, hs u.1⟩
    · have hu_eq : u = ⟨u.1, ⟨0, hs u.1⟩⟩ := Sigma.ext rfl (heq_of_eq hu)
      rw [hu_eq]
      exact hg_top u.1
    · have hcoord := congr_fun hg u
      rw [Finset.sum_apply, Finset.sum_eq_single u] at hcoord
      · have hne : u ≠ ⟨u.1, ⟨0, u.2.pos⟩⟩ := fun h ↦ hu (eq_of_heq (Sigma.ext_iff.mp h).2)
        have hveq : v u u = -1 := by
          simp [v, hu, multipartitePartDiffVec_apply, hne]
        rw [Pi.smul_apply, smul_eq_mul, hveq, Pi.zero_apply] at hcoord
        linarith
      · intro w _ hw
        by_cases hw0 : w.2 = ⟨0, hs w.1⟩
        · have hw_eq : w = ⟨w.1, ⟨0, hs w.1⟩⟩ := Sigma.ext rfl (heq_of_eq hw0)
          rw [hw_eq, hg_top w.1, zero_smul, Pi.zero_apply]
        · have h1 : u ≠ ⟨w.1, ⟨0, w.2.pos⟩⟩ := fun h ↦ hu (by
            cases u with | mk u1 u2 => cases w with | mk w1 w2 =>
              have hfst : u1 = w1 := congrArg Sigma.fst h
              subst hfst
              exact eq_of_heq (Sigma.ext_iff.mp h).2)
          simp [v, hw0, multipartitePartDiffVec_apply, h1, hw.symm]
      · intro h; exact absurd (Finset.mem_univ u) h
  have heig : ∀ u : V, G.lapMatrix ℝ *ᵥ v u = d u • v u := by
    intro u
    by_cases hu : u.2 = ⟨0, hs u.1⟩
    · by_cases hu1 : u.1 = i₀
      · simp only [v, d, hu, hu1, ↓reduceIte, zero_smul]
        exact SimpleGraph.lapMatrix_mulVec_one_eq_zero (R := ℝ) G
      · have hu1_val : u.1.val ≠ 0 := fun h ↦ hu1 (Fin.ext h)
        simp only [v, d, hu, hu1, ↓reduceIte]
        exact (isLapEigenvector_iff G).mp
          (isLapEigenvector_multipartitePartConstVec hs hu1_val) |>.2
    · have hu2_val : u.2.val ≠ 0 := fun h ↦ hu (Fin.ext h)
      simp only [v, d, hu, ↓reduceIte]
      exact (isLapEigenvector_iff G).mp
        (isLapEigenvector_multipartitePartDiffVec hu2_val) |>.2
  have hgoal := charpoly_eq_prod_of_basis_mulVec (G.lapMatrix ℝ) v d hli heig
  have hsigma : (∏ j : V, (Polynomial.X - Polynomial.C (d j))) =
      ∏ i : Fin p, ∏ k : Fin (s i), (Polynomial.X - Polynomial.C (d ⟨i, k⟩)) :=
    Fintype.prod_sigma (fun u : V ↦ Polynomial.X - Polynomial.C (d u))
  rw [hsigma] at hgoal
  have hpart_prod : ∀ i : Fin p,
      (∏ k : Fin (s i), (Polynomial.X - Polynomial.C (d ⟨i, k⟩))) =
        (if i = i₀ then Polynomial.X else Polynomial.X - Polynomial.C (N : ℝ)) *
          (Polynomial.X - Polynomial.C ((N - s i : ℕ) : ℝ)) ^ (s i - 1) := by
    intro i
    rw [← Finset.mul_prod_erase Finset.univ (fun k : Fin (s i) ↦
      Polynomial.X - Polynomial.C (d ⟨i, k⟩)) (Finset.mem_univ ⟨0, hs i⟩)]
    congr 1
    · by_cases hi : i = i₀ <;> simp [d, hi]
    · calc ∏ k ∈ Finset.univ.erase (⟨0, hs i⟩ : Fin (s i)), (Polynomial.X - Polynomial.C (d ⟨i, k⟩))
          = ∏ _k ∈ Finset.univ.erase (⟨0, hs i⟩ : Fin (s i)),
              (Polynomial.X - Polynomial.C ((N - s i : ℕ) : ℝ)) := by
                refine Finset.prod_congr rfl fun k hk ↦ ?_
                have hk0 : k ≠ ⟨0, hs i⟩ := (Finset.mem_erase.mp hk).1
                simp [d, hk0]
        _ = (Polynomial.X - Polynomial.C ((N - s i : ℕ) : ℝ)) ^
              (Finset.univ.erase (⟨0, hs i⟩ : Fin (s i))).card := Finset.prod_const _
        _ = (Polynomial.X - Polynomial.C ((N - s i : ℕ) : ℝ)) ^ (s i - 1) := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  simp_rw [hpart_prod, Finset.prod_mul_distrib] at hgoal
  have hfirst :
      (∏ i : Fin p, if i = i₀ then Polynomial.X else Polynomial.X - Polynomial.C (N : ℝ)) =
      Polynomial.X * (Polynomial.X - Polynomial.C (N : ℝ)) ^ (p - 1) := by
    rw [← Finset.mul_prod_erase Finset.univ
      (fun i : Fin p ↦ if i = i₀ then Polynomial.X else Polynomial.X - Polynomial.C (N : ℝ))
      (Finset.mem_univ i₀)]
    simp only [↓reduceIte]
    congr 1
    calc ∏ i ∈ Finset.univ.erase i₀,
          (if i = i₀ then Polynomial.X else Polynomial.X - Polynomial.C (N : ℝ))
        = ∏ _i ∈ Finset.univ.erase i₀, (Polynomial.X - Polynomial.C (N : ℝ)) := by
            refine Finset.prod_congr rfl fun i hi ↦ ?_
            simp [(Finset.mem_erase.mp hi).1]
      _ = (Polynomial.X - Polynomial.C (N : ℝ)) ^ (Finset.univ.erase i₀).card :=
            Finset.prod_const _
      _ = (Polynomial.X - Polynomial.C (N : ℝ)) ^ (p - 1) := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  rw [hfirst] at hgoal
  simpa [G, N] using hgoal

/-- Characteristic polynomial of the Laplacian of `completeBipartiteGraph (Fin n₁) (Fin n₂)` for
`1 ≤ n₁` and `1 ≤ n₂`:
`χ(X) = X * (X - n₁) ^ (n₂ - 1) * (X - n₂) ^ (n₁ - 1) * (X - (n₁ + n₂))` (`ck.tex:363`). -/
theorem charpoly_lapMatrix_completeBipartiteGraph {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) :
    let _ := Classical.decRel (completeBipartiteGraph (Fin n₁) (Fin n₂)).Adj
    ((completeBipartiteGraph (Fin n₁) (Fin n₂)).lapMatrix ℝ).charpoly =
      Polynomial.X * (Polynomial.X - Polynomial.C (n₁ : ℝ)) ^ (n₂ - 1) *
        (Polynomial.X - Polynomial.C (n₂ : ℝ)) ^ (n₁ - 1) *
        (Polynomial.X - Polynomial.C ((n₁ + n₂ : ℕ) : ℝ)) := by
  intro _
  let s : Fin 2 → ℕ := ![n₁, n₂]
  have hs : ∀ i : Fin 2, 1 ≤ s i := fun i ↦ by fin_cases i <;> assumption
  let G₂ := SimpleGraph.completeMultipartiteGraph (fun i : Fin 2 ↦ Fin (s i))
  let e : (completeBipartiteGraph (Fin n₁) (Fin n₂)) ≃g G₂ :=
    { toFun := fun u ↦ match u with
        | Sum.inl i => ⟨0, i⟩
        | Sum.inr j => ⟨1, j⟩
      invFun := fun u ↦ match u with
        | ⟨0, i⟩ => Sum.inl i
        | ⟨1, j⟩ => Sum.inr j
      left_inv := fun u ↦ by cases u <;> rfl
      right_inv := fun u ↦ by rcases u with ⟨i, x⟩; fin_cases i <;> rfl
      map_rel_iff' := by
        intro u v
        cases u <;> cases v <;> simp [G₂] }
  have hlap : G₂.lapMatrix ℝ =
      Matrix.reindex e.toEquiv e.toEquiv
        ((completeBipartiteGraph (Fin n₁) (Fin n₂)).lapMatrix ℝ) := by
    ext u v
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, SimpleGraph.lapMatrix,
      SimpleGraph.degMatrix, SimpleGraph.adjMatrix, Matrix.sub_apply, Matrix.diagonal_apply,
      Matrix.of_apply]
    by_cases huv : u = v
    · subst huv
      have hdeg_eq : G₂.degree u =
          (completeBipartiteGraph (Fin n₁) (Fin n₂)).degree (e.symm u) :=
        (e.symm.degree_eq u).symm
      simp only [↓reduceIte, G₂.loopless.irrefl,
        (completeBipartiteGraph (Fin n₁) (Fin n₂)).loopless.irrefl, sub_zero]
      exact congrArg (Nat.cast (R := ℝ)) hdeg_eq
    · have huv' : e.symm u ≠ e.symm v := fun h ↦ huv (e.symm.injective h)
      by_cases hG : G₂.Adj u v
      · have hK : (completeBipartiteGraph (Fin n₁) (Fin n₂)).Adj (e.symm u) (e.symm v) :=
          e.symm.map_rel_iff.mpr hG
        simp only [huv, hG, ↓reduceIte]
        split_ifs <;> first | contradiction | norm_num
      · have hK : ¬(completeBipartiteGraph (Fin n₁) (Fin n₂)).Adj (e.symm u) (e.symm v) :=
          fun h ↦ hG (e.symm.map_rel_iff.mp h)
        simp only [huv, hG, ↓reduceIte]
        split_ifs <;> first | contradiction | norm_num
  have hcp := charpoly_lapMatrix_completeMultipartiteGraph (by omega : 1 ≤ 2) s hs
  have hcp' : (G₂.lapMatrix ℝ).charpoly =
      Polynomial.X * (Polynomial.X - Polynomial.C ((∑ i : Fin 2, s i : ℕ) : ℝ)) ^ (2 - 1) *
        ∏ i : Fin 2, (Polynomial.X - Polynomial.C (((∑ j : Fin 2, s j) - s i : ℕ) : ℝ)) ^
          (s i - 1) := hcp
  rw [hlap, Matrix.charpoly_reindex] at hcp'
  have hN : ∑ i : Fin 2, s i = n₁ + n₂ := by simp [Fin.sum_univ_two, s]
  have hprod : ∏ i : Fin 2,
      (Polynomial.X - Polynomial.C (((∑ j : Fin 2, s j) - s i : ℕ) : ℝ)) ^ (s i - 1) =
      (Polynomial.X - Polynomial.C (n₂ : ℝ)) ^ (n₁ - 1) *
        (Polynomial.X - Polynomial.C (n₁ : ℝ)) ^ (n₂ - 1) := by
    rw [hN, Fin.prod_univ_two]
    simp [s]
  rw [hprod, hN] at hcp'
  rw [hcp']
  simp only [Nat.cast_add, Nat.reduceSub, pow_one]
  ring

end CompleteMultipartite

end Papers.arxiv_2301_08369
