module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Carmon, Amir Yehudayoff, "Dual
   Systolic Graphs", arXiv:2304.05456, https://arxiv.org/abs/2304.05456. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.NormalizedAdjacency
public import Papers.arxiv_2304_05456.CliqueProduct

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Threshold Rank Lower Bound for Clique Product Graphs

Threshold rank $TR_{1 - \varepsilon}(G)$ of a finite simple graph and the doubly-exponential
lower bound for the clique product graphs $CP^{(d)}$ from Daniel Carmon and Amir Yehudayoff,
"Dual systolic graphs" (`arXiv:2304.05456`), proved under standard Lean axioms:

- `thresholdRank`, `thresholdRank_def`, `thresholdRank_mono`, `thresholdRank_iso`, and
  `one_le_thresholdRank`.
- `thresholdRank_cliqueProduct_ge` (`thm:trhRk`, `main.tex:1010-1019`, proof
  `main.tex:1412-1497`): for $d > 2$, integer $0 < k \le d / 2$, and $\varepsilon \ge 2k / d$,
  $TR_{1-\varepsilon}(CP^{(d)}) \ge (n^{(d)})^{1 - 2^{-k}} / 2$.
- `thresholdRank_cliqueProduct_ge_of_le_half`: convenience variant with real inequality
  $k \le d / 2$.
- `exists_thresholdRank_cliqueProduct_witness`: explicit joint non-vacuity witness at
  `d = 3`, `k = 1`, `ε = 2 / 3` (`cliqueProductSize 3 = 42`).

## Main declarations

- `Papers.arxiv_2304_05456.thresholdRank`
- `Papers.arxiv_2304_05456.thresholdRank_def`,
  `Papers.arxiv_2304_05456.thresholdRank_mono`,
  `Papers.arxiv_2304_05456.thresholdRank_iso`,
  `Papers.arxiv_2304_05456.one_le_thresholdRank`
- `Papers.arxiv_2304_05456.thresholdRank_cliqueProduct_ge`,
  `Papers.arxiv_2304_05456.thresholdRank_cliqueProduct_ge_of_le_half`
- `Papers.arxiv_2304_05456.exists_thresholdRank_cliqueProduct_witness`

## Source correspondence

- `main.tex:986-992`: `thresholdRank` and basic properties.
- `main.tex:1010-1019`, proof `main.tex:1412-1497`:
  `thresholdRank_cliqueProduct_ge`, `thresholdRank_cliqueProduct_ge_of_le_half`.

## Formalization Notes

None.
-/

public section

open Finset SimpleGraph Matrix
open scoped InnerProductSpace

namespace Papers.arxiv_2304_05456

/-! ### 1. Threshold Rank Definition and Basic Properties -/

section ThresholdRankBasics

/-- The `(1 - ε)`-threshold rank of a finite simple graph `G`: the number of eigenvalues of its
normalized adjacency operator `G.normSymmAdjMatrix` that are at least `1 - ε`. -/
noncomputable def thresholdRank {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (ε : ℝ) : ℕ :=
  let _ := Classical.decEq V
  (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ 1 - ε ≤ G.normAdjEigenvalue i).card

/-- Definitional expansion of `thresholdRank`. -/
theorem thresholdRank_def {V : Type*} [Fintype V] [inst : DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) :
    thresholdRank G ε =
      (Finset.univ.filter fun i : Fin (Fintype.card V) ↦
        1 - ε ≤ G.normAdjEigenvalue i).card := by
  rw [thresholdRank.eq_1]
  have h : Classical.decEq V = inst := Subsingleton.elim _ _
  cases h
  congr 1

/-- Monotonicity of `thresholdRank` in the tolerance parameter `ε`. -/
theorem thresholdRank_mono {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    thresholdRank G ε₁ ≤ thresholdRank G ε₂ := by
  classical
  rw [thresholdRank_def, thresholdRank_def]
  refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  linarith

/-- Graph isomorphisms preserve `thresholdRank`. -/
theorem thresholdRank_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (ε : ℝ) :
    thresholdRank G ε = thresholdRank H ε := by
  classical
  rw [thresholdRank_def, thresholdRank_def]
  have hc : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  symm
  refine Finset.card_bij (fun i _ ↦ finCongr hc.symm i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rwa [← e.normAdjEigenvalue_eq i]
  · intro i₁ _ i₂ _ h
    exact (finCongr hc.symm).injective h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨finCongr hc j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
    rw [e.normAdjEigenvalue_eq]
    simpa using hj

/-- On any nonempty finite graph with `0 ≤ ε`, `1 ≤ thresholdRank G ε`. -/
theorem one_le_thresholdRank {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ε : ℝ} (hε : 0 ≤ ε) :
    1 ≤ thresholdRank G ε := by
  classical
  rw [thresholdRank_def]
  refine Finset.card_pos.mpr ⟨⟨0, Fintype.card_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  rw [G.normAdjEigenvalue_zero_eq_one]
  linarith

end ThresholdRankBasics

/-! ### 2. Spectral Decomposition, Block Unit Vectors, and Theorem `thm:trhRk` -/

section ThresholdRankCliqueProduct

private lemma normSymmAdjMatrix_spectral_quad {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (y : V → ℝ) :
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    let b := G.isHermitian_normSymmAdjMatrix.eigenvectorBasis.reindex e.symm
    let yL : EuclideanSpace ℝ V := WithLp.toLp 2 y
    (y ⬝ᵥ y = ∑ j : Fin (Fintype.card V), (b.repr yL j) ^ 2) ∧
      (y ⬝ᵥ (G.normSymmAdjMatrix *ᵥ y) =
        ∑ j : Fin (Fintype.card V), G.normAdjEigenvalue j * (b.repr yL j) ^ 2) := by
  intro e b yL
  have hBeig : ∀ j : Fin (Fintype.card V),
      G.normSymmAdjMatrix *ᵥ ⇑(b j) = G.normAdjEigenvalue j • ⇑(b j) := fun j ↦ by
    have hBk : (⇑(b j) : V → ℝ) =
        ⇑(G.isHermitian_normSymmAdjMatrix.eigenvectorBasis (e j)) := by
      simp [b, OrthonormalBasis.reindex_apply]
    have heig : G.isHermitian_normSymmAdjMatrix.eigenvalues (e j) = G.normAdjEigenvalue j := by
      rw [G.normAdjEigenvalue_def]
      change G.isHermitian_normSymmAdjMatrix.eigenvalues₀ (e.symm (e j)) = _
      rw [e.symm_apply_apply]
    rw [hBk, ← heig]
    exact G.isHermitian_normSymmAdjMatrix.mulVec_eigenvectorBasis (e j)
  have hnorm_y : y ⬝ᵥ y = ∑ j : Fin (Fintype.card V), (b.repr yL j) ^ 2 := by
    calc y ⬝ᵥ y = ‖yL‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp [yL, dotProduct, sq]
      _ = ‖b.repr yL‖ ^ 2 := (LinearIsometryEquiv.norm_map b.repr yL).symm ▸ rfl
      _ = ∑ j, (b.repr yL j) ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp [sq_abs]
  have hrepr : ∀ j : Fin (Fintype.card V),
      b.repr (Matrix.toEuclideanLin G.normSymmAdjMatrix yL) j =
        G.normAdjEigenvalue j * b.repr yL j := fun j ↦ by
    rw [b.repr_apply_apply, b.repr_apply_apply]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply, yL]
    rw [dotProduct_comm, ← G.isSymm_normSymmAdjMatrix.dotProduct_mulVec_comm,
      hBeig j, dotProduct_smul, smul_eq_mul]
  have hquad : y ⬝ᵥ (G.normSymmAdjMatrix *ᵥ y) =
      ∑ j : Fin (Fintype.card V), G.normAdjEigenvalue j * (b.repr yL j) ^ 2 := by
    calc y ⬝ᵥ (G.normSymmAdjMatrix *ᵥ y)
        = ⟪yL, Matrix.toEuclideanLin G.normSymmAdjMatrix yL⟫_ℝ := by
          rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]; rfl
      _ = ⟪b.repr yL, b.repr (Matrix.toEuclideanLin G.normSymmAdjMatrix yL)⟫_ℝ :=
          (b.repr.inner_map_map _ _).symm
      _ = ∑ j, G.normAdjEigenvalue j * (b.repr yL j) ^ 2 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
          exact Finset.sum_congr rfl fun j _ ↦ by simp only [hrepr j]; ring
  exact ⟨hnorm_y, hquad⟩

private noncomputable def blockUnitVec (m k : ℕ) (j : CliqueProductBlockIdx m k)
    (x : CliqueProductVertex (m + k)) : ℝ :=
  if (cliqueProductBlockEquiv m k x).1 = j then
    (Real.sqrt (cliqueProductSize m : ℝ))⁻¹
  else 0

private lemma blockUnitVec_dotProduct (m k : ℕ) (j j' : CliqueProductBlockIdx m k) :
    blockUnitVec m k j ⬝ᵥ blockUnitVec m k j' = if j = j' then 1 else 0 := by
  have hm_pos : (0 : ℝ) < cliqueProductSize m := Nat.cast_pos.mpr (cliqueProductSize_pos m)
  rw [dotProduct]
  have hsum :
      (∑ x : CliqueProductVertex (m + k), blockUnitVec m k j x * blockUnitVec m k j' x) =
        ∑ p : CliqueProductBlockIdx m k × CliqueProductVertex m,
          (if p.1 = j then (Real.sqrt (cliqueProductSize m : ℝ))⁻¹ else 0) *
            (if p.1 = j' then (Real.sqrt (cliqueProductSize m : ℝ))⁻¹ else 0) :=
    Fintype.sum_equiv (cliqueProductBlockEquiv m k) _ _ fun x ↦ rfl
  rw [hsum, Fintype.sum_prod_type]
  by_cases hjj' : j = j'
  · subst hjj'
    simp only [↓reduceIte]
    have houter :
        (∑ b : CliqueProductBlockIdx m k, ∑ _u : CliqueProductVertex m,
          (if b = j then (Real.sqrt (cliqueProductSize m : ℝ))⁻¹ else 0) *
            (if b = j then (Real.sqrt (cliqueProductSize m : ℝ))⁻¹ else 0)) =
          ∑ _u : CliqueProductVertex m,
            (Real.sqrt (cliqueProductSize m : ℝ))⁻¹ *
              (Real.sqrt (cliqueProductSize m : ℝ))⁻¹ := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hbj
        simp [hbj]
      · intro hj
        exact False.elim (hj (Finset.mem_univ j))
    rw [houter, Finset.sum_const, Finset.card_univ, card_cliqueProductVertex, nsmul_eq_mul,
      ← mul_inv, Real.mul_self_sqrt hm_pos.le, mul_inv_cancel₀ hm_pos.ne']
  · simp only [hjj', ↓reduceIte]
    refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun _ _ ↦ ?_
    by_cases hbj : b = j
    · subst hbj; simp [hjj']
    · simp [hbj]

private lemma orthonormal_blockUnitVec (m k : ℕ) :
    Orthonormal ℝ (fun j : CliqueProductBlockIdx m k ↦
      (WithLp.toLp 2 (blockUnitVec m k j) :
        EuclideanSpace ℝ (CliqueProductVertex (m + k)))) := by
  rw [orthonormal_iff_ite]
  intro j j'
  rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm, blockUnitVec_dotProduct]

private lemma blockUnitVec_quad (m k : ℕ) (hmk : 1 ≤ m + k) (j : CliqueProductBlockIdx m k) :
    blockUnitVec m k j ⬝ᵥ
        ((cliqueProduct (m + k)).normSymmAdjMatrix *ᵥ blockUnitVec m k j) =
      1 - (k : ℝ) / ((m + k : ℕ) : ℝ) := by
  let G := cliqueProduct (m + k)
  let c : ℝ := (Real.sqrt (cliqueProductSize m : ℝ))⁻¹
  have hm_pos : (0 : ℝ) < cliqueProductSize m := Nat.cast_pos.mpr (cliqueProductSize_pos m)
  have hd_pos : (0 : ℝ) < ((m + k : ℕ) : ℝ) := Nat.cast_pos.mpr hmk
  have hnorm : G.normSymmAdjMatrix = G.normAdjMatrix ((m + k : ℕ) : ℝ) :=
    G.normSymmAdjMatrix_eq_normAdjMatrix_of_regular
      (isRegularOfDegree_cliqueProduct (m + k)) hmk
  rw [hnorm]
  have hexp :
      blockUnitVec m k j ⬝ᵥ (G.normAdjMatrix ((m + k : ℕ) : ℝ) *ᵥ blockUnitVec m k j) =
        ∑ x : CliqueProductVertex (m + k), ∑ y : CliqueProductVertex (m + k),
          if (cliqueProductBlockEquiv m k x).1 = j ∧
              (cliqueProductBlockEquiv m k y).1 = j ∧
              (cliqueProduct m).Adj (cliqueProductBlockEquiv m k x).2
                (cliqueProductBlockEquiv m k y).2 then
            c * c * (1 / ((m + k : ℕ) : ℝ))
          else 0 := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    rw [G.normAdjMatrix_apply]
    have hadj_iff :
        ((cliqueProductBlockEquiv m k x).1 = j ∧
            (cliqueProductBlockEquiv m k y).1 = j ∧ G.Adj x y) ↔
          ((cliqueProductBlockEquiv m k x).1 = j ∧
            (cliqueProductBlockEquiv m k y).1 = j ∧
            (cliqueProduct m).Adj (cliqueProductBlockEquiv m k x).2
              (cliqueProductBlockEquiv m k y).2) := by
      have hblk := cliqueProduct_adj_and_block_eq_iff m k x y
      constructor
      · rintro ⟨hxj, hyj, hxy⟩
        exact ⟨hxj, hyj, (hblk.mp ⟨hxy, hxj.trans hyj.symm⟩).2⟩
      · rintro ⟨hxj, hyj, hxy⟩
        exact ⟨hxj, hyj, (hblk.mpr ⟨hxj.trans hyj.symm, hxy⟩).1⟩
    by_cases hxj : (cliqueProductBlockEquiv m k x).1 = j <;>
      by_cases hyj : (cliqueProductBlockEquiv m k y).1 = j <;>
      by_cases hxy : G.Adj x y
    · have hrhs : (cliqueProduct m).Adj (cliqueProductBlockEquiv m k x).2
          (cliqueProductBlockEquiv m k y).2 :=
        (hadj_iff.mp ⟨hxj, hyj, hxy⟩).2.2
      simp [blockUnitVec, c, hxj, hyj, hxy, hrhs]; ring
    · have hrhs : ¬ (cliqueProduct m).Adj (cliqueProductBlockEquiv m k x).2
          (cliqueProductBlockEquiv m k y).2 :=
        fun h ↦ hxy (hadj_iff.mpr ⟨hxj, hyj, h⟩).2.2
      simp [blockUnitVec, hxj, hyj, hxy, hrhs]
    all_goals
      simp [blockUnitVec, hxj, hyj, hxy]
  rw [hexp]
  have h1 :
      (∑ x : CliqueProductVertex (m + k), ∑ y : CliqueProductVertex (m + k),
        if (cliqueProductBlockEquiv m k x).1 = j ∧
            (cliqueProductBlockEquiv m k y).1 = j ∧
            (cliqueProduct m).Adj (cliqueProductBlockEquiv m k x).2
              (cliqueProductBlockEquiv m k y).2 then
          c * c * (1 / ((m + k : ℕ) : ℝ))
        else 0) =
      ∑ p₁ : CliqueProductBlockIdx m k × CliqueProductVertex m,
        ∑ p₂ : CliqueProductBlockIdx m k × CliqueProductVertex m,
          if p₁.1 = j ∧ p₂.1 = j ∧ (cliqueProduct m).Adj p₁.2 p₂.2 then
            c * c * (1 / ((m + k : ℕ) : ℝ))
          else 0 := by
    refine Fintype.sum_equiv (cliqueProductBlockEquiv m k) _ _ fun x ↦ ?_
    exact Fintype.sum_equiv (cliqueProductBlockEquiv m k) _ _ fun y ↦ rfl
  rw [h1, Fintype.sum_prod_type]
  have houter :
      (∑ b₁ : CliqueProductBlockIdx m k, ∑ u₁ : CliqueProductVertex m,
        ∑ p₂ : CliqueProductBlockIdx m k × CliqueProductVertex m,
          if b₁ = j ∧ p₂.1 = j ∧ (cliqueProduct m).Adj u₁ p₂.2 then
            c * c * (1 / ((m + k : ℕ) : ℝ))
          else 0) =
      ∑ u₁ : CliqueProductVertex m, ∑ u₂ : CliqueProductVertex m,
        if (cliqueProduct m).Adj u₁ u₂ then c * c * (1 / ((m + k : ℕ) : ℝ)) else 0 := by
    rw [Finset.sum_eq_single j]
    · refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
      rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
      · simp
      · intro b₂ _ hb₂
        exact Finset.sum_eq_zero fun _ _ ↦ by simp [hb₂]
      · intro hj
        exact False.elim (hj (Finset.mem_univ j))
    · intro b₁ _ hb₁
      exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hb₁]
    · intro hj
      exact False.elim (hj (Finset.mem_univ j))
  rw [houter]
  have hinner : ∀ u₁ : CliqueProductVertex m,
      (∑ u₂ : CliqueProductVertex m,
        if (cliqueProduct m).Adj u₁ u₂ then c * c * (1 / ((m + k : ℕ) : ℝ)) else 0) =
      (m : ℝ) * (c * c * (1 / ((m + k : ℕ) : ℝ))) := fun u₁ ↦ by
    have hdeg := ((cliqueProduct m).degree_eq_sum_if_adj (R := ℝ) u₁).symm
    rw [(isRegularOfDegree_cliqueProduct m).degree_eq u₁] at hdeg
    calc (∑ u₂ : CliqueProductVertex m,
          if (cliqueProduct m).Adj u₁ u₂ then c * c * (1 / ((m + k : ℕ) : ℝ)) else 0)
        = ∑ u₂ : CliqueProductVertex m,
            (if (cliqueProduct m).Adj u₁ u₂ then (1 : ℝ) else 0) *
              (c * c * (1 / ((m + k : ℕ) : ℝ))) :=
          Finset.sum_congr rfl fun u₂ _ ↦ by split_ifs <;> ring
      _ = (∑ u₂ : CliqueProductVertex m, if (cliqueProduct m).Adj u₁ u₂ then (1 : ℝ) else 0) *
            (c * c * (1 / ((m + k : ℕ) : ℝ))) := (Finset.sum_mul ..).symm
      _ = (m : ℝ) * (c * c * (1 / ((m + k : ℕ) : ℝ))) := by rw [hdeg]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, card_cliqueProductVertex, nsmul_eq_mul]
  have hcc : (cliqueProductSize m : ℝ) * (c * c) = 1 := by
    dsimp [c]
    rw [← mul_inv, Real.mul_self_sqrt hm_pos.le, mul_inv_cancel₀ hm_pos.ne']
  calc (cliqueProductSize m : ℝ) * ((m : ℝ) * (c * c * (1 / ((m + k : ℕ) : ℝ))))
      = (m : ℝ) * ((cliqueProductSize m : ℝ) * (c * c)) * (1 / ((m + k : ℕ) : ℝ)) := by ring
    _ = (m : ℝ) * 1 * (1 / ((m + k : ℕ) : ℝ)) := by rw [hcc]
    _ = 1 - (k : ℝ) / ((m + k : ℕ) : ℝ) := by
        rw [one_sub_div hd_pos.ne']
        push_cast
        ring

private lemma thresholdRank_cliqueProduct_add_ge {m k : ℕ} (hmk : 2 < m + k) (hk_pos : 0 < k)
    {ε : ℝ} (hε : 2 * (k : ℝ) / ((m + k : ℕ) : ℝ) ≤ ε) :
    (cliqueProductSize (m + k) : ℝ) ^ (1 - (2 : ℝ) ^ (-(k : ℝ))) / 2 ≤
      (thresholdRank (cliqueProduct (m + k)) ε : ℝ) := by
  let G := cliqueProduct (m + k)
  let V := CliqueProductVertex (m + k)
  let B := CliqueProductBlockIdx m k
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let b := G.isHermitian_normSymmAdjMatrix.eigenvectorBasis.reindex e.symm
  let vL : B → EuclideanSpace ℝ V := fun j ↦ WithLp.toLp 2 (blockUnitVec m k j)
  let θ : ℝ := 1 - 2 * (k : ℝ) / ((m + k : ℕ) : ℝ)
  let Sgt : Finset (Fin (Fintype.card V)) := Finset.univ.filter fun t ↦ θ < G.normAdjEigenvalue t
  have hmk_pos : 1 ≤ m + k := by omega
  have hkd_pos : (0 : ℝ) < (k : ℝ) / ((m + k : ℕ) : ℝ) :=
    div_pos (Nat.cast_pos.mpr hk_pos) (Nat.cast_pos.mpr hmk_pos)
  have h_bessel : ∀ t : Fin (Fintype.card V), ∑ j : B, (b.repr (vL j) t) ^ 2 ≤ 1 := fun t ↦ by
    have hbes := (orthonormal_blockUnitVec m k).sum_inner_products_le (s := Finset.univ) (b t)
    rw [b.orthonormal.norm_eq_one t, one_pow] at hbes
    have heq : ∑ j : B, ‖⟪vL j, b t⟫_ℝ‖ ^ 2 = ∑ j : B, (b.repr (vL j) t) ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [Real.norm_eq_abs, sq_abs, real_inner_comm, ← b.repr_apply_apply]
    exact heq ▸ hbes
  have h_proj : ∀ j : B, (1 / 2 : ℝ) ≤ ∑ t ∈ Sgt, (b.repr (vL j) t) ^ 2 := fun j ↦ by
    obtain ⟨hnorm, hquad⟩ := normSymmAdjMatrix_spectral_quad G (blockUnitVec m k j)
    have hunit : blockUnitVec m k j ⬝ᵥ blockUnitVec m k j = 1 := by
      simpa using blockUnitVec_dotProduct m k j j
    have hnorm1 : ∑ t : Fin (Fintype.card V), (b.repr (vL j) t) ^ 2 = 1 :=
      hnorm.symm.trans hunit
    have hquad1 :
        ∑ t : Fin (Fintype.card V), G.normAdjEigenvalue t * (b.repr (vL j) t) ^ 2 =
          1 - (k : ℝ) / ((m + k : ℕ) : ℝ) :=
      hquad.symm.trans (blockUnitVec_quad m k hmk_pos j)
    have hsplit_norm :
        (∑ t ∈ Sgt, (b.repr (vL j) t) ^ 2) + (∑ t ∈ Sgtᶜ, (b.repr (vL j) t) ^ 2) = 1 := by
      rw [Finset.sum_add_sum_compl, hnorm1]
    have hsplit_quad :
        1 - (k : ℝ) / ((m + k : ℕ) : ℝ) =
          (∑ t ∈ Sgt, G.normAdjEigenvalue t * (b.repr (vL j) t) ^ 2) +
            (∑ t ∈ Sgtᶜ, G.normAdjEigenvalue t * (b.repr (vL j) t) ^ 2) := by
      rw [← hquad1, Finset.sum_add_sum_compl]
    have hle_gt :
        ∑ t ∈ Sgt, G.normAdjEigenvalue t * (b.repr (vL j) t) ^ 2 ≤
          ∑ t ∈ Sgt, (b.repr (vL j) t) ^ 2 :=
      Finset.sum_le_sum fun t _ ↦
        mul_le_of_le_one_left (sq_nonneg _) (G.normAdjEigenvalue_le_one t)
    have hle_compl :
        ∑ t ∈ Sgtᶜ, G.normAdjEigenvalue t * (b.repr (vL j) t) ^ 2 ≤
          θ * ∑ t ∈ Sgtᶜ, (b.repr (vL j) t) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun t ht ↦ ?_
      have hnot : ¬ (θ < G.normAdjEigenvalue t) := fun hlt ↦
        (Finset.mem_compl.mp ht) (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hlt⟩)
      exact mul_le_mul_of_nonneg_right (not_lt.mp hnot) (sq_nonneg _)
    set W : ℝ := ∑ t ∈ Sgt, (b.repr (vL j) t) ^ 2
    have hcompl_eq : ∑ t ∈ Sgtᶜ, (b.repr (vL j) t) ^ 2 = 1 - W := by linarith
    have hineq : 1 - (k : ℝ) / ((m + k : ℕ) : ℝ) ≤ W + θ * (1 - W) := by
      rw [hcompl_eq] at hle_compl
      linarith
    have hmul_le :
        (1 : ℝ) * ((k : ℝ) / ((m + k : ℕ) : ℝ)) ≤ (2 * W) * ((k : ℝ) / ((m + k : ℕ) : ℝ)) := by
      have hexp_rhs :
          W + θ * (1 - W) =
            1 - 2 * ((k : ℝ) / ((m + k : ℕ) : ℝ)) +
              (2 * W) * ((k : ℝ) / ((m + k : ℕ) : ℝ)) := by
        dsimp [θ]
        ring
      linarith
    have h2W : 1 ≤ 2 * W := le_of_mul_le_mul_right hmul_le hkd_pos
    linarith
  have hcard_Sgt : (Fintype.card B : ℝ) / 2 ≤ (Sgt.card : ℝ) := by
    calc (Fintype.card B : ℝ) / 2
        = ∑ _j : B, (1 / 2 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      _ ≤ ∑ j : B, ∑ t ∈ Sgt, (b.repr (vL j) t) ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ h_proj j
      _ = ∑ t ∈ Sgt, ∑ j : B, (b.repr (vL j) t) ^ 2 := Finset.sum_comm
      _ ≤ ∑ _t ∈ Sgt, (1 : ℝ) := Finset.sum_le_sum fun t _ ↦ h_bessel t
      _ = (Sgt.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hSgt_le_tr : Sgt.card ≤ thresholdRank G ε := by
    rw [thresholdRank_def]
    refine Finset.card_le_card fun t ht ↦ ?_
    have hlt : θ < G.normAdjEigenvalue t := (Finset.mem_filter.mp ht).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ t, ?_⟩
    dsimp [θ] at hlt
    linarith
  have hpow_nat : cliqueProductSize m ^ (2 ^ k) < cliqueProductSize (m + k) :=
    cliqueProductSize_pow_lt_add m hk_pos
  have hM_pos : (0 : ℝ) < cliqueProductSize m := Nat.cast_pos.mpr (cliqueProductSize_pos m)
  have hN_pos : (0 : ℝ) < cliqueProductSize (m + k) :=
    Nat.cast_pos.mpr (cliqueProductSize_pos (m + k))
  have hM_pow_le : (cliqueProductSize m : ℝ) ^ ((2 : ℝ) ^ (k : ℝ)) ≤
      (cliqueProductSize (m + k) : ℝ) := by
    have hpow_real : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ (k : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
    rw [← hpow_real, Real.rpow_natCast]
    exact_mod_cast hpow_nat.le
  have hM_le_N_rpow : (cliqueProductSize m : ℝ) ≤
      (cliqueProductSize (m + k) : ℝ) ^ ((2 : ℝ) ^ (-(k : ℝ))) := by
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hM_pos.le _) hM_pow_le
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-(k : ℝ))).le
    rw [← Real.rpow_mul hM_pos.le, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel,
      Real.rpow_zero, Real.rpow_one] at hpow
    exact hpow
  have hB_eq : (Fintype.card B : ℝ) =
      (cliqueProductSize (m + k) : ℝ) / (cliqueProductSize m : ℝ) := by
    have hnat : (Fintype.card B : ℝ) * (cliqueProductSize m : ℝ) =
        (cliqueProductSize (m + k) : ℝ) := by
      exact_mod_cast card_cliqueProductBlockIdx_mul m k
    exact eq_div_of_mul_eq hM_pos.ne' hnat
  have hexp_le : (cliqueProductSize (m + k) : ℝ) ^ (1 - (2 : ℝ) ^ (-(k : ℝ))) ≤
      (Fintype.card B : ℝ) := by
    rw [Real.rpow_sub hN_pos, Real.rpow_one, hB_eq]
    exact div_le_div_of_nonneg_left hN_pos.le hM_pos hM_le_N_rpow
  have hSgt_real : (Sgt.card : ℝ) ≤ (thresholdRank G ε : ℝ) := by exact_mod_cast hSgt_le_tr
  linarith

private def cliqueProductIsoOfEq {a b : ℕ} (hab : a = b) :
    cliqueProduct a ≃g cliqueProduct b := by
  subst hab
  exact SimpleGraph.Iso.refl

/-- **Threshold rank lower bound (`thm:trhRk`)** (`main.tex:1010-1019`, proof `1412-1497`):
for `d > 2`, integer `0 < k ≤ d / 2`, and `ε ≥ 2k / d`,
`TR_{1 - ε}(CP^{(d)}) ≥ (n^{(d)})^{1 - 2^{-k}} / 2`. -/
theorem thresholdRank_cliqueProduct_ge {d k : ℕ} (hd : 2 < d) (hk_pos : 0 < k)
    (hk_le : 2 * k ≤ d) {ε : ℝ} (hε : (2 * (k : ℝ)) / (d : ℝ) ≤ ε) :
    (cliqueProductSize d : ℝ) ^ (1 - (2 : ℝ) ^ (-(k : ℝ))) / 2 ≤
      (thresholdRank (cliqueProduct d) ε : ℝ) := by
  have hkd : k ≤ d := by omega
  have h_eq : (d - k) + k = d := Nat.sub_add_cancel hkd
  have hmk : 2 < (d - k) + k := by rw [h_eq]; exact hd
  have hε' : 2 * (k : ℝ) / ((d - k + k : ℕ) : ℝ) ≤ ε := by
    simpa [h_eq] using hε
  have hcore := thresholdRank_cliqueProduct_add_ge (m := d - k) hmk hk_pos hε'
  have hiso : thresholdRank (cliqueProduct (d - k + k)) ε =
      thresholdRank (cliqueProduct d) ε :=
    thresholdRank_iso (cliqueProductIsoOfEq h_eq) ε
  have hsz : cliqueProductSize (d - k + k) = cliqueProductSize d := congrArg cliqueProductSize h_eq
  rw [hsz, hiso] at hcore
  exact hcore

/-- Real-inequality variant of `thresholdRank_cliqueProduct_ge` taking `(k : ℝ) ≤ (d : ℝ) / 2`. -/
theorem thresholdRank_cliqueProduct_ge_of_le_half {d k : ℕ} (hd : 2 < d) (hk_pos : 0 < k)
    (hk_le : (k : ℝ) ≤ (d : ℝ) / 2) {ε : ℝ} (hε : (2 * (k : ℝ)) / (d : ℝ) ≤ ε) :
    (cliqueProductSize d : ℝ) ^ (1 - (2 : ℝ) ^ (-(k : ℝ))) / 2 ≤
      (thresholdRank (cliqueProduct d) ε : ℝ) := by
  have hk_real : ((2 * k : ℕ) : ℝ) ≤ (d : ℝ) := by push_cast; linarith
  exact thresholdRank_cliqueProduct_ge hd hk_pos (Nat.cast_le.mp hk_real) hε

/-- Joint non-vacuity witness at `d = 3`, `k = 1`, `ε = 2 / 3` (`cliqueProductSize 3 = 42`). -/
theorem exists_thresholdRank_cliqueProduct_witness :
    ∃ (d k : ℕ) (ε : ℝ),
      d = 3 ∧ k = 1 ∧ ε = 2 / 3 ∧
        IsWeaklyDualSystolic (cliqueProduct d) d (cliqueProductColoring d) ∧
        2 < d ∧ 0 < k ∧ 2 * k ≤ d ∧ (2 * (k : ℝ)) / (d : ℝ) ≤ ε ∧
        cliqueProductSize d = 42 ∧
        (42 : ℝ) ^ (1 - (2 : ℝ) ^ (-(1 : ℝ))) / 2 ≤
          (thresholdRank (cliqueProduct 3) (2 / 3) : ℝ) := by
  refine ⟨3, 1, 2 / 3, rfl, rfl, rfl,
    cliqueProduct_isWeaklyDualSystolic (d := 3) (by omega),
    by omega, by omega, by omega, by norm_num, cliqueProductSize_three, ?_⟩
  have h := thresholdRank_cliqueProduct_ge (d := 3) (k := 1) (by omega) (by omega) (by omega)
    (ε := 2 / 3) (by norm_num)
  simpa [cliqueProductSize_three] using h

end ThresholdRankCliqueProduct

end Papers.arxiv_2304_05456
