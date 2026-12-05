module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Catherine Babecki, Stefan Steinerberger,
   Rekha R. Thomas, "Spectrahedral Geometry of Graph Sparsifiers", arXiv:2306.06204v1,
   https://arxiv.org/abs/2306.06204v1, DOI: https://doi.org/10.1137/23m1610069. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_06204.Families

/-!
# Barbell Graph Spectrum and Double-Star Spanning-Tree $2$-Sparsifiers

This module formalizes the barbell graph $B_{n,n}$ (`barbellGraph n`), its double-star spanning
tree (`barbellDoubleStar n`), the complete spectral decomposition of both graphs, and the
eigenbasis-independent spanning-tree $2$-sparsifier corollary in `Papers.«arxiv-2306.06204»` under
standard Lean axioms:

1. **Barbell graph and double-star spanning tree**: `barbellGraph n` and `barbellDoubleStar n` on
   `Fin n ⊕ Fin n` with bridge `(Sum.inl ⟨n - 1, _⟩, Sum.inr ⟨0, _⟩)`, connectivity and spanning
   tree proofs (`connected_barbellGraph`, `isTree_barbellDoubleStar`), and strict-subgraph
   characterization `barbellDoubleStar_lt_barbellGraph_iff` (`3 ≤ n`).
2. **Complete spectral decomposition**: Spectral parameters `barbellAlpha n` and `barbellBeta n`
   with `-1 < barbellAlpha n < 0` and `(n : ℝ) < barbellBeta n` (`2 ≤ n`), common orthonormal
   eigenbasis `barbellEigenvec n` diagonalizing `(barbellGraph n).lapMatrix ℝ` and
   `(barbellDoubleStar n).lapMatrix ℝ`, and eigenbasis independence of
   `isospectralLaplacianSet (barbellGraph n) (unitEdgeWeight (barbellGraph n)) lam phi 2`.
3. **Barbell $2$-sparsifier corollary via the general spanning-tree principle**: Direct application
   of `exists_isLaplacianEigenbasis_and_isKIsospectralSubgraph_of_isTree` and
   `exists_isLaplacianEigenbasis_and_isKSparsifier_of_isTree` yields `2`-isospectrality for every
   `2 ≤ n`, the sharp `3 ≤ n` spanning-tree `2`-sparsifier theorem
   (`isKSparsifier_barbellDoubleStar`), and the `n = 2` boundary counterexample
   (`counterexample_barbellGraph_two`).

## Source correspondence

`main.tex`:
- Barbell definition and Laplacian (`main.tex:887–895`): `barbellGraph`, `barbellDoubleStar`.
- `\label{tab: barbell spectrum}` (`main.tex:903–914`): `barbellAlpha`, `barbellBeta`,
  `barbellAlpha_bounds_and_barbellBeta_gt`, `isLaplacianEigenbasis_barbellGraph`.
- Unlabelled Barbell Corollary (`main.tex:897–901`):
  `isKIsospectralSubgraph_barbellDoubleStar`, `isKSparsifier_barbellDoubleStar`.
-/

@[expose] public section

namespace Papers.arxiv_2306_06204

open Matrix SimpleGraph
open scoped BigOperators Matrix

/-! ### Barbell Graph and Double-Star Spanning Tree on `Fin n ⊕ Fin n` -/

section BarbellDefs

/-- The barbell graph $B_{n,n}$ on `Fin n ⊕ Fin n`: two `n`-cliques on `Sum.inl` and `Sum.inr`
connected by the single bridge `(Sum.inl ⟨n - 1, _⟩, Sum.inr ⟨0, _⟩)`. -/
def barbellGraph (n : ℕ) : SimpleGraph (Fin n ⊕ Fin n) where
  Adj
    | .inl i, .inl j => i ≠ j
    | .inl i, .inr j => i.1 = n - 1 ∧ j.1 = 0
    | .inr j, .inl i => i.1 = n - 1 ∧ j.1 = 0
    | .inr i, .inr j => i ≠ j
  symm := ⟨fun x y ↦ by cases x <;> cases y <;> simp [ne_comm]⟩
  loopless := ⟨fun x ↦ by cases x <;> simp⟩

/-- Definitional expansion of adjacency in `barbellGraph`. -/
theorem barbellGraph_def (n : ℕ) :
    (barbellGraph n).Adj = fun x y ↦ match x, y with
      | .inl i, .inl j => i ≠ j
      | .inl i, .inr j => i.1 = n - 1 ∧ j.1 = 0
      | .inr j, .inl i => i.1 = n - 1 ∧ j.1 = 0
      | .inr i, .inr j => i ≠ j := rfl

@[simp, grind =] theorem barbellGraph_adj_inl_inl (n : ℕ) (i j : Fin n) :
    (barbellGraph n).Adj (Sum.inl i) (Sum.inl j) ↔ i ≠ j := Iff.rfl

@[simp, grind =] theorem barbellGraph_adj_inl_inr (n : ℕ) (i j : Fin n) :
    (barbellGraph n).Adj (Sum.inl i) (Sum.inr j) ↔ i.1 = n - 1 ∧ j.1 = 0 := Iff.rfl

@[simp, grind =] theorem barbellGraph_adj_inr_inl (n : ℕ) (j i : Fin n) :
    (barbellGraph n).Adj (Sum.inr j) (Sum.inl i) ↔ i.1 = n - 1 ∧ j.1 = 0 := Iff.rfl

@[simp, grind =] theorem barbellGraph_adj_inr_inr (n : ℕ) (i j : Fin n) :
    (barbellGraph n).Adj (Sum.inr i) (Sum.inr j) ↔ i ≠ j := Iff.rfl

/-- Decidable adjacency instance for `barbellGraph n`. -/
instance instDecidableRelBarbellGraphAdj (n : ℕ) : DecidableRel (barbellGraph n).Adj
  | .inl i, .inl j => inferInstanceAs (Decidable (i ≠ j))
  | .inl i, .inr j => inferInstanceAs (Decidable (i.1 = n - 1 ∧ j.1 = 0))
  | .inr j, .inl i => inferInstanceAs (Decidable (i.1 = n - 1 ∧ j.1 = 0))
  | .inr i, .inr j => inferInstanceAs (Decidable (i ≠ j))

/-- The double-star spanning tree of `barbellGraph n`: left star centered at `Sum.inl ⟨n - 1, _⟩`,
right star centered at `Sum.inr ⟨0, _⟩`, and the bridge `(Sum.inl ⟨n - 1, _⟩, Sum.inr ⟨0, _⟩)`. -/
def barbellDoubleStar (n : ℕ) : SimpleGraph (Fin n ⊕ Fin n) where
  Adj
    | .inl i, .inl j => i ≠ j ∧ (i.1 = n - 1 ∨ j.1 = n - 1)
    | .inl i, .inr j => i.1 = n - 1 ∧ j.1 = 0
    | .inr j, .inl i => i.1 = n - 1 ∧ j.1 = 0
    | .inr i, .inr j => i ≠ j ∧ (i.1 = 0 ∨ j.1 = 0)
  symm := ⟨fun x y ↦ by
    cases x <;> cases y
    · exact fun ⟨hne, hor⟩ ↦ ⟨hne.symm, hor.symm⟩
    · exact id
    · exact id
    · exact fun ⟨hne, hor⟩ ↦ ⟨hne.symm, hor.symm⟩⟩
  loopless := ⟨fun x ↦ by cases x <;> simp⟩

/-- Definitional expansion of adjacency in `barbellDoubleStar`. -/
theorem barbellDoubleStar_def (n : ℕ) :
    (barbellDoubleStar n).Adj = fun x y ↦ match x, y with
      | .inl i, .inl j => i ≠ j ∧ (i.1 = n - 1 ∨ j.1 = n - 1)
      | .inl i, .inr j => i.1 = n - 1 ∧ j.1 = 0
      | .inr j, .inl i => i.1 = n - 1 ∧ j.1 = 0
      | .inr i, .inr j => i ≠ j ∧ (i.1 = 0 ∨ j.1 = 0) := rfl

@[simp, grind =] theorem barbellDoubleStar_adj_inl_inl (n : ℕ) (i j : Fin n) :
    (barbellDoubleStar n).Adj (Sum.inl i) (Sum.inl j) ↔
      i ≠ j ∧ (i.1 = n - 1 ∨ j.1 = n - 1) := Iff.rfl

@[simp, grind =] theorem barbellDoubleStar_adj_inl_inr (n : ℕ) (i j : Fin n) :
    (barbellDoubleStar n).Adj (Sum.inl i) (Sum.inr j) ↔ i.1 = n - 1 ∧ j.1 = 0 := Iff.rfl

@[simp, grind =] theorem barbellDoubleStar_adj_inr_inl (n : ℕ) (j i : Fin n) :
    (barbellDoubleStar n).Adj (Sum.inr j) (Sum.inl i) ↔ i.1 = n - 1 ∧ j.1 = 0 := Iff.rfl

@[simp, grind =] theorem barbellDoubleStar_adj_inr_inr (n : ℕ) (i j : Fin n) :
    (barbellDoubleStar n).Adj (Sum.inr i) (Sum.inr j) ↔
      i ≠ j ∧ (i.1 = 0 ∨ j.1 = 0) := Iff.rfl

/-- Decidable adjacency instance for `barbellDoubleStar n`. -/
instance instDecidableRelBarbellDoubleStarAdj (n : ℕ) : DecidableRel (barbellDoubleStar n).Adj
  | .inl i, .inl j => inferInstanceAs (Decidable (i ≠ j ∧ (i.1 = n - 1 ∨ j.1 = n - 1)))
  | .inl i, .inr j => inferInstanceAs (Decidable (i.1 = n - 1 ∧ j.1 = 0))
  | .inr j, .inl i => inferInstanceAs (Decidable (i.1 = n - 1 ∧ j.1 = 0))
  | .inr i, .inr j => inferInstanceAs (Decidable (i ≠ j ∧ (i.1 = 0 ∨ j.1 = 0)))

/-- `barbellDoubleStar n` is a spanning subgraph of `barbellGraph n`. -/
theorem barbellDoubleStar_le_barbellGraph (n : ℕ) : barbellDoubleStar n ≤ barbellGraph n := by
  intro x y hadj; cases x <;> cases y
  · exact hadj.1
  · exact hadj
  · exact hadj
  · exact hadj.1

private def barbellRev (n : ℕ) : Fin n ⊕ Fin n ≃ Fin n ⊕ Fin n where
  toFun
    | .inl i => .inr ⟨n - 1 - i.1, by omega⟩
    | .inr j => .inl ⟨n - 1 - j.1, by omega⟩
  invFun
    | .inl i => .inr ⟨n - 1 - i.1, by omega⟩
    | .inr j => .inl ⟨n - 1 - j.1, by omega⟩
  left_inv x := by
    rcases x with i | i <;> simp only [Sum.inl.injEq, Sum.inr.injEq, Fin.ext_iff] <;>
      (have := i.2; omega)
  right_inv x := by
    rcases x with i | i <;> simp only [Sum.inl.injEq, Sum.inr.injEq, Fin.ext_iff] <;>
      (have := i.2; omega)

private lemma barbellRev_adj (n : ℕ) (x y : Fin n ⊕ Fin n) :
    ((barbellGraph n).Adj (barbellRev n x) (barbellRev n y) ↔ (barbellGraph n).Adj x y) ∧
    ((barbellDoubleStar n).Adj (barbellRev n x) (barbellRev n y) ↔
      (barbellDoubleStar n).Adj x y) := by
  refine ⟨?_, ?_⟩
  · rcases x with i | i <;> rcases y with j | j <;>
      simp only [barbellRev, Equiv.coe_fn_mk, barbellGraph_adj_inl_inl, barbellGraph_adj_inl_inr,
        barbellGraph_adj_inr_inl, barbellGraph_adj_inr_inr, ne_eq, Fin.ext_iff] <;>
      (have := i.2; have := j.2; omega)
  · rcases x with i | i <;> rcases y with j | j <;>
      simp only [barbellRev, Equiv.coe_fn_mk, barbellDoubleStar_adj_inl_inl,
        barbellDoubleStar_adj_inl_inr, barbellDoubleStar_adj_inr_inl,
        barbellDoubleStar_adj_inr_inr, ne_eq, Fin.ext_iff] <;>
      (have := i.2; have := j.2; omega)

/-- For `1 ≤ n`, `barbellDoubleStar n` is connected. -/
theorem connected_barbellDoubleStar {n : ℕ} (hn : 1 ≤ n) : (barbellDoubleStar n).Connected := by
  let hubL : Fin n ⊕ Fin n := Sum.inl ⟨n - 1, by omega⟩
  let hubR : Fin n ⊕ Fin n := Sum.inr ⟨0, by omega⟩
  have hbridge : (barbellDoubleStar n).Adj hubL hubR := by simp [hubL, hubR]
  have hreach : ∀ x : Fin n ⊕ Fin n, (barbellDoubleStar n).Reachable x hubL := fun x ↦ by
    cases x with
    | inl i =>
      by_cases hi : i = ⟨n - 1, by omega⟩
      · subst hi; exact Reachable.refl _
      · exact Adj.reachable (by simp [hubL, hi])
    | inr j =>
      have hjR : (barbellDoubleStar n).Reachable (Sum.inr j) hubR := by
        by_cases hj : j = ⟨0, by omega⟩
        · subst hj; exact Reachable.refl _
        · exact Adj.reachable (by simp [hubR, hj])
      exact hjR.trans hbridge.symm.reachable
  have : Nonempty (Fin n ⊕ Fin n) := ⟨hubL⟩
  exact ⟨fun x y ↦ (hreach x).trans (hreach y).symm⟩

/-- For `1 ≤ n`, `barbellGraph n` is connected. -/
theorem connected_barbellGraph {n : ℕ} (hn : 1 ≤ n) : (barbellGraph n).Connected :=
  (connected_barbellDoubleStar hn).mono (barbellDoubleStar_le_barbellGraph n)

/-- For `1 ≤ n`, `barbellDoubleStar n` is a spanning tree on `Fin n ⊕ Fin n`. -/
theorem isTree_barbellDoubleStar {n : ℕ} (hn : 1 ≤ n) : (barbellDoubleStar n).IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨connected_barbellDoubleStar hn, ?_⟩
  let cL : Fin n := ⟨n - 1, by omega⟩
  let cR : Fin n := ⟨0, by omega⟩
  have hdeg_sum : ∀ v : Fin n ⊕ Fin n,
      (barbellDoubleStar n).degree v = ∑ w, if (barbellDoubleStar n).Adj v w then 1 else 0 :=
    fun v ↦ by
      have hd := degree_eq_sum_if_adj (R := ℕ) (barbellDoubleStar n) v
      rwa [Nat.cast_id] at hd
  have hdegL : ∀ i : Fin n,
      (barbellDoubleStar n).degree (Sum.inl i) = if i = cL then n else 1 := fun i ↦ by
    rw [hdeg_sum, Fintype.sum_sum_type]
    by_cases hi : i = cL
    · subst hi
      have h1 : (∑ j : Fin n, if (barbellDoubleStar n).Adj (Sum.inl cL) (Sum.inl j)
          then 1 else 0) = n - 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ cL)]
        simp only [barbellDoubleStar_adj_inl_inl, ne_eq, not_true_eq_false, false_and, ↓reduceIte,
          zero_add]
        have hc : ∀ j ∈ Finset.univ.erase cL,
            (if ¬cL = j ∧ (cL.1 = n - 1 ∨ j.1 = n - 1) then 1 else 0) = 1 := fun j hj ↦ by
          simp [Ne.symm (Finset.ne_of_mem_erase hj), cL]
        rw [Finset.sum_congr rfl hc, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ cL), Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, mul_one]
      have h2 : (∑ j : Fin n, if (barbellDoubleStar n).Adj (Sum.inl cL) (Sum.inr j)
          then 1 else 0) = 1 :=
        Finset.sum_eq_single cR
          (fun j _ hj ↦ by simp [cL, show j.1 ≠ 0 from fun h ↦ hj (Fin.ext h)])
          (fun h ↦ absurd (Finset.mem_univ cR) h) |>.trans (by simp [cL, cR])
      rw [h1, h2]; simp only [↓reduceIte]; omega
    · have hi_val : i.1 ≠ n - 1 := fun h ↦ hi (Fin.ext h)
      have h1 : (∑ j : Fin n, if (barbellDoubleStar n).Adj (Sum.inl i) (Sum.inl j)
          then 1 else 0) = 1 :=
        Finset.sum_eq_single cL
          (fun j _ hj ↦ by simp [hi_val, show j.1 ≠ n - 1 from fun h ↦ hj (Fin.ext h)])
          (fun h ↦ absurd (Finset.mem_univ cL) h) |>.trans (by simp [hi, cL])
      have h2 : (∑ j : Fin n, if (barbellDoubleStar n).Adj (Sum.inl i) (Sum.inr j)
          then 1 else 0) = 0 := Finset.sum_eq_zero fun _ _ ↦ by simp [hi_val]
      rw [h1, h2]; simp only [hi, ↓reduceIte, add_zero]
  have hdegR : ∀ j : Fin n,
      (barbellDoubleStar n).degree (Sum.inr j) = if j = cR then n else 1 := fun j ↦ by
    have hrev : (barbellDoubleStar n).degree (Sum.inr j) =
        (barbellDoubleStar n).degree (barbellRev n (Sum.inr j)) := by
      rw [hdeg_sum, hdeg_sum]
      exact (Finset.sum_congr rfl fun y _ ↦ by
        simp [(barbellRev_adj n (Sum.inr j) y).2.symm]).trans
        ((barbellRev n).sum_comp fun z ↦
          if (barbellDoubleStar n).Adj (barbellRev n (Sum.inr j)) z then 1 else 0)
    rw [hrev]; change (barbellDoubleStar n).degree (Sum.inl ⟨n - 1 - j.1, by omega⟩) = _
    rw [hdegL]
    have hiff : (⟨n - 1 - j.1, by omega⟩ : Fin n) = cL ↔ j = cR := by
      simp only [cL, cR, Fin.ext_iff]; have := j.2; omega
    simp [hiff]
  have hsum_deg : ∑ v : Fin n ⊕ Fin n, (barbellDoubleStar n).degree v = 4 * n - 2 := by
    rw [Fintype.sum_sum_type]; simp_rw [hdegL, hdegR]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ cL),
      ← Finset.add_sum_erase (a := cR) _ _ (Finset.mem_univ cR)]
    simp only [↓reduceIte]
    have hcL : ∀ x ∈ Finset.univ.erase cL, (if x = cL then n else 1) = 1 :=
      fun x hx ↦ by simp [Finset.ne_of_mem_erase hx]
    have hcR : ∀ x ∈ Finset.univ.erase cR, (if x = cR then n else 1) = 1 :=
      fun x hx ↦ by simp [Finset.ne_of_mem_erase hx]
    rw [Finset.sum_congr rfl hcL, Finset.sum_congr rfl hcR]
    simp [Finset.card_erase_of_mem]; omega
  have htwice := (barbellDoubleStar n).sum_degrees_eq_twice_card_edges
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, Nat.card_eq_fintype_card, Fintype.card_sum,
    Fintype.card_fin]
  omega

/-- `barbellDoubleStar n` is a strict subgraph of `barbellGraph n` if and only if `3 ≤ n`. -/
theorem barbellDoubleStar_lt_barbellGraph_iff {n : ℕ} :
    barbellDoubleStar n < barbellGraph n ↔ 3 ≤ n := by
  rw [lt_iff_le_and_ne, and_iff_right (barbellDoubleStar_le_barbellGraph n)]
  refine ⟨fun hne ↦ ?_, fun h3 heq ↦ ?_⟩
  · by_contra! hlt
    apply hne; ext x y
    rcases x with i | i <;> rcases y with j | j
    · simp only [barbellDoubleStar_adj_inl_inl, barbellGraph_adj_inl_inl, and_iff_left_iff_imp]
      intro hij; have := i.2; have := j.2; have := Fin.ext_iff.not.mp hij; omega
    · rfl
    · rfl
    · simp only [barbellDoubleStar_adj_inr_inr, barbellGraph_adj_inr_inr, and_iff_left_iff_imp]
      intro hij; have := i.2; have := j.2; have := Fin.ext_iff.not.mp hij; omega
  · have hadj : (barbellGraph n).Adj (Sum.inl ⟨0, by omega⟩) (Sum.inl ⟨1, by omega⟩) := by simp
    rw [← heq, barbellDoubleStar_adj_inl_inl] at hadj
    simp only [ne_eq, Fin.mk.injEq, zero_ne_one, not_false_eq_true, true_and] at hadj; omega

/-- For `n ≤ 2`, `barbellDoubleStar n` coincides with `barbellGraph n`. -/
theorem barbellDoubleStar_eq_barbellGraph_of_le_two {n : ℕ} (hn : n ≤ 2) :
    barbellDoubleStar n = barbellGraph n := by
  by_contra hne
  have := barbellDoubleStar_lt_barbellGraph_iff.mp
    (lt_of_le_of_ne (barbellDoubleStar_le_barbellGraph n) hne)
  omega

end BarbellDefs

/-! ### Complete Spectral Decomposition of `barbellGraph n` and `barbellDoubleStar n` -/

section BarbellSpectrum

/-- Spectral parameter $\alpha_n = \frac{n}{2} - \frac{\sqrt{n^2 + 4(n - 1)}}{2}$ of $B_{n,n}$. -/
noncomputable def barbellAlpha (n : ℕ) : ℝ :=
  (n : ℝ) / 2 - Real.sqrt ((n : ℝ) ^ 2 + 4 * ((n : ℝ) - 1)) / 2

/-- Definitional expansion of `barbellAlpha`. -/
theorem barbellAlpha_def (n : ℕ) :
    barbellAlpha n = (n : ℝ) / 2 - Real.sqrt ((n : ℝ) ^ 2 + 4 * ((n : ℝ) - 1)) / 2 := rfl

/-- Spectral parameter $\beta_n = \frac{n}{2} + \frac{\sqrt{n^2 + 4(n - 1)}}{2}$ of $B_{n,n}$. -/
noncomputable def barbellBeta (n : ℕ) : ℝ :=
  (n : ℝ) / 2 + Real.sqrt ((n : ℝ) ^ 2 + 4 * ((n : ℝ) - 1)) / 2

/-- Definitional expansion of `barbellBeta`. -/
theorem barbellBeta_def (n : ℕ) :
    barbellBeta n = (n : ℝ) / 2 + Real.sqrt ((n : ℝ) ^ 2 + 4 * ((n : ℝ) - 1)) / 2 := rfl

/-- Bounds `-1 < barbellAlpha n < 0` and `(n : ℝ) < barbellBeta n` for `2 ≤ n`. -/
theorem barbellAlpha_bounds_and_barbellBeta_gt {n : ℕ} (hn : 2 ≤ n) :
    -1 < barbellAlpha n ∧ barbellAlpha n < 0 ∧ (n : ℝ) < barbellBeta n := by
  have hnR : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  let Δ : ℝ := (n : ℝ) ^ 2 + 4 * ((n : ℝ) - 1)
  have hgt_n : (n : ℝ) < Real.sqrt Δ := by
    rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ n)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by dsimp only [Δ]; nlinarith)
  have hlt_n2 : Real.sqrt Δ < (n : ℝ) + 2 := by
    rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ (n : ℝ) + 2)]
    exact Real.sqrt_lt_sqrt (by dsimp only [Δ]; nlinarith) (by dsimp only [Δ]; nlinarith)
  rw [barbellAlpha_def, barbellBeta_def]; exact ⟨by linarith, by linarith, by linarith⟩

private lemma barbellAlpha_beta_identities {n : ℕ} (hn : 2 ≤ n) :
    barbellAlpha n + barbellBeta n = (n : ℝ) ∧
    barbellAlpha n * barbellBeta n = 1 - (n : ℝ) ∧
    barbellAlpha n ^ 2 = (n : ℝ) * barbellAlpha n + ((n : ℝ) - 1) ∧
    barbellBeta n ^ 2 = (n : ℝ) * barbellBeta n + ((n : ℝ) - 1) := by
  have hnR : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  let Δ : ℝ := (n : ℝ) ^ 2 + 4 * ((n : ℝ) - 1)
  have hsq : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt (by dsimp only [Δ]; nlinarith)
  have hsum : barbellAlpha n + barbellBeta n = (n : ℝ) := by
    rw [barbellAlpha_def, barbellBeta_def]; ring
  have hprod : barbellAlpha n * barbellBeta n = 1 - (n : ℝ) := by
    rw [barbellAlpha_def, barbellBeta_def]
    calc ((n : ℝ) / 2 - Real.sqrt Δ / 2) * ((n : ℝ) / 2 + Real.sqrt Δ / 2)
        = ((n : ℝ) ^ 2 - Real.sqrt Δ ^ 2) / 4 := by ring
      _ = 1 - (n : ℝ) := by rw [hsq]; dsimp only [Δ]; ring
  refine ⟨hsum, hprod, ?_, ?_⟩
  · have : barbellAlpha n * ((n : ℝ) - barbellAlpha n) = 1 - (n : ℝ) := by
      rw [← hprod]; congr 1; linarith
    nlinarith
  · have : ((n : ℝ) - barbellBeta n) * barbellBeta n = 1 - (n : ℝ) := by
      rw [← hprod]; congr 1; linarith
    nlinarith

/-- Unnormalized antisymmetric barbell vector `(-1_{n-1}, x, -x, 1_{n-1})`. -/
def barbellOddVec (n : ℕ) (x : ℝ) : Fin n ⊕ Fin n → ℝ
  | .inl i => if i.1 = n - 1 then x else -1
  | .inr j => if j.1 = 0 then -x else 1

/-- Definitional expansion of `barbellOddVec`. -/
theorem barbellOddVec_def (n : ℕ) (x : ℝ) :
    barbellOddVec n x = fun v ↦ match v with
      | .inl i => if i.1 = n - 1 then x else -1
      | .inr j => if j.1 = 0 then -x else 1 := rfl

@[simp, grind =] theorem barbellOddVec_inl (n : ℕ) (x : ℝ) (i : Fin n) :
    barbellOddVec n x (Sum.inl i) = if i.1 = n - 1 then x else -1 := rfl

@[simp, grind =] theorem barbellOddVec_inr (n : ℕ) (x : ℝ) (j : Fin n) :
    barbellOddVec n x (Sum.inr j) = if j.1 = 0 then -x else 1 := rfl

/-- Unnormalized symmetric hub-contrast vector `(1_{n-1}, 1 - n, 1 - n, 1_{n-1})`. -/
def barbellSymHubVec (n : ℕ) : Fin n ⊕ Fin n → ℝ
  | .inl i => if i.1 = n - 1 then 1 - (n : ℝ) else 1
  | .inr j => if j.1 = 0 then 1 - (n : ℝ) else 1

/-- Definitional expansion of `barbellSymHubVec`. -/
theorem barbellSymHubVec_def (n : ℕ) :
    barbellSymHubVec n = fun v ↦ match v with
      | .inl i => if i.1 = n - 1 then 1 - (n : ℝ) else 1
      | .inr j => if j.1 = 0 then 1 - (n : ℝ) else 1 := rfl

@[simp, grind =] theorem barbellSymHubVec_inl (n : ℕ) (i : Fin n) :
    barbellSymHubVec n (Sum.inl i) = if i.1 = n - 1 then 1 - (n : ℝ) else 1 := rfl

@[simp, grind =] theorem barbellSymHubVec_inr (n : ℕ) (j : Fin n) :
    barbellSymHubVec n (Sum.inr j) = if j.1 = 0 then 1 - (n : ℝ) else 1 := rfl

private def barbellBlockVec (n : ℕ) (a b c d : ℝ) : Fin n ⊕ Fin n → ℝ
  | .inl i => if i.1 = n - 1 then b else a
  | .inr j => if j.1 = 0 then c else d

private lemma barbellBlockVec_dotProduct {n : ℕ} (hn : 1 ≤ n) (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ) :
    barbellBlockVec n a₁ b₁ c₁ d₁ ⬝ᵥ barbellBlockVec n a₂ b₂ c₂ d₂ =
      ((n : ℝ) - 1) * (a₁ * a₂ + d₁ * d₂) + b₁ * b₂ + c₁ * c₂ := by
  let cL : Fin n := ⟨n - 1, by omega⟩
  let cR : Fin n := ⟨0, by omega⟩
  have hcard : ∀ c : Fin n, ((Finset.univ.erase c).card : ℝ) = (n : ℝ) - 1 := fun c ↦ by
    rw [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub hn, Nat.cast_one]
  rw [dotProduct, Fintype.sum_sum_type, ← Finset.add_sum_erase _ _ (Finset.mem_univ cL),
    ← Finset.add_sum_erase (a := cR) _ _ (Finset.mem_univ cR)]
  have hL : ∑ i ∈ Finset.univ.erase cL,
      barbellBlockVec n a₁ b₁ c₁ d₁ (Sum.inl i) * barbellBlockVec n a₂ b₂ c₂ d₂ (Sum.inl i) =
      ((n : ℝ) - 1) * (a₁ * a₂) := by
    have hc : ∀ i ∈ Finset.univ.erase cL,
        barbellBlockVec n a₁ b₁ c₁ d₁ (Sum.inl i) * barbellBlockVec n a₂ b₂ c₂ d₂ (Sum.inl i) =
          a₁ * a₂ := fun i hi ↦ by
      simp [barbellBlockVec, show i.1 ≠ n - 1 from fun h ↦ Finset.ne_of_mem_erase hi (Fin.ext h)]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, hcard cL]
  have hR : ∑ j ∈ Finset.univ.erase cR,
      barbellBlockVec n a₁ b₁ c₁ d₁ (Sum.inr j) * barbellBlockVec n a₂ b₂ c₂ d₂ (Sum.inr j) =
      ((n : ℝ) - 1) * (d₁ * d₂) := by
    have hc : ∀ j ∈ Finset.univ.erase cR,
        barbellBlockVec n a₁ b₁ c₁ d₁ (Sum.inr j) * barbellBlockVec n a₂ b₂ c₂ d₂ (Sum.inr j) =
          d₁ * d₂ := fun j hj ↦ by
      simp [barbellBlockVec, show j.1 ≠ 0 from fun h ↦ Finset.ne_of_mem_erase hj (Fin.ext h)]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, hcard cR]
  rw [hL, hR]; simp [barbellBlockVec, cL, cR]; ring

private lemma barbellBlockVec_lapMatrix_mulVec {n : ℕ} (hn : 2 ≤ n) (a b c d : ℝ) :
    (barbellDoubleStar n).lapMatrix ℝ *ᵥ barbellBlockVec n a b c d =
      barbellBlockVec n (a - b) (((n : ℝ) - 1) * (b - a) + (b - c))
        ((c - b) + ((n : ℝ) - 1) * (c - d)) (d - c) ∧
    (barbellGraph n).lapMatrix ℝ *ᵥ barbellBlockVec n a b c d =
      (barbellDoubleStar n).lapMatrix ℝ *ᵥ barbellBlockVec n a b c d := by
  let cL : Fin n := ⟨n - 1, by omega⟩
  let cR : Fin n := ⟨0, by omega⟩
  have hcard : ∀ c : Fin n, ((Finset.univ.erase c).card : ℝ) = (n : ℝ) - 1 := fun c ↦ by
    rw [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  refine ⟨?_, ?_⟩
  · rw [← weightedLapMatrix_unitEdgeWeight]
    ext z; rw [weightedLapMatrix_mulVec_apply _ (isPosEdgeWeight_unitEdgeWeight _).symm]
    rcases z with i | j <;> rw [Fintype.sum_sum_type]
    · by_cases hi : i = cL
      · subst hi
        have h1 : (∑ k : Fin n, if (barbellDoubleStar n).Adj (Sum.inl cL) (Sum.inl k) then
            unitEdgeWeight (barbellDoubleStar n) (Sum.inl cL) (Sum.inl k) *
              (barbellBlockVec n a b c d (Sum.inl cL) -
                barbellBlockVec n a b c d (Sum.inl k)) else 0) = ((n : ℝ) - 1) * (b - a) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ cL)]
          simp only [barbellDoubleStar_adj_inl_inl, ne_eq, not_true_eq_false, false_and,
            ↓reduceIte, zero_add]
          have hc : ∀ k ∈ Finset.univ.erase cL,
              (if ¬cL = k ∧ (cL.1 = n - 1 ∨ k.1 = n - 1) then
                unitEdgeWeight (barbellDoubleStar n) (Sum.inl cL) (Sum.inl k) *
                  (barbellBlockVec n a b c d (Sum.inl cL) -
                    barbellBlockVec n a b c d (Sum.inl k)) else 0) = b - a := fun k hk ↦ by
            have hne := Finset.ne_of_mem_erase hk
            simp [hne.symm, cL, barbellBlockVec,
              show k.1 ≠ n - 1 from fun h ↦ hne (Fin.ext h)]
          rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, hcard cL]
        have h2 : (∑ k : Fin n, if (barbellDoubleStar n).Adj (Sum.inl cL) (Sum.inr k) then
            unitEdgeWeight (barbellDoubleStar n) (Sum.inl cL) (Sum.inr k) *
              (barbellBlockVec n a b c d (Sum.inl cL) -
                barbellBlockVec n a b c d (Sum.inr k)) else 0) = b - c := by
          rw [Finset.sum_eq_single cR]
          · simp [cL, cR, barbellBlockVec]
          · intro k _ hk; simp [cL, show k.1 ≠ 0 from fun h ↦ hk (Fin.ext h)]
          · intro h; exact absurd (Finset.mem_univ cR) h
        rw [h1, h2]; simp [barbellBlockVec, cL]
      · have hi_val : i.1 ≠ n - 1 := fun h ↦ hi (Fin.ext h)
        have h1 : (∑ k : Fin n, if (barbellDoubleStar n).Adj (Sum.inl i) (Sum.inl k) then
            unitEdgeWeight (barbellDoubleStar n) (Sum.inl i) (Sum.inl k) *
              (barbellBlockVec n a b c d (Sum.inl i) -
                barbellBlockVec n a b c d (Sum.inl k)) else 0) = a - b := by
          rw [Finset.sum_eq_single cL]
          · simp [hi, hi_val, cL, barbellBlockVec]
          · intro k _ hk; simp [hi_val, show k.1 ≠ n - 1 from fun h ↦ hk (Fin.ext h)]
          · intro h; exact absurd (Finset.mem_univ cL) h
        have h2 : (∑ k : Fin n, if (barbellDoubleStar n).Adj (Sum.inl i) (Sum.inr k) then
            unitEdgeWeight (barbellDoubleStar n) (Sum.inl i) (Sum.inr k) *
              (barbellBlockVec n a b c d (Sum.inl i) -
                barbellBlockVec n a b c d (Sum.inr k)) else 0) = 0 :=
          Finset.sum_eq_zero fun _ _ ↦ by simp [hi_val]
        rw [h1, h2, add_zero]; simp [barbellBlockVec, hi_val]
    · by_cases hj : j = cR
      · subst hj
        have h1 : (∑ k : Fin n, if (barbellDoubleStar n).Adj (Sum.inr cR) (Sum.inl k) then
            unitEdgeWeight (barbellDoubleStar n) (Sum.inr cR) (Sum.inl k) *
              (barbellBlockVec n a b c d (Sum.inr cR) -
                barbellBlockVec n a b c d (Sum.inl k)) else 0) = c - b := by
          rw [Finset.sum_eq_single cL]
          · simp [cL, cR, barbellBlockVec]
          · intro k _ hk; simp [cR, show k.1 ≠ n - 1 from fun h ↦ hk (Fin.ext h)]
          · intro h; exact absurd (Finset.mem_univ cL) h
        have h2 : (∑ k : Fin n, if (barbellDoubleStar n).Adj (Sum.inr cR) (Sum.inr k) then
            unitEdgeWeight (barbellDoubleStar n) (Sum.inr cR) (Sum.inr k) *
              (barbellBlockVec n a b c d (Sum.inr cR) -
                barbellBlockVec n a b c d (Sum.inr k)) else 0) = ((n : ℝ) - 1) * (c - d) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ cR)]
          simp only [barbellDoubleStar_adj_inr_inr, ne_eq, not_true_eq_false, false_and,
            ↓reduceIte, zero_add]
          have hc : ∀ k ∈ Finset.univ.erase cR,
              (if ¬cR = k ∧ (cR.1 = 0 ∨ k.1 = 0) then
                unitEdgeWeight (barbellDoubleStar n) (Sum.inr cR) (Sum.inr k) *
                  (barbellBlockVec n a b c d (Sum.inr cR) -
                    barbellBlockVec n a b c d (Sum.inr k)) else 0) = c - d := fun k hk ↦ by
            have hne := Finset.ne_of_mem_erase hk
            simp [hne.symm, cR, barbellBlockVec,
              show k.1 ≠ 0 from fun h ↦ hne (Fin.ext h)]
          rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, hcard cR]
        rw [h1, h2]; simp [barbellBlockVec, cR]
      · have hj_val : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
        have h1 : (∑ k : Fin n, if (barbellDoubleStar n).Adj (Sum.inr j) (Sum.inl k) then
            unitEdgeWeight (barbellDoubleStar n) (Sum.inr j) (Sum.inl k) *
              (barbellBlockVec n a b c d (Sum.inr j) -
                barbellBlockVec n a b c d (Sum.inl k)) else 0) = 0 :=
          Finset.sum_eq_zero fun _ _ ↦ by simp [hj_val]
        have h2 : (∑ k : Fin n, if (barbellDoubleStar n).Adj (Sum.inr j) (Sum.inr k) then
            unitEdgeWeight (barbellDoubleStar n) (Sum.inr j) (Sum.inr k) *
              (barbellBlockVec n a b c d (Sum.inr j) -
                barbellBlockVec n a b c d (Sum.inr k)) else 0) = d - c := by
          rw [Finset.sum_eq_single cR]
          · simp [hj, hj_val, cR, barbellBlockVec]
          · intro k _ hk; simp [hj_val, show k.1 ≠ 0 from fun h ↦ hk (Fin.ext h)]
          · intro h; exact absurd (Finset.mem_univ cR) h
        rw [h1, h2, zero_add]; simp [barbellBlockVec, hj_val]
  · let f : Fin 1 → Fin n ⊕ Fin n → ℝ := fun _ ↦ barbellBlockVec n a b c d
    obtain ⟨_, h0⟩ := posSemidef_weightedLapMatrix_sub_restrict_and_mulVec_eq_zero
      (G := barbellGraph n) (T := barbellDoubleStar n) (k := 1) (phiT := f)
      (isPosEdgeWeight_unitEdgeWeight _) (barbellDoubleStar_le_barbellGraph n) fun u w hadj ↦ by
        rcases u with i | i <;> rcases w with j | j
        · by_cases hhub : i.1 = n - 1 ∨ j.1 = n - 1
          · exact Or.inl ⟨hadj, hhub⟩
          · push Not at hhub; exact Or.inr fun _ _ ↦ by simp [f, barbellBlockVec, hhub.1, hhub.2]
        · exact Or.inl hadj
        · exact Or.inl hadj
        · by_cases hhub : i.1 = 0 ∨ j.1 = 0
          · exact Or.inl ⟨hadj, hhub⟩
          · push Not at hhub; exact Or.inr fun _ _ ↦ by simp [f, barbellBlockVec, hhub.1, hhub.2]
    have hv0 := h0 ⟨0, Nat.zero_lt_one⟩ Nat.zero_lt_one
    rwa [restrictEdgeWeight_unitEdgeWeight_of_le (barbellDoubleStar_le_barbellGraph n),
      weightedLapMatrix_unitEdgeWeight, weightedLapMatrix_unitEdgeWeight, sub_mulVec,
      sub_eq_zero] at hv0

private noncomputable abbrev barbellLeftLeafVec (n r : ℕ) (v : Fin n ⊕ Fin n) : ℝ :=
  let S := Real.sqrt (((r + 1 : ℕ) : ℝ) * ((r + 2 : ℕ) : ℝ))
  Sum.elim (fun i : Fin n ↦ if i.1 ≤ r then 1 / S
    else if i.1 = r + 1 then -((r + 1 : ℕ) : ℝ) / S else 0) (fun _ ↦ 0) v

private noncomputable abbrev barbellRightLeafVec (n r : ℕ) (v : Fin n ⊕ Fin n) : ℝ :=
  let S := Real.sqrt (((r + 1 : ℕ) : ℝ) * ((r + 2 : ℕ) : ℝ))
  Sum.elim (fun _ ↦ 0) (fun j : Fin n ↦ if n - 1 - j.1 ≤ r then 1 / S
    else if n - 1 - j.1 = r + 1 then -((r + 1 : ℕ) : ℝ) / S else 0) v

/-- Ordered eigenvalues of `barbellGraph n` (`2n` vertices):
`0`, `1 + barbellAlpha n`, `n` (multiplicity `2n - 3`), and `1 + barbellBeta n`. -/
noncomputable def barbellEigenval (n : ℕ) (k : Fin (2 * n)) : ℝ :=
  if k.1 = 0 then 0
  else if k.1 = 1 then 1 + barbellAlpha n
  else if k.1 < 2 * n - 1 then (n : ℝ)
  else 1 + barbellBeta n

/-- Definitional expansion of `barbellEigenval`. -/
theorem barbellEigenval_def (n : ℕ) (k : Fin (2 * n)) :
    barbellEigenval n k = if k.1 = 0 then 0
      else if k.1 = 1 then 1 + barbellAlpha n
      else if k.1 < 2 * n - 1 then (n : ℝ)
      else 1 + barbellBeta n := rfl

/-- Ordered eigenvalues of `barbellDoubleStar n` (`2n` vertices):
`0`, `1 + barbellAlpha n`, `1` (multiplicity `2n - 4`), `n`, and `1 + barbellBeta n`. -/
noncomputable def barbellDoubleStarEigenval (n : ℕ) (k : Fin (2 * n)) : ℝ :=
  if k.1 = 0 then 0
  else if k.1 = 1 then 1 + barbellAlpha n
  else if k.1 < 2 * n - 2 then 1
  else if k.1 = 2 * n - 2 then (n : ℝ)
  else 1 + barbellBeta n

/-- Definitional expansion of `barbellDoubleStarEigenval`. -/
theorem barbellDoubleStarEigenval_def (n : ℕ) (k : Fin (2 * n)) :
    barbellDoubleStarEigenval n k = if k.1 = 0 then 0
      else if k.1 = 1 then 1 + barbellAlpha n
      else if k.1 < 2 * n - 2 then 1
      else if k.1 = 2 * n - 2 then (n : ℝ)
      else 1 + barbellBeta n := rfl

/-- Common ordered orthonormal eigenbasis of `barbellGraph n` and `barbellDoubleStar n`
(`2 ≤ n`). -/
noncomputable def barbellEigenvec (n : ℕ) (k : Fin (2 * n)) : Fin n ⊕ Fin n → ℝ :=
  if k.1 = 0 then fun _ ↦ 1 / Real.sqrt (2 * (n : ℝ))
  else if k.1 = 1 then
    (1 / Real.sqrt (2 * (((n : ℝ) - 1) + barbellAlpha n ^ 2))) • barbellOddVec n (barbellAlpha n)
  else if k.1 < n then
    let r := k.1 - 2
    let S := Real.sqrt (((r + 1 : ℕ) : ℝ) * ((r + 2 : ℕ) : ℝ))
    fun v ↦ Sum.elim (fun i : Fin n ↦ if i.1 ≤ r then 1 / S
      else if i.1 = r + 1 then -((r + 1 : ℕ) : ℝ) / S else 0) (fun _ ↦ 0) v
  else if k.1 < 2 * n - 2 then
    let r := k.1 - n
    let S := Real.sqrt (((r + 1 : ℕ) : ℝ) * ((r + 2 : ℕ) : ℝ))
    fun v ↦ Sum.elim (fun _ ↦ 0) (fun j : Fin n ↦ if n - 1 - j.1 ≤ r then 1 / S
      else if n - 1 - j.1 = r + 1 then -((r + 1 : ℕ) : ℝ) / S else 0) v
  else if k.1 = 2 * n - 2 then
    (1 / Real.sqrt (2 * (n : ℝ) * ((n : ℝ) - 1))) • barbellSymHubVec n
  else
    (1 / Real.sqrt (2 * (((n : ℝ) - 1) + barbellBeta n ^ 2))) • barbellOddVec n (barbellBeta n)

/-- Definitional expansion of `barbellEigenvec`. -/
theorem barbellEigenvec_def (n : ℕ) (k : Fin (2 * n)) :
    barbellEigenvec n k =
      if k.1 = 0 then fun _ ↦ 1 / Real.sqrt (2 * (n : ℝ))
      else if k.1 = 1 then
        (1 / Real.sqrt (2 * (((n : ℝ) - 1) + barbellAlpha n ^ 2))) •
          barbellOddVec n (barbellAlpha n)
      else if k.1 < n then
        let r := k.1 - 2
        let S := Real.sqrt (((r + 1 : ℕ) : ℝ) * ((r + 2 : ℕ) : ℝ))
        fun v ↦ Sum.elim (fun i : Fin n ↦ if i.1 ≤ r then 1 / S
          else if i.1 = r + 1 then -((r + 1 : ℕ) : ℝ) / S else 0) (fun _ ↦ 0) v
      else if k.1 < 2 * n - 2 then
        let r := k.1 - n
        let S := Real.sqrt (((r + 1 : ℕ) : ℝ) * ((r + 2 : ℕ) : ℝ))
        fun v ↦ Sum.elim (fun _ ↦ 0) (fun j : Fin n ↦ if n - 1 - j.1 ≤ r then 1 / S
          else if n - 1 - j.1 = r + 1 then -((r + 1 : ℕ) : ℝ) / S else 0) v
      else if k.1 = 2 * n - 2 then
        (1 / Real.sqrt (2 * (n : ℝ) * ((n : ℝ) - 1))) • barbellSymHubVec n
      else
        (1 / Real.sqrt (2 * (((n : ℝ) - 1) + barbellBeta n ^ 2))) •
          barbellOddVec n (barbellBeta n) := rfl

private lemma barbellRightLeafVec_eq_comp (n r : ℕ) :
    barbellRightLeafVec n r = barbellLeftLeafVec n r ∘ barbellRev n := by
  ext v; rcases v with i | j <;> simp [barbellRightLeafVec, barbellLeftLeafVec, barbellRev]

private lemma barbellLeftLeafVec_props {n r : ℕ} (hr : r + 2 < n) :
    barbellLeftLeafVec n r (Sum.inl ⟨n - 1, by omega⟩) = 0 ∧
    (∀ j : Fin n, barbellLeftLeafVec n r (Sum.inr j) = 0) ∧
    (∑ i : Fin n, barbellLeftLeafVec n r (Sum.inl i) = 0) ∧
    (∀ r₂ : ℕ, r₂ + 2 < n →
      barbellLeftLeafVec n r ⬝ᵥ barbellLeftLeafVec n r₂ = if r = r₂ then 1 else 0) := by
  let S : ℕ → ℝ := fun m ↦ Real.sqrt (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ))
  have hS_pos : ∀ m : ℕ, 0 < ((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) := fun _ ↦ by positivity
  have hS_sq : ∀ m : ℕ, S m * S m = ((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) :=
    fun m ↦ Real.mul_self_sqrt (hS_pos m).le
  let f : ℕ → ℕ → ℝ := fun m k ↦
    if k ≤ m then 1 / S m else if k = m + 1 then -((m + 1 : ℕ) : ℝ) / S m else 0
  have hf_eq : ∀ m (i : Fin n), barbellLeftLeafVec n m (Sum.inl i) = f m i.1 := fun _ _ ↦ rfl
  have hf_sum : ∀ m : ℕ, m + 2 < n → ∑ i : Fin n, f m i.1 = 0 := fun m hm ↦ by
    rw [Fin.sum_univ_eq_sum_range,
      ← Finset.sum_subset (Finset.range_mono (by omega : m + 2 ≤ n)) (fun k _ hk ↦ by
        rw [Finset.mem_range] at hk; simp [f, show ¬(k ≤ m) by omega, show k ≠ m + 1 by omega]),
      Finset.sum_range_succ]
    have hc : ∀ k ∈ Finset.range (m + 1), f m k = 1 / S m := fun k hk ↦ by
      rw [Finset.mem_range] at hk; simp [f, show k ≤ m by omega]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div]
    simp [f]; ring
  have horth : ∀ {r₁ r₂ : ℕ}, r₁ + 2 < n → r₂ + 2 < n →
      barbellLeftLeafVec n r₁ ⬝ᵥ barbellLeftLeafVec n r₂ = if r₁ = r₂ then 1 else 0 := by
    intro r₁ r₂ hr₁ hr₂
    wlog hle : r₁ ≤ r₂ generalizing r₁ r₂
    · rw [dotProduct_comm, this hr₂ hr₁ (by omega)]; simp only [eq_comm]
    have hinr : ∑ j : Fin n, barbellLeftLeafVec n r₁ (Sum.inr j) *
        barbellLeftLeafVec n r₂ (Sum.inr j) = 0 := Finset.sum_eq_zero fun _ _ ↦ by
      simp [barbellLeftLeafVec]
    rw [dotProduct, Fintype.sum_sum_type, hinr, add_zero]
    simp_rw [hf_eq]
    by_cases hrr : r₁ = r₂
    · subst hrr; simp only [↓reduceIte]
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ f r₁ k * f r₁ k),
        ← Finset.sum_subset (Finset.range_mono (by omega : r₁ + 2 ≤ n)) (fun k _ hk ↦ by
          rw [Finset.mem_range] at hk
          simp [f, show ¬(k ≤ r₁) by omega, show k ≠ r₁ + 1 by omega]),
        Finset.sum_range_succ]
      have hc : ∀ k ∈ Finset.range (r₁ + 1), f r₁ k * f r₁ k = 1 / (S r₁ * S r₁) := fun k hk ↦ by
        rw [Finset.mem_range] at hk; simp [f, show k ≤ r₁ by omega]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div]
      simp only [f, show ¬(r₁ + 1 ≤ r₁) by omega, ↓reduceIte, div_mul_div_comm, hS_sq r₁]
      field_simp [(hS_pos r₁).ne']; push_cast; ring
    · simp only [hrr, ↓reduceIte]
      have hc : ∀ k ∈ Finset.range (r₁ + 2), f r₁ k * f r₂ k = f r₁ k * (1 / S r₂) :=
        fun k hk ↦ by
          rw [Finset.mem_range] at hk; simp [f, show k ≤ r₂ by omega]
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ f r₁ k * f r₂ k),
        ← Finset.sum_subset (Finset.range_mono (by omega : r₁ + 2 ≤ n)) (fun k _ hk ↦ by
          rw [Finset.mem_range] at hk
          simp [f, show ¬(k ≤ r₁) by omega, show k ≠ r₁ + 1 by omega]),
        Finset.sum_congr rfl hc, ← Finset.sum_mul]
      have h0 := hf_sum r₁ hr₁
      rw [Fin.sum_univ_eq_sum_range,
        ← Finset.sum_subset (Finset.range_mono (by omega : r₁ + 2 ≤ n)) (fun k _ hk ↦ by
          rw [Finset.mem_range] at hk
          simp [f, show ¬(k ≤ r₁) by omega, show k ≠ r₁ + 1 by omega])] at h0
      rw [h0, zero_mul]
  exact ⟨by simp [barbellLeftLeafVec, show ¬(n - 1 ≤ r) by omega, show n - 1 ≠ r + 1 by omega],
    fun _ ↦ rfl, by simp_rw [hf_eq]; exact hf_sum r hr, fun _ hr₂ ↦ horth hr hr₂⟩

private lemma barbell_leaf_zero_sum_lapMatrix_mulVec {n : ℕ} (hn : 2 ≤ n)
    {g : Fin n ⊕ Fin n → ℝ}
    (h_hub : g (Sum.inl ⟨n - 1, by omega⟩) = 0)
    (h_inr : ∀ j : Fin n, g (Sum.inr j) = 0)
    (h_sum : ∑ i : Fin n, g (Sum.inl i) = 0) :
    (barbellDoubleStar n).lapMatrix ℝ *ᵥ g = g ∧
    (barbellGraph n).lapMatrix ℝ *ᵥ g = (n : ℝ) • g := by
  let cL : Fin n := ⟨n - 1, by omega⟩
  have h_hub' : g (Sum.inl cL) = 0 := h_hub
  rw [← weightedLapMatrix_unitEdgeWeight (barbellDoubleStar n),
    ← weightedLapMatrix_unitEdgeWeight (barbellGraph n)]
  refine ⟨?_, ?_⟩
  · ext x; rw [weightedLapMatrix_mulVec_apply _ (isPosEdgeWeight_unitEdgeWeight _).symm]
    rcases x with i | j <;> rw [Fintype.sum_sum_type]
    · by_cases hi : i = cL
      · subst hi
        have h1 : (∑ k : Fin n, if (barbellDoubleStar n).Adj (Sum.inl cL) (Sum.inl k) then
            unitEdgeWeight (barbellDoubleStar n) (Sum.inl cL) (Sum.inl k) *
              (g (Sum.inl cL) - g (Sum.inl k)) else 0) = -∑ k : Fin n, g (Sum.inl k) := by
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hk : k = cL
          · subst hk; simp [h_hub']
          · have hadj : (barbellDoubleStar n).Adj (Sum.inl cL) (Sum.inl k) := by
              simp [Ne.symm hk, cL]
            simp [hadj, h_hub']
        have h2 : (∑ k : Fin n, if (barbellDoubleStar n).Adj (Sum.inl cL) (Sum.inr k) then
            unitEdgeWeight (barbellDoubleStar n) (Sum.inl cL) (Sum.inr k) *
              (g (Sum.inl cL) - g (Sum.inr k)) else 0) = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by simp [h_hub', h_inr k]
        rw [h1, h_sum, neg_zero, h2, add_zero, h_hub']
      · have hi_val : i.1 ≠ n - 1 := fun h ↦ hi (Fin.ext h)
        have h1 : (∑ k : Fin n, if (barbellDoubleStar n).Adj (Sum.inl i) (Sum.inl k) then
            unitEdgeWeight (barbellDoubleStar n) (Sum.inl i) (Sum.inl k) *
              (g (Sum.inl i) - g (Sum.inl k)) else 0) = g (Sum.inl i) := by
          rw [Finset.sum_eq_single cL]
          · have hadj : (barbellDoubleStar n).Adj (Sum.inl i) (Sum.inl cL) := by simp [hi, cL]
            simp [hadj, h_hub']
          · intro k _ hk; simp [hi_val, show k.1 ≠ n - 1 from fun h ↦ hk (Fin.ext h)]
          · intro h; exact absurd (Finset.mem_univ cL) h
        have h2 : (∑ k : Fin n, if (barbellDoubleStar n).Adj (Sum.inl i) (Sum.inr k) then
            unitEdgeWeight (barbellDoubleStar n) (Sum.inl i) (Sum.inr k) *
              (g (Sum.inl i) - g (Sum.inr k)) else 0) = 0 :=
          Finset.sum_eq_zero fun _ _ ↦ by simp [hi_val]
        rw [h1, h2, add_zero]
    · rw [h_inr j]
      have h1 : (∑ i : Fin n, if (barbellDoubleStar n).Adj (Sum.inr j) (Sum.inl i) then
          unitEdgeWeight (barbellDoubleStar n) (Sum.inr j) (Sum.inl i) *
            (0 - g (Sum.inl i)) else 0) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          by_cases hi : i.1 = n - 1
          · have hi_eq : i = cL := Fin.ext hi; subst hi_eq; simp [h_hub']
          · simp [hi]
      have h2 : (∑ i : Fin n, if (barbellDoubleStar n).Adj (Sum.inr j) (Sum.inr i) then
          unitEdgeWeight (barbellDoubleStar n) (Sum.inr j) (Sum.inr i) *
            (0 - g (Sum.inr i)) else 0) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by simp [h_inr i]
      rw [h1, h2, add_zero]
  · ext x; rw [weightedLapMatrix_mulVec_apply _ (isPosEdgeWeight_unitEdgeWeight _).symm,
      Pi.smul_apply, smul_eq_mul]
    rcases x with i | j <;> rw [Fintype.sum_sum_type]
    · have h1 : (∑ k : Fin n, if (barbellGraph n).Adj (Sum.inl i) (Sum.inl k) then
          unitEdgeWeight (barbellGraph n) (Sum.inl i) (Sum.inl k) *
            (g (Sum.inl i) - g (Sum.inl k)) else 0) = (n : ℝ) * g (Sum.inl i) := by
        have hc : (∑ k : Fin n, if (barbellGraph n).Adj (Sum.inl i) (Sum.inl k) then
            unitEdgeWeight (barbellGraph n) (Sum.inl i) (Sum.inl k) *
              (g (Sum.inl i) - g (Sum.inl k)) else 0) =
            ∑ k : Fin n, (g (Sum.inl i) - g (Sum.inl k)) :=
          Finset.sum_congr rfl fun k _ ↦ by
            by_cases hik : i = k
            · subst hik; simp
            · have hadj : (barbellGraph n).Adj (Sum.inl i) (Sum.inl k) := hik
              simp [hadj]
        rw [hc, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, h_sum, sub_zero]
      have h2 : (∑ k : Fin n, if (barbellGraph n).Adj (Sum.inl i) (Sum.inr k) then
          unitEdgeWeight (barbellGraph n) (Sum.inl i) (Sum.inr k) *
            (g (Sum.inl i) - g (Sum.inr k)) else 0) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by
          by_cases hi : i.1 = n - 1
          · have hi_eq : i = cL := Fin.ext hi; subst hi_eq; simp [h_hub', h_inr k]
          · simp [hi]
      rw [h1, h2, add_zero]
    · rw [h_inr j, mul_zero]
      have h1 : (∑ i : Fin n, if (barbellGraph n).Adj (Sum.inr j) (Sum.inl i) then
          unitEdgeWeight (barbellGraph n) (Sum.inr j) (Sum.inl i) *
            (0 - g (Sum.inl i)) else 0) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          by_cases hi : i.1 = n - 1
          · have hi_eq : i = cL := Fin.ext hi; subst hi_eq; simp [h_hub']
          · simp [hi]
      have h2 : (∑ i : Fin n, if (barbellGraph n).Adj (Sum.inr j) (Sum.inr i) then
          unitEdgeWeight (barbellGraph n) (Sum.inr j) (Sum.inr i) *
            (0 - g (Sum.inr i)) else 0) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by simp [h_inr i]
      rw [h1, h2, add_zero]

private lemma barbell_leaf_lapMatrix_mulVec {n : ℕ} (hn : 2 ≤ n) {r : ℕ} (hr : r + 2 < n) :
    ((barbellDoubleStar n).lapMatrix ℝ *ᵥ barbellLeftLeafVec n r = barbellLeftLeafVec n r ∧
     (barbellGraph n).lapMatrix ℝ *ᵥ barbellLeftLeafVec n r =
       (n : ℝ) • barbellLeftLeafVec n r) ∧
    ((barbellDoubleStar n).lapMatrix ℝ *ᵥ barbellRightLeafVec n r = barbellRightLeafVec n r ∧
     (barbellGraph n).lapMatrix ℝ *ᵥ barbellRightLeafVec n r =
       (n : ℝ) • barbellRightLeafVec n r) := by
  obtain ⟨h_hub, h_inr, h_sum, _⟩ := barbellLeftLeafVec_props hr
  have hleft := barbell_leaf_zero_sum_lapMatrix_mulVec hn h_hub h_inr h_sum
  let e := barbellRev n
  have hauto : ∀ G : SimpleGraph (Fin n ⊕ Fin n), [DecidableRel G.Adj] →
      (∀ x y, G.Adj (e x) (e y) ↔ G.Adj x y) →
      ∀ f : Fin n ⊕ Fin n → ℝ, G.lapMatrix ℝ *ᵥ (f ∘ e) = (G.lapMatrix ℝ *ᵥ f) ∘ e :=
    fun G _ hG f ↦ by
      rw [← weightedLapMatrix_unitEdgeWeight G]
      ext x; rw [Function.comp_apply,
        weightedLapMatrix_mulVec_apply G (isPosEdgeWeight_unitEdgeWeight G).symm,
        weightedLapMatrix_mulVec_apply G (isPosEdgeWeight_unitEdgeWeight G).symm]
      refine (Finset.sum_congr rfl fun y _ ↦ ?_).trans
        (e.sum_comp fun z ↦ if G.Adj (e x) z then unitEdgeWeight G (e x) z * (f (e x) - f z) else 0)
      by_cases hadj : G.Adj x y
      · have hadj' := (hG x y).mpr hadj; simp [hadj, hadj']
      · have hadj' : ¬G.Adj (e x) (e y) := fun h ↦ hadj ((hG x y).mp h)
        simp [hadj, hadj']
  refine ⟨hleft, ?_, ?_⟩
  · rw [barbellRightLeafVec_eq_comp n, hauto _ (fun x y ↦ (barbellRev_adj n x y).2), hleft.1]
  · rw [barbellRightLeafVec_eq_comp n, hauto _ (fun x y ↦ (barbellRev_adj n x y).1), hleft.2]
    rfl

private lemma barbell_hub_lapMatrix_mulVec {n : ℕ} (hn : 2 ≤ n) :
    (∀ x : ℝ, x ^ 2 = (n : ℝ) * x + ((n : ℝ) - 1) →
      (barbellDoubleStar n).lapMatrix ℝ *ᵥ barbellOddVec n x = (1 + x) • barbellOddVec n x ∧
      (barbellGraph n).lapMatrix ℝ *ᵥ barbellOddVec n x = (1 + x) • barbellOddVec n x) ∧
    (barbellDoubleStar n).lapMatrix ℝ *ᵥ barbellSymHubVec n = (n : ℝ) • barbellSymHubVec n ∧
    (barbellGraph n).lapMatrix ℝ *ᵥ barbellSymHubVec n = (n : ℝ) • barbellSymHubVec n := by
  have hodd_eq : ∀ x, barbellOddVec n x = barbellBlockVec n (-1) x (-x) 1 := fun _ ↦ rfl
  have hsym_eq : barbellSymHubVec n = barbellBlockVec n 1 (1 - (n : ℝ)) (1 - (n : ℝ)) 1 := rfl
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · obtain ⟨hT, hG⟩ := barbellBlockVec_lapMatrix_mulVec hn (-1) x (-x) 1
    have hT' : (barbellDoubleStar n).lapMatrix ℝ *ᵥ barbellOddVec n x =
        (1 + x) • barbellOddVec n x := by
      rw [hodd_eq, hT]
      ext v; rcases v with i | j <;> simp only [barbellBlockVec, Pi.smul_apply, smul_eq_mul] <;>
        split_ifs <;> nlinarith [hx]
    exact ⟨hT', by rw [hodd_eq] at hT' ⊢; rw [hG, hT']⟩
  · obtain ⟨hT, hG⟩ := barbellBlockVec_lapMatrix_mulVec hn 1 (1 - (n : ℝ)) (1 - (n : ℝ)) 1
    have hT' : (barbellDoubleStar n).lapMatrix ℝ *ᵥ barbellSymHubVec n =
        (n : ℝ) • barbellSymHubVec n := by
      rw [hsym_eq, hT]
      ext v; rcases v with i | j <;> simp only [barbellBlockVec, Pi.smul_apply, smul_eq_mul] <;>
        split_ifs <;> ring
    exact ⟨hT', by rw [hsym_eq] at hT' ⊢; rw [hG, hT']⟩

private lemma barbell_fin_cases {n : ℕ} (hn : 2 ≤ n) (k : Fin (2 * n)) :
    k.1 = 0 ∨ k.1 = 1 ∨ (2 ≤ k.1 ∧ k.1 < n) ∨ (n ≤ k.1 ∧ k.1 < 2 * n - 2) ∨
      k.1 = 2 * n - 2 ∨ k.1 = 2 * n - 1 := by
  have := k.2; omega

private lemma barbellEigen_eq_zero {n : ℕ} {k : Fin (2 * n)} (hk : k.1 = 0) :
    barbellEigenvec n k = (1 / Real.sqrt (2 * (n : ℝ))) • 1 ∧
      barbellDoubleStarEigenval n k = 0 ∧ barbellEigenval n k = 0 :=
  ⟨by simp only [barbellEigenvec_def, hk, ↓reduceIte]; ext; simp,
   by simp [barbellDoubleStarEigenval_def, hk],
   by simp [barbellEigenval_def, hk]⟩

private lemma barbellEigen_eq_one {n : ℕ} {k : Fin (2 * n)} (hk : k.1 = 1) :
    barbellEigenvec n k =
        (1 / Real.sqrt (2 * (((n : ℝ) - 1) + barbellAlpha n ^ 2))) •
          barbellOddVec n (barbellAlpha n) ∧
      barbellDoubleStarEigenval n k = 1 + barbellAlpha n ∧
      barbellEigenval n k = 1 + barbellAlpha n :=
  ⟨by rw [barbellEigenvec_def]; split_ifs <;> first | rfl | omega,
   by rw [barbellDoubleStarEigenval_def]; split_ifs <;> first | rfl | omega,
   by rw [barbellEigenval_def]; split_ifs <;> first | rfl | omega⟩

private lemma barbellEigen_eq_left {n : ℕ} {k : Fin (2 * n)} (hk : 2 ≤ k.1 ∧ k.1 < n) :
    barbellEigenvec n k = barbellLeftLeafVec n (k.1 - 2) ∧
      barbellDoubleStarEigenval n k = 1 ∧ barbellEigenval n k = (n : ℝ) :=
  ⟨by rw [barbellEigenvec_def]; split_ifs <;> first | rfl | omega,
   by rw [barbellDoubleStarEigenval_def]; split_ifs <;> first | rfl | omega,
   by rw [barbellEigenval_def]; split_ifs <;> first | rfl | omega⟩

private lemma barbellEigen_eq_right {n : ℕ} {k : Fin (2 * n)} (hk : n ≤ k.1 ∧ k.1 < 2 * n - 2) :
    barbellEigenvec n k = barbellRightLeafVec n (k.1 - n) ∧
      barbellDoubleStarEigenval n k = 1 ∧ barbellEigenval n k = (n : ℝ) :=
  ⟨by rw [barbellEigenvec_def]; split_ifs <;> first | rfl | omega,
   by rw [barbellDoubleStarEigenval_def]; split_ifs <;> first | rfl | omega,
   by rw [barbellEigenval_def]; split_ifs <;> first | rfl | omega⟩

private lemma barbellEigen_eq_sym {n : ℕ} (hn : 2 ≤ n) {k : Fin (2 * n)} (hk : k.1 = 2 * n - 2) :
    barbellEigenvec n k = (1 / Real.sqrt (2 * (n : ℝ) * ((n : ℝ) - 1))) • barbellSymHubVec n ∧
      barbellDoubleStarEigenval n k = (n : ℝ) ∧ barbellEigenval n k = (n : ℝ) :=
  ⟨by rw [barbellEigenvec_def]; split_ifs <;> first | rfl | omega,
   by rw [barbellDoubleStarEigenval_def]; split_ifs <;> first | rfl | omega,
   by rw [barbellEigenval_def]; split_ifs <;> first | rfl | omega⟩

private lemma barbellEigen_eq_top {n : ℕ} (hn : 2 ≤ n) {k : Fin (2 * n)} (hk : k.1 = 2 * n - 1) :
    barbellEigenvec n k =
        (1 / Real.sqrt (2 * (((n : ℝ) - 1) + barbellBeta n ^ 2))) •
          barbellOddVec n (barbellBeta n) ∧
      barbellDoubleStarEigenval n k = 1 + barbellBeta n ∧
      barbellEigenval n k = 1 + barbellBeta n :=
  ⟨by rw [barbellEigenvec_def]; split_ifs <;> first | rfl | omega,
   by rw [barbellDoubleStarEigenval_def]; split_ifs <;> first | rfl | omega,
   by rw [barbellEigenval_def]; split_ifs <;> first | rfl | omega⟩

private lemma barbellEigenvec_orthonormal {n : ℕ} (hn : 2 ≤ n) (k₁ k₂ : Fin (2 * n)) :
    barbellEigenvec n k₁ ⬝ᵥ barbellEigenvec n k₂ = if k₁ = k₂ then 1 else 0 := by
  wlog hle : k₁ ≤ k₂ generalizing k₁ k₂
  · rw [dotProduct_comm, this k₂ k₁ (le_of_not_ge hle)]; simp only [eq_comm]
  have hk_le : k₁.1 ≤ k₂.1 := Fin.le_iff_val_le_val.mp hle
  have hn1 : 1 ≤ n := by omega
  have hnR : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  let cL : Fin n := ⟨n - 1, by omega⟩
  obtain ⟨_, hab_prod, _, _⟩ := barbellAlpha_beta_identities hn
  have hone_eq : (1 : Fin n ⊕ Fin n → ℝ) = barbellBlockVec n 1 1 1 1 := by
    ext v; rcases v with i | j <;> simp [barbellBlockVec]
  have hodd_eq : ∀ x, barbellOddVec n x = barbellBlockVec n (-1) x (-x) 1 := fun _ ↦ rfl
  have hsym_eq : barbellSymHubVec n = barbellBlockVec n 1 (1 - (n : ℝ)) (1 - (n : ℝ)) 1 := rfl
  have hblock_left : ∀ (a b c d : ℝ) {r : ℕ}, r + 2 < n →
      barbellBlockVec n a b c d ⬝ᵥ barbellLeftLeafVec n r = 0 := fun a b c d {r} hr ↦ by
    obtain ⟨hhub, hinr, hsum, _⟩ := barbellLeftLeafVec_props hr
    have hr0 : ∑ j : Fin n,
        barbellBlockVec n a b c d (Sum.inr j) * barbellLeftLeafVec n r (Sum.inr j) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hinr j, mul_zero]
    rw [dotProduct, Fintype.sum_sum_type, hr0, add_zero]
    have hl : ∑ i : Fin n,
        barbellBlockVec n a b c d (Sum.inl i) * barbellLeftLeafVec n r (Sum.inl i) =
        a * ∑ i : Fin n, barbellLeftLeafVec n r (Sum.inl i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i.1 = n - 1
      · have hi_eq : i = cL := Fin.ext hi; subst hi_eq; simp [cL, hhub]
      · simp [barbellBlockVec, hi]
    rw [hl, hsum, mul_zero]
  have hblock_right : ∀ (a b c d : ℝ) {r : ℕ}, r + 2 < n →
      barbellBlockVec n a b c d ⬝ᵥ barbellRightLeafVec n r = 0 := fun a b c d {r} hr ↦ by
    rw [barbellRightLeafVec_eq_comp n]
    have hcomp : barbellBlockVec n a b c d ⬝ᵥ (barbellLeftLeafVec n r ∘ barbellRev n) =
        barbellBlockVec n d c b a ⬝ᵥ barbellLeftLeafVec n r := by
      rw [dotProduct, dotProduct]
      refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans
        ((barbellRev n).sum_comp fun z ↦
          barbellBlockVec n d c b a z * barbellLeftLeafVec n r z)
      rcases x with i | j <;> simp only [Function.comp_apply, barbellRev, Equiv.coe_fn_mk,
        barbellBlockVec]
      · have hiff : n - 1 - i.1 = 0 ↔ i.1 = n - 1 := by have := i.2; omega
        simp [hiff]
      · have hiff : n - 1 - j.1 = n - 1 ↔ j.1 = 0 := by have := j.2; omega
        simp [hiff]
    rw [hcomp]; exact hblock_left d c b a hr
  have hleft_right : ∀ r₁ r₂ : ℕ, barbellLeftLeafVec n r₁ ⬝ᵥ barbellRightLeafVec n r₂ = 0 :=
    fun r₁ r₂ ↦ by
      have h1 : ∑ i : Fin n, barbellLeftLeafVec n r₁ (Sum.inl i) *
          barbellRightLeafVec n r₂ (Sum.inl i) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by simp [barbellRightLeafVec]
      have h2 : ∑ j : Fin n, barbellLeftLeafVec n r₁ (Sum.inr j) *
          barbellRightLeafVec n r₂ (Sum.inr j) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by simp [barbellLeftLeafVec]
      rw [dotProduct, Fintype.sum_sum_type, h1, h2, add_zero]
  have hright_right : ∀ {r₁ r₂ : ℕ}, r₁ + 2 < n → r₂ + 2 < n →
      barbellRightLeafVec n r₁ ⬝ᵥ barbellRightLeafVec n r₂ = if r₁ = r₂ then 1 else 0 :=
    fun {r₁ r₂} hr₁ hr₂ ↦ by
      rw [barbellRightLeafVec_eq_comp n, barbellRightLeafVec_eq_comp n]
      have heq : (barbellLeftLeafVec n r₁ ∘ barbellRev n) ⬝ᵥ
          (barbellLeftLeafVec n r₂ ∘ barbellRev n) =
          barbellLeftLeafVec n r₁ ⬝ᵥ barbellLeftLeafVec n r₂ :=
        (barbellRev n).sum_comp fun x ↦ barbellLeftLeafVec n r₁ x * barbellLeftLeafVec n r₂ x
      rw [heq, (barbellLeftLeafVec_props hr₁).2.2.2 r₂ hr₂]
  by_cases heq : k₁ = k₂
  · subst heq; simp only [↓reduceIte]
    rcases barbell_fin_cases hn k₁ with hk | hk | hk | hk | hk | hk
    · have hpos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
      rw [(barbellEigen_eq_zero hk).1, smul_dotProduct, dotProduct_smul, hone_eq,
        barbellBlockVec_dotProduct hn1,
        show ((n : ℝ) - 1) * (1 * 1 + 1 * 1) + 1 * 1 + 1 * 1 = 2 * (n : ℝ) by ring,
        smul_eq_mul, smul_eq_mul, ← mul_assoc, one_div_mul_one_div,
        Real.mul_self_sqrt hpos.le, one_div_mul_cancel hpos.ne']
    · have hpos : 0 < 2 * (((n : ℝ) - 1) + barbellAlpha n ^ 2) := by
        nlinarith [sq_nonneg (barbellAlpha n)]
      rw [(barbellEigen_eq_one hk).1, smul_dotProduct, dotProduct_smul, hodd_eq,
        barbellBlockVec_dotProduct hn1,
        show ((n : ℝ) - 1) * (-1 * -1 + 1 * 1) + barbellAlpha n * barbellAlpha n +
          -barbellAlpha n * -barbellAlpha n = 2 * (((n : ℝ) - 1) + barbellAlpha n ^ 2) by ring,
        smul_eq_mul, smul_eq_mul, ← mul_assoc, one_div_mul_one_div,
        Real.mul_self_sqrt hpos.le, one_div_mul_cancel hpos.ne']
    · rw [(barbellEigen_eq_left hk).1,
        (barbellLeftLeafVec_props (n := n) (r := k₁.1 - 2) (by omega)).2.2.2 (k₁.1 - 2) (by omega)]
      simp
    · rw [(barbellEigen_eq_right hk).1,
        hright_right (r₁ := k₁.1 - n) (r₂ := k₁.1 - n) (by omega) (by omega)]
      simp
    · have hpos : 0 < 2 * (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
      rw [(barbellEigen_eq_sym hn hk).1, smul_dotProduct, dotProduct_smul, hsym_eq,
        barbellBlockVec_dotProduct hn1,
        show ((n : ℝ) - 1) * (1 * 1 + 1 * 1) + (1 - (n : ℝ)) * (1 - (n : ℝ)) +
          (1 - (n : ℝ)) * (1 - (n : ℝ)) = 2 * (n : ℝ) * ((n : ℝ) - 1) by ring,
        smul_eq_mul, smul_eq_mul, ← mul_assoc, one_div_mul_one_div,
        Real.mul_self_sqrt hpos.le, one_div_mul_cancel hpos.ne']
    · have hpos : 0 < 2 * (((n : ℝ) - 1) + barbellBeta n ^ 2) := by
        nlinarith [sq_nonneg (barbellBeta n)]
      rw [(barbellEigen_eq_top hn hk).1, smul_dotProduct, dotProduct_smul, hodd_eq,
        barbellBlockVec_dotProduct hn1,
        show ((n : ℝ) - 1) * (-1 * -1 + 1 * 1) + barbellBeta n * barbellBeta n +
          -barbellBeta n * -barbellBeta n = 2 * (((n : ℝ) - 1) + barbellBeta n ^ 2) by ring,
        smul_eq_mul, smul_eq_mul, ← mul_assoc, one_div_mul_one_div,
        Real.mul_self_sqrt hpos.le, one_div_mul_cancel hpos.ne']
  · have hk_lt : k₁.1 < k₂.1 := lt_of_le_of_ne hk_le fun h ↦ heq (Fin.ext h)
    simp only [heq, ↓reduceIte]
    rcases barbell_fin_cases hn k₁ with h1 | h1 | h1 | h1 | h1 | h1
    · rw [(barbellEigen_eq_zero h1).1, smul_dotProduct, hone_eq]
      rcases barbell_fin_cases hn k₂ with h2 | h2 | h2 | h2 | h2 | h2
      · omega
      · rw [(barbellEigen_eq_one h2).1, dotProduct_smul, hodd_eq, barbellBlockVec_dotProduct hn1]
        simp only [smul_eq_mul]; ring
      · rw [(barbellEigen_eq_left h2).1, hblock_left _ _ _ _ (by omega), smul_zero]
      · rw [(barbellEigen_eq_right h2).1, hblock_right _ _ _ _ (by omega), smul_zero]
      · rw [(barbellEigen_eq_sym hn h2).1, dotProduct_smul, hsym_eq,
          barbellBlockVec_dotProduct hn1]; simp only [smul_eq_mul]; ring
      · rw [(barbellEigen_eq_top hn h2).1, dotProduct_smul, hodd_eq,
          barbellBlockVec_dotProduct hn1]; simp only [smul_eq_mul]; ring
    · rw [(barbellEigen_eq_one h1).1, smul_dotProduct, hodd_eq]
      rcases barbell_fin_cases hn k₂ with h2 | h2 | h2 | h2 | h2 | h2
      · omega
      · omega
      · rw [(barbellEigen_eq_left h2).1, hblock_left _ _ _ _ (by omega), smul_zero]
      · rw [(barbellEigen_eq_right h2).1, hblock_right _ _ _ _ (by omega), smul_zero]
      · rw [(barbellEigen_eq_sym hn h2).1, dotProduct_smul, hsym_eq,
          barbellBlockVec_dotProduct hn1]; simp only [smul_eq_mul]; ring
      · rw [(barbellEigen_eq_top hn h2).1, dotProduct_smul, hodd_eq,
          barbellBlockVec_dotProduct hn1]; simp only [smul_eq_mul]
        have hzero : ((n : ℝ) - 1) * (-1 * -1 + 1 * 1) + barbellAlpha n * barbellBeta n +
            -barbellAlpha n * -barbellBeta n = 0 := by nlinarith [hab_prod]
        rw [hzero, mul_zero, mul_zero]
    · rw [(barbellEigen_eq_left h1).1]
      rcases barbell_fin_cases hn k₂ with h2 | h2 | h2 | h2 | h2 | h2
      · omega
      · omega
      · rw [(barbellEigen_eq_left h2).1,
          (barbellLeftLeafVec_props (n := n) (r := k₁.1 - 2) (by omega)).2.2.2 (k₂.1 - 2)
            (by omega)]
        simp [show k₁.1 - 2 ≠ k₂.1 - 2 by omega]
      · rw [(barbellEigen_eq_right h2).1]; exact hleft_right _ _
      · rw [(barbellEigen_eq_sym hn h2).1, dotProduct_comm, smul_dotProduct, hsym_eq,
          hblock_left _ _ _ _ (by omega), smul_zero]
      · rw [(barbellEigen_eq_top hn h2).1, dotProduct_comm, smul_dotProduct, hodd_eq,
          hblock_left _ _ _ _ (by omega), smul_zero]
    · rw [(barbellEigen_eq_right h1).1]
      rcases barbell_fin_cases hn k₂ with h2 | h2 | h2 | h2 | h2 | h2
      · omega
      · omega
      · omega
      · rw [(barbellEigen_eq_right h2).1,
          hright_right (r₁ := k₁.1 - n) (r₂ := k₂.1 - n) (by omega) (by omega)]
        simp [show k₁.1 - n ≠ k₂.1 - n by omega]
      · rw [(barbellEigen_eq_sym hn h2).1, dotProduct_comm, smul_dotProduct, hsym_eq,
          hblock_right _ _ _ _ (by omega), smul_zero]
      · rw [(barbellEigen_eq_top hn h2).1, dotProduct_comm, smul_dotProduct, hodd_eq,
          hblock_right _ _ _ _ (by omega), smul_zero]
    · rw [(barbellEigen_eq_sym hn h1).1, smul_dotProduct, hsym_eq]
      rcases barbell_fin_cases hn k₂ with h2 | h2 | h2 | h2 | h2 | h2
      · omega
      · omega
      · omega
      · omega
      · omega
      · rw [(barbellEigen_eq_top hn h2).1, dotProduct_smul, hodd_eq,
          barbellBlockVec_dotProduct hn1]; simp only [smul_eq_mul]; ring
    · omega

/-- **Complete spectral decomposition of `barbellDoubleStar n` (`2 ≤ n`)**:
`(barbellDoubleStarEigenval n, barbellEigenvec n)` is a Laplacian eigenbasis of
`(barbellDoubleStar n, unitEdgeWeight (barbellDoubleStar n))`. -/
theorem isLaplacianEigenbasis_barbellDoubleStar {n : ℕ} (hn : 2 ≤ n) :
    IsLaplacianEigenbasis (barbellDoubleStar n) (unitEdgeWeight (barbellDoubleStar n))
      (barbellDoubleStarEigenval n) (barbellEigenvec n) := by
  have hnR : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  obtain ⟨hα_gt, hα_lt, hβ_gt⟩ := barbellAlpha_bounds_and_barbellBeta_gt hn
  obtain ⟨_, _, hα_sq, hβ_sq⟩ := barbellAlpha_beta_identities hn
  obtain ⟨hodd_ev, hsym_T, _⟩ := barbell_hub_lapMatrix_mulVec hn
  refine ⟨⟨by simp [two_mul], barbellEigenvec_orthonormal hn, fun k ↦ ?_, fun k₁ k₂ hk ↦ ?_⟩,
    fun _ ↦ ⟨(barbellEigen_eq_zero rfl).2.1, ?_⟩⟩
  · rw [weightedLapMatrix_unitEdgeWeight]
    rcases barbell_fin_cases hn k with hk | hk | hk | hk | hk | hk
    · obtain ⟨hv, hl, _⟩ := barbellEigen_eq_zero hk
      rw [hv, hl, zero_smul, mulVec_smul, lapMatrix_mulVec_one_eq_zero, smul_zero]
    · obtain ⟨hv, hl, _⟩ := barbellEigen_eq_one hk
      rw [hv, hl, mulVec_smul, (hodd_ev _ hα_sq).1, smul_comm]
    · obtain ⟨hv, hl, _⟩ := barbellEigen_eq_left hk
      rw [hv, hl, one_smul]
      exact (barbell_leaf_lapMatrix_mulVec hn (r := k.1 - 2) (by omega)).1.1
    · obtain ⟨hv, hl, _⟩ := barbellEigen_eq_right hk
      rw [hv, hl, one_smul]
      exact (barbell_leaf_lapMatrix_mulVec hn (r := k.1 - n) (by omega)).2.1
    · obtain ⟨hv, hl, _⟩ := barbellEigen_eq_sym hn hk
      rw [hv, hl, mulVec_smul, hsym_T, smul_comm]
    · obtain ⟨hv, hl, _⟩ := barbellEigen_eq_top hn hk
      rw [hv, hl, mulVec_smul, (hodd_ev _ hβ_sq).1, smul_comm]
  · have hle : k₁.1 ≤ k₂.1 := Fin.le_iff_val_le_val.mp hk
    simp only [barbellDoubleStarEigenval_def]
    split_ifs <;> first | omega | linarith
  · ext v; simp [(barbellEigen_eq_zero (k := ⟨0, by omega⟩) rfl).1, Nat.cast_mul, Nat.cast_ofNat]

/-- **Complete spectral decomposition of `barbellGraph n` (`2 ≤ n`)**:
`(barbellEigenval n, barbellEigenvec n)` is a Laplacian eigenbasis of
`(barbellGraph n, unitEdgeWeight (barbellGraph n))`. -/
theorem isLaplacianEigenbasis_barbellGraph {n : ℕ} (hn : 2 ≤ n) :
    IsLaplacianEigenbasis (barbellGraph n) (unitEdgeWeight (barbellGraph n))
      (barbellEigenval n) (barbellEigenvec n) := by
  have hnR : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  obtain ⟨hα_gt, hα_lt, hβ_gt⟩ := barbellAlpha_bounds_and_barbellBeta_gt hn
  obtain ⟨_, _, hα_sq, hβ_sq⟩ := barbellAlpha_beta_identities hn
  obtain ⟨hodd_ev, _, hsym_G⟩ := barbell_hub_lapMatrix_mulVec hn
  refine ⟨⟨by simp [two_mul], barbellEigenvec_orthonormal hn, fun k ↦ ?_, fun k₁ k₂ hk ↦ ?_⟩,
    fun _ ↦ ⟨(barbellEigen_eq_zero rfl).2.2, ?_⟩⟩
  · rw [weightedLapMatrix_unitEdgeWeight]
    rcases barbell_fin_cases hn k with hk | hk | hk | hk | hk | hk
    · obtain ⟨hv, _, hl⟩ := barbellEigen_eq_zero hk
      rw [hv, hl, zero_smul, mulVec_smul, lapMatrix_mulVec_one_eq_zero, smul_zero]
    · obtain ⟨hv, _, hl⟩ := barbellEigen_eq_one hk
      rw [hv, hl, mulVec_smul, (hodd_ev _ hα_sq).2, smul_comm]
    · obtain ⟨hv, _, hl⟩ := barbellEigen_eq_left hk
      rw [hv, hl]
      exact (barbell_leaf_lapMatrix_mulVec hn (r := k.1 - 2) (by omega)).1.2
    · obtain ⟨hv, _, hl⟩ := barbellEigen_eq_right hk
      rw [hv, hl]
      exact (barbell_leaf_lapMatrix_mulVec hn (r := k.1 - n) (by omega)).2.2
    · obtain ⟨hv, _, hl⟩ := barbellEigen_eq_sym hn hk
      rw [hv, hl, mulVec_smul, hsym_G, smul_comm]
    · obtain ⟨hv, _, hl⟩ := barbellEigen_eq_top hn hk
      rw [hv, hl, mulVec_smul, (hodd_ev _ hβ_sq).2, smul_comm]
  · have hle : k₁.1 ≤ k₂.1 := Fin.le_iff_val_le_val.mp hk
    simp only [barbellEigenval_def]
    split_ifs <;> first | omega | linarith
  · ext v; simp [(barbellEigen_eq_zero (k := ⟨0, by omega⟩) rfl).1, Nat.cast_mul, Nat.cast_ofNat]

/-- **Eigenbasis independence of $\mathrm{Sp}_{B_{n,n}}(2)$ (`2 ≤ n`)**: since
`lam ⟨1, _⟩ = 1 + barbellAlpha n < n = lam ⟨2, _⟩`,
`isospectralLaplacianSet (barbellGraph n) (unitEdgeWeight (barbellGraph n)) lam phi 2` is
independent of the choice of Laplacian eigenbasis `(lam, phi)`. -/
theorem isospectralLaplacianSet_barbellGraph_two_eq {n : ℕ} (hn : 2 ≤ n)
    {lam₁ lam₂ : Fin (2 * n) → ℝ} {phi₁ phi₂ : Fin (2 * n) → Fin n ⊕ Fin n → ℝ}
    (hBasis₁ : IsLaplacianEigenbasis (barbellGraph n) (unitEdgeWeight (barbellGraph n)) lam₁ phi₁)
    (hBasis₂ : IsLaplacianEigenbasis (barbellGraph n) (unitEdgeWeight (barbellGraph n)) lam₂ phi₂) :
    isospectralLaplacianSet (barbellGraph n) (unitEdgeWeight (barbellGraph n)) lam₁ phi₁ 2 =
      isospectralLaplacianSet (barbellGraph n) (unitEdgeWeight (barbellGraph n)) lam₂ phi₂ 2 := by
  have hB := isLaplacianEigenbasis_barbellGraph hn
  have hlam₁ : lam₁ = barbellEigenval n := hBasis₁.isOrderedEigenbasis.lam_eq hB.isOrderedEigenbasis
  obtain ⟨_, hα_lt, _⟩ := barbellAlpha_bounds_and_barbellBeta_gt hn
  have hnR : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hlt : barbellEigenval n ⟨1, by omega⟩ < barbellEigenval n ⟨2, by omega⟩ := by
    simp only [barbellEigenval_def, one_ne_zero, ↓reduceIte, OfNat.ofNat_ne_zero,
      show ¬((2 : ℕ) = 1) by decide, show 2 < 2 * n - 1 by omega]
    linarith
  exact isospectralLaplacianSet_eq_of_lam_lt hBasis₁ hBasis₂ (by omega) (by omega) (hlam₁ ▸ hlt)

end BarbellSpectrum

/-! ### Barbell $2$-Sparsifier Corollary via the General Spanning-Tree Principle -/

section BarbellSparsifier

private lemma barbellEigenvec_const_off_doubleStar (n : ℕ) :
    ∀ u v : Fin n ⊕ Fin n, (barbellGraph n).Adj u v →
      (barbellDoubleStar n).Adj u v ∨
        ∀ i : Fin (2 * n), i.1 < 2 → barbellEigenvec n i u = barbellEigenvec n i v := by
  intro u v hadj
  rcases u with a | a <;> rcases v with b | b
  · by_cases hhub : a.1 = n - 1 ∨ b.1 = n - 1
    · exact Or.inl ⟨hadj, hhub⟩
    · push Not at hhub; refine Or.inr fun i hi ↦ ?_
      rcases i with ⟨_ | _ | iv, _⟩
      · simp [barbellEigenvec_def]
      · simp [barbellEigenvec_def, hhub.1, hhub.2]
      · simp at hi
  · exact Or.inl hadj
  · exact Or.inl hadj
  · by_cases hhub : a.1 = 0 ∨ b.1 = 0
    · exact Or.inl ⟨hadj, hhub⟩
    · push Not at hhub; refine Or.inr fun i hi ↦ ?_
      rcases i with ⟨_ | _ | iv, _⟩
      · simp [barbellEigenvec_def]
      · simp [barbellEigenvec_def, hhub.1, hhub.2]
      · simp at hi

/-- For `2 ≤ n` and **every** Laplacian eigenbasis `(lam, phi)` of `barbellGraph n`, the
double-star spanning tree `(barbellDoubleStar n, unitEdgeWeight _)` is `2`-isospectral to
`(barbellGraph n, unitEdgeWeight _)` (derived directly from the general spanning-tree principle). -/
theorem isKIsospectralSubgraph_barbellDoubleStar {n : ℕ} (hn : 2 ≤ n)
    {lam : Fin (2 * n) → ℝ} {phi : Fin (2 * n) → Fin n ⊕ Fin n → ℝ}
    (hBasis : IsLaplacianEigenbasis (barbellGraph n) (unitEdgeWeight (barbellGraph n)) lam phi) :
    IsKIsospectralSubgraph (barbellGraph n) (unitEdgeWeight (barbellGraph n)) lam phi 2
      (barbellDoubleStar n) (unitEdgeWeight (barbellDoubleStar n)) := by
  have hTG := barbellDoubleStar_le_barbellGraph n
  have hBasisT : IsLaplacianEigenbasis (barbellDoubleStar n)
      (restrictEdgeWeight (barbellDoubleStar n) (unitEdgeWeight (barbellGraph n)))
      (barbellDoubleStarEigenval n) (barbellEigenvec n) := by
    rw [restrictEdgeWeight_unitEdgeWeight_of_le hTG]
    exact isLaplacianEigenbasis_barbellDoubleStar hn
  obtain ⟨lamG, phiG, hBasisG, _, hIsoG⟩ :=
    exists_isLaplacianEigenbasis_and_isKIsospectralSubgraph_of_isTree
      (isPosEdgeWeight_unitEdgeWeight (barbellGraph n)) hTG hBasisT (k := 2) (by omega)
      (barbellEigenvec_const_off_doubleStar n)
  rw [restrictEdgeWeight_unitEdgeWeight_of_le hTG] at hIsoG
  have hSetEq := isospectralLaplacianSet_barbellGraph_two_eq hn hBasis hBasisG
  rw [← weightedLapMatrix_mem_isospectralLaplacianSet_iff (isPosEdgeWeight_unitEdgeWeight _),
    hSetEq, weightedLapMatrix_mem_isospectralLaplacianSet_iff (isPosEdgeWeight_unitEdgeWeight _)]
  exact hIsoG

/-- **Barbell spanning-tree $2$-sparsifier corollary (`3 ≤ n`)**: for `3 ≤ n`, `barbellDoubleStar n`
is a spanning tree and, for **every** Laplacian eigenbasis `(lam, phi)` of `barbellGraph n`,
`(barbellDoubleStar n, unitEdgeWeight (barbellDoubleStar n))` is a $2$-sparsifier of
`(barbellGraph n, unitEdgeWeight (barbellGraph n))` via the general spanning-tree sparsification
principle. -/
theorem isKSparsifier_barbellDoubleStar {n : ℕ} (hn : 3 ≤ n)
    {lam : Fin (2 * n) → ℝ} {phi : Fin (2 * n) → Fin n ⊕ Fin n → ℝ}
    (hBasis : IsLaplacianEigenbasis (barbellGraph n) (unitEdgeWeight (barbellGraph n)) lam phi) :
    (barbellDoubleStar n).IsTree ∧
      IsKSparsifier (barbellGraph n) (unitEdgeWeight (barbellGraph n)) lam phi 2
        (barbellDoubleStar n) (unitEdgeWeight (barbellDoubleStar n)) := by
  have hTG := barbellDoubleStar_le_barbellGraph n
  have hTree := isTree_barbellDoubleStar (n := n) (by omega)
  have hnTree : ¬(barbellGraph n).IsTree :=
    (lt_iff_not_isTree_of_le_of_isTree hTG hTree).mp (barbellDoubleStar_lt_barbellGraph_iff.mpr hn)
  have hBasisT : IsLaplacianEigenbasis (barbellDoubleStar n)
      (restrictEdgeWeight (barbellDoubleStar n) (unitEdgeWeight (barbellGraph n)))
      (barbellDoubleStarEigenval n) (barbellEigenvec n) := by
    rw [restrictEdgeWeight_unitEdgeWeight_of_le hTG]
    exact isLaplacianEigenbasis_barbellDoubleStar (by omega)
  obtain ⟨_, lamG, phiG, hBasisG, _, hSpG⟩ :=
    exists_isLaplacianEigenbasis_and_isKSparsifier_of_isTree hnTree
      (isPosEdgeWeight_unitEdgeWeight (barbellGraph n)) hTG hTree hBasisT (k := 2) (by omega)
      (barbellEigenvec_const_off_doubleStar n)
  rw [restrictEdgeWeight_unitEdgeWeight_of_le hTG] at hSpG
  have hSetEq := isospectralLaplacianSet_barbellGraph_two_eq (by omega) hBasis hBasisG
  refine ⟨hTree, hSpG.lt, ?_⟩
  rw [← weightedLapMatrix_mem_isospectralLaplacianSet_iff (isPosEdgeWeight_unitEdgeWeight _),
    hSetEq, weightedLapMatrix_mem_isospectralLaplacianSet_iff (isPosEdgeWeight_unitEdgeWeight _)]
  exact hSpG.isKIsospectralSubgraph

/-- **Boundary counterexample at `n = 2`**: `barbellGraph 2` is connected on `4` vertices and
coincides with `barbellDoubleStar 2` (so `(barbellGraph 2).IsTree` holds), yet admits no
$2$-sparsifiers for any Laplacian eigenbasis `(lam, phi)`. -/
theorem counterexample_barbellGraph_two :
    (barbellGraph 2).Connected ∧
      barbellDoubleStar 2 = barbellGraph 2 ∧
      (barbellGraph 2).IsTree ∧
      ∀ {lam : Fin (2 * 2) → ℝ} {phi : Fin (2 * 2) → Fin 2 ⊕ Fin 2 → ℝ},
        IsLaplacianEigenbasis (barbellGraph 2) (unitEdgeWeight (barbellGraph 2)) lam phi →
        ∀ (H : SimpleGraph (Fin 2 ⊕ Fin 2)) (w' : (Fin 2 ⊕ Fin 2) → (Fin 2 ⊕ Fin 2) → ℝ),
          ¬IsKSparsifier (barbellGraph 2) (unitEdgeWeight (barbellGraph 2)) lam phi 2 H w' := by
  have heq := barbellDoubleStar_eq_barbellGraph_of_le_two (le_rfl : 2 ≤ 2)
  have hTree : (barbellGraph 2).IsTree := heq ▸ isTree_barbellDoubleStar (by omega)
  exact ⟨connected_barbellGraph (by omega), heq, hTree, fun hBasis _ _ ↦
    not_isKSparsifier_of_isTree hTree (isPosEdgeWeight_unitEdgeWeight _) hBasis le_rfl⟩

end BarbellSparsifier

end Papers.arxiv_2306_06204
