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

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Papers.arxiv_2306_06204.Defs

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Spectral Rigidity of the Hypercube Graph $Q_d$ at $k = d + 1$

This module formalizes the Walsh–Hadamard spectral theory of the binary hypercube graph
`SimpleGraph.hypercubeGraph d` ($Q_d$ on `Fin d → Bool`) and proves its $(d + 1)$-isospectral
rigidity in `Papers.«arxiv-2306.06204»` under standard Lean axioms:

1. **Walsh–Hadamard eigenfunctions and first two eigenspaces**:
   Normalized Walsh characters `hypercubeWalsh`, single-coordinate bitmasks `hypercubeSingle`,
   exact Laplacian eigenpair equations with eigenvalues `2 * #{i | s i}`, Walsh orthonormality,
   ordered Laplacian eigenbases (`exists_walsh_isLaplacianEigenbasis`), exact low eigenvalues
   `0` (multiplicity `1`) and `2` (multiplicity `d`) with gap `2 < 4` for `2 ≤ d`
   (`IsLaplacianEigenbasis.hypercubeGraph_eigenvalues`), and basis-independent characterization
   of `lowEigenSpan phi (d + 1)` (`IsLaplacianEigenbasis.lowEigenSpan_hypercubeGraph_eq`).
2. **Rayleigh–Ritz spectral rigidity of $Q_d$ (`eq_hypercubeGraph_of_isKIsospectralSubgraph`,
   `not_isKSparsifier_hypercubeGraph`, `isospectralLaplacianSet_hypercubeGraph_eq_singleton`)**:
   Every $(d + 1)$-isospectral subgraph `(H, w')` of `(hypercubeGraph d, unitEdgeWeight _)`
   satisfies `H = hypercubeGraph d` and `w' = unitEdgeWeight (hypercubeGraph d)`; hence $Q_d$
   admits no $(d + 1)$-sparsifier for any choice of Laplacian eigenbasis.

## Main declarations

- `hypercubeWalsh`, `hypercubeSingle`,
  `weightedLapMatrix_hypercubeGraph_mulVec_hypercubeWalsh`,
  `lapMatrix_hypercubeGraph_mulVec_hypercubeWalsh`, `dotProduct_hypercubeWalsh`
- `exists_walsh_isLaplacianEigenbasis`, `IsLaplacianEigenbasis.hypercubeGraph_eigenvalues`,
  `IsLaplacianEigenbasis.lowEigenSpan_hypercubeGraph_eq`
- `eq_hypercubeGraph_of_isKIsospectralSubgraph`, `not_isKSparsifier_hypercubeGraph`,
  `isospectralLaplacianSet_hypercubeGraph_eq_singleton`,
  `isospectralLaplacianSet_hypercubeGraph_eq`

## Source correspondence

`main.tex` (`arXiv:2306.06204`):
- `\label{thm:cube}` (`main.tex:776–778`, proof `\label{pf:cube}`, `main.tex:1377–1452`):
  `hypercubeWalsh`, `weightedLapMatrix_hypercubeGraph_mulVec_hypercubeWalsh`,
  `dotProduct_hypercubeWalsh`, `IsLaplacianEigenbasis.lowEigenSpan_hypercubeGraph_eq`,
  `eq_hypercubeGraph_of_isKIsospectralSubgraph`, `not_isKSparsifier_hypercubeGraph`,
  `isospectralLaplacianSet_hypercubeGraph_eq_singleton`.
-/

@[expose] public section

namespace Papers.arxiv_2306_06204

open Matrix SimpleGraph
open scoped BigOperators Matrix

/-! ### Walsh–Hadamard Characters and Hypercube Laplacian Spectrum -/

section WalshHadamard

/-- Normalized Walsh–Hadamard character $\phi_s(v) = 2^{-d/2} (-1)^{|\{i : s_i \wedge v_i\}|}$ on
vertices `Fin d → Bool` of `hypercubeGraph d`. -/
noncomputable def hypercubeWalsh {d : ℕ} (s v : Fin d → Bool) : ℝ :=
  (1 / Real.sqrt ((2 : ℝ) ^ d)) *
    (-1 : ℝ) ^ (Finset.univ.filter fun i : Fin d ↦ s i && v i).card

/-- Definitional expansion of `hypercubeWalsh`. -/
theorem hypercubeWalsh_def {d : ℕ} (s : Fin d → Bool) :
    hypercubeWalsh s = fun v ↦ (1 / Real.sqrt ((2 : ℝ) ^ d)) *
      (-1 : ℝ) ^ (Finset.univ.filter fun i : Fin d ↦ s i && v i).card := rfl

@[simp, grind =] theorem hypercubeWalsh_apply {d : ℕ} (s v : Fin d → Bool) :
    hypercubeWalsh s v = (1 / Real.sqrt ((2 : ℝ) ^ d)) *
      (-1 : ℝ) ^ (Finset.univ.filter fun i : Fin d ↦ s i && v i).card := rfl

/-- At `s = fun _ ↦ false`, `hypercubeWalsh` is the constant vector `2^{-d/2}`. -/
theorem hypercubeWalsh_false {d : ℕ} (v : Fin d → Bool) :
    hypercubeWalsh (fun _ : Fin d ↦ false) v = 1 / Real.sqrt ((2 : ℝ) ^ d) := by
  simp [hypercubeWalsh_apply]

/-- Single-coordinate bitmask `e_i : Fin d → Bool` equal to `true` at `i` and `false` elsewhere. -/
def hypercubeSingle {d : ℕ} (i : Fin d) : Fin d → Bool :=
  Function.update (fun _ : Fin d ↦ false) i true

/-- Definitional expansion of `hypercubeSingle`. -/
theorem hypercubeSingle_def {d : ℕ} (i : Fin d) :
    hypercubeSingle i = Function.update (fun _ : Fin d ↦ false) i true := rfl

@[simp, grind =] theorem hypercubeSingle_self {d : ℕ} (i : Fin d) :
    hypercubeSingle i i = true := by simp [hypercubeSingle]

/-- Off-coordinate evaluation of `hypercubeSingle`. -/
theorem hypercubeSingle_of_ne {d : ℕ} {i j : Fin d} (hij : j ≠ i) :
    hypercubeSingle i j = false := by simp [hypercubeSingle, hij]

/-- Pointwise evaluation of `hypercubeWalsh (hypercubeSingle i)`. -/
theorem hypercubeWalsh_single_apply {d : ℕ} (i : Fin d) (v : Fin d → Bool) :
    hypercubeWalsh (hypercubeSingle i) v =
      (1 / Real.sqrt ((2 : ℝ) ^ d)) * if v i then -1 else 1 := by
  rw [hypercubeWalsh_apply]
  congr 1
  cases hvi : v i
  · rw [show (Finset.univ.filter fun j : Fin d ↦ hypercubeSingle i j && v j) = ∅ by
      ext j; by_cases hji : j = i <;> simp [hypercubeSingle, hji, hvi]]
    simp
  · rw [show (Finset.univ.filter fun j : Fin d ↦ hypercubeSingle i j && v j) = {i} by
      ext j; by_cases hji : j = i <;> simp [hypercubeSingle, hji, hvi]]
    simp

private lemma filter_hypercubeSingle_eq {d : ℕ} (i : Fin d) :
    (Finset.univ.filter fun j : Fin d ↦ hypercubeSingle i j) = {i} := by
  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  by_cases hji : j = i
  · subst hji; simp [hypercubeSingle]
  · simp [hypercubeSingle_of_ne hji, hji]

private def walshSign {d : ℕ} (s v : Fin d → Bool) : ℝ :=
  (-1 : ℝ) ^ (Finset.univ.filter fun i : Fin d ↦ s i && v i).card

private lemma walshSign_eq_prod {d : ℕ} (s v : Fin d → Bool) :
    walshSign s v = ∏ i : Fin d, if s i && v i then (-1 : ℝ) else 1 := by
  simp only [walshSign, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]

private lemma walshSign_update_not {d : ℕ} (s v : Fin d → Bool) (i : Fin d) :
    walshSign s (Function.update v i (!v i)) =
      if s i then -walshSign s v else walshSign s v := by
  rw [walshSign_eq_prod, walshSign_eq_prod,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ
      (fun j : Fin d ↦ if s j && v j then (-1 : ℝ) else 1) (Finset.mem_univ i)]
  have hrest : (∏ j ∈ Finset.univ.erase i,
        if s j && Function.update v i (!v i) j then (-1 : ℝ) else 1) =
      ∏ j ∈ Finset.univ.erase i, if s j && v j then (-1 : ℝ) else 1 :=
    Finset.prod_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
  rw [hrest]
  cases s i <;> cases v i <;> simp

/-- Action of `(hypercubeGraph d).weightedLapMatrix (unitEdgeWeight (hypercubeGraph d))` on
`hypercubeWalsh s`: eigenvalue `2 * #{i | s i}`. -/
theorem weightedLapMatrix_hypercubeGraph_mulVec_hypercubeWalsh {d : ℕ} (s : Fin d → Bool) :
    (hypercubeGraph d).weightedLapMatrix (unitEdgeWeight (hypercubeGraph d)) *ᵥ hypercubeWalsh s =
      (2 * ((Finset.univ.filter fun i : Fin d ↦ s i).card : ℝ)) • hypercubeWalsh s := by
  let _ : DecidableRel (hypercubeGraph d).Adj := Classical.decRel _
  ext v
  rw [weightedLapMatrix_mulVec_apply (hypercubeGraph d)
    (isPosEdgeWeight_unitEdgeWeight _).symm (hypercubeWalsh s) v]
  let emb : Fin d ↪ (Fin d → Bool) :=
    ⟨fun i ↦ Function.update v i (!v i), fun i j hij ↦ by
      by_contra hne
      have hi : Function.update v i (!v i) i = Function.update v j (!v j) i := congrFun hij i
      rw [Function.update_self, Function.update_of_ne hne] at hi
      exact Bool.not_ne_self (v i) hi⟩
  have himg : (Finset.univ.filter fun w : Fin d → Bool ↦ (hypercubeGraph d).Adj v w) =
      Finset.univ.map emb := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      hypercubeGraph_adj_iff_exists_update_not, Finset.mem_map, emb]
    exact ⟨fun ⟨i, hw⟩ ↦ ⟨i, hw.symm⟩, fun ⟨i, hw⟩ ↦ ⟨i, hw.symm⟩⟩
  have hsum_adj : (∑ w : Fin d → Bool,
      if (hypercubeGraph d).Adj v w then
        unitEdgeWeight (hypercubeGraph d) v w * (hypercubeWalsh s v - hypercubeWalsh s w)
      else 0) = ∑ i : Fin d, (hypercubeWalsh s v - hypercubeWalsh s (emb i)) := by
    rw [← Finset.sum_filter]
    have hcongr : (∑ w ∈ Finset.univ.filter (fun w ↦ (hypercubeGraph d).Adj v w),
        unitEdgeWeight (hypercubeGraph d) v w * (hypercubeWalsh s v - hypercubeWalsh s w)) =
        ∑ w ∈ Finset.univ.filter (fun w ↦ (hypercubeGraph d).Adj v w),
          (hypercubeWalsh s v - hypercubeWalsh s w) :=
      Finset.sum_congr rfl fun w hw ↦ by
        rw [unitEdgeWeight_of_adj _ (Finset.mem_filter.mp hw).2, one_mul]
    rw [hcongr, himg, Finset.sum_map]
  rw [hsum_adj]
  have hterm : ∀ i : Fin d, hypercubeWalsh s v - hypercubeWalsh s (emb i) =
      if s i then 2 * hypercubeWalsh s v else 0 := fun i ↦ by
    change (1 / Real.sqrt ((2 : ℝ) ^ d)) * walshSign s v -
        (1 / Real.sqrt ((2 : ℝ) ^ d)) * walshSign s (Function.update v i (!v i)) =
      if s i then 2 * ((1 / Real.sqrt ((2 : ℝ) ^ d)) * walshSign s v) else 0
    rw [walshSign_update_not]
    cases s i <;> simp; ring
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul,
    Pi.smul_apply, smul_eq_mul]
  ring

/-- `SimpleGraph.lapMatrix` form of `weightedLapMatrix_hypercubeGraph_mulVec_hypercubeWalsh`. -/
theorem lapMatrix_hypercubeGraph_mulVec_hypercubeWalsh {d : ℕ}
    [DecidableRel (hypercubeGraph d).Adj] (s : Fin d → Bool) :
    (hypercubeGraph d).lapMatrix ℝ *ᵥ hypercubeWalsh s =
      (2 * ((Finset.univ.filter fun i : Fin d ↦ s i).card : ℝ)) • hypercubeWalsh s := by
  rw [← weightedLapMatrix_unitEdgeWeight (hypercubeGraph d)]
  exact weightedLapMatrix_hypercubeGraph_mulVec_hypercubeWalsh s

/-- Orthonormality of the Walsh–Hadamard characters on `Fin d → Bool`. -/
theorem dotProduct_hypercubeWalsh {d : ℕ} (s t : Fin d → Bool) :
    hypercubeWalsh s ⬝ᵥ hypercubeWalsh t = if s = t then 1 else 0 := by
  have hprod_sum : (∑ v : Fin d → Bool, walshSign s v * walshSign t v) =
      ∏ i : Fin d, if s i = t i then (2 : ℝ) else 0 := by
    have h1 : ∀ v : Fin d → Bool, walshSign s v * walshSign t v =
        ∏ i : Fin d, ((if s i && v i then (-1 : ℝ) else 1) *
          (if t i && v i then (-1 : ℝ) else 1)) := fun v ↦ by
      rw [walshSign_eq_prod, walshSign_eq_prod, ← Finset.prod_mul_distrib]
    simp_rw [h1]
    rw [← Fintype.prod_sum (fun (i : Fin d) (b : Bool) ↦
      (if s i && b then (-1 : ℝ) else 1) * (if t i && b then (-1 : ℝ) else 1))]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_bool]
    cases s i <;> cases t i <;> norm_num
  have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  have hdot : hypercubeWalsh s ⬝ᵥ hypercubeWalsh t =
      (1 / (2 : ℝ) ^ d) * ∑ v : Fin d → Bool, walshSign s v * walshSign t v := by
    simp only [dotProduct, hypercubeWalsh_apply]
    have hsq : Real.sqrt ((2 : ℝ) ^ d) * Real.sqrt ((2 : ℝ) ^ d) = (2 : ℝ) ^ d :=
      Real.mul_self_sqrt h2d_pos.le
    have hpull : ∀ v : Fin d → Bool,
        (1 / Real.sqrt ((2 : ℝ) ^ d) *
            (-1 : ℝ) ^ (Finset.univ.filter fun i : Fin d ↦ s i && v i).card) *
          (1 / Real.sqrt ((2 : ℝ) ^ d) *
            (-1 : ℝ) ^ (Finset.univ.filter fun i : Fin d ↦ t i && v i).card) =
        (1 / (2 : ℝ) ^ d) * (walshSign s v * walshSign t v) := fun v ↦ by
      calc (1 / Real.sqrt ((2 : ℝ) ^ d) *
              (-1 : ℝ) ^ (Finset.univ.filter fun i : Fin d ↦ s i && v i).card) *
            (1 / Real.sqrt ((2 : ℝ) ^ d) *
              (-1 : ℝ) ^ (Finset.univ.filter fun i : Fin d ↦ t i && v i).card)
          = (1 / Real.sqrt ((2 : ℝ) ^ d) * (1 / Real.sqrt ((2 : ℝ) ^ d))) *
              (walshSign s v * walshSign t v) := by dsimp only [walshSign]; ring
        _ = (1 / (2 : ℝ) ^ d) * (walshSign s v * walshSign t v) := by
            rw [one_div_mul_one_div, hsq]
    simp_rw [hpull, ← Finset.mul_sum]
  rw [hdot, hprod_sum]
  by_cases hst : s = t
  · subst hst
    simp only [↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact one_div_mul_cancel h2d_pos.ne'
  · simp only [hst, ↓reduceIte]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hst
    rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀]), mul_zero]

private def hammingWt {d : ℕ} (s : Fin d → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin d ↦ s i).card

private lemma card_hammingWt_eq_zero (d : ℕ) :
    (Finset.univ.filter fun s : Fin d → Bool ↦ hammingWt s = 0).card = 1 := by
  have heq : (Finset.univ.filter fun s : Fin d → Bool ↦ hammingWt s = 0) =
      {fun _ ↦ false} := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      hammingWt, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact ⟨fun h ↦ funext fun i ↦ Bool.eq_false_iff.mpr fun ht ↦ h trivial ht,
      fun h _ ↦ by simp [h]⟩
  rw [heq, Finset.card_singleton]

private lemma card_hammingWt_eq_one (d : ℕ) :
    (Finset.univ.filter fun s : Fin d → Bool ↦ hammingWt s = 1).card = d := by
  let emb : Fin d ↪ (Fin d → Bool) := ⟨hypercubeSingle, fun i j hij ↦ by
    by_contra hne
    have hi : hypercubeSingle i i = hypercubeSingle j i := congrFun hij i
    rw [hypercubeSingle_self, hypercubeSingle_of_ne hne] at hi
    cases hi⟩
  have heq : (Finset.univ.filter fun s : Fin d → Bool ↦ hammingWt s = 1) =
      Finset.univ.map emb := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hammingWt, Finset.card_eq_one,
      Finset.mem_map]
    refine ⟨fun ⟨i, hi⟩ ↦ ⟨i, funext fun j ↦ ?_⟩, fun ⟨i, hs⟩ ↦ ⟨i, ?_⟩⟩
    · change hypercubeSingle i j = s j
      have hmem : (s j = true) ↔ j = i := by simpa using Finset.ext_iff.mp hi j
      by_cases hji : j = i
      · subst hji; rw [hypercubeSingle_self, (hmem.mpr rfl).symm]
      · rw [hypercubeSingle_of_ne hji, (Bool.eq_false_iff.mpr (mt hmem.mp hji)).symm]
    · subst hs; exact filter_hypercubeSingle_eq i
  rw [heq, Finset.card_map, Finset.card_fin]

private lemma monotone_fin_threshold_iff {N : ℕ} {g : Fin N → ℕ} (hg : Monotone g)
    (t K : ℕ) (hK : K ≤ N) (hcard : (Finset.univ.filter fun i : Fin N ↦ g i ≤ t).card = K)
    (i : Fin N) : g i ≤ t ↔ i.1 < K := by
  let A := Finset.univ.filter fun j : Fin N ↦ g j ≤ t
  let B := Finset.univ.filter fun j : Fin N ↦ j.1 < K
  have hAcard : A.card = K := hcard
  have hBcard : B.card = K := by
    have heq : B = Finset.univ.map ⟨fun j : Fin K ↦ ⟨j.1, Nat.lt_of_lt_of_le j.2 hK⟩,
        fun j₁ j₂ h ↦ Fin.ext (Fin.mk.inj h)⟩ := by
      ext j; simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, rfl⟩, fun ⟨k, hk⟩ ↦ hk ▸ k.2⟩
    rw [heq, Finset.card_map, Finset.card_fin]
  have hAB : A = B := by
    by_contra hne
    have hnot_sub : ¬A ⊆ B := fun hsub ↦
      hne (Finset.eq_of_subset_of_card_le hsub (by omega))
    have hnot_sup : ¬B ⊆ A := fun hsub ↦
      hne (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    obtain ⟨j, hjA, hjB⟩ := Finset.not_subset.mp hnot_sub
    obtain ⟨k, hkB, hkA⟩ := Finset.not_subset.mp hnot_sup
    have hj_ge : K ≤ j.1 := not_lt.mp (by simpa [B] using hjB)
    have hk_lt : k.1 < K := (Finset.mem_filter.mp hkB).2
    have hkj : k ≤ j := Fin.mk_le_mk.mpr (by omega)
    have hgk : g k ≤ t := le_trans (hg hkj) (Finset.mem_filter.mp hjA).2
    exact hkA (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hgk⟩)
  simpa [A, B] using Finset.ext_iff.mp hAB i

/-- Existence of an ordered Walsh–Hadamard `IsLaplacianEigenbasis` of `hypercubeGraph d`. -/
theorem exists_walsh_isLaplacianEigenbasis (d : ℕ) :
    ∃ (lam : Fin (2 ^ d) → ℝ) (phi : Fin (2 ^ d) → (Fin d → Bool) → ℝ)
      (e : Fin (2 ^ d) ≃ (Fin d → Bool)),
      IsLaplacianEigenbasis (hypercubeGraph d) (unitEdgeWeight (hypercubeGraph d)) lam phi ∧
      Monotone (fun i ↦ (Finset.univ.filter fun j : Fin d ↦ e i j).card) ∧
      (∀ i, lam i = 2 * ((Finset.univ.filter fun j : Fin d ↦ e i j).card : ℝ)) ∧
      (∀ i, phi i = hypercubeWalsh (e i)) := by
  have hcard : Fintype.card (Fin d → Bool) = 2 ^ d := by simp
  let e₀ : Fin (2 ^ d) ≃ (Fin d → Bool) := Fintype.equivOfCardEq (by simp)
  let σ : Equiv.Perm (Fin (2 ^ d)) := Tuple.sort (fun i ↦ hammingWt (e₀ i))
  let e : Fin (2 ^ d) ≃ (Fin d → Bool) := σ.trans e₀
  have hmono_wt : Monotone (fun i ↦ hammingWt (e i)) :=
    fun i j hij ↦ Tuple.monotone_sort (fun k ↦ hammingWt (e₀ k)) hij
  let lam : Fin (2 ^ d) → ℝ := fun i ↦ 2 * (hammingWt (e i) : ℝ)
  let phi : Fin (2 ^ d) → (Fin d → Bool) → ℝ := fun i ↦ hypercubeWalsh (e i)
  have hOrdered : IsOrderedEigenbasis
      ((hypercubeGraph d).weightedLapMatrix (unitEdgeWeight (hypercubeGraph d))) lam phi := by
    refine ⟨hcard, fun i j ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · rw [dotProduct_hypercubeWalsh]; simp [e.injective.eq_iff]
    · exact weightedLapMatrix_hypercubeGraph_mulVec_hypercubeWalsh (e i)
    · exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hmono_wt hij)) zero_le_two
  have he0 : ∀ h0 : 0 < 2 ^ d, e ⟨0, h0⟩ = fun _ ↦ false := fun h0 ↦ by
    have hle : hammingWt (e ⟨0, h0⟩) ≤ hammingWt (e (e.symm (fun _ ↦ false))) :=
      hmono_wt (Fin.mk_le_mk.mpr (Nat.zero_le _))
    rw [e.apply_symm_apply] at hle
    have hwf : hammingWt (fun _ : Fin d ↦ false) = 0 := by simp [hammingWt]
    rw [hwf] at hle
    have hz : hammingWt (e ⟨0, h0⟩) = 0 := Nat.eq_zero_of_le_zero hle
    simp only [hammingWt, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hz
    exact funext fun j ↦ Bool.eq_false_iff.mpr (fun ht ↦ hz (Finset.mem_univ j) ht)
  refine ⟨lam, phi, e, ⟨hOrdered, fun h0 ↦ ⟨?_, ?_⟩⟩, hmono_wt, fun _ ↦ rfl, fun _ ↦ rfl⟩
  · change 2 * (hammingWt (e ⟨0, h0⟩) : ℝ) = 0
    rw [he0 h0]; simp [hammingWt]
  · change hypercubeWalsh (e ⟨0, h0⟩) = _
    ext v; rw [he0 h0, hypercubeWalsh_false]; norm_cast

private lemma d_add_one_le_two_pow : ∀ d : ℕ, d + 1 ≤ 2 ^ d
  | 0 => by decide
  | d + 1 => by
    have ih := d_add_one_le_two_pow d
    have hpos : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
    calc d + 1 + 1 ≤ 2 ^ d + 2 ^ d := by omega
      _ = 2 ^ (d + 1) := by ring

private lemma d_add_two_le_two_pow {d : ℕ} (hd : 2 ≤ d) : d + 2 ≤ 2 ^ d := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  induction m with
  | zero => decide
  | succ m ih =>
    have hm := ih (by omega)
    have hpos : 2 ≤ 2 ^ (m + 2) := by
      calc 2 = 2 ^ 1 := by ring
        _ ≤ 2 ^ (m + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    calc m + 1 + 2 + 2 ≤ 2 ^ (m + 2) + 2 ^ (m + 2) := by omega
      _ = 2 ^ (m + 1 + 2) := by ring

/-- Ordered Laplacian eigenvalues of `hypercubeGraph d` for any `IsLaplacianEigenbasis`:
`0` at index `0`, `2` on `1 ≤ i.1 < d + 1`, at least `4` for `d + 1 ≤ i.1`, and `lam ⟨d + 1, _⟩ = 4`
whenever `2 ≤ d`. -/
theorem IsLaplacianEigenbasis.hypercubeGraph_eigenvalues {d n : ℕ}
    {lam : Fin n → ℝ} {phi : Fin n → (Fin d → Bool) → ℝ}
    (hBasis : IsLaplacianEigenbasis (hypercubeGraph d) (unitEdgeWeight (hypercubeGraph d))
      lam phi) :
    n = 2 ^ d ∧
      (∀ h0 : 0 < n, lam ⟨0, h0⟩ = 0) ∧
      (∀ i : Fin n, 1 ≤ i.1 → i.1 < d + 1 → lam i = 2) ∧
      (∀ i : Fin n, d + 1 ≤ i.1 → 4 ≤ lam i) ∧
      (∀ (_hd : 2 ≤ d) (hbound : d + 1 < n), lam ⟨d + 1, hbound⟩ = 4) := by
  have hn : n = 2 ^ d := by have := hBasis.card_eq; simpa using this.symm
  subst hn
  obtain ⟨lam₀, phi₀, e, hBasis₀, hmono_wt, hlam₀, _⟩ := exists_walsh_isLaplacianEigenbasis d
  have hlam_eq : lam = lam₀ := hBasis.isOrderedEigenbasis.lam_eq hBasis₀.isOrderedEigenbasis
  have hcard_le0 : (Finset.univ.filter fun i : Fin (2 ^ d) ↦ hammingWt (e i) ≤ 0).card = 1 := by
    have hbij : (Finset.univ.filter fun i : Fin (2 ^ d) ↦ hammingWt (e i) ≤ 0).card =
        (Finset.univ.filter fun s : Fin d → Bool ↦ hammingWt s = 0).card := by
      rw [← Fintype.card_coe, ← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.subtypeEquiv e fun i ↦ by simp)
    rw [hbij, card_hammingWt_eq_zero]
  have hcard_le1 : (Finset.univ.filter fun i : Fin (2 ^ d) ↦ hammingWt (e i) ≤ 1).card =
      d + 1 := by
    have hbij : (Finset.univ.filter fun i : Fin (2 ^ d) ↦ hammingWt (e i) ≤ 1).card =
        (Finset.univ.filter fun s : Fin d → Bool ↦ hammingWt s ≤ 1).card := by
      rw [← Fintype.card_coe, ← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.subtypeEquiv e fun i ↦ by simp)
    have hpart : (Finset.univ.filter fun s : Fin d → Bool ↦ hammingWt s ≤ 1) =
        (Finset.univ.filter fun s ↦ hammingWt s = 0) ∪
          (Finset.univ.filter fun s ↦ hammingWt s = 1) := by
      ext s; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hdisj : Disjoint (Finset.univ.filter fun s : Fin d → Bool ↦ hammingWt s = 0)
        (Finset.univ.filter fun s ↦ hammingWt s = 1) :=
      Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦ by omega
    rw [hbij, hpart, Finset.card_union_of_disjoint hdisj, card_hammingWt_eq_zero,
      card_hammingWt_eq_one, add_comm]
  have hiff0 := monotone_fin_threshold_iff hmono_wt 0 1 (Nat.one_le_pow d 2 (by decide)) hcard_le0
  have hiff1 := monotone_fin_threshold_iff hmono_wt 1 (d + 1) (d_add_one_le_two_pow d) hcard_le1
  refine ⟨rfl, fun h0 ↦ hBasis.lam_zero h0, fun i hi1 hi2 ↦ ?_, fun i hi ↦ ?_,
    fun _hd hbound ↦ ?_⟩
  · rw [congrFun hlam_eq i, hlam₀]
    have hle1 : hammingWt (e i) ≤ 1 := (hiff1 i).mpr hi2
    have hgt0 : ¬hammingWt (e i) ≤ 0 := mt (hiff0 i).mp (by omega)
    have hwt1 : hammingWt (e i) = 1 := by omega
    change 2 * (hammingWt (e i) : ℝ) = 2
    rw [hwt1]; norm_num
  · rw [congrFun hlam_eq i, hlam₀]
    have hgt1 : ¬hammingWt (e i) ≤ 1 := mt (hiff1 i).mp (by omega)
    have hge2 : (2 : ℝ) ≤ (hammingWt (e i) : ℝ) := Nat.ofNat_le_cast.mpr (by omega)
    change 4 ≤ 2 * (hammingWt (e i) : ℝ)
    linarith
  · rw [congrFun hlam_eq ⟨d + 1, hbound⟩, hlam₀]
    let s₂ : Fin d → Bool := fun j ↦ decide (j.1 < 2)
    have hwt_s₂ : hammingWt s₂ = 2 := by
      let emb2 : Fin 2 ↪ Fin d := ⟨fun k ↦ ⟨k.1, by omega⟩, fun k₁ k₂ h ↦ Fin.ext (Fin.mk.inj h)⟩
      have heq : (Finset.univ.filter fun j : Fin d ↦ s₂ j) = Finset.univ.map emb2 := by
        ext j; simp only [s₂, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
          Finset.mem_map, emb2]
        exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, rfl⟩, fun ⟨k, hk⟩ ↦ hk ▸ k.2⟩
      simp [hammingWt, heq]
    let idx₂ : Fin (2 ^ d) := e.symm s₂
    have hwt_idx₂ : hammingWt (e idx₂) = 2 := by simp [idx₂, hwt_s₂]
    have hidx₂_ge : d + 1 ≤ idx₂.1 := by
      by_contra hlt
      have hle1 : hammingWt (e idx₂) ≤ 1 := (hiff1 idx₂).mpr (Nat.lt_of_not_le hlt)
      omega
    have hle2 : hammingWt (e ⟨d + 1, hbound⟩) ≤ 2 := by
      have hmono := hmono_wt (show (⟨d + 1, hbound⟩ : Fin (2 ^ d)) ≤ idx₂ from
        Fin.mk_le_mk.mpr hidx₂_ge)
      change hammingWt (e ⟨d + 1, hbound⟩) ≤ hammingWt (e idx₂) at hmono
      omega
    have hgt1 : ¬hammingWt (e ⟨d + 1, hbound⟩) ≤ 1 := mt (hiff1 _).mp (by simp)
    have hwt2 : hammingWt (e ⟨d + 1, hbound⟩) = 2 := by omega
    change 2 * (hammingWt (e ⟨d + 1, hbound⟩) : ℝ) = 4
    rw [hwt2]; norm_num

private lemma dotProduct_mulVec_of_isSymm {α : Type*} [Fintype α] {M : Matrix α α ℝ}
    (hM : M.IsSymm) (u v : α → ℝ) : u ⬝ᵥ (M *ᵥ v) = (M *ᵥ u) ⬝ᵥ v := by
  have hT : u ⬝ᵥ (M *ᵥ v) = (Mᵀ *ᵥ u) ⬝ᵥ v := by
    simp only [dotProduct, mulVec, transpose_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hT, hM.eq]

/-- For **every** `d : ℕ` and **every** Laplacian eigenbasis `(lam, phi)` of `hypercubeGraph d`,
`lowEigenSpan phi (d + 1)` equals the span of `{1} ∪ {hypercubeWalsh (hypercubeSingle i) | i}`
(in particular, it is independent of the choice of eigenbasis). -/
theorem IsLaplacianEigenbasis.lowEigenSpan_hypercubeGraph_eq {d n : ℕ}
    {lam : Fin n → ℝ} {phi : Fin n → (Fin d → Bool) → ℝ}
    (hBasis : IsLaplacianEigenbasis (hypercubeGraph d) (unitEdgeWeight (hypercubeGraph d))
      lam phi) :
    lowEigenSpan phi (d + 1) =
      Submodule.span ℝ ({(1 : (Fin d → Bool) → ℝ)} ∪
        Set.range fun i : Fin d ↦ hypercubeWalsh (hypercubeSingle i)) := by
  obtain ⟨hn, hlam0, hlam2, hlam_ge4, -⟩ := IsLaplacianEigenbasis.hypercubeGraph_eigenvalues hBasis
  let LQ := (hypercubeGraph d).weightedLapMatrix (unitEdgeWeight (hypercubeGraph d))
  have hLSymm : LQ.IsSymm := (isPosEdgeWeight_unitEdgeWeight _).isSymm_weightedLapMatrix
  refine le_antisymm ?_ ?_
  · obtain ⟨lam₀, phi₀, e, hBasis₀, -, -, hphi₀⟩ := exists_walsh_isLaplacianEigenbasis d
    intro x hx
    rw [hBasis₀.isOrderedEigenbasis.eq_sum_dotProduct_phi x]
    refine Submodule.sum_mem _ fun r _ ↦ ?_
    rw [hphi₀ r]
    by_cases hwt : hammingWt (e r) ≤ 1
    · by_cases hw0 : hammingWt (e r) = 0
      · have her : e r = fun _ ↦ false := by
          simp only [hammingWt, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hw0
          exact funext fun j ↦ Bool.eq_false_iff.mpr (hw0 (Finset.mem_univ j))
        have hsc : hypercubeWalsh (e r) =
            (1 / Real.sqrt ((2 : ℝ) ^ d)) • (1 : (Fin d → Bool) → ℝ) := by
          ext v; simp [her]
        rw [hsc, smul_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl))
      · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp (show hammingWt (e r) = 1 by omega)
        have her : e r = hypercubeSingle i₀ := by
          ext j
          have hmem : (e r j = true) ↔ j = i₀ := by simpa using Finset.ext_iff.mp hi₀ j
          by_cases hji : j = i₀
          · subst hji; simp [hmem.mpr rfl]
          · rw [hypercubeSingle_of_ne hji, Bool.eq_false_iff.mpr (mt hmem.mp hji)]
        rw [her]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨i₀, rfl⟩))
    · have hge2 : 2 ≤ hammingWt (e r) := by omega
      have horth_low : ∀ i : Fin n, i.1 < d + 1 → phi i ⬝ᵥ hypercubeWalsh (e r) = 0 :=
        fun i hi ↦ by
          have hli_le : lam i ≤ 2 := by
            by_cases hi0 : i.1 = 0
            · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
              rw [hi_eq, hlam0 (by omega)]; norm_num
            · rw [hlam2 i (by omega) hi]
          have h1 : phi i ⬝ᵥ (LQ *ᵥ hypercubeWalsh (e r)) =
              (2 * (hammingWt (e r) : ℝ)) * (phi i ⬝ᵥ hypercubeWalsh (e r)) := by
            rw [weightedLapMatrix_hypercubeGraph_mulVec_hypercubeWalsh, dotProduct_smul,
              smul_eq_mul]; rfl
          have h2 : phi i ⬝ᵥ (LQ *ᵥ hypercubeWalsh (e r)) =
              lam i * (phi i ⬝ᵥ hypercubeWalsh (e r)) := by
            rw [dotProduct_mulVec_of_isSymm hLSymm, hBasis.isOrderedEigenbasis.mulVec_phi i,
              smul_dotProduct, smul_eq_mul]
          have hge4 : (4 : ℝ) ≤ 2 * (hammingWt (e r) : ℝ) := by
            have : (2 : ℝ) ≤ (hammingWt (e r) : ℝ) := Nat.ofNat_le_cast.mpr hge2; linarith
          exact (mul_eq_zero.mp (show (2 * (hammingWt (e r) : ℝ) - lam i) *
            (phi i ⬝ᵥ hypercubeWalsh (e r)) = 0 by linarith)).resolve_left (by linarith)
      have hx_orth : hypercubeWalsh (e r) ⬝ᵥ x = 0 := by
        refine Submodule.span_induction ?_ (by simp)
          (fun y z _ _ hy hz ↦ by rw [dotProduct_add, hy, hz, add_zero])
          (fun c y _ hy ↦ by rw [dotProduct_smul, hy, smul_zero]) hx
        rintro _ ⟨i, hi, rfl⟩
        rw [dotProduct_comm]; exact horth_low i hi
      rw [hx_orth, zero_smul]; exact Submodule.zero_mem _
  · rw [Submodule.span_le]
    rintro v (rfl | ⟨i, rfl⟩)
    · have h0 : 0 < n := by subst hn; exact Nat.two_pow_pos d
      have hone : (1 : (Fin d → Bool) → ℝ) = Real.sqrt (n : ℝ) • phi ⟨0, h0⟩ := by
        ext x; rw [Pi.smul_apply, hBasis.phi_zero_apply h0 x, smul_eq_mul,
          mul_one_div_cancel (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr h0)), Pi.one_apply]
      rw [hone]
      exact Submodule.smul_mem _ _ (phi_mem_lowEigenSpan phi (by simp))
    · rw [SetLike.mem_coe,
        hBasis.isOrderedEigenbasis.mem_lowEigenSpan_iff_dotProduct_eq_zero (d + 1)]
      intro j hj
      have hwt1 : (Finset.univ.filter fun m : Fin d ↦ hypercubeSingle i m).card = 1 := by
        rw [filter_hypercubeSingle_eq, Finset.card_singleton]
      have h1 : phi j ⬝ᵥ (LQ *ᵥ hypercubeWalsh (hypercubeSingle i)) =
          2 * (phi j ⬝ᵥ hypercubeWalsh (hypercubeSingle i)) := by
        rw [weightedLapMatrix_hypercubeGraph_mulVec_hypercubeWalsh, hwt1]
        simp [dotProduct_smul]
      have h2 : phi j ⬝ᵥ (LQ *ᵥ hypercubeWalsh (hypercubeSingle i)) =
          lam j * (phi j ⬝ᵥ hypercubeWalsh (hypercubeSingle i)) := by
        rw [dotProduct_mulVec_of_isSymm hLSymm, hBasis.isOrderedEigenbasis.mulVec_phi j,
          smul_dotProduct, smul_eq_mul]
      have hlj : 4 ≤ lam j := hlam_ge4 j hj
      exact (mul_eq_zero.mp (show (lam j - 2) * (phi j ⬝ᵥ hypercubeWalsh (hypercubeSingle i)) = 0
        by linarith)).resolve_left (by linarith)

end WalshHadamard

/-! ### Rayleigh–Ritz Perturbation Proof of $(d + 1)$-Isospectral Rigidity -/

section Rigidity

private def coordSign {d : ℕ} (ℓ : Fin d) (v : Fin d → Bool) : ℝ :=
  if v ℓ then -1 else 1

private lemma coordSign_eq_smul_walsh {d : ℕ} (ℓ : Fin d) :
    coordSign ℓ = Real.sqrt ((2 : ℝ) ^ d) • hypercubeWalsh (hypercubeSingle ℓ) := by
  have h2d : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  ext v; rw [Pi.smul_apply, hypercubeWalsh_single_apply, smul_eq_mul, ← mul_assoc,
    mul_one_div_cancel (Real.sqrt_ne_zero'.mpr h2d), one_mul]; rfl

private lemma coordSign_props {d : ℕ} (ℓ : Fin d) :
    (∑ v : Fin d → Bool, coordSign ℓ v = 0) ∧
      coordSign ℓ ⬝ᵥ coordSign ℓ = (2 : ℝ) ^ d ∧
      weightedQuadForm (hypercubeGraph d) (unitEdgeWeight (hypercubeGraph d)) (coordSign ℓ) =
        2 * (2 : ℝ) ^ d := by
  have h2d : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  have horth := dotProduct_hypercubeWalsh (fun _ : Fin d ↦ false) (hypercubeSingle ℓ)
  have hne : (fun _ : Fin d ↦ false) ≠ hypercubeSingle ℓ := fun h ↦ by
    have := congrFun h ℓ; simp at this
  simp only [hne, ↓reduceIte] at horth
  have hsum : ∑ v : Fin d → Bool, coordSign ℓ v = 0 := by
    have hc : (1 / Real.sqrt ((2 : ℝ) ^ d)) ^ 2 * ∑ v : Fin d → Bool, coordSign ℓ v = 0 := by
      rw [← horth, dotProduct]
      simp only [hypercubeWalsh_false, hypercubeWalsh_single_apply, coordSign]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ by ring
    exact (mul_eq_zero.mp hc).resolve_left (by positivity)
  have hdot : coordSign ℓ ⬝ᵥ coordSign ℓ = (2 : ℝ) ^ d := by
    have hsq : ∀ v : Fin d → Bool, coordSign ℓ v * coordSign ℓ v = 1 := fun v ↦ by
      simp only [coordSign]; cases v ℓ <;> norm_num
    simp [dotProduct, hsq]
  have hwt1 : (Finset.univ.filter fun m : Fin d ↦ hypercubeSingle ℓ m).card = 1 := by
    rw [filter_hypercubeSingle_eq, Finset.card_singleton]
  have hmul : (hypercubeGraph d).weightedLapMatrix (unitEdgeWeight (hypercubeGraph d)) *ᵥ
      coordSign ℓ = (2 : ℝ) • coordSign ℓ := by
    rw [coordSign_eq_smul_walsh, mulVec_smul,
      weightedLapMatrix_hypercubeGraph_mulVec_hypercubeWalsh, hwt1, Nat.cast_one, mul_one,
      smul_comm]
  refine ⟨hsum, hdot, ?_⟩
  rw [weightedQuadForm_def, hmul, dotProduct_smul, hdot, smul_eq_mul]

private lemma weightedLapMatrix_mulVec_coordSign_endpoint {d : ℕ}
    {H : SimpleGraph (Fin d → Bool)} {w' : (Fin d → Bool) → (Fin d → Bool) → ℝ}
    (hHQ : H ≤ hypercubeGraph d) (hw' : IsPosEdgeWeight H w')
    {a b : Fin d → Bool} {ℓ : Fin d} (haℓ : a ℓ ≠ b ℓ) (hrest : ∀ j, j ≠ ℓ → a j = b j) :
    (H.weightedLapMatrix w' *ᵥ coordSign ℓ) a = 2 * w' a b * coordSign ℓ a := by
  let _ : DecidableRel H.Adj := Classical.decRel H.Adj
  rw [weightedLapMatrix_mulVec_apply H hw'.symm (coordSign ℓ) a, Finset.sum_eq_single b]
  · have hdiff : coordSign ℓ a - coordSign ℓ b = 2 * coordSign ℓ a := by
      simp only [coordSign]; cases ha : a ℓ <;> cases hb : b ℓ <;> simp_all <;> norm_num
    by_cases hadj : H.Adj a b
    · simp only [hadj, ↓reduceIte, hdiff]; ring
    · simp [hadj, hw'.eq_zero_of_not_adj hadj]
  · intro v _ hvb
    by_cases hadjH : H.Adj a v
    · obtain ⟨j, hj_ne, hj_eq⟩ := hypercubeGraph_adj.mp (hHQ hadjH)
      have hjℓ : j ≠ ℓ := fun h ↦ by
        subst h
        refine hvb (funext fun m ↦ ?_)
        by_cases hm : m = j
        · subst hm; cases ha : a m <;> cases hb : b m <;> cases hv : v m <;> simp_all
        · exact (hj_eq m hm).symm.trans (hrest m hm)
      simp [hadjH, coordSign, (hj_eq ℓ hjℓ.symm).symm]
    · simp [hadjH]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ b))

private lemma sum_pair_eq {α : Type*} [Fintype α] {x y : α} (hxy : x ≠ y)
    (f : α → ℝ) (hzero : ∀ v, v ≠ x → v ≠ y → f v = 0) : ∑ v : α, f v = f x + f y := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩)]
  have h0 : ∑ v ∈ (Finset.univ.erase x).erase y, f v = 0 :=
    Finset.sum_eq_zero fun v hv ↦ by
      rcases Finset.mem_erase.mp hv with ⟨hvy, hvx⟩
      exact hzero v (Finset.ne_of_mem_erase hvx) hvy
  rw [h0, add_zero]

private lemma one_le_edgeWeight_of_rayleigh_ritz {d : ℕ}
    {H : SimpleGraph (Fin d → Bool)} {w' : (Fin d → Bool) → (Fin d → Bool) → ℝ}
    (hHQ : H ≤ hypercubeGraph d) (hw' : IsPosEdgeWeight H w')
    (hCF : ∀ ψ : (Fin d → Bool) → ℝ, (∑ v, ψ v = 0) → 2 * (ψ ⬝ᵥ ψ) ≤ weightedQuadForm H w' ψ)
    (hQφ : ∀ ℓ : Fin d, weightedQuadForm H w' (coordSign ℓ) = 2 * (2 : ℝ) ^ d)
    {a b : Fin d → Bool} (hadj : (hypercubeGraph d).Adj a b) :
    1 ≤ w' a b := by
  obtain ⟨ℓ, haℓ, hrest⟩ := hypercubeGraph_adj.mp hadj
  suffices haux : ∀ x y : Fin d → Bool, x ℓ = false → y ℓ = true →
      (∀ j, j ≠ ℓ → x j = y j) → 1 ≤ w' x y by
    cases ha : a ℓ
    · have hb : b ℓ = true := by cases hb' : b ℓ <;> simp_all
      exact haux a b ha hb hrest
    · have hb : b ℓ = false := by cases hb' : b ℓ <;> simp_all
      rw [hw'.symm a b]; exact haux b a hb ha fun j hj ↦ (hrest j hj).symm
  intro x y hxℓ hyℓ hxy_rest
  have hxy_ne : x ≠ y := fun h ↦ by rw [h, hyℓ] at hxℓ; exact Bool.false_ne_true hxℓ.symm
  obtain ⟨hφ_sum, hφ_dot, _⟩ := coordSign_props ℓ
  have hφx : coordSign ℓ x = 1 := by simp [coordSign, hxℓ]
  have hφy : coordSign ℓ y = -1 := by simp [coordSign, hyℓ]
  let δ : (Fin d → Bool) → ℝ := fun v ↦ if v = x then 1 else if v = y then -1 else 0
  have hδ_z : ∀ v, v ≠ x → v ≠ y → δ v = 0 := fun v hx hy ↦ by simp [δ, hx, hy]
  have hδ_sum : ∑ v : Fin d → Bool, δ v = 0 := by
    rw [sum_pair_eq hxy_ne δ hδ_z]; simp [δ, hxy_ne.symm]
  have hδ_φ : δ ⬝ᵥ coordSign ℓ = 2 := by
    rw [dotProduct, sum_pair_eq hxy_ne _ (fun v hx hy ↦ by simp [hδ_z v hx hy])]
    simp only [δ, ↓reduceIte, hxy_ne.symm, hφx, hφy]; ring
  have hδ_δ : δ ⬝ᵥ δ = 2 := by
    rw [dotProduct, sum_pair_eq hxy_ne _ (fun v hx hy ↦ by simp [hδ_z v hx hy])]
    simp only [δ, ↓reduceIte, hxy_ne.symm]; ring
  have hLx := weightedLapMatrix_mulVec_coordSign_endpoint hHQ hw'
    (by simp [hxℓ, hyℓ] : x ℓ ≠ y ℓ) hxy_rest
  have hLy := weightedLapMatrix_mulVec_coordSign_endpoint hHQ hw'
    (by simp [hxℓ, hyℓ] : y ℓ ≠ x ℓ) (fun j hj ↦ (hxy_rest j hj).symm)
  rw [hφx, mul_one] at hLx
  rw [hφy, hw'.symm y x] at hLy
  have hδ_Lφ : δ ⬝ᵥ (H.weightedLapMatrix w' *ᵥ coordSign ℓ) = 4 * w' x y := by
    rw [dotProduct, sum_pair_eq hxy_ne _ (fun v hx hy ↦ by simp [hδ_z v hx hy])]
    simp only [δ, ↓reduceIte, hxy_ne.symm, hLx, hLy]; ring
  let C : ℝ := weightedQuadForm H w' δ
  have hineq : ∀ ε : ℝ, 0 < ε → 0 ≤ 8 * (w' x y - 1) + (C - 4) * ε := fun ε hε ↦ by
    let ψ : (Fin d → Bool) → ℝ := coordSign ℓ + ε • δ
    have hψ_sum : ∑ v, ψ v = 0 := by
      simp [ψ, Finset.sum_add_distrib, ← Finset.mul_sum, hφ_sum, hδ_sum]
    have hψ_norm : ψ ⬝ᵥ ψ = (2 : ℝ) ^ d + 4 * ε + 2 * ε ^ 2 := by
      simp only [ψ, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        dotProduct_comm (coordSign ℓ) δ, hφ_dot, hδ_φ, hδ_δ]; ring
    have hsymm_cross : coordSign ℓ ⬝ᵥ (H.weightedLapMatrix w' *ᵥ δ) =
        δ ⬝ᵥ (H.weightedLapMatrix w' *ᵥ coordSign ℓ) := by
      rw [dotProduct_mulVec_of_isSymm hw'.isSymm_weightedLapMatrix, dotProduct_comm]
    have hψ_quad : weightedQuadForm H w' ψ =
        2 * (2 : ℝ) ^ d + 8 * w' x y * ε + C * ε ^ 2 := by
      have hQ : coordSign ℓ ⬝ᵥ (H.weightedLapMatrix w' *ᵥ coordSign ℓ) = 2 * (2 : ℝ) ^ d := hQφ ℓ
      have hC : δ ⬝ᵥ (H.weightedLapMatrix w' *ᵥ δ) = C := rfl
      simp only [ψ, weightedQuadForm_def, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, hsymm_cross, hδ_Lφ, hQ, hC]
      ring
    have hcf := hCF ψ hψ_sum
    rw [hψ_norm, hψ_quad] at hcf
    have hmul : 0 ≤ ε * (8 * (w' x y - 1) + (C - 4) * ε) := by nlinarith
    exact nonneg_of_mul_nonneg_right hmul hε
  by_contra hlt; push Not at hlt
  let D : ℝ := |C - 4| + 1
  have hD_pos : 0 < D := by positivity
  let ε₀ : ℝ := 4 * (1 - w' x y) / D
  have hε₀_pos : 0 < ε₀ := div_pos (by linarith) hD_pos
  have hstep := hineq ε₀ hε₀_pos
  have hle_abs : C - 4 ≤ D := by simp only [D]; linarith [le_abs_self (C - 4)]
  have hprod_le : (C - 4) * ε₀ ≤ 4 * (1 - w' x y) := by
    calc (C - 4) * ε₀ ≤ D * ε₀ := mul_le_mul_of_nonneg_right hle_abs hε₀_pos.le
      _ = 4 * (1 - w' x y) := mul_div_cancel₀ _ hD_pos.ne'
  linarith

/-- **Spectral rigidity of the hypercube graph $Q_d$ at $k = d + 1$**: for **every** `d : ℕ` and
**every** Laplacian eigenbasis `(lam, phi)` of `(hypercubeGraph d, unitEdgeWeight _)`, the only
$(d + 1)$-isospectral subgraph `(H, w')` of `hypercubeGraph d` is
`(hypercubeGraph d, unitEdgeWeight (hypercubeGraph d))` itself. -/
theorem eq_hypercubeGraph_of_isKIsospectralSubgraph {d n : ℕ}
    {lam : Fin n → ℝ} {phi : Fin n → (Fin d → Bool) → ℝ}
    {H : SimpleGraph (Fin d → Bool)} {w' : (Fin d → Bool) → (Fin d → Bool) → ℝ}
    (hBasis : IsLaplacianEigenbasis (hypercubeGraph d) (unitEdgeWeight (hypercubeGraph d))
      lam phi)
    (hIso : IsKIsospectralSubgraph (hypercubeGraph d) (unitEdgeWeight (hypercubeGraph d))
      lam phi (d + 1) H w') :
    H = hypercubeGraph d ∧ w' = unitEdgeWeight (hypercubeGraph d) := by
  by_cases hd0 : d = 0
  · subst hd0
    have hbot : hypercubeGraph 0 = ⊥ := hypercubeGraph_eq_bot_iff.mpr rfl
    have hH : H = ⊥ := le_bot_iff.mp (hbot ▸ hIso.le)
    have hw0 : w' = 0 := eq_zero_of_isPosEdgeWeight_bot (hH ▸ hIso.isPosEdgeWeight)
    have hu0 : unitEdgeWeight (hypercubeGraph 0) = 0 :=
      eq_zero_of_isPosEdgeWeight_bot (hbot ▸ isPosEdgeWeight_unitEdgeWeight _)
    exact ⟨hH.trans hbot.symm, hw0.trans hu0.symm⟩
  · have hd1 : 1 ≤ d := Nat.pos_iff_ne_zero.mpr hd0
    obtain ⟨hn, _, hlam2, _, _⟩ := IsLaplacianEigenbasis.hypercubeGraph_eigenvalues hBasis
    obtain ⟨hHQ, hw', lam', phi', hBasis', hAgree⟩ := hIso
    have hn2 : 2 ≤ n := by
      subst hn
      calc 2 = 2 ^ 1 := by ring
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd1
    have hCF : ∀ ψ : (Fin d → Bool) → ℝ, (∑ v, ψ v = 0) →
        2 * (ψ ⬝ᵥ ψ) ≤ weightedQuadForm H w' ψ := fun ψ hψ_sum ↦ by
      let i0 : Fin n := ⟨0, by omega⟩
      let i1 : Fin n := ⟨1, by omega⟩
      have hphi'0 : phi' i0 = fun _ ↦ 1 / Real.sqrt (n : ℝ) :=
        (hAgree i0 (by simp [i0])).2.trans (hBasis.phi_zero (by omega))
      have horth0 : phi' i0 ⬝ᵥ ψ = 0 := by
        rw [hphi'0, dotProduct, ← Finset.mul_sum, hψ_sum, mul_zero]
      have hlam'1 : lam' i1 = 2 :=
        (hAgree i1 (by simp [i1]; omega)).1.trans (hlam2 i1 le_rfl (by simp [i1]; omega))
      rw [weightedQuadForm_def, hBasis'.quadForm_eq_sum ψ,
        hBasis'.dotProduct_eq_sum_dotProduct_phi ψ ψ, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hi0 : i = i0
      · subst hi0; simp [horth0]
      · have hi1_le : i1 ≤ i := Fin.mk_le_mk.mpr
          (Nat.pos_of_ne_zero fun h ↦ hi0 (Fin.ext h))
        have h2_le : 2 ≤ lam' i := hlam'1 ▸ hBasis'.monotone_lam hi1_le
        rw [← sq]
        exact mul_le_mul_of_nonneg_right h2_le (sq_nonneg _)
    have hφ_mem : ∀ ℓ : Fin d, coordSign ℓ ∈ lowEigenSpan phi (d + 1) := fun ℓ ↦ by
      rw [hBasis.lowEigenSpan_hypercubeGraph_eq, coordSign_eq_smul_walsh]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨ℓ, rfl⟩))
    have hQφ : ∀ ℓ : Fin d, weightedQuadForm H w' (coordSign ℓ) = 2 * (2 : ℝ) ^ d := fun ℓ ↦ by
      rw [← hBasis.weightedQuadForm_eq_on_lowEigenSpan ⟨hHQ, hw', lam', phi', hBasis', hAgree⟩
        (hφ_mem ℓ), (coordSign_props ℓ).2.2]
    have hw_ge1 : ∀ u v : Fin d → Bool, (hypercubeGraph d).Adj u v → 1 ≤ w' u v :=
      fun u v hadj ↦ one_le_edgeWeight_of_rayleigh_ritz hHQ hw' hCF hQφ hadj
    have hH_eq : H = hypercubeGraph d := le_antisymm hHQ fun u v hadj ↦
      hw'.adj_iff_pos.mpr (lt_of_lt_of_le zero_lt_one (hw_ge1 u v hadj))
    refine ⟨hH_eq, funext fun a ↦ funext fun b ↦ ?_⟩
    by_cases hadj : (hypercubeGraph d).Adj a b
    · rw [unitEdgeWeight_of_adj _ hadj]
      obtain ⟨ℓ, haℓ, -⟩ := hypercubeGraph_adj.mp hadj
      have hQ_eq : weightedQuadForm (hypercubeGraph d) w' (coordSign ℓ) =
          weightedQuadForm (hypercubeGraph d) (unitEdgeWeight (hypercubeGraph d)) (coordSign ℓ) :=
        calc weightedQuadForm (hypercubeGraph d) w' (coordSign ℓ)
            = weightedQuadForm H w' (coordSign ℓ) := by rw [hH_eq]
          _ = 2 * (2 : ℝ) ^ d := hQφ ℓ
          _ = weightedQuadForm (hypercubeGraph d) (unitEdgeWeight (hypercubeGraph d))
                (coordSign ℓ) := (coordSign_props ℓ).2.2.symm
      let _ : DecidableRel (hypercubeGraph d).Adj := Classical.decRel _
      rw [weightedQuadForm_eq_half_sum (hypercubeGraph d) hw'.symm,
        weightedQuadForm_eq_half_sum (hypercubeGraph d)
          (isPosEdgeWeight_unitEdgeWeight _).symm] at hQ_eq
      have hdiff_zero : (∑ u : Fin d → Bool, ∑ v : Fin d → Bool,
          if (hypercubeGraph d).Adj u v then
            (w' u v - 1) * (coordSign ℓ u - coordSign ℓ v) ^ 2
          else 0) = 0 := by
        have hsums : (∑ u : Fin d → Bool, ∑ v : Fin d → Bool,
            if (hypercubeGraph d).Adj u v then w' u v * (coordSign ℓ u - coordSign ℓ v) ^ 2
            else 0) = ∑ u : Fin d → Bool, ∑ v : Fin d → Bool,
            if (hypercubeGraph d).Adj u v then 1 * (coordSign ℓ u - coordSign ℓ v) ^ 2 else 0 := by
          have h1 : (∑ u, ∑ v, if (hypercubeGraph d).Adj u v then
              unitEdgeWeight (hypercubeGraph d) u v * (coordSign ℓ u - coordSign ℓ v) ^ 2
              else 0) = ∑ u, ∑ v, if (hypercubeGraph d).Adj u v then
              1 * (coordSign ℓ u - coordSign ℓ v) ^ 2 else 0 :=
            Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
              split_ifs with h
              · rw [unitEdgeWeight_of_adj _ h, one_mul]
              · rfl
          linarith
        have hsub : (∑ u : Fin d → Bool, ∑ v : Fin d → Bool,
            if (hypercubeGraph d).Adj u v then
              (w' u v - 1) * (coordSign ℓ u - coordSign ℓ v) ^ 2
            else 0) = (∑ u, ∑ v, if (hypercubeGraph d).Adj u v then
              w' u v * (coordSign ℓ u - coordSign ℓ v) ^ 2 else 0) -
            (∑ u, ∑ v, if (hypercubeGraph d).Adj u v then
              1 * (coordSign ℓ u - coordSign ℓ v) ^ 2 else 0) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> ring
        rw [hsub, hsums, sub_self]
      have hterm_nn : ∀ u v : Fin d → Bool, 0 ≤ if (hypercubeGraph d).Adj u v then
          (w' u v - 1) * (coordSign ℓ u - coordSign ℓ v) ^ 2 else 0 := fun u v ↦ by
        split_ifs with h
        · exact mul_nonneg (sub_nonneg.mpr (hw_ge1 u v h)) (sq_nonneg _)
        · exact le_rfl
      have hu0 := (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦
        Finset.sum_nonneg fun v _ ↦ hterm_nn u v).mp hdiff_zero a (Finset.mem_univ a)
      have hab0 := (Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦ hterm_nn a v).mp
        hu0 b (Finset.mem_univ b)
      simp only [hadj, ↓reduceIte] at hab0
      have hsq4 : (coordSign ℓ a - coordSign ℓ b) ^ 2 = 4 := by
        simp only [coordSign]; cases ha : a ℓ <;> cases hb : b ℓ <;> simp_all <;> norm_num
      rw [hsq4] at hab0; linarith
    · rw [unitEdgeWeight_of_not_adj _ hadj, hw'.eq_zero_of_not_adj (hH_eq.symm ▸ hadj)]

/-- **No $(d + 1)$-sparsifier of the hypercube graph $Q_d$**: for **every** `d : ℕ` and **every**
Laplacian eigenbasis `(lam, phi)`, `hypercubeGraph d` admits no $(d + 1)$-sparsifier. -/
theorem not_isKSparsifier_hypercubeGraph {d n : ℕ}
    {lam : Fin n → ℝ} {phi : Fin n → (Fin d → Bool) → ℝ}
    (hBasis : IsLaplacianEigenbasis (hypercubeGraph d) (unitEdgeWeight (hypercubeGraph d))
      lam phi)
    (H : SimpleGraph (Fin d → Bool)) (w' : (Fin d → Bool) → (Fin d → Bool) → ℝ) :
    ¬IsKSparsifier (hypercubeGraph d) (unitEdgeWeight (hypercubeGraph d)) lam phi (d + 1) H w' :=
  fun hSp ↦ hSp.ne (eq_hypercubeGraph_of_isKIsospectralSubgraph hBasis hSp.isKIsospectralSubgraph).1

/-- For **every** `d : ℕ` and **every** Laplacian eigenbasis `(lam, phi)` of `hypercubeGraph d`,
$\mathrm{Sp}_{Q_d}(d + 1)$ is the singleton `{(hypercubeGraph d).weightedLapMatrix _}`. -/
theorem isospectralLaplacianSet_hypercubeGraph_eq_singleton {d n : ℕ}
    {lam : Fin n → ℝ} {phi : Fin n → (Fin d → Bool) → ℝ}
    (hBasis : IsLaplacianEigenbasis (hypercubeGraph d) (unitEdgeWeight (hypercubeGraph d))
      lam phi) :
    isospectralLaplacianSet (hypercubeGraph d) (unitEdgeWeight (hypercubeGraph d))
      lam phi (d + 1) =
      {(hypercubeGraph d).weightedLapMatrix (unitEdgeWeight (hypercubeGraph d))} := by
  ext L; rw [mem_isospectralLaplacianSet_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨H, w', hIso, hL⟩ ↦ ?_, fun hL ↦ ?_⟩
  · obtain ⟨rfl, rfl⟩ := eq_hypercubeGraph_of_isKIsospectralSubgraph hBasis hIso
    exact hL
  · rw [hL]
    exact ⟨hypercubeGraph d, unitEdgeWeight (hypercubeGraph d),
      hBasis.isKIsospectralSubgraph_self (isPosEdgeWeight_unitEdgeWeight _) (d + 1), rfl⟩

/-- Basis-independence of $\mathrm{Sp}_{Q_d}(d + 1)$ across all Laplacian eigenbases of $Q_d$. -/
theorem isospectralLaplacianSet_hypercubeGraph_eq {d n : ℕ}
    {lam₁ lam₂ : Fin n → ℝ} {phi₁ phi₂ : Fin n → (Fin d → Bool) → ℝ}
    (hBasis₁ : IsLaplacianEigenbasis (hypercubeGraph d) (unitEdgeWeight (hypercubeGraph d))
      lam₁ phi₁)
    (hBasis₂ : IsLaplacianEigenbasis (hypercubeGraph d) (unitEdgeWeight (hypercubeGraph d))
      lam₂ phi₂) :
    isospectralLaplacianSet (hypercubeGraph d) (unitEdgeWeight (hypercubeGraph d))
      lam₁ phi₁ (d + 1) =
    isospectralLaplacianSet (hypercubeGraph d) (unitEdgeWeight (hypercubeGraph d))
      lam₂ phi₂ (d + 1) := by
  rw [isospectralLaplacianSet_hypercubeGraph_eq_singleton hBasis₁,
    isospectralLaplacianSet_hypercubeGraph_eq_singleton hBasis₂]

end Rigidity

end Papers.arxiv_2306_06204
