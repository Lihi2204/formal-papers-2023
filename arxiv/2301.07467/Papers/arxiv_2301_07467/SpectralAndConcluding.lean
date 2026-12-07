module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Jun Gao, Hong Liu, "Many
   Hamiltonian subsets in large graphs with given density", arXiv:2301.07467
   (arXiv:2301.07467v1), https://arxiv.org/abs/2301.07467,
   DOI: https://doi.org/10.1017/s0963548323000317. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.CanonicalGraphSpectra
public import Papers.arxiv_2301_07467.BetaGraph
public import Papers.arxiv_2301_07467.Defs

import PaperLib.Combinatorics.SimpleGraph.Hamiltonian
import PaperLib.Combinatorics.SpectralGraph.SpectralRadius

/-!
# Spectral Expander Bounds on Hamiltonian Subsets (`arXiv:2301.07467v1`)

This module formalizes under standard Lean axioms the spectral Hamiltonian-subset bounds for
$(n, d, \lambda)$-graphs and intended-domain spectral benchmarks from Stijn Cambie, Jun Gao, and
Hong Liu, *Many Hamiltonian subsets in large graphs with given density* (`arXiv:2301.07467v1`):

1. **Minimum-degree cycles, trace lower bound, and spectral-to-$\beta$-graph bridge**:
   `sub_one_le_hamiltonianSubsetCount_of_minDegree`, `one_le_abs_lam_of_isNDLambdaGraph`, and
   `IsNDLambdaGraph.isBetaGraph`.
2. **Unconditional Hamiltonian-subset lower bounds for $(n, d, \lambda)$-graphs**:
   `ndLambdaGraph_choose_ratio_le_hamiltonianSubsetCount` and
   `ndLambdaGraph_two_rpow_le_hamiltonianSubsetCount`, establishing both the binomial-ratio lower
   bound and the polylog-free exponential bound $h(G) \ge 2^{(1/2 - 3\beta)n}$ for every nonempty
   $(n, d, \lambda)$-graph with $0 < \beta < 1$ (respectively $0 < \beta < 1/6$) and
   $d / |\lambda| \ge 1 / \beta^2$.
3. **Intended-domain spectral benchmarks on `SimpleGraph.cocktailPartyGraph`**:
   `isNDLambdaGraph_top`, `isNDLambdaGraph_completeGraph`, `isNDLambdaGraph_cocktailPartyGraph`,
   `exists_ndLambdaGraph_benchmark_fin40`, and `exists_noncomplete_ndLambdaGraph_benchmark`.

## Main declarations

- `Papers.«arxiv-2301.07467».sub_one_le_hamiltonianSubsetCount_of_minDegree`,
  `Papers.«arxiv-2301.07467».one_le_abs_lam_of_isNDLambdaGraph`,
  `Papers.«arxiv-2301.07467».IsNDLambdaGraph.isBetaGraph`
- `Papers.«arxiv-2301.07467».ndLambdaGraph_choose_ratio_le_hamiltonianSubsetCount`,
  `Papers.«arxiv-2301.07467».ndLambdaGraph_two_rpow_le_hamiltonianSubsetCount`
- `Papers.«arxiv-2301.07467».isNDLambdaGraph_completeGraph`,
  `Papers.«arxiv-2301.07467».isNDLambdaGraph_cocktailPartyGraph`,
  `Papers.«arxiv-2301.07467».exists_ndLambdaGraph_benchmark_fin40`,
  `Papers.«arxiv-2301.07467».exists_noncomplete_ndLambdaGraph_benchmark`

## Source correspondence

- Section 1 & Section 5 (`main.tex`, `arXiv:2301.07467v1`, lines 128–133, 755–761, `\label{coro:3}`,
  `\label{main:3}`): `IsNDLambdaGraph.isBetaGraph`,
  `ndLambdaGraph_choose_ratio_le_hamiltonianSubsetCount`,
  `ndLambdaGraph_two_rpow_le_hamiltonianSubsetCount`.

## Formalization notes

- For `\label{main:3}` (`main.tex`, `arXiv:2301.07467v1`, lines 758–760), see
  `Papers.«arxiv-2301.07467».BetaGraph` and `not_forall_betaGraph_hamiltonianSubsetCount_unbounded`
  for the minimum-order threshold $3 \le (1 / 2 - 3 \beta) n$ on general $\beta$-graphs (note that
  `\label{coro:3}` for nonempty $(n, d, \lambda)$-graphs holds unconditionally without any extra
  order threshold because $d \ge |\lambda| / \beta^2$ forces large minimum degree when
  $(1 / 2 - 3 \beta) n < 3$).
-/

public section

open Finset Function SimpleGraph
open scoped BigOperators Matrix

namespace Papers.arxiv_2301_07467

/-! ### 1. Minimum-Degree Cycles, Trace Lower Bound, and Spectral-to-$\beta$-Graph Bridge -/

section BridgesAndTrace

variable {V : Type*}

/-- Elementary longest-path lower bound on Hamiltonian subsets: in any nonempty finite simple graph
$G$ in which every vertex has degree at least $\delta$, $G$ contains at least $\delta - 1$
Hamiltonian subsets of pairwise distinct cardinalities. -/
theorem sub_one_le_hamiltonianSubsetCount_of_minDegree [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [G.LocallyFinite] {δ : ℕ} (hδ : ∀ v : V, δ ≤ G.degree v) :
    δ - 1 ≤ hamiltonianSubsetCount G := by
  have hdeg_nb : ∀ v : V, δ ≤ #(G.neighborFinset v) := fun v ↦ by
    rw [G.card_neighborFinset_eq_degree]; exact hδ v
  classical
  obtain ⟨u, v, P, hP, hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length G
  have hw_mem : ∀ w : V, G.Adj u w → w ∈ P.support := fun w hadj ↦ by
    by_contra hnot
    have hle := hmax w v (.cons hadj.symm P) (hP.cons hnot)
    simp at hle
  let I : Finset ℕ := (Finset.range (P.length + 1)).filter fun k ↦ G.Adj u (P.getVert k)
  have hI_card : #(G.neighborFinset u) = #I := by
    refine Finset.card_bij (fun w hw ↦ ?_) ?_ ?_ ?_
    · exact Classical.choose
        (Walk.mem_support_iff_exists_getVert.mp (hw_mem w ((G.mem_neighborFinset u w).mp hw)))
    · intro w hw
      have hspec := Classical.choose_spec
        (Walk.mem_support_iff_exists_getVert.mp (hw_mem w ((G.mem_neighborFinset u w).mp hw)))
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        hspec.1.symm ▸ (G.mem_neighborFinset u w).mp hw⟩
    · intro w₁ hw₁ w₂ hw₂ heq
      have hs₁ := Classical.choose_spec
        (Walk.mem_support_iff_exists_getVert.mp (hw_mem w₁ ((G.mem_neighborFinset u w₁).mp hw₁)))
      have hs₂ := Classical.choose_spec
        (Walk.mem_support_iff_exists_getVert.mp (hw_mem w₂ ((G.mem_neighborFinset u w₂).mp hw₂)))
      rw [← hs₁.1, ← hs₂.1, heq]
    · intro k hk
      obtain ⟨hk_lt, hadj⟩ := Finset.mem_filter.mp hk
      have hk_le : k ≤ P.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_lt)
      refine ⟨P.getVert k, (G.mem_neighborFinset u _).mpr hadj, ?_⟩
      have hmem : P.getVert k ∈ P.support := P.getVert_mem_support k
      have hs := Classical.choose_spec (Walk.mem_support_iff_exists_getVert.mp hmem)
      exact hP.getVert_injOn hs.2 hk_le hs.1
  have h0_notMem : 0 ∉ I := fun h0 ↦
    G.loopless.irrefl u (by simpa [I] using (Finset.mem_filter.mp h0).2)
  let J : Finset ℕ := I.erase 1
  have hJ_card : δ - 1 ≤ #J := by
    have hδI : δ ≤ #I := hI_card ▸ hdeg_nb u
    by_cases h1 : 1 ∈ I
    · have hc := Finset.card_erase_of_mem h1
      dsimp [J]; omega
    · rw [show J = I from Finset.erase_eq_of_notMem h1]; omega
  let mkSet : ℕ → Finset V := fun k ↦ (P.take k).support.toFinset
  have hmk_mem : ∀ k ∈ J, mkSet k ∈ hamiltonianSubsets G := by
    intro k hk
    have hk_ne1 : k ≠ 1 := (Finset.mem_erase.mp hk).1
    have hkI : k ∈ I := (Finset.mem_erase.mp hk).2
    have hk_ne0 : k ≠ 0 := fun h ↦ h0_notMem (h ▸ hkI)
    have hk2 : 2 ≤ k := by omega
    obtain ⟨hk_lt, hadj⟩ := Finset.mem_filter.mp hkI
    have hk_le : k ≤ P.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_lt)
    let cyc : G.Walk (P.getVert k) (P.getVert k) := Walk.cons hadj.symm (P.take k)
    have hcyc : cyc.IsCycle := by
      rw [Walk.isCycle_iff_isPath_tail_and_le_length]
      refine ⟨by simpa [cyc] using hP.take k, ?_⟩
      simp only [cyc, Walk.length_cons, Walk.take_length, Nat.min_eq_left hk_le]
      omega
    refine mem_hamiltonianSubsets_iff.mpr ⟨P.getVert k, cyc, hcyc, fun z ↦ ?_⟩
    simp [cyc, mkSet]
  have hmk_card : ∀ k ∈ J, #(mkSet k) = k + 1 := by
    intro k hk
    have hkI : k ∈ I := (Finset.mem_erase.mp hk).2
    have hk_le : k ≤ P.length :=
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hkI).1)
    dsimp only [mkSet]
    rw [List.toFinset_card_of_nodup (hP.take k).support_nodup, Walk.length_support,
      Walk.take_length, Nat.min_eq_left hk_le]
  have hinj : Set.InjOn mkSet J := fun k₁ hk₁ k₂ hk₂ heq ↦ by
    have hc := congrArg Finset.card heq
    rw [hmk_card k₁ hk₁, hmk_card k₂ hk₂] at hc
    omega
  rw [hamiltonianSubsetCount_def]
  exact hJ_card.trans (Finset.card_le_card_of_injOn mkSet hmk_mem hinj)

private lemma sum_sq_adjEigenvalues_eq_sum_degree [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ i : Fin (Fintype.card V), (G.adjEigenvalues i) ^ 2 = ∑ u : V, (G.degree u : ℝ) := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let b : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V) :=
    G.isHermitian_adjMatrix_real.eigenvectorBasis.reindex e.symm
  let ev : Fin (Fintype.card V) → ℝ := G.adjEigenvalues
  let T := (G.adjMatrix ℝ).toEuclideanLin
  have hb_eig : ∀ i : Fin (Fintype.card V), T (b i) = ev i • b i := fun i ↦ by
    have heig_val : G.isHermitian_adjMatrix_real.eigenvalues (e i) = ev i := by
      simp [Matrix.IsHermitian.eigenvalues, e, ev, SimpleGraph.adjEigenvalues_def]
    apply WithLp.ofLp_injective 2
    simpa [T, Matrix.toLpLin_apply, b, OrthonormalBasis.reindex_apply, heig_val] using
      G.isHermitian_adjMatrix_real.mulVec_eigenvectorBasis (e i)
  let r : V → EuclideanSpace ℝ V := fun u ↦ WithLp.toLp 2 (G.adjMatrix ℝ u)
  have hinner : ∀ (i : Fin (Fintype.card V)) (u : V),
      inner ℝ (b i) (r u) = ev i * (b i).ofLp u := fun i u ↦ by
    have hmul : ∑ w : V, G.adjMatrix ℝ u w * (b i).ofLp w = (T (b i)).ofLp u := rfl
    have hev_u : (T (b i)).ofLp u = ev i * (b i).ofLp u := by
      simpa using congrArg (fun x : EuclideanSpace ℝ V ↦ x.ofLp u) (hb_eig i)
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    simpa [dotProduct, r, mul_comm, hev_u] using hmul
  have hlhs : ∑ i : Fin (Fintype.card V), (ev i) ^ 2 =
      ∑ i : Fin (Fintype.card V), ∑ u : V, ‖inner ℝ (b i) (r u)‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hbi_norm : ∑ u : V, ‖(b i).ofLp u‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq (b i), b.orthonormal.1 i, one_pow]
    calc (ev i) ^ 2 = (ev i) ^ 2 * ∑ u : V, ‖(b i).ofLp u‖ ^ 2 := by rw [hbi_norm, mul_one]
      _ = ∑ u : V, (ev i) ^ 2 * ‖(b i).ofLp u‖ ^ 2 := Finset.mul_sum _ _ _
      _ = ∑ u : V, ‖inner ℝ (b i) (r u)‖ ^ 2 := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [hinner i u, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow]
  have hrhs : ∑ u : V, (G.degree u : ℝ) =
      ∑ u : V, ∑ i : Fin (Fintype.card V), ‖inner ℝ (b i) (r u)‖ ^ 2 := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [b.sum_sq_norm_inner_right (r u), EuclideanSpace.norm_sq_eq]
    have hdeg : (G.degree u : ℝ) = ∑ w : V, ‖(r u).ofLp w‖ ^ 2 := by
      rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter, Finset.card_filter,
        Nat.cast_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      simp only [r, SimpleGraph.adjMatrix_apply, Real.norm_eq_abs, sq_abs]
      split_ifs <;> norm_num
    exact hdeg
  change ∑ i : Fin (Fintype.card V), (ev i) ^ 2 = _
  rw [hlhs, hrhs, Finset.sum_comm]

/-- In any nonempty $(n, d, \lambda)$-graph with $d \ge 1$, the trace identity
$\sum_i \mu_i^2 = n d$ forces $(n - 1) |\lambda|^2 \ge d (n - d) \ge n - 1 > 0$ and hence
$1 \le |\lambda|$. -/
theorem one_le_abs_lam_of_isNDLambdaGraph [Fintype V] [Nonempty V] {G : SimpleGraph V}
    {n d : ℕ} {lam : ℝ} (hd : 1 ≤ d) (hG : IsNDLambdaGraph G n d lam) :
    1 ≤ |lam| := by
  classical
  have hn_eq : Fintype.card V = n := hG.card_eq
  have hreg : G.IsRegularOfDegree d := hG.isRegularOfDegree
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hd_lt_n : d < n := by
    have hsub : G.neighborFinset v₀ ⊆ Finset.univ.erase v₀ := fun w hw ↦
      Finset.mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset v₀ w).mp hw)).symm,
        Finset.mem_univ w⟩
    have hle := Finset.card_le_card hsub
    rw [G.card_neighborFinset_eq_degree, hreg.degree_eq v₀,
      Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, hn_eq] at hle
    have hn_pos : 0 < n := hn_eq ▸ Fintype.card_pos
    omega
  have hsum_sq : ∑ i : Fin (Fintype.card V), (G.adjEigenvalues i) ^ 2 = (n : ℝ) * (d : ℝ) := by
    rw [sum_sq_adjEigenvalues_eq_sum_degree]
    simp [hreg.degree_eq, hn_eq]
  let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  have hev0 : G.adjEigenvalues i₀ = (d : ℝ) := by
    let ones : V → ℝ := Function.const V 1
    have hA : ∀ i j : V, 0 ≤ G.adjMatrix ℝ i j := fun i j ↦ by
      simp only [adjMatrix_apply]; split_ifs <;> norm_num
    have hAv : G.adjMatrix ℝ *ᵥ ones = (d : ℝ) • ones := by
      ext v; simp [ones, hreg.degree_eq v]
    have hρ := Matrix.realSpectralRadius_eq_of_mulVec_eq_smul hA (fun _ ↦ zero_lt_one) hAv
    rwa [← G.adjSpectralRadius_def, G.adjSpectralRadius_eq_adjEigenvalues_zero] at hρ
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), hev0] at hsum_sq
  have htail_le : ∑ i ∈ Finset.univ.erase i₀, (G.adjEigenvalues i) ^ 2 ≤
      ((n : ℝ) - 1) * |lam| ^ 2 := by
    calc ∑ i ∈ Finset.univ.erase i₀, (G.adjEigenvalues i) ^ 2
        ≤ ∑ _i ∈ Finset.univ.erase i₀, |lam| ^ 2 := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi0 : 0 < (i : ℕ) :=
            Nat.pos_of_ne_zero fun h0 ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h0)
          have habs := hG.abs_adjEigenvalues_le hi0
          rw [← sq_abs (G.adjEigenvalues i)]
          exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = (#(Finset.univ.erase i₀) : ℝ) * |lam| ^ 2 := by simp
      _ = ((n : ℝ) - 1) * |lam| ^ 2 := by
          have hc : #(Finset.univ.erase i₀) = n - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
              Fintype.card_fin, hn_eq]
          rw [hc, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hd_real : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdn_real : (d : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hd_lt_n
  have hlam_sq : 1 ≤ |lam| ^ 2 := by nlinarith
  nlinarith [abs_nonneg lam]

/-- Every $(n, d, \lambda)$-graph satisfying $0 < \beta \le 1$ and $d / |\lambda| \ge 1 / \beta^2$
is a $\beta$-graph. -/
theorem IsNDLambdaGraph.isBetaGraph [Fintype V] {G : SimpleGraph V} {n d : ℕ} {lam β : ℝ}
    (hG : IsNDLambdaGraph G n d lam) (hβ₀ : 0 < β) (hβ₁ : β ≤ 1)
    (hlam : 1 / β ^ 2 ≤ (d : ℝ) / |lam|) :
    IsBetaGraph G β := by
  classical
  have hpos_div : 0 < (d : ℝ) / |lam| := lt_of_lt_of_le (by positivity) hlam
  have hlam_ne : |lam| ≠ 0 := fun h0 ↦ by simp [h0] at hpos_div
  have hlam_pos : 0 < |lam| := lt_of_le_of_ne (abs_nonneg lam) hlam_ne.symm
  have hd_pos : 0 < (d : ℝ) := by
    by_contra hnp
    have : (d : ℝ) / |lam| ≤ 0 := div_nonpos_of_nonpos_of_nonneg (not_lt.mp hnp) hlam_pos.le
    linarith
  have hlam_le : |lam| ≤ β ^ 2 * (d : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hlam (mul_nonneg (sq_nonneg β) hlam_pos.le)
    have hl : 1 / β ^ 2 * (β ^ 2 * |lam|) = |lam| := by field_simp [hβ₀.ne']
    have hr : (d : ℝ) / |lam| * (β ^ 2 * |lam|) = β ^ 2 * (d : ℝ) := by field_simp [hlam_ne]
    linarith
  refine isBetaGraph_of_expander_mixing G hd_pos hβ₀ hβ₁ hlam_le fun A B _ ↦ ?_
  have heml := hG.abs_edgeCountBetween_sub_le A B
  rwa [G.edgeCountBetween_eq_card_filter, ← hG.card_eq] at heml

end BridgesAndTrace

/-! ### 2. Unconditional Spectral Lower Bounds on Hamiltonian Subsets -/

section SpectralLowerBounds

private lemma choose_odd_step_four_le_36 {m : ℕ} (hm : 4 ≤ m) :
    (2 * m + 7).choose (m + 3) ≤ 36 * (2 * m + 3).choose m := by
  have h1 := Nat.add_one_mul_choose_eq (2 * m + 3) m
  have h2 := Nat.add_one_mul_choose_eq (2 * m + 4) (m + 1)
  have h3 := Nat.add_one_mul_choose_eq (2 * m + 5) (m + 2)
  have h4 := Nat.add_one_mul_choose_eq (2 * m + 6) (m + 3)
  have hsymm : (2 * m + 7).choose (m + 4) = (2 * m + 7).choose (m + 3) :=
    Nat.choose_symm_of_eq_add (by omega)
  have hid : (2 * m + 7).choose (m + 3) * ((m + 1) * (m + 2) * (m + 3) * (m + 4)) =
      ((2 * m + 4) * (2 * m + 5) * (2 * m + 6) * (2 * m + 7)) * (2 * m + 3).choose m := by
    calc (2 * m + 7).choose (m + 3) * ((m + 1) * (m + 2) * (m + 3) * (m + 4))
        = ((2 * m + 7).choose (m + 4) * (m + 4)) * ((m + 1) * (m + 2) * (m + 3)) := by
            rw [hsymm]; ring
      _ = (2 * m + 7) * ((2 * m + 6).choose (m + 3) * (m + 3)) * ((m + 1) * (m + 2)) := by
            rw [← h4]; ring
      _ = (2 * m + 7) * (2 * m + 6) * ((2 * m + 5).choose (m + 2) * (m + 2)) * (m + 1) := by
            rw [← h3]; ring
      _ = (2 * m + 7) * (2 * m + 6) * (2 * m + 5) * ((2 * m + 4).choose (m + 1) * (m + 1)) := by
            rw [← h2]; ring
      _ = ((2 * m + 4) * (2 * m + 5) * (2 * m + 6) * (2 * m + 7)) * (2 * m + 3).choose m := by
            rw [← h1]; ring
  have hpoly : (2 * m + 4) * (2 * m + 5) * (2 * m + 6) * (2 * m + 7) ≤
      36 * ((m + 1) * (m + 2) * (m + 3) * (m + 4)) := by
    have f1 : 2 * m + 7 ≤ 3 * (m + 1) := by omega
    have f2 : 2 * m + 6 ≤ 2 * (m + 3) := by omega
    have f3 : 2 * m + 5 ≤ 2 * (m + 4) := by omega
    have f4 : 2 * m + 4 ≤ 2 * (m + 2) := by omega
    calc (2 * m + 4) * (2 * m + 5) * (2 * m + 6) * (2 * m + 7)
        ≤ (2 * (m + 2)) * (2 * (m + 4)) * (2 * (m + 3)) * (3 * (m + 1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul f4 f3) f2) f1
      _ = 24 * ((m + 1) * (m + 2) * (m + 3) * (m + 4)) := by ring
      _ ≤ 36 * ((m + 1) * (m + 2) * (m + 3) * (m + 4)) :=
          Nat.mul_le_mul_right _ (by decide)
  have hpos : 0 < (m + 1) * (m + 2) * (m + 3) * (m + 4) := by positivity
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc (2 * m + 7).choose (m + 3) * ((m + 1) * (m + 2) * (m + 3) * (m + 4))
      = ((2 * m + 4) * (2 * m + 5) * (2 * m + 6) * (2 * m + 7)) * (2 * m + 3).choose m := hid
    _ ≤ (36 * ((m + 1) * (m + 2) * (m + 3) * (m + 4))) * (2 * m + 3).choose m :=
        Nat.mul_le_mul_right _ hpoly
    _ = 36 * (2 * m + 3).choose m * ((m + 1) * (m + 2) * (m + 3) * (m + 4)) := by ring

/-- Binomial-ratio lower bound on Hamiltonian subsets of a nonempty $(n, d, \lambda)$-graph:
if $0 < \beta < 1$ and $d / |\lambda| \ge 1 / \beta^2$, then
$$h(G) \ge \binom{n}{\lfloor n / 2 \rfloor} \Big/
  \binom{\lfloor (1 / 2 + 3\beta) n \rfloor}{\lfloor 3\beta n \rfloor}.$$ -/
theorem ndLambdaGraph_choose_ratio_le_hamiltonianSubsetCount {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {n d : ℕ} {lam β : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β < 1) (hG : IsNDLambdaGraph G n d lam)
    (hlam : 1 / β ^ 2 ≤ (d : ℝ) / |lam|) :
    ((n.choose (n / 2) : ℝ) /
      (((⌊(1 / 2 + 3 * β) * (n : ℝ)⌋₊).choose ⌊3 * β * (n : ℝ)⌋₊ : ℕ) : ℝ)) ≤
      (hamiltonianSubsetCount G : ℝ) := by
  classical
  have hn_eq : Fintype.card V = n := hG.card_eq
  have hreg : G.IsRegularOfDegree d := hG.isRegularOfDegree
  have hpos_div : 0 < (d : ℝ) / |lam| := lt_of_lt_of_le (by positivity) hlam
  have hlam_ne : |lam| ≠ 0 := fun h0 ↦ by simp [h0] at hpos_div
  have hlam_pos : 0 < |lam| := lt_of_le_of_ne (abs_nonneg lam) hlam_ne.symm
  have hd_pos_real : 0 < (d : ℝ) := by
    by_contra hnp
    have : (d : ℝ) / |lam| ≤ 0 := div_nonpos_of_nonpos_of_nonneg (not_lt.mp hnp) hlam_pos.le
    linarith
  have hd1 : 1 ≤ d := by
    have : (0 : ℕ) < d := by exact_mod_cast hd_pos_real
    omega
  have h1_lam : 1 ≤ |lam| := one_le_abs_lam_of_isNDLambdaGraph hd1 hG
  have hd_ge_inv_sq : 1 / β ^ 2 ≤ (d : ℝ) := by
    calc 1 / β ^ 2 ≤ |lam| / β ^ 2 :=
          div_le_div_of_nonneg_right h1_lam (sq_nonneg β)
      _ = |lam| * (1 / β ^ 2) := by ring
      _ ≤ |lam| * ((d : ℝ) / |lam|) := mul_le_mul_of_nonneg_left hlam hlam_pos.le
      _ = (d : ℝ) := mul_div_cancel₀ _ hlam_ne
  have hd2 : 2 ≤ d := by
    have hsq_lt : β ^ 2 < 1 := by nlinarith
    have hgt1 : (1 : ℝ) < 1 / β ^ 2 := (one_lt_div (sq_pos_of_pos hβ₀)).mpr hsq_lt
    have hgt1_nat : 1 < d := by exact_mod_cast lt_of_lt_of_le hgt1 hd_ge_inv_sq
    omega
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hd_lt_n : d < n := by
    have hsub : G.neighborFinset v₀ ⊆ Finset.univ.erase v₀ := fun w hw ↦
      Finset.mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset v₀ w).mp hw)).symm,
        Finset.mem_univ w⟩
    have hle := Finset.card_le_card hsub
    rw [G.card_neighborFinset_eq_degree, hreg.degree_eq v₀,
      Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, hn_eq] at hle
    have hn_pos : 0 < n := hn_eq ▸ Fintype.card_pos
    omega
  have hmin_ham : d - 1 ≤ hamiltonianSubsetCount G :=
    sub_one_le_hamiltonianSubsetCount_of_minDegree G (fun v ↦ (hreg.degree_eq v).ge)
  let top := ⌊(1 / 2 + 3 * β) * (n : ℝ)⌋₊
  let bot := ⌊3 * β * (n : ℝ)⌋₊
  have hden_pos : (0 : ℝ) < ((top.choose bot : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.floor_mono
      (by linarith [Nat.cast_nonneg (α := ℝ) n] :
        3 * β * (n : ℝ) ≤ (1 / 2 + 3 * β) * (n : ℝ)))
  have htop_ge_add : n / 2 + bot ≤ top := by
    apply Nat.le_floor
    have hnhalf : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
      have : 2 * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.mul_div_le n 2
      linarith
    have hbot_le : (bot : ℝ) ≤ 3 * β * (n : ℝ) := Nat.floor_le (by positivity)
    push_cast; linarith
  by_cases hA : 3 ≤ (1 / 2 - 3 * β) * (n : ℝ)
  · have hbeta : IsBetaGraph G β := hG.isBetaGraph hβ₀ hβ₁.le hlam
    have hbd := betaGraph_choose_ratio_le_hamiltonianSubsetCount G hβ₀.le hbeta (hn_eq ▸ hA)
    rwa [hn_eq] at hbd
  · by_cases hB : (1 / 2 - 3 * β) * (n : ℝ) ≤ 0
    · have hhalf_le : (n : ℝ) / 2 ≤ 3 * β * (n : ℝ) := by linarith
      have hnhalf_bot : n / 2 ≤ bot := by
        apply Nat.le_floor
        have : 2 * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.mul_div_le n 2
        linarith
      have hn_top : n ≤ top := Nat.le_floor (by linarith)
      have hchoose_le : n.choose (n / 2) ≤ top.choose bot := by
        rcases eq_or_lt_of_le hnhalf_bot with hbot_eq | hbot_gt
        · rw [← hbot_eq]
          exact Nat.choose_le_choose (n / 2) hn_top
        · calc n.choose (n / 2)
              ≤ (n / 2 + bot).choose (n / 2) := Nat.choose_le_choose (n / 2) (by omega)
            _ = (n / 2 + bot).choose bot := Nat.choose_symm_add
            _ ≤ top.choose bot := Nat.choose_le_choose bot htop_ge_add
      have hratio_le_one : (n.choose (n / 2) : ℝ) / ((top.choose bot : ℕ) : ℝ) ≤ 1 :=
        (div_le_one hden_pos).mpr (by exact_mod_cast hchoose_le)
      have h1_le_ham : (1 : ℝ) ≤ (hamiltonianSubsetCount G : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ hamiltonianSubsetCount G)
      exact hratio_le_one.trans h1_le_ham
    · have hpos_gap : 0 < (1 / 2 - 3 * β) * (n : ℝ) := not_le.mp hB
      have hlt3 : (1 / 2 - 3 * β) * (n : ℝ) < 3 := not_le.mp hA
      have hn_pos_real : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hβ_lt_sixth : β < 1 / 6 := by
        have : 0 < 1 / 2 - 3 * β := pos_of_mul_pos_left hpos_gap hn_pos_real.le
        linarith
      have h36_lt_d : (36 : ℝ) < (d : ℝ) := by
        have hsq : β ^ 2 < 1 / 36 := by nlinarith
        have h36_inv : (36 : ℝ) < 1 / β ^ 2 := by
          rw [lt_div_iff₀ (sq_pos_of_pos hβ₀)]; linarith
        exact lt_of_lt_of_le h36_inv hd_ge_inv_sq
      have hd37 : 37 ≤ d := by
        have : 36 < d := by exact_mod_cast h36_lt_d
        omega
      have hn38 : 38 ≤ n := by omega
      let q := n / 2
      have hq19 : 19 ≤ q := by omega
      let m := q - 3
      have hm16 : 16 ≤ m := by omega
      have hq_eq : q = m + 3 := by omega
      have hm_le_bot : m ≤ bot := by
        apply Nat.le_floor
        have hq_le : (q : ℝ) ≤ (n : ℝ) / 2 := by
          have : 2 * (q : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.mul_div_le n 2
          linarith
        have hm_cast : (m : ℝ) = (q : ℝ) - 3 := by
          rw [hq_eq]; push_cast; ring
        linarith
      have hbot_mono : (2 * m + 3).choose m ≤ top.choose bot := by
        calc (2 * m + 3).choose m
            = (q + m).choose m := by congr 1; omega
          _ = (q + m).choose q := Nat.choose_symm_add.symm
          _ ≤ (q + bot).choose q := Nat.choose_le_choose q (Nat.add_le_add_left hm_le_bot q)
          _ = (q + bot).choose bot := Nat.choose_symm_add
          _ ≤ top.choose bot := Nat.choose_le_choose bot htop_ge_add
      have hchoose_36 : n.choose q ≤ 36 * top.choose bot := by
        calc n.choose q
            ≤ (2 * m + 7).choose (m + 3) := by
                rw [← hq_eq]
                exact Nat.choose_le_choose q (by omega : n ≤ 2 * m + 7)
          _ ≤ 36 * (2 * m + 3).choose m := choose_odd_step_four_le_36 (by omega)
          _ ≤ 36 * top.choose bot := Nat.mul_le_mul_left 36 hbot_mono
      have hratio_le_36 : (n.choose (n / 2) : ℝ) / ((top.choose bot : ℕ) : ℝ) ≤ 36 := by
        rw [div_le_iff₀ hden_pos]
        exact_mod_cast hchoose_36
      have h36_le_ham : (36 : ℝ) ≤ (hamiltonianSubsetCount G : ℝ) := by
        exact_mod_cast (by omega : 36 ≤ hamiltonianSubsetCount G)
      exact hratio_le_36.trans h36_le_ham

/-- Polylog-free exponential lower bound on Hamiltonian subsets of a nonempty
$(n, d, \lambda)$-graph: if $0 < \beta < 1 / 6$ and $d / |\lambda| \ge 1 / \beta^2$, then
$$h(G) \ge 2^{(1 / 2 - 3\beta) n}.$$ -/
theorem ndLambdaGraph_two_rpow_le_hamiltonianSubsetCount {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {n d : ℕ} {lam β : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β < 1 / 6) (hG : IsNDLambdaGraph G n d lam)
    (hlam : 1 / β ^ 2 ≤ (d : ℝ) / |lam|) :
    (2 : ℝ) ^ ((1 / 2 - 3 * β) * (n : ℝ)) ≤ (hamiltonianSubsetCount G : ℝ) := by
  classical
  have hpos_div : 0 < (d : ℝ) / |lam| := lt_of_lt_of_le (by positivity) hlam
  have hlam_ne : |lam| ≠ 0 := fun h0 ↦ by simp [h0] at hpos_div
  have hlam_pos : 0 < |lam| := lt_of_le_of_ne (abs_nonneg lam) hlam_ne.symm
  have hd1 : 1 ≤ d := by
    have hd_pos : 0 < (d : ℝ) := by
      by_contra hnp
      have : (d : ℝ) / |lam| ≤ 0 := div_nonpos_of_nonpos_of_nonneg (not_lt.mp hnp) hlam_pos.le
      linarith
    have : 0 < d := by exact_mod_cast hd_pos
    omega
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hn2 : 2 ≤ n := by
    have hsub : G.neighborFinset v₀ ⊆ Finset.univ.erase v₀ := fun w hw ↦
      Finset.mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset v₀ w).mp hw)).symm,
        Finset.mem_univ w⟩
    have hle := Finset.card_le_card hsub
    rw [G.card_neighborFinset_eq_degree, hG.isRegularOfDegree.degree_eq v₀,
      Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, hG.card_eq] at hle
    have hn_pos : 0 < n := hG.card_eq ▸ Fintype.card_pos
    omega
  exact (two_rpow_le_betaGraph_choose_ratio hn2 hβ₀.le hβ₁.le).trans
    (ndLambdaGraph_choose_ratio_le_hamiltonianSubsetCount hβ₀ (by linarith) hG hlam)

end SpectralLowerBounds

/-! ### 3. Intended-Domain Spectral Benchmarks -/

section SpectralBenchmarks

private lemma adjEigenvalues_top_eq_neg_one {V : Type*} [Fintype V] [DecidableEq V]
    {i : Fin (Fintype.card V)} (hi : 0 < (i : ℕ)) :
    (⊤ : SimpleGraph V).adjEigenvalues i = -1 := by
  let G : SimpleGraph V := ⊤
  have hcard2 : 2 ≤ Fintype.card V := by have := i.isLt; omega
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let b : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V) :=
    G.isHermitian_adjMatrix_real.eigenvectorBasis.reindex e.symm
  let ev : Fin (Fintype.card V) → ℝ := G.adjEigenvalues
  let T := (G.adjMatrix ℝ).toEuclideanLin
  have hb_eig : ∀ j : Fin (Fintype.card V), T (b j) = ev j • b j := fun j ↦ by
    have heig_val : G.isHermitian_adjMatrix_real.eigenvalues (e j) = ev j := by
      simp [Matrix.IsHermitian.eigenvalues, e, ev, SimpleGraph.adjEigenvalues_def]
    apply WithLp.ofLp_injective 2
    simpa [T, Matrix.toLpLin_apply, b, OrthonormalBasis.reindex_apply, heig_val] using
      G.isHermitian_adjMatrix_real.mulVec_eigenvectorBasis (e j)
  let ones : V → ℝ := Function.const V 1
  let onesE : EuclideanSpace ℝ V := WithLp.toLp 2 ones
  have hrow_sum : ∀ (j : Fin (Fintype.card V)),
      (ev j + 1) • b j = inner ℝ onesE (b j) • onesE := fun j ↦ by
    apply WithLp.ofLp_injective 2
    ext u
    have h1 : (T (b j)).ofLp u = ev j * (b j).ofLp u := by
      simpa using congrArg (fun x : EuclideanSpace ℝ V ↦ x.ofLp u) (hb_eig j)
    have h2 : (T (b j)).ofLp u + (b j).ofLp u = ∑ w : V, (b j).ofLp w := by
      change (G.adjMatrix ℝ *ᵥ (b j).ofLp) u + (b j).ofLp u = _
      rw [Matrix.mulVec, dotProduct]
      have hsplit : (∑ w : V, G.adjMatrix ℝ u w * (b j).ofLp w) + (b j).ofLp u =
          ∑ w : V, ((if u ≠ w then (1 : ℝ) else 0) * (b j).ofLp w +
            (if u = w then (b j).ofLp w else 0)) := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq Finset.univ u]
        simp [G, SimpleGraph.adjMatrix_apply]
      rw [hsplit]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      by_cases huw : u = w <;> simp [huw]
    have hinn : inner ℝ onesE (b j) = ∑ w : V, (b j).ofLp w := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, onesE, ones]
    change (ev j + 1) * (b j).ofLp u = inner ℝ onesE (b j) * 1
    rw [hinn, mul_one]
    linarith
  let i₀ : Fin (Fintype.card V) := ⟨0, by omega⟩
  have hev0 : ev i₀ = (Fintype.card V : ℝ) - 1 := by
    have hrad := G.adjSpectralRadius_eq_adjEigenvalues_zero
    rw [SimpleGraph.adjSpectralRadius_top] at hrad
    exact hrad.symm
  have hcard_ne : (Fintype.card V : ℝ) ≠ 0 := by positivity
  have hb0_eq := hrow_sum i₀
  rw [hev0, sub_add_cancel] at hb0_eq
  have hinn0_ne : inner ℝ onesE (b i₀) ≠ 0 := fun h0 ↦ by
    rw [h0, zero_smul] at hb0_eq
    exact (smul_eq_zero.mp hb0_eq).elim hcard_ne (b.orthonormal.ne_zero i₀)
  have hones_repr : onesE = ((Fintype.card V : ℝ) / inner ℝ onesE (b i₀)) • b i₀ := by
    have hsmul := congrArg ((inner ℝ onesE (b i₀))⁻¹ • ·) hb0_eq
    rw [smul_smul, smul_smul, inv_mul_cancel₀ hinn0_ne, one_smul, ← div_eq_inv_mul] at hsmul
    exact hsmul.symm
  have hi_ne0 : i₀ ≠ i := fun h ↦ by have := congrArg Fin.val h; simp [i₀] at this; omega
  have hinn_i : inner ℝ onesE (b i) = 0 := by
    rw [hones_repr, inner_smul_left, b.orthonormal.2 hi_ne0, mul_zero]
  have hbi_eq := hrow_sum i
  rw [hinn_i, zero_smul] at hbi_eq
  have hev_add : ev i + 1 = 0 := (smul_eq_zero.mp hbi_eq).resolve_right (b.orthonormal.ne_zero i)
  linarith

/-- On any finite vertex type $V$, the complete graph $\top$ is an
$(|V|, |V| - 1, 1)$-graph. -/
theorem isNDLambdaGraph_top {V : Type*} [Fintype V] :
    IsNDLambdaGraph (⊤ : SimpleGraph V) (Fintype.card V) (Fintype.card V - 1) 1 := by
  classical
  rw [isNDLambdaGraph_iff]
  refine ⟨rfl, SimpleGraph.IsRegularOfDegree.top, fun i hi ↦ ?_⟩
  rw [adjEigenvalues_top_eq_neg_one hi]
  norm_num

/-- On `Fin n`, the complete graph $K_n$ is an $(n, n - 1, 1)$-graph. -/
theorem isNDLambdaGraph_completeGraph (n : ℕ) :
    IsNDLambdaGraph (⊤ : SimpleGraph (Fin n)) n (n - 1) 1 := by
  simpa [Fintype.card_fin] using isNDLambdaGraph_top (V := Fin n)

/-- Every cocktail-party graph `SimpleGraph.cocktailPartyGraph m` on `Fin m × Bool` has nontrivial
eigenvalues in $\{0, -2\}$ and is therefore a $(2m, 2m - 2, 2)$-graph. -/
theorem isNDLambdaGraph_cocktailPartyGraph (m : ℕ) :
    IsNDLambdaGraph (SimpleGraph.cocktailPartyGraph m) (2 * m) (2 * m - 2) 2 := by
  rw [isNDLambdaGraph_iff]
  have hcard : Fintype.card (Fin m × Bool) = 2 * m := by
    simp [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
  have hreg : (SimpleGraph.cocktailPartyGraph m).IsRegularOfDegree (2 * m - 2) := fun u ↦ by
    rw [SimpleGraph.degree_cocktailPartyGraph]; omega
  refine ⟨hcard, hreg, fun i hi ↦ ?_⟩
  let G := SimpleGraph.cocktailPartyGraph m
  have hi_lt : (i : ℕ) < 2 * m := hcard ▸ i.isLt
  have hm1 : 1 ≤ m := by omega
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m × Bool)))
  let b : OrthonormalBasis (Fin (Fintype.card (Fin m × Bool))) ℝ
      (EuclideanSpace ℝ (Fin m × Bool)) :=
    G.isHermitian_adjMatrix_real.eigenvectorBasis.reindex e.symm
  let ev : Fin (Fintype.card (Fin m × Bool)) → ℝ := G.adjEigenvalues
  have hb_mulVec : ∀ j : Fin (Fintype.card (Fin m × Bool)),
      G.adjMatrix ℝ *ᵥ ⇑(b j) = ev j • ⇑(b j) := fun j ↦ by
    have heig_val : G.isHermitian_adjMatrix_real.eigenvalues (e j) = ev j := by
      simp [Matrix.IsHermitian.eigenvalues, e, ev, SimpleGraph.adjEigenvalues_def]
    simpa [b, OrthonormalBasis.reindex_apply, heig_val] using
      G.isHermitian_adjMatrix_real.mulVec_eigenvectorBasis (e j)
  rcases eq_or_lt_of_le hm1 with rfl | hm2
  · have hbot : G.adjMatrix ℝ = 0 := by
      ext u v
      simp only [G, SimpleGraph.adjMatrix_apply, SimpleGraph.cocktailPartyGraph_adj,
        Matrix.zero_apply, ite_eq_right_iff]
      intro hne
      exact False.elim (hne (Subsingleton.elim u.1 v.1))
    have hmul0 := hb_mulVec i
    rw [hbot, Matrix.zero_mulVec] at hmul0
    have hsmul0 : ev i • b i = 0 := by
      apply WithLp.ofLp_injective 2
      exact hmul0.symm
    have hev0 : ev i = 0 :=
      (smul_eq_zero.mp hsmul0).resolve_right (b.orthonormal.ne_zero i)
    change |ev i| ≤ |(2 : ℝ)|
    rw [hev0]; norm_num
  · let i₀ : Fin (Fintype.card (Fin m × Bool)) := ⟨0, by rw [hcard]; omega⟩
    have hev0 : ev i₀ = 2 * ((m : ℝ) - 1) := by
      let ones : Fin m × Bool → ℝ := Function.const _ 1
      have : Nonempty (Fin m × Bool) := ⟨(⟨0, by omega⟩, false)⟩
      have hA : ∀ x y : Fin m × Bool, 0 ≤ G.adjMatrix ℝ x y := fun x y ↦ by
        simp only [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num
      have hAv : G.adjMatrix ℝ *ᵥ ones = (((2 * m - 2 : ℕ) : ℝ)) • ones := by
        ext v; simp [G, ones, hreg.degree_eq v]
      have hρ := Matrix.realSpectralRadius_eq_of_mulVec_eq_smul hA (fun _ ↦ zero_lt_one) hAv
      rw [← G.adjSpectralRadius_def, G.adjSpectralRadius_eq_adjEigenvalues_zero] at hρ
      have hcast : ((2 * m - 2 : ℕ) : ℝ) = 2 * ((m : ℝ) - 1) := by
        rw [Nat.cast_sub (by omega : 2 ≤ 2 * m)]; push_cast; ring
      exact hρ.trans hcast
    have hb0_mem : b i₀ ∈ G.adjEuclideanEigenspace (2 * ((m : ℝ) - 1)) :=
      (G.mem_adjEuclideanEigenspace_iff _ (b i₀)).mpr (hev0 ▸ hb_mulVec i₀)
    have hbi_mem : b i ∈ G.adjEuclideanEigenspace (ev i) :=
      (G.mem_adjEuclideanEigenspace_iff _ (b i)).mpr (hb_mulVec i)
    have hne_top_ev : ev i ≠ 2 * ((m : ℝ) - 1) := fun htop_ev ↦ by
      have hbi_top : b i ∈ G.adjEuclideanEigenspace (2 * ((m : ℝ) - 1)) := htop_ev ▸ hbi_mem
      rw [SimpleGraph.mem_adjEuclideanEigenspace_cocktailPartyGraph_top hm2] at hb0_mem hbi_top
      obtain ⟨c₀, hc₀⟩ := hb0_mem
      obtain ⟨c₁, hc₁⟩ := hbi_top
      have hc₀_ne : c₀ ≠ 0 := fun h0 ↦ b.orthonormal.ne_zero i₀ (by
        apply WithLp.ofLp_injective 2; ext u; exact (hc₀ u).trans h0)
      have hc₁_ne : c₁ ≠ 0 := fun h0 ↦ b.orthonormal.ne_zero i (by
        apply WithLp.ofLp_injective 2; ext u; exact (hc₁ u).trans h0)
      have hbi_smul : b i = (c₁ / c₀) • b i₀ := by
        apply WithLp.ofLp_injective 2; ext u
        change b i u = (c₁ / c₀) * b i₀ u
        rw [hc₁ u, hc₀ u, div_mul_cancel₀ _ hc₀_ne]
      have hi_ne0 : i₀ ≠ i := fun h ↦ by have := congrArg Fin.val h; simp [i₀] at this; omega
      have horth : inner ℝ (b i₀) (b i) = 0 := b.orthonormal.2 hi_ne0
      rw [hbi_smul, inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i₀,
        one_pow, mul_one] at horth
      exact (div_ne_zero hc₁_ne hc₀_ne) horth
    have hev_cases : ev i = -2 ∨ ev i = 0 := by
      by_contra hneither
      push Not at hneither
      have hbot := SimpleGraph.adjEuclideanEigenspace_cocktailPartyGraph_eq_bot hm2
        hne_top_ev hneither.1 hneither.2
      rw [hbot, Submodule.mem_bot] at hbi_mem
      exact b.orthonormal.ne_zero i hbi_mem
    change |ev i| ≤ |(2 : ℝ)|
    rcases hev_cases with h | h <;> rw [h] <;> norm_num

/-- Concrete benchmark on `Fin 40`: the complete graph $K_{40}$ is a $(40, 39, 1)$-graph that
jointly satisfies all hypotheses of both spectral Hamiltonian-subset bounds with
$\beta = 10 / 61 < 1 / 6$ ($39 / 1 \ge (61 / 10)^2 = 37.21$). -/
theorem exists_ndLambdaGraph_benchmark_fin40 :
    IsNDLambdaGraph (⊤ : SimpleGraph (Fin 40)) 40 39 1 ∧
      (0 : ℝ) < 10 / 61 ∧ (10 / 61 : ℝ) < 1 / 6 ∧
      1 / (10 / 61 : ℝ) ^ 2 ≤ (39 : ℝ) / |(1 : ℝ)| ∧
      (2 : ℝ) ^ ((1 / 2 - 3 * (10 / 61 : ℝ)) * (40 : ℝ)) ≤
        (hamiltonianSubsetCount (⊤ : SimpleGraph (Fin 40)) : ℝ) := by
  have hG : IsNDLambdaGraph (⊤ : SimpleGraph (Fin 40)) 40 39 1 :=
    isNDLambdaGraph_completeGraph 40
  have hβ0 : (0 : ℝ) < 10 / 61 := by norm_num
  have hβ1 : (10 / 61 : ℝ) < 1 / 6 := by norm_num
  have hlam : 1 / (10 / 61 : ℝ) ^ 2 ≤ (39 : ℝ) / |(1 : ℝ)| := by norm_num
  exact ⟨hG, hβ0, hβ1, hlam,
    ndLambdaGraph_two_rpow_le_hamiltonianSubsetCount hβ0 hβ1 hG hlam⟩

/-- Concrete non-complete benchmark on `Fin 40 × Bool` ($80$ vertices): the $78$-regular
cocktail-party graph `SimpleGraph.cocktailPartyGraph 40` is a non-complete $(80, 78, 2)$-graph that
jointly satisfies all hypotheses of both spectral Hamiltonian-subset bounds with
$\beta = 10 / 61 < 1 / 6$ ($78 / 2 = 39 \ge (61 / 10)^2 = 37.21$). -/
theorem exists_noncomplete_ndLambdaGraph_benchmark :
    SimpleGraph.cocktailPartyGraph 40 ≠ ⊤ ∧
      IsNDLambdaGraph (SimpleGraph.cocktailPartyGraph 40) 80 78 2 ∧
      (0 : ℝ) < 10 / 61 ∧ (10 / 61 : ℝ) < 1 / 6 ∧
      1 / (10 / 61 : ℝ) ^ 2 ≤ (78 : ℝ) / |(2 : ℝ)| ∧
      (2 : ℝ) ^ ((1 / 2 - 3 * (10 / 61 : ℝ)) * (80 : ℝ)) ≤
        (hamiltonianSubsetCount (SimpleGraph.cocktailPartyGraph 40) : ℝ) := by
  let G := SimpleGraph.cocktailPartyGraph 40
  have hne_top : G ≠ ⊤ := fun htop ↦ by
    have hadj : G.Adj (0, false) (0, true) := by rw [htop]; simp
    exact SimpleGraph.cocktailPartyGraph_adj.mp hadj rfl
  have hG : IsNDLambdaGraph G 80 78 2 := isNDLambdaGraph_cocktailPartyGraph 40
  have hβ0 : (0 : ℝ) < 10 / 61 := by norm_num
  have hβ1 : (10 / 61 : ℝ) < 1 / 6 := by norm_num
  have hlam : 1 / (10 / 61 : ℝ) ^ 2 ≤ (78 : ℝ) / |(2 : ℝ)| := by norm_num
  exact ⟨hne_top, hG, hβ0, hβ1, hlam,
    ndLambdaGraph_two_rpow_le_hamiltonianSubsetCount hβ0 hβ1 hG hlam⟩

end SpectralBenchmarks

end Papers.arxiv_2301_07467

end
