module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soňa Pavlíková, Daniel Ševčovič, Jozef
   Širáň, "Extreme and statistical properties of eigenvalue indices of simple connected graphs",
   arXiv:2306.06860, https://arxiv.org/abs/2306.06860, DOI:
   https://doi.org/10.1016/j.disc.2023.113635. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_06860.Defs
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import PaperLib.Combinatorics.SpectralGraph.CaoHong
public import PaperLib.Combinatorics.WeightedSpectrum.Graphs

import PaperLib.Combinatorics.SpectralGraph.BipartiteExtremal
import PaperLib.Combinatorics.SpectralGraph.BipartiteSpectrum
import PaperLib.Combinatorics.SpectralGraph.MultipartiteSpectrum
import PaperLib.Combinatorics.SpectralGraph.CollatzSinogowitz
import PaperLib.Combinatorics.SimpleGraph.Energetic
import PaperLib.Analysis.Matrix.Interlacing
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# General Eigenvalue Bounds, Perturbation Estimates, and Spectral Indices

Formalization of the recalled classical eigenvalue bounds in Section 2, Powers' second-eigenvalue
bound, Proposition 2(a), Proposition 6 and its `K_{m_1, m_1}^{-e}` specialization,
Proposition 7 on universal and pendant vertex extensions, and the Caporossi–Cvetković–Gutman–Hansen
minimal spectral-power bound from `paper-clean.tex`.

## Main declarations

- **Section 2 recalled bounds**: `adjSpectralRadius_le_card_sub_one`,
  `adjSpectralRadius_eq_card_sub_one_iff_eq_top`, `two_mul_cos_pi_div_le_adjSpectralRadius`,
  `adjSpectralRadius_eq_two_mul_cos_pi_div_iff_iso_pathGraph`, `adjSpectralRadius_pathGraph_eq`,
  `adjMinEigenvalue_ge_neg_sqrt_floor_ceil`, `adjMinEigenvalue_completeBipartiteGraph_ceil_floor`,
  `adjMinEigenvalue_eq_neg_sqrt_floor_ceil_iff_iso`, `adjMinEigenvalue_le_neg_one_of_card_edge_pos`,
  `adjMinEigenvalue_top`, `adjMinEigenvalue_eq_neg_one_iff_eq_top`.
- **Powers' second-eigenvalue bound**: `neg_one_le_adjEigenvalues_one_of_connected`,
  `powers_second_eigenvalue_bound`.
- **Proposition 2(a)**: `four_le_card_of_connected_not_isCompleteMultipartite`,
  `adjEigenvalues_one_pos_of_connected_not_isCompleteMultipartite`,
  `lambdaPlus_le_of_connected_not_isCompleteMultipartite`,
  `spectralGap_and_spectralIndex_le_of_even`, `spectralGap_and_spectralIndex_le_of_odd`.
- **Proposition 6 and `K_{m_1, m_1}^{-e}` remark**:
  `isCompleteMultipartite_iff_exists_iso_completeBipartiteGraph`,
  `isBipartite_lambdaMinus_eq_neg_lambdaPlus`, `bipartite_not_complete_spectralGap_le`,
  `bipartite_not_iso_completeBipartite_spectralGap_le`,
  `spectralGap_completeEquipartiteMinusEdge_two_le`.
- **Proposition 7**: `addUniversalVertex_adjSpectralRadius_ge`,
  `exists_addPendantVertex_adjMinEigenvalue_le`.
- **Caporossi–Cvetković–Gutman–Hansen minimal energy bound**:
  `two_mul_sqrt_card_sub_one_le_spectralPower`,
  `spectralPower_eq_two_mul_sqrt_card_sub_one_iff_iso_star`.

## Source correspondence

- `paper-clean.tex:135`: classical bounds on `\lambda_{max}` (`K_m`, `P_m`) and `\lambda_{min}`
  (Constantine–Hong–Powers lower bound, `-1` upper bound on `K_m`).
- `paper-clean.tex:229-230, 237-246`: Proposition 2(a) via Smith's
  theorem and Powers' bound `-1 ≤ \lambda_2 ≤ ⌊m / 2⌋ - 1`.
- `paper-clean.tex:350-357, 361-377`: Proposition 6 for connected bipartite
  non-complete-bipartite graphs and its specialization to `K_{m_1, m_1}^{-e}`.
- `paper-clean.tex:382-391, 394-468`: Proposition 7 on adding a
  universal vertex or an optimal pendant vertex.
- `paper-clean.tex:639-645`: Caporossi et al. lower bound `\Lambda^{pow}(G) ≥ 2 \sqrt{m - 1}`
  with equality uniquely at the star `K_{m - 1, 1}`.

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2306_06860

/-! ### 1. Recalled Bounds on Maximal and Minimal Adjacency Eigenvalues -/

section RecalledBounds

private lemma single_one_dotProduct {V : Type*} [Fintype V] [DecidableEq V]
    (u : V) (f : V → ℝ) : Pi.single u (1 : ℝ) ⬝ᵥ f = f u := by
  simp [dotProduct, Pi.single_apply]

private lemma single_dotProduct {V : Type*} [Fintype V] [DecidableEq V]
    (u : V) (a : ℝ) (f : V → ℝ) : Pi.single u a ⬝ᵥ f = a * f u := by
  simp [dotProduct, Pi.single_apply]

private lemma mulVec_single_one {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (u x : V) : (A *ᵥ Pi.single u (1 : ℝ)) x = A x u := by
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- The adjacency spectral radius of any finite simple graph on a nonempty vertex set is at most
`|V| - 1`. -/
theorem adjSpectralRadius_le_card_sub_one {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.adjSpectralRadius ≤ (Fintype.card V : ℝ) - 1 := by
  classical
  have hmono : G.adjSpectralRadius ≤ (⊤ : SimpleGraph V).adjSpectralRadius :=
    SimpleGraph.adjSpectralRadius_mono le_top
  simpa only [SimpleGraph.adjSpectralRadius_top] using hmono

/-- A connected finite simple graph attains `G.adjSpectralRadius = |V| - 1` if and only if it is
the complete graph `⊤`. -/
theorem adjSpectralRadius_eq_card_sub_one_iff_eq_top {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) :
    G.adjSpectralRadius = (Fintype.card V : ℝ) - 1 ↔ G = ⊤ := by
  classical
  have : Nonempty V := hconn.nonempty
  rw [← SimpleGraph.adjSpectralRadius_top (V := V)]
  exact (SimpleGraph.connected_top (V := V)).adjSpectralRadius_eq_iff_eq_of_le_right le_top

/-- Every connected finite simple graph `G` satisfies
`2 * cos(π / (|V| + 1)) ≤ G.adjSpectralRadius`. -/
theorem two_mul_cos_pi_div_le_adjSpectralRadius {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) :
    2 * Real.cos (Real.pi / ((Fintype.card V : ℝ) + 1)) ≤ G.adjSpectralRadius :=
  hconn.two_mul_cos_pi_div_le_adjSpectralRadius

/-- A connected finite simple graph `G` attains `G.adjSpectralRadius = 2 * cos(π / (|V| + 1))`
if and only if `G` is isomorphic to `pathGraph |V|`. -/
theorem adjSpectralRadius_eq_two_mul_cos_pi_div_iff_iso_pathGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) :
    G.adjSpectralRadius = 2 * Real.cos (Real.pi / ((Fintype.card V : ℝ) + 1)) ↔
      Nonempty (G ≃g SimpleGraph.pathGraph (Fintype.card V)) :=
  hconn.adjSpectralRadius_eq_two_mul_cos_pi_div_iff_nonempty_iso

/-- For `1 ≤ m`, the `m`-vertex path graph has adjacency spectral radius `2 * cos(π / (m + 1))`. -/
theorem adjSpectralRadius_pathGraph_eq {m : ℕ} (hm : 1 ≤ m) :
    (SimpleGraph.pathGraph m).adjSpectralRadius =
      2 * Real.cos (Real.pi / ((m : ℝ) + 1)) :=
  SimpleGraph.adjSpectralRadius_pathGraph (by omega)

private def completeBipartiteGraphComm (α β : Type*) :
    completeBipartiteGraph α β ≃g completeBipartiteGraph β α where
  __ := Equiv.sumComm α β
  map_rel_iff' := by rintro (a | b) (a' | b') <;> simp

/-- **Constantine–Hong–Powers lower bound**: every finite simple graph `G` on `V` satisfies
`-√(⌊|V| / 2⌋ · ⌈|V| / 2⌉) ≤ G.adjMinEigenvalue`. -/
theorem adjMinEigenvalue_ge_neg_sqrt_floor_ceil {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    -Real.sqrt (((Fintype.card V / 2 : ℕ) : ℝ) * (((Fintype.card V + 1) / 2 : ℕ) : ℝ)) ≤
      G.adjMinEigenvalue := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [G.adjMinEigenvalue_isEmpty, Fintype.card_eq_zero]; simp
  · obtain ⟨H, -, hHbip, hHle⟩ := G.exists_spanning_isBipartite_adjMinEigenvalue_le
    have hrad : H.adjSpectralRadius ≤
        Real.sqrt (((Fintype.card V / 2 : ℕ) : ℝ) * (((Fintype.card V + 1) / 2 : ℕ) : ℝ)) :=
      hHbip.adjSpectralRadius_le_sqrt_div_two_mul
    linarith [hHle, hHbip.adjMinEigenvalue_eq_neg_adjSpectralRadius]

/-- The balanced complete bipartite graph `K_{⌈m / 2⌉, ⌊m / 2⌋}` attains the Constantine–Hong–Powers
lower bound `-√(⌊m / 2⌋ · ⌈m / 2⌉)`. -/
theorem adjMinEigenvalue_completeBipartiteGraph_ceil_floor (m : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin ((m + 1) / 2)) (Fin (m / 2))).Adj] :
    (completeBipartiteGraph (Fin ((m + 1) / 2)) (Fin (m / 2))).adjMinEigenvalue =
      -Real.sqrt (((m / 2 : ℕ) : ℝ) * (((m + 1) / 2 : ℕ) : ℝ)) := by
  rw [SimpleGraph.adjMinEigenvalue_completeBipartiteGraph_fin, mul_comm]

/-- A connected finite simple graph attains the Constantine–Hong–Powers lower bound
`-√(⌊|V| / 2⌋ · ⌈|V| / 2⌉)` if and only if it is isomorphic to `K_{⌈|V| / 2⌉, ⌊|V| / 2⌋}`. -/
theorem adjMinEigenvalue_eq_neg_sqrt_floor_ceil_iff_iso {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) :
    G.adjMinEigenvalue =
      -Real.sqrt (((Fintype.card V / 2 : ℕ) : ℝ) * (((Fintype.card V + 1) / 2 : ℕ) : ℝ)) ↔
      Nonempty (G ≃g completeBipartiteGraph
        (Fin ((Fintype.card V + 1) / 2)) (Fin (Fintype.card V / 2))) := by
  classical
  refine ⟨fun heq ↦ ?_, fun ⟨φ⟩ ↦ ?_⟩
  · obtain ⟨H, -, hHbip, hspec⟩ := hconn.exists_spanning_isBipartite_adjMinEigenvalue_le
    have hH_ge := adjMinEigenvalue_ge_neg_sqrt_floor_ceil H
    have hHG_eq : H = G := hspec.2.mp (by linarith [hspec.1])
    have hGbip : G.IsBipartite := hHG_eq ▸ hHbip
    have hGrad : G.adjSpectralRadius = Real.sqrt (((Fintype.card V / 2 : ℕ) : ℝ) *
        (((Fintype.card V + 1) / 2 : ℕ) : ℝ)) := by
      linarith [hGbip.adjMinEigenvalue_eq_neg_adjSpectralRadius]
    obtain ⟨ψ⟩ := (hconn.adjSpectralRadius_eq_sqrt_div_two_mul_iff_nonempty_iso hGbip).mp hGrad
    exact ⟨ψ.trans (completeBipartiteGraphComm _ _)⟩
  · rw [φ.adjMinEigenvalue_eq, adjMinEigenvalue_completeBipartiteGraph_ceil_floor]

/-- Any finite simple graph with at least one edge satisfies `G.adjMinEigenvalue ≤ -1`. -/
theorem adjMinEigenvalue_le_neg_one_of_card_edge_pos {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (he : 0 < G.edgeFinset.card) :
    G.adjMinEigenvalue ≤ -1 := by
  classical
  obtain ⟨⟨u, v⟩, he_mem⟩ := Finset.card_pos.mp he
  have huv : G.Adj u v := G.mem_edgeFinset.mp he_mem
  have hne : u ≠ v := huv.ne
  let c : V → ℝ := Pi.single u (1 : ℝ) - Pi.single v (1 : ℝ)
  have hc_dot : c ⬝ᵥ c = 2 := by
    rw [sub_dotProduct, single_one_dotProduct, single_one_dotProduct]
    simp [c, hne, hne.symm]
    norm_num
  have hquad : c ⬝ᵥ (G.adjMatrix ℝ *ᵥ c) = -2 := by
    rw [sub_dotProduct, single_one_dotProduct, single_one_dotProduct, Matrix.mulVec_sub]
    simp only [Pi.sub_apply, mulVec_single_one, SimpleGraph.adjMatrix_apply, SimpleGraph.irrefl,
      huv, huv.symm, ↓reduceIte]
    norm_num
  have hray := G.adjMinEigenvalue_mul_dotProduct_le c
  rw [hc_dot, hquad] at hray
  linarith

private lemma adjEigenvalues_top_eq_neg_one_of_ne_zero {V : Type*} [Fintype V] [DecidableEq V]
    (hcard : 2 ≤ Fintype.card V) [DecidableRel (⊤ : SimpleGraph V).Adj]
    {j : Fin (Fintype.card V)} (hj : j ≠ ⟨0, by omega⟩) :
    (⊤ : SimpleGraph V).adjEigenvalues j = -1 := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hdec : ‹DecidableRel (⊤ : SimpleGraph V).Adj› =
      fun a b ↦ SimpleGraph.Top.adjDecidable V a b := Subsingleton.elim _ _
  subst hdec
  have hne1 : Polynomial.X - Polynomial.C ((Fintype.card V : ℝ) - 1) ≠ 0 :=
    Polynomial.X_sub_C_ne_zero _
  have hne2 : (Polynomial.X + (1 : Polynomial ℝ)) ^ (Fintype.card V - 1) ≠ 0 :=
    pow_ne_zero _ (by
      rw [show Polynomial.X + (1 : Polynomial ℝ) = Polynomial.X - Polynomial.C (-1) by
        simp [sub_neg_eq_add]]
      exact Polynomial.X_sub_C_ne_zero _)
  have hroots : ((⊤ : SimpleGraph V).adjMatrix ℝ).charpoly.roots =
      ((Fintype.card V : ℝ) - 1) ::ₘ Multiset.replicate (Fintype.card V - 1) (-1) := by
    rw [SimpleGraph.charpoly_adjMatrix_top_real, Polynomial.roots_mul (mul_ne_zero hne1 hne2),
      Polynomial.roots_X_sub_C, show Polynomial.X + (1 : Polynomial ℝ) = Polynomial.X -
        Polynomial.C (-1) by simp [sub_neg_eq_add],
      Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton,
      Multiset.singleton_add]
  have hmem : ∀ k : Fin (Fintype.card V),
      (⊤ : SimpleGraph V).adjEigenvalues k = (Fintype.card V : ℝ) - 1 ∨
        (⊤ : SimpleGraph V).adjEigenvalues k = -1 := fun k ↦ by
    have hk : (⊤ : SimpleGraph V).adjEigenvalues k ∈
        ((Fintype.card V : ℝ) - 1) ::ₘ Multiset.replicate (Fintype.card V - 1) (-1) := by
      rw [← hroots, SimpleGraph.roots_charpoly_adjMatrix_real]
      exact Multiset.mem_map.mpr ⟨k, Finset.mem_univ k, rfl⟩
    rcases Multiset.mem_cons.mp hk with h | h
    · exact Or.inl h
    · exact Or.inr (Multiset.mem_replicate.mp h).2
  have hge_neg1 : ∀ k : Fin (Fintype.card V), -1 ≤ (⊤ : SimpleGraph V).adjEigenvalues k := by
    intro k
    have hm2 : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
    rcases hmem k with h | h <;> linarith
  rcases hmem j with htop | hneg
  · exfalso
    have h0 : (⊤ : SimpleGraph V).adjEigenvalues ⟨0, by omega⟩ = (Fintype.card V : ℝ) - 1 := by
      rw [← SimpleGraph.adjSpectralRadius_eq_adjEigenvalues_zero, SimpleGraph.adjSpectralRadius_top]
    have hsum := (⊤ : SimpleGraph V).sum_adjEigenvalues_eq_zero
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin (Fintype.card V))),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)] at hsum
    have hrest : -(((Fintype.card V - 2 : ℕ) : ℝ)) ≤
        ∑ k ∈ (Finset.univ.erase ⟨0, by omega⟩).erase j,
          (⊤ : SimpleGraph V).adjEigenvalues k := by
      calc
        -(((Fintype.card V - 2 : ℕ) : ℝ))
            = ∑ _k ∈ (Finset.univ.erase ⟨0, by omega⟩).erase j, (-1 : ℝ) := by
                rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_erase.mpr
                  ⟨hj, Finset.mem_univ j⟩), Finset.card_erase_of_mem (Finset.mem_univ _),
                  Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_neg_one,
                  show Fintype.card V - 1 - 1 = Fintype.card V - 2 by omega]
        _ ≤ ∑ k ∈ (Finset.univ.erase ⟨0, by omega⟩).erase j,
              (⊤ : SimpleGraph V).adjEigenvalues k := Finset.sum_le_sum fun k _ ↦ hge_neg1 k
    have hcast : ((Fintype.card V - 2 : ℕ) : ℝ) = (Fintype.card V : ℝ) - 2 := by
      rw [Nat.cast_sub hcard, Nat.cast_two]
    have hm2 : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hcard
    linarith
  · exact hneg

/-- On any vertex type with `2 ≤ |V|`, the complete graph has `adjMinEigenvalue = -1`. -/
theorem adjMinEigenvalue_top {V : Type*} [Fintype V] (hcard : 2 ≤ Fintype.card V)
    [DecidableRel (⊤ : SimpleGraph V).Adj] :
    (⊤ : SimpleGraph V).adjMinEigenvalue = -1 := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  rw [SimpleGraph.adjMinEigenvalue_eq_adjEigenvalues_last]
  refine adjEigenvalues_top_eq_neg_one_of_ne_zero hcard ?_
  intro h
  have := congrArg Fin.val h
  dsimp at this
  omega

private lemma exists_induced_p3_of_walk_not_adj {V : Type*} {G : SimpleGraph V} :
    ∀ (n : ℕ) {x z : V} (p : G.Walk x z),
      p.length = n → x ≠ z → ¬ G.Adj x z →
      ∃ u v w : V, u ≠ v ∧ v ≠ w ∧ u ≠ w ∧ G.Adj u v ∧ G.Adj v w ∧ ¬ G.Adj u w := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x z p hlen hxz hnadj
    cases p with
    | nil => exact absurd rfl hxz
    | @cons _ y _ hxy q =>
      have hyz : y ≠ z := fun h ↦ hnadj (h ▸ hxy)
      by_cases hadj_yz : G.Adj y z
      · exact ⟨x, y, z, hxy.ne, hadj_yz.ne, hxz, hxy, hadj_yz, hnadj⟩
      · exact ih q.length (by rw [← hlen, SimpleGraph.Walk.length_cons]; omega) q rfl hyz hadj_yz

private lemma exists_induced_p3_of_connected_ne_top {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (hne : G ≠ ⊤) :
    ∃ u v w : V, u ≠ v ∧ v ≠ w ∧ u ≠ w ∧ G.Adj u v ∧ G.Adj v w ∧ ¬ G.Adj u w := by
  have hex : ∃ a c : V, a ≠ c ∧ ¬ G.Adj a c := by
    by_contra hall
    push Not at hall
    exact hne (by
      ext a c; simp only [SimpleGraph.top_adj]; exact ⟨fun h ↦ h.ne, fun h ↦ hall a c h⟩)
  obtain ⟨a, c, hac, hnadj⟩ := hex
  obtain ⟨p⟩ := hconn a c
  exact exists_induced_p3_of_walk_not_adj p.length p rfl hac hnadj

/-- A connected finite simple graph on at least `2` vertices has `G.adjMinEigenvalue = -1` if and
only if it is the complete graph `⊤`. -/
theorem adjMinEigenvalue_eq_neg_one_iff_eq_top {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    G.adjMinEigenvalue = -1 ↔ G = ⊤ := by
  classical
  refine ⟨fun heq ↦ ?_, fun htop ↦ by subst htop; exact adjMinEigenvalue_top hcard⟩
  by_contra hne
  obtain ⟨u, v, w, huv, hvw, huw, hadj_uv, hadj_vw, hnadj_uw⟩ :=
    exists_induced_p3_of_connected_ne_top hconn hne
  let c : V → ℝ := Pi.single u (1 : ℝ) + Pi.single w (1 : ℝ) - Pi.single v (Real.sqrt 2)
  have hc_dot : c ⬝ᵥ c = 4 := by
    rw [sub_dotProduct, add_dotProduct, single_one_dotProduct, single_one_dotProduct,
      single_dotProduct]
    simp [c, huv, hvw, huw, huv.symm, hvw.symm, huw.symm]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hquad : c ⬝ᵥ (G.adjMatrix ℝ *ᵥ c) = -4 * Real.sqrt 2 := by
    have hnadj_wu : ¬ G.Adj w u := fun h ↦ hnadj_uw h.symm
    have hv_smul : Pi.single v (Real.sqrt 2) = Real.sqrt 2 • Pi.single v (1 : ℝ) := by
      ext x; simp [Pi.single_apply]
    have hmc : G.adjMatrix ℝ *ᵥ c = (G.adjMatrix ℝ *ᵥ Pi.single u (1 : ℝ) +
        G.adjMatrix ℝ *ᵥ Pi.single w (1 : ℝ)) -
        Real.sqrt 2 • (G.adjMatrix ℝ *ᵥ Pi.single v (1 : ℝ)) := by
      simp [c, hv_smul, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul]
    rw [show c ⬝ᵥ (G.adjMatrix ℝ *ᵥ c) =
        (Pi.single u (1 : ℝ) + Pi.single w (1 : ℝ) - Pi.single v (Real.sqrt 2)) ⬝ᵥ
          (G.adjMatrix ℝ *ᵥ c) from rfl,
      hmc, sub_dotProduct, add_dotProduct, single_one_dotProduct, single_one_dotProduct,
      single_dotProduct]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec_single_one,
      SimpleGraph.adjMatrix_apply, SimpleGraph.irrefl, hadj_uv, hadj_uv.symm, hadj_vw,
      hadj_vw.symm, hnadj_uw, hnadj_wu, ↓reduceIte]
    ring
  have hray := G.adjMinEigenvalue_mul_dotProduct_le c
  rw [hc_dot, hquad, heq] at hray
  have hlt : (1 : ℝ) < Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  linarith

end RecalledBounds

/-! ### 2. Powers' Bound on the Second Largest Eigenvalue -/

section PowersBound

/-- For any connected finite simple graph `G` on `|V| ≥ 2` vertices, the second largest
eigenvalue satisfies `-1 ≤ G.adjEigenvalues 1`. -/
theorem neg_one_le_adjEigenvalues_one_of_connected {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    -1 ≤ G.adjEigenvalues ⟨1, by omega⟩ := by
  by_cases htop : G = ⊤
  · subst htop
    rw [adjEigenvalues_top_eq_neg_one_of_ne_zero hcard (by simp [Fin.ext_iff])]
  · obtain ⟨u, v, w, huv, hvw, huw, hadj_uv, hadj_vw, hnadj_uw⟩ :=
      exists_induced_p3_of_connected_ne_top hconn htop
    let f : Fin 3 ↪ V :=
      { toFun := ![u, v, w]
        inj' := fun a b hab ↦ by
          fin_cases a <;> fin_cases b
          · rfl
          · exact absurd hab huv
          · exact absurd hab huw
          · exact absurd hab.symm huv
          · rfl
          · exact absurd hab hvw
          · exact absurd hab.symm huw
          · exact absurd hab.symm hvw
          · rfl }
    have hnadj_wu : ¬ G.Adj w u := fun h ↦ hnadj_uw h.symm
    have hf0 : f 0 = u := rfl
    have hf1 : f 1 = v := rfl
    have hf2 : f 2 = w := rfl
    have hsub_eq : (G.adjMatrix ℝ).submatrix f f = (SimpleGraph.pathGraph 3).adjMatrix ℝ := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.submatrix_apply, hf0, hf1, hf2, SimpleGraph.adjMatrix_apply,
          SimpleGraph.pathGraph_adj, hadj_uv, hadj_uv.symm, hadj_vw, hadj_vw.symm,
          hnadj_uw, hnadj_wu]
    have hupper := (Matrix.Interlaces.submatrix G.isHermitian_adjMatrix_real f).eigenvaluesInc_le
      ⟨1, by simp⟩
    have hcard_ge : 3 ≤ Fintype.card V := by simpa using Fintype.card_le_of_embedding f
    have heigB : (G.isHermitian_adjMatrix_real.submatrix f).eigenvaluesInc ⟨1, by simp⟩ =
        (SimpleGraph.pathGraph 3).adjEigenvalues ⟨1, by simp⟩ := by
      rw [Matrix.IsHermitian.eigenvaluesInc_congr hsub_eq
        (G.isHermitian_adjMatrix_real.submatrix f)
        (SimpleGraph.pathGraph 3).isHermitian_adjMatrix_real,
        Matrix.IsHermitian.eigenvaluesInc_def, ← SimpleGraph.adjEigenvalues_def]
      rfl
    have heigA : G.isHermitian_adjMatrix_real.eigenvaluesInc
        ⟨1 + (Fintype.card V - Fintype.card (Fin 3)), by simp only [Fintype.card_fin]; omega⟩ =
        G.adjEigenvalues ⟨1, by omega⟩ := by
      rw [Matrix.IsHermitian.eigenvaluesInc_def, ← SimpleGraph.adjEigenvalues_def]
      congr 1; ext; simp [Fin.rev]; omega
    have hp3_zero : (SimpleGraph.pathGraph 3).adjEigenvalues ⟨1, by simp⟩ = 0 := by
      have hi : (⟨1, by simp⟩ : Fin (Fintype.card (Fin 3))) =
          Fin.cast (Fintype.card_fin 3).symm ⟨1, by decide⟩ := rfl
      rw [hi, SimpleGraph.adjEigenvalues_pathGraph_eq_pathAdjEigenvalue 3 ⟨1, by decide⟩,
        SimpleGraph.pathAdjEigenvalue_apply]
      simp only [Nat.cast_one, Nat.cast_ofNat]
      rw [show ((1 : ℝ) + 1) * Real.pi / (3 + 1) = Real.pi / 2 by ring,
        Real.cos_pi_div_two, mul_zero]
    rw [heigB, heigA, hp3_zero] at hupper
    linarith

private lemma exists_pos_nonempty_of_orth {V : Type*} [Fintype V] {u w : V → ℝ}
    (hu : ∀ x, 0 < u x) (hw : w ≠ 0) (horth : u ⬝ᵥ w = 0) :
    (Finset.univ.filter fun x ↦ 0 < w x).Nonempty := by
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  have hle : ∀ x, w x ≤ 0 := fun x ↦ by
    by_contra hgt
    exact Finset.notMem_empty x (hempty ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ x, not_le.mp hgt⟩)
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hw
  have hsum_neg : u ⬝ᵥ w < 0 := by
    classical
    simp only [dotProduct]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₀)]
    have hterm : u x₀ * w x₀ < 0 := mul_neg_of_pos_of_neg (hu x₀) ((hle x₀).lt_of_ne hx₀)
    have hrest : ∑ x ∈ Finset.univ.erase x₀, u x * w x ≤ 0 :=
      Finset.sum_nonpos fun x _ ↦ mul_nonpos_of_nonneg_of_nonpos (hu x).le (hle x)
    linarith
  linarith

/-- **Powers' upper bound**: for any connected finite simple graph `G` on `|V| ≥ 2` vertices,
`G.adjEigenvalues 1 ≤ ⌊|V| / 2⌋ - 1`. -/
theorem powers_second_eigenvalue_bound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    G.adjEigenvalues ⟨1, by omega⟩ ≤ ((Fintype.card V / 2 : ℕ) : ℝ) - 1 := by
  have hpos_ne : Nonempty V := hconn.nonempty
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, hu_pos, -, hu_eig⟩ := hconn.exists_pos_unit_eigenvector_adjSpectralRadius
  let hA := G.isHermitian_adjMatrix_real
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let v₀ : V → ℝ := ⇑(hA.eigenvectorBasis (e ⟨0, by omega⟩))
  let v₁ : V → ℝ := ⇑(hA.eigenvectorBasis (e ⟨1, by omega⟩))
  have hv₀_eig : G.adjMatrix ℝ *ᵥ v₀ = G.adjSpectralRadius • v₀ := by
    have h := hA.mulVec_eigenvectorBasis (e ⟨0, by omega⟩)
    rwa [hA.eigenvalues_apply_equivOfCardEq, ← SimpleGraph.adjEigenvalues_def,
      ← G.adjSpectralRadius_eq_adjEigenvalues_zero] at h
  have hv₁_eig : G.adjMatrix ℝ *ᵥ v₁ = G.adjEigenvalues ⟨1, by omega⟩ • v₁ := by
    have h := hA.mulVec_eigenvectorBasis (e ⟨1, by omega⟩)
    rwa [hA.eigenvalues_apply_equivOfCardEq, ← SimpleGraph.adjEigenvalues_def] at h
  have hv₀_ne : v₀ ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.2 (hA.eigenvectorBasis.orthonormal.ne_zero (e ⟨0, by omega⟩))
  have hv₁_ne : v₁ ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.2 (hA.eigenvectorBasis.orthonormal.ne_zero (e ⟨1, by omega⟩))
  have hv₀₁_orth : v₀ ⬝ᵥ v₁ = 0 := by
    have hne : e ⟨0, by omega⟩ ≠ e ⟨1, by omega⟩ := e.injective.ne (by simp [Fin.ext_iff])
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] using
      hA.eigenvectorBasis.orthonormal.2 hne
  obtain ⟨c, hc⟩ := hconn.isIrreducible_adjMatrix.exists_eq_smul_of_mulVec_eq_smul
    hu_pos hu_eig hv₀_eig
  have hc_ne : c ≠ 0 := fun hc0 ↦ hv₀_ne (by rw [hc, hc0, zero_smul])
  have hu_orth : u ⬝ᵥ v₁ = 0 := by
    rw [hc, smul_dotProduct, smul_eq_mul, mul_eq_zero] at hv₀₁_orth
    exact hv₀₁_orth.resolve_left hc_ne
  let Spos := Finset.univ.filter fun x ↦ 0 < v₁ x
  let Sneg := Finset.univ.filter fun x ↦ 0 < (-v₁) x
  have hSpos_ne : Spos.Nonempty := exists_pos_nonempty_of_orth hu_pos hv₁_ne hu_orth
  have hSneg_ne : Sneg.Nonempty :=
    exists_pos_nonempty_of_orth hu_pos (neg_ne_zero.mpr hv₁_ne)
      (by rw [dotProduct_neg, hu_orth, neg_zero])
  have hdisj : Disjoint Spos Sneg :=
    Finset.disjoint_filter.mpr fun x _ h1 h2 ↦ by simp at h2; linarith
  have hcard_sum : Spos.card + Sneg.card ≤ Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj]; exact Finset.card_le_univ _
  have hpick : ∃ w : V → ℝ, G.adjMatrix ℝ *ᵥ w = G.adjEigenvalues ⟨1, by omega⟩ • w ∧
      (Finset.univ.filter fun x ↦ 0 < w x).Nonempty ∧
      (Finset.univ.filter fun x ↦ 0 < w x).card ≤ Fintype.card V / 2 := by
    by_cases hle : Spos.card ≤ Fintype.card V / 2
    · exact ⟨v₁, hv₁_eig, hSpos_ne, hle⟩
    · have hSneg_le : Sneg.card ≤ Fintype.card V / 2 := by omega
      exact ⟨-v₁, by rw [Matrix.mulVec_neg, hv₁_eig, smul_neg], hSneg_ne, hSneg_le⟩
  obtain ⟨w, hw_eig, hS_ne, hS_le⟩ := hpick
  let S : Finset V := Finset.univ.filter fun x ↦ 0 < w x
  obtain ⟨x₀, hx₀_mem, hx₀_max⟩ := Finset.exists_max_image S w hS_ne
  have hwx₀_pos : 0 < w x₀ := (Finset.mem_filter.mp hx₀_mem).2
  have hrow : G.adjEigenvalues ⟨1, by omega⟩ * w x₀ = ∑ y ∈ G.neighborFinset x₀, w y := by
    have h := congrFun hw_eig x₀
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at h
    rw [← h, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y ↦ G.Adj x₀ y)]
    have hzero : ∑ y ∈ Finset.univ.filter (fun y ↦ ¬ G.Adj x₀ y),
        G.adjMatrix ℝ x₀ y * w y = 0 :=
      Finset.sum_eq_zero fun y hy ↦ by
        simp [SimpleGraph.adjMatrix_apply, (Finset.mem_filter.mp hy).2]
    rw [hzero, add_zero]
    refine Finset.sum_nbij' id id
      (fun y hy ↦ (G.mem_neighborFinset x₀ y).mpr (Finset.mem_filter.mp hy).2)
      (fun y hy ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (G.mem_neighborFinset x₀ y).mp hy⟩)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun y hy ↦ by
        simp [SimpleGraph.adjMatrix_apply, (Finset.mem_filter.mp hy).2]
  have hsplit := (Finset.sum_filter_add_sum_filter_not (G.neighborFinset x₀) (· ∈ S) w).symm
  have hnonpos : ∑ y ∈ (G.neighborFinset x₀).filter (· ∉ S), w y ≤ 0 :=
    Finset.sum_nonpos fun y hy ↦ not_lt.mp fun hgt ↦
      (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hgt⟩)
  have hpos_sum : ∑ y ∈ (G.neighborFinset x₀).filter (· ∈ S), w y ≤
      (((G.neighborFinset x₀).filter (· ∈ S)).card : ℝ) * w x₀ := by
    calc ∑ y ∈ (G.neighborFinset x₀).filter (· ∈ S), w y
        ≤ ∑ _y ∈ (G.neighborFinset x₀).filter (· ∈ S), w x₀ :=
          Finset.sum_le_sum fun y hy ↦ hx₀_max y (Finset.mem_filter.mp hy).2
      _ = (((G.neighborFinset x₀).filter (· ∈ S)).card : ℝ) * w x₀ := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hsub : (G.neighborFinset x₀).filter (· ∈ S) ⊆ S.erase x₀ := fun y hy ↦
    Finset.mem_erase.mpr ⟨((G.mem_neighborFinset x₀ y).mp (Finset.mem_filter.mp hy).1).ne.symm,
      (Finset.mem_filter.mp hy).2⟩
  have hcard_le_half : ((G.neighborFinset x₀).filter (· ∈ S)).card ≤ Fintype.card V / 2 - 1 := by
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hx₀_mem] at h1
    have hS1 : 1 ≤ S.card := Finset.card_pos.mpr ⟨x₀, hx₀_mem⟩
    change S.card ≤ Fintype.card V / 2 at hS_le
    omega
  have hcard_real : (((G.neighborFinset x₀).filter (· ∈ S)).card : ℝ) ≤
      ((Fintype.card V / 2 : ℕ) : ℝ) - 1 := by
    have h1 : (((G.neighborFinset x₀).filter (· ∈ S)).card : ℝ) ≤
        ((Fintype.card V / 2 - 1 : ℕ) : ℝ) := by exact_mod_cast hcard_le_half
    rwa [Nat.cast_sub (by omega : 1 ≤ Fintype.card V / 2), Nat.cast_one] at h1
  have hmul_le : G.adjEigenvalues ⟨1, by omega⟩ * w x₀ ≤
      (((Fintype.card V / 2 : ℕ) : ℝ) - 1) * w x₀ := by
    have h2 := mul_le_mul_of_nonneg_right hcard_real hwx₀_pos.le
    linarith
  exact le_of_mul_le_mul_right hmul_le hwx₀_pos

end PowersBound

/-! ### 3. Bounds for Connected Graphs Not Complete Multipartite -/

section NotCompleteMultipartite

private lemma support_eq_univ_of_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) : G.support = Set.univ := by
  ext v
  simp only [Set.mem_univ, iff_true]
  obtain ⟨w, hw⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card V) v
  obtain ⟨p⟩ := hconn v w
  cases p with
  | nil => exact absurd rfl hw.symm
  | cons hadj _ => exact hadj.mem_support_left

/-- Every connected non-complete-multipartite finite simple graph has at least `4` vertices. -/
theorem four_le_card_of_connected_not_isCompleteMultipartite {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (hncm : ¬ G.IsCompleteMultipartite) :
    4 ≤ Fintype.card V := by
  classical
  rw [SimpleGraph.isCompleteMultipartite_iff_forall] at hncm
  push Not at hncm
  obtain ⟨u, v, w, hnuv, hnvw, hadj_uw⟩ := hncm
  have huv : u ≠ v := fun h ↦ hnvw (h ▸ hadj_uw)
  have hvw : v ≠ w := fun h ↦ hnuv (h ▸ hadj_uw)
  have huw : u ≠ w := hadj_uw.ne
  obtain ⟨p⟩ := hconn v u
  cases p with
  | nil => exact absurd rfl huv.symm
  | @cons _ z _ hvz _ =>
    have hzu : z ≠ u := fun h ↦ hnuv (h ▸ hvz).symm
    have hzv : z ≠ v := hvz.ne.symm
    have hzw : z ≠ w := fun h ↦ hnvw (h ▸ hvz)
    have hcard : ({u, v, w, z} : Finset V).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [huv, huw, hzu.symm]),
        Finset.card_insert_of_notMem (by simp [hvw, hzv.symm]), Finset.card_pair hzw.symm]
    exact hcard ▸ Finset.card_le_univ _

/-- Every connected non-complete-multipartite finite simple graph has strictly positive second
largest adjacency eigenvalue `0 < G.adjEigenvalues 1`. -/
theorem adjEigenvalues_one_pos_of_connected_not_isCompleteMultipartite {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hncm : ¬ G.IsCompleteMultipartite) :
    0 < G.adjEigenvalues ⟨1, by
      have := four_le_card_of_connected_not_isCompleteMultipartite hconn hncm; omega⟩ := by
  have : Nonempty V := hconn.nonempty
  have h4 := four_le_card_of_connected_not_isCompleteMultipartite hconn hncm
  have hsupp : G.support = Set.univ := support_eq_univ_of_connected hconn (by omega)
  have hnot_smith : (Finset.univ.filter fun i ↦ 0 < G.adjEigenvalues i).card ≠ 1 := by
    intro h1
    rw [SimpleGraph.card_pos_adjEigenvalues_eq_one_iff] at h1
    apply hncm
    have hiso : G.induce G.support ≃g G :=
      { toFun := Subtype.val, invFun := fun v ↦ ⟨v, hsupp ▸ Set.mem_univ v⟩,
        left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
    exact hiso.isCompleteMultipartite_iff.mp h1.2
  by_contra hle
  push Not at hle
  have hpos0 : 0 < G.adjEigenvalues ⟨0, by omega⟩ := by
    rw [← G.adjSpectralRadius_eq_adjEigenvalues_zero,
      ← SimpleGraph.spectralRadius_eq_adjSpectralRadius,
      SimpleGraph.spectralRadius_pos_iff_card_edgeFinset_pos]
    obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
    obtain ⟨p⟩ := hconn u v
    cases p with
    | nil => exact absurd rfl huv
    | @cons _ b _ hab _ => exact Finset.card_pos.mpr ⟨s(u, b), G.mem_edgeFinset.mpr hab⟩
  have hfilt : (Finset.univ.filter fun i ↦ 0 < G.adjEigenvalues i) = {⟨0, by omega⟩} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun hi ↦ ?_, fun hi ↦ hi ▸ hpos0⟩
    by_contra hi0
    have h1_le : (⟨1, by omega⟩ : Fin (Fintype.card V)) ≤ i := by
      change 1 ≤ i.val; have : i.val ≠ 0 := fun h ↦ hi0 (Fin.ext h); omega
    linarith [G.adjEigenvalues_antitone h1_le]
  exact hnot_smith (by rw [hfilt, Finset.card_singleton])

/-- Upper bound on `lambdaPlus G` for connected non-complete-multipartite graphs:
`lambdaPlus G ≤ ⌊|V| / 2⌋ - 1`. -/
theorem lambdaPlus_le_of_connected_not_isCompleteMultipartite {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hncm : ¬ G.IsCompleteMultipartite) :
    lambdaPlus G ≤ ((Fintype.card V / 2 : ℕ) : ℝ) - 1 := by
  have h4 := four_le_card_of_connected_not_isCompleteMultipartite hconn hncm
  exact (lambdaPlus_le_of_pos (adjEigenvalues_one_pos_of_connected_not_isCompleteMultipartite
    hconn hncm)).trans (powers_second_eigenvalue_bound hconn (by omega))

private lemma adjMinEigenvalue_le_lambdaMinus {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hne : (negSpectrum G).Nonempty) :
    G.adjMinEigenvalue ≤ lambdaMinus G := by
  obtain ⟨i₀, hi₀⟩ := exists_adjEigenvalues_eq_lambdaMinus hne
  have hpos_card : 0 < Fintype.card V := Nat.pos_of_ne_zero fun h0 ↦
    (h0 ▸ Fin.isEmpty : IsEmpty (Fin (Fintype.card V))).elim i₀
  have : Nonempty V := Fintype.card_pos_iff.mp hpos_card
  rw [SimpleGraph.adjMinEigenvalue_eq_adjEigenvalues_last, ← hi₀]
  exact G.adjEigenvalues_antitone (Nat.le_sub_one_of_lt i₀.isLt)

/-- For a connected non-complete-multipartite finite simple graph on an even number of vertices,
`spectralGap G ≤ |V| - 1` and `spectralIndex G ≤ |V| / 2`. -/
theorem spectralGap_and_spectralIndex_le_of_even {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hncm : ¬ G.IsCompleteMultipartite) (heven : Even (Fintype.card V)) :
    spectralGap G ≤ (Fintype.card V : ℝ) - 1 ∧
      spectralIndex G ≤ (Fintype.card V : ℝ) / 2 := by
  have h4 := four_le_card_of_connected_not_isCompleteMultipartite hconn hncm
  have hp := posSpectrum_nonempty_of_connected hconn (by omega)
  have hn := negSpectrum_nonempty_of_connected hconn (by omega)
  have hupper := lambdaPlus_le_of_connected_not_isCompleteMultipartite hconn hncm
  have hlower := (adjMinEigenvalue_ge_neg_sqrt_floor_ceil G).trans
    (adjMinEigenvalue_le_lambdaMinus hn)
  rcases heven with ⟨k, hk⟩
  have hm_eq : Fintype.card V = 2 * k := by omega
  have hdiv : Fintype.card V / 2 = k := by omega
  have hceil : (Fintype.card V + 1) / 2 = k := by omega
  rw [hdiv] at hupper hlower
  rw [hceil] at hlower
  have hk_real : (k : ℝ) = (Fintype.card V : ℝ) / 2 := by
    have : (Fintype.card V : ℝ) = 2 * (k : ℝ) := by exact_mod_cast hm_eq
    linarith
  rw [← sq, Real.sqrt_sq (Nat.cast_nonneg k), hk_real] at hlower
  rw [hk_real] at hupper
  refine ⟨(spectralGap_le_of_bounds hupper hlower).trans_eq (by ring),
    (spectralIndex_le_of_bounds hp hn hupper hlower).trans ?_⟩
  rw [neg_neg, max_le_iff]
  constructor <;> linarith

/-- For a connected non-complete-multipartite finite simple graph on an odd number of vertices,
`spectralGap G ≤ |V| - 3 / 2` and `spectralIndex G ≤ √(|V| ^ 2 - 1) / 2`. -/
theorem spectralGap_and_spectralIndex_le_of_odd {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hncm : ¬ G.IsCompleteMultipartite) (hodd : Odd (Fintype.card V)) :
    spectralGap G ≤ (Fintype.card V : ℝ) - 3 / 2 ∧
      spectralIndex G ≤ Real.sqrt ((Fintype.card V : ℝ) ^ 2 - 1) / 2 := by
  have h4 := four_le_card_of_connected_not_isCompleteMultipartite hconn hncm
  have hp := posSpectrum_nonempty_of_connected hconn (by omega)
  have hn := negSpectrum_nonempty_of_connected hconn (by omega)
  have hupper := lambdaPlus_le_of_connected_not_isCompleteMultipartite hconn hncm
  have hlower := (adjMinEigenvalue_ge_neg_sqrt_floor_ceil G).trans
    (adjMinEigenvalue_le_lambdaMinus hn)
  rcases hodd with ⟨k, hk⟩
  have hm_eq : Fintype.card V = 2 * k + 1 := by omega
  have hdiv : Fintype.card V / 2 = k := by omega
  have hceil : (Fintype.card V + 1) / 2 = k + 1 := by omega
  rw [hdiv] at hupper hlower
  rw [hceil] at hlower
  have hm_real : (Fintype.card V : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast hm_eq
  have hprod_eq : ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) = ((Fintype.card V : ℝ) ^ 2 - 1) / 4 := by
    push_cast; rw [hm_real]; ring
  have hsqrt_eq : Real.sqrt ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) =
      Real.sqrt ((Fintype.card V : ℝ) ^ 2 - 1) / 2 := by
    rw [hprod_eq, Real.sqrt_div (by
      have hm1 : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast (by omega : 1 ≤ Fintype.card V)
      nlinarith), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt_eq] at hlower
  have hupper_m : lambdaPlus G ≤ (Fintype.card V : ℝ) / 2 - 3 / 2 := by
    have : (k : ℝ) = ((Fintype.card V : ℝ) - 1) / 2 := by linarith [hm_real]
    linarith
  have hupper_le_sqrt : (Fintype.card V : ℝ) / 2 - 3 / 2 ≤
      Real.sqrt ((Fintype.card V : ℝ) ^ 2 - 1) / 2 := by
    have hm4 : (4 : ℝ) ≤ Fintype.card V := by exact_mod_cast h4
    have h1 := Real.le_sqrt_of_sq_le (by nlinarith : ((Fintype.card V : ℝ) - 3) ^ 2 ≤
      (Fintype.card V : ℝ) ^ 2 - 1)
    linarith
  have hsqrt_le_m : Real.sqrt ((Fintype.card V : ℝ) ^ 2 - 1) / 2 ≤ (Fintype.card V : ℝ) / 2 := by
    have h1 : Real.sqrt ((Fintype.card V : ℝ) ^ 2 - 1) ≤ (Fintype.card V : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by linarith⟩
    linarith
  refine ⟨by linarith [spectralGap_le_of_bounds hupper_m hlower], ?_⟩
  refine (spectralIndex_le_of_bounds hp hn hupper_m hlower).trans ?_
  rw [neg_neg, max_le_iff]
  exact ⟨hupper_le_sqrt, le_rfl⟩

end NotCompleteMultipartite

/-! ### 4. Bipartite Non-Complete-Bipartite Spectral Gap Bound -/

section BipartiteNonComplete

/-- For any connected bipartite graph on `|V| ≥ 2` vertices, `IsCompleteMultipartite` is
equivalent to being isomorphic to `completeBipartiteGraph (Fin r) (Fin s)` with `1 ≤ r, s`. -/
theorem isCompleteMultipartite_iff_exists_iso_completeBipartiteGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (hbip : G.IsBipartite) (hcard : 2 ≤ Fintype.card V) :
    G.IsCompleteMultipartite ↔
      ∃ r s : ℕ, 1 ≤ r ∧ 1 ≤ s ∧
        Nonempty (G ≃g completeBipartiteGraph (Fin r) (Fin s)) := by
  classical
  refine ⟨fun hcm ↦ ?_, fun ⟨r, s, _, _, ⟨e⟩⟩ ↦
    (SimpleGraph.Iso.isCompleteMultipartite_iff e).mpr
      (SimpleGraph.IsCompleteMultipartite.completeBipartiteGraph _ _)⟩
  obtain ⟨r, p, hp, ⟨e⟩⟩ :=
    (SimpleGraph.isCompleteMultipartite_iff_exists_iso_completeMultipartiteGraphFin G).mp hcm
  have hr2 : r = 2 := by
    by_cases hr_lt : r < 2
    · exfalso
      obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
      obtain ⟨w⟩ := hconn u v
      cases w with
      | nil => exact absurd rfl huv
      | @cons _ b _ hab _ =>
        have hadj : (e u).1 ≠ (e b).1 := e.map_rel_iff.mpr hab
        exact hadj (Fin.ext (by omega))
    · by_contra hr_ne
      have hr3 : 3 ≤ r := by omega
      let a₀ : Σ i : Fin r, Fin (p i) := ⟨⟨0, by omega⟩, ⟨0, hp _⟩⟩
      let a₁ : Σ i : Fin r, Fin (p i) := ⟨⟨1, by omega⟩, ⟨0, hp _⟩⟩
      let a₂ : Σ i : Fin r, Fin (p i) := ⟨⟨2, by omega⟩, ⟨0, hp _⟩⟩
      obtain ⟨c⟩ := hbip
      let c' : (SimpleGraph.completeMultipartiteGraphFin p).Coloring (Fin 2) := c.comp e.symm.toHom
      have hc01 : c' a₀ ≠ c' a₁ := c'.valid (by simp [a₀, a₁, Fin.ext_iff])
      have hc02 : c' a₀ ≠ c' a₂ := c'.valid (by simp [a₀, a₂, Fin.ext_iff])
      have hc12 : c' a₁ ≠ c' a₂ := c'.valid (by simp [a₁, a₂, Fin.ext_iff])
      omega
  subst hr2
  let eCB : SimpleGraph.completeMultipartiteGraphFin p ≃g
      completeBipartiteGraph (Fin (p 0)) (Fin (p 1)) :=
    { toFun := fun ⟨i, x⟩ ↦ if h : i = 0 then Sum.inl (Fin.cast (by rw [h]) x)
        else Sum.inr (Fin.cast (by have : i = 1 := Fin.ext (by omega); rw [this]) x)
      invFun := Sum.elim (fun x ↦ ⟨0, x⟩) (fun y ↦ ⟨1, y⟩)
      left_inv := fun ⟨i, x⟩ ↦ by fin_cases i <;> rfl
      right_inv := by rintro (x | y) <;> rfl
      map_rel_iff' := by rintro ⟨i, x⟩ ⟨j, y⟩; fin_cases i <;> fin_cases j <;> simp }
  exact ⟨p 0, p 1, hp 0, hp 1, ⟨e.trans eCB⟩⟩

/-- For every finite bipartite simple graph `G`, `lambdaMinus G = -lambdaPlus G`. -/
theorem isBipartite_lambdaMinus_eq_neg_lambdaPlus {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hbip : G.IsBipartite) :
    lambdaMinus G = -lambdaPlus G := by
  have hmem_iff : ∀ r : ℝ, r ∈ negSpectrum G ↔ -r ∈ posSpectrum G := fun r ↦ by
    simp only [mem_negSpectrum_iff, mem_posSpectrum_iff]
    refine ⟨fun ⟨i, hi, hlt⟩ ↦ ⟨Fin.rev i, by rw [hbip.adjEigenvalues_rev, hi], neg_pos.mpr hlt⟩,
      fun ⟨i, hi, hpos⟩ ↦ ⟨Fin.rev i, by rw [hbip.adjEigenvalues_rev, hi, neg_neg], by linarith⟩⟩
  by_cases hp : (posSpectrum G).Nonempty
  · refine lambdaMinus_eq_of_mem_of_ge ?_ (neg_lt_zero.mpr (lambdaPlus_pos hp)) ?_
    · obtain ⟨i, hi⟩ := exists_adjEigenvalues_eq_lambdaPlus hp
      exact ⟨Fin.rev i, by rw [hbip.adjEigenvalues_rev, hi]⟩
    · intro i hi
      have hle := lambdaPlus_le_of_pos (by rw [hbip.adjEigenvalues_rev]; exact neg_pos.mpr hi)
      rw [hbip.adjEigenvalues_rev] at hle
      linarith
  · have hn : ¬ (negSpectrum G).Nonempty := fun ⟨r, hr⟩ ↦ hp ⟨-r, (hmem_iff r).mp hr⟩
    rw [lambdaMinus_def, lambdaPlus_def, Set.not_nonempty_iff_eq_empty.mp hp,
      Set.not_nonempty_iff_eq_empty.mp hn, Real.sSup_empty, Real.sInf_empty, neg_zero]

/-- **Bipartite non-complete-bipartite spectral-gap bound**: for any connected bipartite graph `G`
that is not complete multipartite, with average degree `d` and zero-eigenvalue multiplicity `k`,
we have `k + 4 ≤ |V|`, `2 * d < |V|`, and
`spectralGap G ≤ 2 * √(d * (|V| - 2 * d) / (|V| - k - 2))`. -/
theorem bipartite_not_complete_spectralGap_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hbip : G.IsBipartite)
    (hncm : ¬ G.IsCompleteMultipartite) :
    let m : ℕ := Fintype.card V
    let d : ℝ := (∑ v : V, (G.degree v : ℝ)) / m
    let k : ℕ := (Finset.univ.filter fun i : Fin m ↦ G.adjEigenvalues i = 0).card
    k + 4 ≤ m ∧ 2 * d < m ∧
      spectralGap G ≤ 2 * Real.sqrt (d * ((m : ℝ) - 2 * d) / ((m : ℝ) - (k : ℝ) - 2)) := by
  intro m d k
  have : Nonempty V := hconn.nonempty
  have h4 : 4 ≤ m := four_le_card_of_connected_not_isCompleteMultipartite hconn hncm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  let P : Finset (Fin m) := Finset.univ.filter fun i ↦ 0 < G.adjEigenvalues i
  let Z : Finset (Fin m) := Finset.univ.filter fun i ↦ G.adjEigenvalues i = 0
  let N : Finset (Fin m) := Finset.univ.filter fun i ↦ G.adjEigenvalues i < 0
  have hPN : P.card = N.card := by
    refine Finset.card_bij (fun i _ ↦ Fin.rev i)
      (fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, N] at hi ⊢
        rw [hbip.adjEigenvalues_rev]; linarith)
      (fun _ _ _ _ h ↦ Fin.rev_injective h)
      fun j hj ↦ ⟨Fin.rev j, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, N] at hj ⊢
        rw [hbip.adjEigenvalues_rev]; linarith, Fin.rev_rev j⟩
  have hdisjPZ : Disjoint P Z := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1.ne' h2
  have hdisjPZN : Disjoint (P ∪ Z) N := Finset.disjoint_left.mpr fun i hi hN ↦ by
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, P, Z, N] at hi hN
    rcases hi with h | h <;> linarith
  have hunion : (P ∪ Z) ∪ N = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, P, Z, N]
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    rcases lt_trichotomy (G.adjEigenvalues i) 0 with h | h | h
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl h)
  have hcard_part : P.card + Z.card + N.card = m := by
    have := congrArg Finset.card hunion
    rwa [Finset.card_union_of_disjoint hdisjPZN, Finset.card_union_of_disjoint hdisjPZ,
      Finset.card_univ, Fintype.card_fin] at this
  have hpos1 := adjEigenvalues_one_pos_of_connected_not_isCompleteMultipartite hconn hncm
  have hpos0 : 0 < G.adjEigenvalues ⟨0, by omega⟩ :=
    lt_of_lt_of_le hpos1 (G.adjEigenvalues_antitone (Fin.zero_le _))
  have h0_mem : (⟨0, by omega⟩ : Fin m) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos0⟩
  have hP_ge2 : 2 ≤ P.card := by
    have h1_mem : (⟨1, by omega⟩ : Fin m) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos1⟩
    have hpair : ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin m)) ⊆ P := fun i hi ↦ by
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact h0_mem
      · rw [Finset.mem_singleton.mp hi']; exact h1_mem
    have h2 : ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin m)).card = 2 :=
      Finset.card_pair (by simp [Fin.ext_iff])
    exact h2 ▸ Finset.card_le_card hpair
  have hk4 : k + 4 ≤ m := by change Z.card + 4 ≤ m; omega
  have hsum_sq : ∑ i : Fin m, G.adjEigenvalues i ^ 2 = m * d := by
    rw [G.sum_adjEigenvalues_sq_eq_sum_degrees]; dsimp [d]; field_simp [hm_pos.ne']
  have hsum_split : ∑ i : Fin m, G.adjEigenvalues i ^ 2 = 2 * ∑ i ∈ P, G.adjEigenvalues i ^ 2 := by
    have hP_N : ∑ i ∈ N, G.adjEigenvalues i ^ 2 = ∑ i ∈ P, G.adjEigenvalues i ^ 2 :=
      Finset.sum_bij (fun i _ ↦ Fin.rev i)
        (fun i hi ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, N] at hi ⊢
          rw [hbip.adjEigenvalues_rev]; linarith)
        (fun _ _ _ _ h ↦ Fin.rev_injective h)
        (fun j hj ↦ ⟨Fin.rev j, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, N] at hj ⊢
          rw [hbip.adjEigenvalues_rev]; linarith, Fin.rev_rev j⟩)
        fun i _ ↦ by rw [hbip.adjEigenvalues_rev, neg_sq]
    have hZ0 : ∑ i ∈ Z, G.adjEigenvalues i ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
    rw [← hunion, Finset.sum_union hdisjPZN, Finset.sum_union hdisjPZ, hZ0, add_zero, hP_N]
    ring
  have hp : (posSpectrum G).Nonempty := posSpectrum_nonempty_of_connected hconn (by omega)
  have havg : d ≤ G.adjEigenvalues ⟨0, by omega⟩ := by
    rw [← G.adjSpectralRadius_eq_adjEigenvalues_zero]; exact G.avgDegree_le_adjSpectralRadius
  have hsum_P_ge : d ^ 2 + ((P.card - 1 : ℕ) : ℝ) * lambdaPlus G ^ 2 ≤
      ∑ i ∈ P, G.adjEigenvalues i ^ 2 := by
    rw [← Finset.add_sum_erase P (fun i ↦ G.adjEigenvalues i ^ 2) h0_mem]
    have hhead : d ^ 2 ≤ G.adjEigenvalues ⟨0, by omega⟩ ^ 2 :=
      pow_le_pow_left₀ (by dsimp [d]; positivity) havg 2
    have htail : ((P.card - 1 : ℕ) : ℝ) * lambdaPlus G ^ 2 ≤
        ∑ i ∈ P.erase ⟨0, by omega⟩, G.adjEigenvalues i ^ 2 := by
      calc ((P.card - 1 : ℕ) : ℝ) * lambdaPlus G ^ 2
          = ∑ _i ∈ P.erase ⟨0, by omega⟩, lambdaPlus G ^ 2 := by
              rw [Finset.sum_const, Finset.card_erase_of_mem h0_mem, nsmul_eq_mul]
        _ ≤ ∑ i ∈ P.erase ⟨0, by omega⟩, G.adjEigenvalues i ^ 2 := Finset.sum_le_sum fun i hi ↦
              pow_le_pow_left₀ (lambdaPlus_pos hp).le
                (lambdaPlus_le_of_pos (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2) 2
    linarith
  have hm_k_eq : ((m : ℝ) - (k : ℝ) - 2) = 2 * ((P.card - 1 : ℕ) : ℝ) := by
    have hm_nat : m = 2 * P.card + k := by change m = 2 * P.card + Z.card; omega
    have hm_real : (m : ℝ) = 2 * (P.card : ℝ) + (k : ℝ) := by exact_mod_cast hm_nat
    rw [Nat.cast_sub (by omega : 1 ≤ P.card), Nat.cast_one]; linarith
  have hmain_ineq : 2 * d ^ 2 + ((m : ℝ) - (k : ℝ) - 2) * lambdaPlus G ^ 2 ≤ (m : ℝ) * d := by
    rw [hm_k_eq, ← hsum_sq, hsum_split]; linarith
  have hmk_ge2 : (2 : ℝ) ≤ (m : ℝ) - (k : ℝ) - 2 := by
    have : (k + 4 : ℝ) ≤ m := by exact_mod_cast hk4
    linarith
  have hd_pos : 0 < d := by
    have hed : 0 < G.edgeFinset.card := by
      obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < m)
      obtain ⟨p⟩ := hconn u v
      cases p with
      | nil => exact absurd rfl huv
      | @cons _ b _ hab _ => exact Finset.card_pos.mpr ⟨s(u, b), G.mem_edgeFinset.mpr hab⟩
    have hsum_deg : ∑ v : V, (G.degree v : ℝ) = 2 * (G.edgeFinset.card : ℝ) := by
      rw [← G.sum_adjEigenvalues_sq_eq_sum_degrees,
        G.sum_adjEigenvalues_sq_eq_two_mul_card_edgeFinset]
    dsimp [d]; rw [hsum_deg]; positivity
  have h2dm : 2 * d < m := by
    have hpos_term : 0 < ((m : ℝ) - (k : ℝ) - 2) * lambdaPlus G ^ 2 := by
      have := lambdaPlus_pos hp; positivity
    nlinarith
  have hgap_eq : spectralGap G = 2 * lambdaPlus G := by
    rw [spectralGap_def, isBipartite_lambdaMinus_eq_neg_lambdaPlus hbip]; ring
  have hlp_sq : lambdaPlus G ^ 2 ≤ d * ((m : ℝ) - 2 * d) / ((m : ℝ) - (k : ℝ) - 2) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  refine ⟨hk4, h2dm, ?_⟩
  rw [hgap_eq]
  linarith [Real.le_sqrt_of_sq_le hlp_sq]

/-- Explicit complete-bipartite-exclusion formulation of the bipartite spectral-gap bound on
graphs with `|V| ≥ 2`. -/
theorem bipartite_not_iso_completeBipartite_spectralGap_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hbip : G.IsBipartite)
    (hcard : 2 ≤ Fintype.card V)
    (hncb : ¬ ∃ r s : ℕ, 1 ≤ r ∧ 1 ≤ s ∧ Nonempty (G ≃g completeBipartiteGraph (Fin r) (Fin s))) :
    let m : ℕ := Fintype.card V
    let d : ℝ := (∑ v : V, (G.degree v : ℝ)) / m
    let k : ℕ := (Finset.univ.filter fun i : Fin m ↦ G.adjEigenvalues i = 0).card
    k + 4 ≤ m ∧ 2 * d < m ∧
      spectralGap G ≤ 2 * Real.sqrt (d * ((m : ℝ) - 2 * d) / ((m : ℝ) - (k : ℝ) - 2)) :=
  bipartite_not_complete_spectralGap_le hconn hbip fun hcm ↦
    hncb ((isCompleteMultipartite_iff_exists_iso_completeBipartiteGraph hconn hbip hcard).mp hcm)

private lemma connected_completeEquipartiteMinusEdge_two {m₁ : ℕ} (hm₁ : 2 ≤ m₁) :
    (SimpleGraph.completeEquipartiteMinusEdge 2 m₁).Connected := by
  have : Nonempty (Fin 2 × Fin m₁) := ⟨(0, ⟨0, by omega⟩)⟩
  refine ⟨fun u v ↦ ?_⟩
  let hub : Fin 2 × Fin m₁ := (1, ⟨1, by omega⟩)
  let hub0 : Fin 2 × Fin m₁ := (0, ⟨1, by omega⟩)
  have hreach : ∀ x : Fin 2 × Fin m₁,
      (SimpleGraph.completeEquipartiteMinusEdge 2 m₁).Reachable x hub := fun ⟨xi, xj⟩ ↦ by
    fin_cases xi
    · exact SimpleGraph.Adj.reachable
        (by simp [hub, SimpleGraph.completeEquipartiteMinusEdge_adj])
    · have h1 : (SimpleGraph.completeEquipartiteMinusEdge 2 m₁).Adj (1, xj) hub0 := by
        simp [hub0, SimpleGraph.completeEquipartiteMinusEdge_adj]
      have h2 : (SimpleGraph.completeEquipartiteMinusEdge 2 m₁).Adj hub0 hub := by
        simp [hub0, hub, SimpleGraph.completeEquipartiteMinusEdge_adj]
      exact h1.reachable.trans h2.reachable
  exact (hreach u).trans (hreach v).symm

private lemma card_zero_adjEigenvalues_completeEquipartiteMinusEdge_two {m₁ : ℕ} (hm₁ : 2 ≤ m₁) :
    (Finset.univ.filter fun i : Fin (Fintype.card (Fin 2 × Fin m₁)) ↦
      (SimpleGraph.completeEquipartiteMinusEdge 2 m₁).adjEigenvalues i = 0).card =
      2 * m₁ - 4 := by
  let G := SimpleGraph.completeEquipartiteMinusEdge 2 m₁
  let A := G.adjMatrix ℝ
  let i0 : Fin m₁ := ⟨0, by omega⟩
  let i1 : Fin m₁ := ⟨1, by omega⟩
  let f : Fin 4 → Fin 2 × Fin m₁ := ![(0, i0), (0, i1), (1, i0), (1, i1)]
  let col : Fin 4 → (Fin 2 × Fin m₁ → ℝ) := fun k q ↦ A q (f k)
  have hadj0 : ∀ {pj : Fin m₁}, pj ≠ i0 →
      ∀ q : Fin 2 × Fin m₁, G.Adj q (0, pj) ↔ G.Adj q (0, i1) := by
    intro pj hpj ⟨qi, qj⟩
    have hpj_val : pj.val ≠ 0 := fun h ↦ hpj (Fin.ext h)
    fin_cases qi <;> simp [G, SimpleGraph.completeEquipartiteMinusEdge_adj, i1, hpj_val]
  have hadj1 : ∀ {pj : Fin m₁}, pj ≠ i0 →
      ∀ q : Fin 2 × Fin m₁, G.Adj q (1, pj) ↔ G.Adj q (1, i1) := by
    intro pj hpj ⟨qi, qj⟩
    have hpj_val : pj.val ≠ 0 := fun h ↦ hpj (Fin.ext h)
    fin_cases qi <;> simp [G, SimpleGraph.completeEquipartiteMinusEdge_adj, i1, hpj_val]
  have hf1 : f 1 = (0, i1) := rfl
  have hf3 : f 3 = (1, i1) := rfl
  have hcol_mem : ∀ p : Fin 2 × Fin m₁,
      (fun q ↦ A q p) ∈ Submodule.span ℝ (Set.range col) := fun ⟨pi, pj⟩ ↦ by
    have hidx : ∃ k : Fin 4, (fun q ↦ A q (pi, pj)) = col k := by
      fin_cases pi <;> by_cases hj : pj = i0
      · exact ⟨0, by subst hj; rfl⟩
      · refine ⟨1, funext fun q ↦ ?_⟩
        change A q (0, pj) = A q (f 1)
        rw [hf1]
        simp only [A, SimpleGraph.adjMatrix_apply, hadj0 hj q]
      · exact ⟨2, by subst hj; rfl⟩
      · refine ⟨3, funext fun q ↦ ?_⟩
        change A q (1, pj) = A q (f 3)
        rw [hf3]
        simp only [A, SimpleGraph.adjMatrix_apply, hadj1 hj q]
    obtain ⟨k, hk⟩ := hidx
    rw [hk]
    exact Submodule.subset_span ⟨k, rfl⟩
  have hrange_le : LinearMap.range A.mulVecLin ≤ Submodule.span ℝ (Set.range col) := by
    rintro _ ⟨x, rfl⟩
    have hmul : A.mulVecLin x = ∑ p : Fin 2 × Fin m₁, x p • (fun q ↦ A q p) := by
      ext q
      simp [Matrix.mulVec, dotProduct, mul_comm]
    rw [hmul]
    exact Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ (hcol_mem p)
  have hcard4 : (Set.range col).toFinset.card ≤ 4 := by
    rw [Set.toFinset_range]
    exact Finset.card_image_le.trans (by simp)
  have hrank_le : A.rank ≤ 4 :=
    (Submodule.finrank_mono hrange_le).trans
      ((finrank_span_le_card (Set.range col)).trans hcard4)
  have hrank_ge : 4 ≤ A.rank := by
    let v : Fin 4 → LinearMap.range A.mulVecLin := fun k ↦
      ⟨A.mulVecLin (Pi.single (f k) 1), LinearMap.mem_range_self _ _⟩
    have hli : LinearIndependent ℝ v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have heval : ∀ q : Fin 2 × Fin m₁, ∑ k : Fin 4, c k * A q (f k) = 0 := fun q ↦ by
        have hq := congrFun (congrArg Subtype.val hc) q
        simpa [v, Finset.sum_apply, Matrix.mulVec_single, mulVec_single_one] using hq
      have h00 := heval (0, i0); have h01 := heval (0, i1)
      have h10 := heval (1, i0); have h11 := heval (1, i1)
      simp only [Fin.sum_univ_four, f, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three] at h00 h01 h10 h11
      have hA_simp : ∀ (a b : Fin 2) (c' d : Fin m₁), A (a, c') (b, d) =
          if G.Adj (a, c') (b, d) then 1 else 0 := fun _ _ _ _ ↦ rfl
      simp only [hA_simp, G, SimpleGraph.completeEquipartiteMinusEdge_adj, i0, i1, Fin.ext_iff,
        ne_eq] at h00 h01 h10 h11
      norm_num at h00 h01 h10 h11
      intro k; fin_cases k <;> dsimp <;> linarith
    rw [Matrix.rank]
    simpa only [Fintype.card_fin] using hli.fintype_card_le_finrank
  have hrank4 : A.rank = 4 := le_antisymm hrank_le hrank_ge
  rw [G.rank_adjMatrix_eq_card_filter_adjEigenvalues_ne_zero] at hrank4
  have hne_eq : (Finset.univ.filter fun i : Fin (Fintype.card (Fin 2 × Fin m₁)) ↦
      ¬ G.adjEigenvalues i = 0) =
      Finset.univ.filter fun i : Fin (Fintype.card (Fin 2 × Fin m₁)) ↦ G.adjEigenvalues i ≠ 0 := by
    congr 1
  have hcomp := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (Fintype.card (Fin 2 × Fin m₁)))))
    (fun i ↦ G.adjEigenvalues i = 0)
  rw [hne_eq, hrank4, Finset.card_univ, Fintype.card_fin] at hcomp
  dsimp only [G] at hcomp
  have hcard_prod : Fintype.card (Fin 2 × Fin m₁) = 2 * m₁ := by simp
  omega

/-- Specialization of the bipartite spectral-gap bound to `K_{m_1, m_1}^{-e}` (`2 ≤ m_1`),
recovering `spectralGap (completeEquipartiteMinusEdge 2 m₁) ≤ 2 * √(1 - 4 / (2 * m₁)^2)`. -/
theorem spectralGap_completeEquipartiteMinusEdge_two_le {m₁ : ℕ} (hm₁ : 2 ≤ m₁) :
    spectralGap (SimpleGraph.completeEquipartiteMinusEdge 2 m₁) ≤
      2 * Real.sqrt (1 - 4 / ((2 * m₁ : ℝ) ^ 2)) := by
  let G := SimpleGraph.completeEquipartiteMinusEdge 2 m₁
  have hbip : G.IsBipartite := ⟨SimpleGraph.Coloring.mk (fun v ↦ v.1) fun huv ↦
    (SimpleGraph.completeEquipartiteMinusEdge_adj.mp huv).1⟩
  have hncm : ¬ G.IsCompleteMultipartite := by
    rw [SimpleGraph.isCompleteMultipartite_iff_forall]; push Not
    exact ⟨(1, ⟨0, by omega⟩), (0, ⟨0, by omega⟩), (0, ⟨1, by omega⟩),
      by simp [G, SimpleGraph.completeEquipartiteMinusEdge_adj],
      by simp [G, SimpleGraph.completeEquipartiteMinusEdge_adj],
      by simp [G, SimpleGraph.completeEquipartiteMinusEdge_adj]⟩
  have hmain := bipartite_not_complete_spectralGap_le
    (connected_completeEquipartiteMinusEdge_two hm₁) hbip hncm
  dsimp only at hmain
  have hm_card : Fintype.card (Fin 2 × Fin m₁) = 2 * m₁ := by simp
  have hk_val := card_zero_adjEigenvalues_completeEquipartiteMinusEdge_two hm₁
  have hm1_pos : (0 : ℝ) < (m₁ : ℝ) := by exact_mod_cast (by omega : 0 < m₁)
  have hedge : G.edgeFinset.card = m₁ ^ 2 - 1 := by
    simpa [G, Nat.choose_two_right] using
      SimpleGraph.card_edgeFinset_completeEquipartiteMinusEdge (t := 2) (p := m₁) le_rfl (by omega)
  have hsum : ∑ v : Fin 2 × Fin m₁, (G.degree v : ℝ) = 2 * ((m₁ : ℝ) ^ 2 - 1) := by
    rw [← G.sum_adjEigenvalues_sq_eq_sum_degrees,
      G.sum_adjEigenvalues_sq_eq_two_mul_card_edgeFinset,
      hedge, Nat.cast_sub (by nlinarith : 1 ≤ m₁ ^ 2)]
    push_cast; ring
  have hd_val : (∑ v : Fin 2 × Fin m₁, (G.degree v : ℝ)) /
      (Fintype.card (Fin 2 × Fin m₁) : ℝ) = (m₁ : ℝ) - 1 / (m₁ : ℝ) := by
    rw [hsum, hm_card]; push_cast; field_simp [hm1_pos.ne']
  have hm4 : 4 ≤ 2 * m₁ := by omega
  have hrhs : ((∑ v : Fin 2 × Fin m₁, (G.degree v : ℝ)) / (Fintype.card (Fin 2 × Fin m₁) : ℝ)) *
      ((Fintype.card (Fin 2 × Fin m₁) : ℝ) -
        2 * ((∑ v : Fin 2 × Fin m₁, (G.degree v : ℝ)) / (Fintype.card (Fin 2 × Fin m₁) : ℝ))) /
      ((Fintype.card (Fin 2 × Fin m₁) : ℝ) -
        ((Finset.univ.filter fun i : Fin (Fintype.card (Fin 2 × Fin m₁)) ↦
          G.adjEigenvalues i = 0).card : ℝ) - 2) = 1 - 4 / ((2 * (m₁ : ℝ)) ^ 2) := by
    rw [hd_val, hk_val, hm_card, Nat.cast_sub hm4]; push_cast; field_simp [hm1_pos.ne']; ring
  have hle := hmain.2.2
  rw [hrhs] at hle
  simpa using hle

end BipartiteNonComplete

/-! ### 5. Spectral Bounds Under Universal and Pendant Vertex Extensions -/

section VertexExtensions

/-- Adding one universal vertex to a connected finite simple graph `G` satisfies
`(G.adjSpectralRadius + √(G.adjSpectralRadius^2 + 4)) / 2 ≤
(addUniversalVertex G).adjSpectralRadius`. -/
theorem addUniversalVertex_adjSpectralRadius_ge {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) :
    (G.adjSpectralRadius + Real.sqrt (G.adjSpectralRadius ^ 2 + 4)) / 2 ≤
      (addUniversalVertex G).adjSpectralRadius := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨u, hu_pos, hu1, hu_eig⟩ := hconn.exists_pos_unit_eigenvector_adjSpectralRadius
  let lam := G.adjSpectralRadius
  let s : ℝ := ∑ v : V, u v
  have hs_ge1 : 1 ≤ s := by
    have hsq : 1 ≤ s ^ 2 := by
      have h1 : ∑ v : V, u v * u v = 1 := hu1
      have hle : ∑ v : V, u v * u v ≤ ∑ v : V, ∑ w : V, u v * u w :=
        Finset.sum_le_sum fun v _ ↦ Finset.single_le_sum
          (fun w _ ↦ mul_nonneg (hu_pos v).le (hu_pos w).le) (Finset.mem_univ v)
      simpa only [s, sq, Finset.sum_mul_sum, h1] using hle
    have hs_pos : 0 < s := Finset.sum_pos (fun v _ ↦ hu_pos v) Finset.univ_nonempty
    nlinarith [sq_nonneg (s - 1)]
  let R : ℝ := (lam + Real.sqrt (lam ^ 2 + 4 * s ^ 2)) / 2
  have hR_quad : R ^ 2 = lam * R + s ^ 2 := by
    have hsq := Real.sq_sqrt (by positivity : 0 ≤ lam ^ 2 + 4 * s ^ 2)
    have hexpand : R ^ 2 =
        (lam ^ 2 + 2 * lam * Real.sqrt (lam ^ 2 + 4 * s ^ 2) +
          Real.sqrt (lam ^ 2 + 4 * s ^ 2) ^ 2) / 4 := by
      dsimp [R]; ring
    rw [hexpand, hsq]
    dsimp [R]; ring
  let c : V ⊕ Fin 1 → ℝ := Sum.elim (R • u) (fun _ ↦ s)
  have hc_dot : c ⬝ᵥ c = R ^ 2 + s ^ 2 := by
    simp only [dotProduct, Fintype.sum_sum_type, c, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply,
      smul_eq_mul, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    have h1 : ∑ x : V, R * u x * (R * u x) = R ^ 2 * ∑ x : V, u x * u x := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    have hnorm : ∑ x : V, u x * u x = 1 := hu1
    rw [h1, hnorm]; ring
  have hc_ne : c ≠ 0 := fun h0 ↦ by
    have : (0 : ℝ) < R ^ 2 + s ^ 2 := by positivity
    have hdot0 : c ⬝ᵥ c = 0 := by simp [h0]
    linarith
  have hquad : c ⬝ᵥ ((addUniversalVertex G).adjMatrix ℝ *ᵥ c) =
      R ^ 2 * lam + 2 * R * s ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, c, Sum.elim_inl, Sum.elim_inr,
      Pi.smul_apply, smul_eq_mul, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    have hu_ray : ∑ x : V, u x * ∑ y : V, G.adjMatrix ℝ x y * u y = lam := by
      have := congrArg (u ⬝ᵥ ·) hu_eig
      rwa [dotProduct_smul, smul_eq_mul, hu1, mul_one] at this
    have h00 : (addUniversalVertex G).adjMatrix ℝ (Sum.inr 0) (Sum.inr 0) = 0 := by
      simp [SimpleGraph.adjMatrix_apply]
    have hx_0 : ∀ x : V, (addUniversalVertex G).adjMatrix ℝ (Sum.inl x) (Sum.inr 0) = 1 :=
      fun x ↦ by simp [SimpleGraph.adjMatrix_apply, addUniversalVertex_adj]
    have h0_y : ∀ y : V, (addUniversalVertex G).adjMatrix ℝ (Sum.inr 0) (Sum.inl y) = 1 :=
      fun y ↦ by simp [SimpleGraph.adjMatrix_apply, addUniversalVertex_adj]
    have hxy : ∀ x y : V,
        (addUniversalVertex G).adjMatrix ℝ (Sum.inl x) (Sum.inl y) = G.adjMatrix ℝ x y :=
      fun x y ↦ by simp [SimpleGraph.adjMatrix_apply, addUniversalVertex_adj]
    simp_rw [hxy, hx_0, h0_y, h00, one_mul, zero_mul, add_zero]
    have hsum1 : ∑ x : V, (R * u x) * ((∑ y : V, G.adjMatrix ℝ x y * (R * u y)) + s) =
        R ^ 2 * lam + R * s ^ 2 := by
      calc ∑ x : V, (R * u x) * ((∑ y : V, G.adjMatrix ℝ x y * (R * u y)) + s)
          = ∑ x : V, (R ^ 2 * (u x * ∑ y : V, G.adjMatrix ℝ x y * u y) + R * s * u x) := by
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [show ∑ y : V, G.adjMatrix ℝ x y * (R * u y) =
                  R * ∑ y : V, G.adjMatrix ℝ x y * u y by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring]
              ring
        _ = R ^ 2 * (∑ x : V, u x * ∑ y : V, G.adjMatrix ℝ x y * u y) + R * s * s := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = R ^ 2 * lam + R * s ^ 2 := by rw [hu_ray]; ring
    have hsum2 : ∑ y : V, R * u y = R * s := by rw [← Finset.mul_sum]
    rw [hsum1, hsum2]; ring
  have hR_le : R ≤ (addUniversalVertex G).adjSpectralRadius := by
    refine (addUniversalVertex G).le_adjSpectralRadius_of_dotProduct_mulVec hc_ne ?_
    rw [hc_dot, hquad]
    have heq : R * (R ^ 2 + s ^ 2) = R ^ 2 * lam + 2 * R * s ^ 2 := by
      calc R * (R ^ 2 + s ^ 2) = R * (lam * R + s ^ 2 + s ^ 2) := by rw [hR_quad]
        _ = R ^ 2 * lam + 2 * R * s ^ 2 := by ring
    exact heq.le
  have hsqrt_le := Real.sqrt_le_sqrt (by nlinarith : lam ^ 2 + 4 ≤ lam ^ 2 + 4 * s ^ 2)
  have hbound_le : (lam + Real.sqrt (lam ^ 2 + 4)) / 2 ≤ R := by dsimp [R]; linarith
  exact hbound_le.trans hR_le

/-- Adding a pendant vertex adjacent to an extremal-entry vertex `i₀` of a minimal eigenvector of
`G` satisfies `(addPendantVertex G i₀).adjMinEigenvalue ≤ (λ_min - √(λ_min^2 + 4 / |V|)) / 2`. -/
theorem exists_addPendantVertex_adjMinEigenvalue_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) :
    ∃ i₀ : V,
      (addPendantVertex G i₀).adjMinEigenvalue ≤
        (G.adjMinEigenvalue -
          Real.sqrt (G.adjMinEigenvalue ^ 2 + 4 / (Fintype.card V : ℝ))) / 2 := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨v, hv1, hv_eig⟩ := G.exists_unit_eigenvector_adjMinEigenvalue
  obtain ⟨i₀, -, hi₀_max⟩ :=
    Finset.exists_max_image (Finset.univ : Finset V) (fun i ↦ v i ^ 2) Finset.univ_nonempty
  have ha_sq : 1 / (Fintype.card V : ℝ) ≤ v i₀ ^ 2 := by
    have hm_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
    have hsum1 : ∑ i : V, v i ^ 2 = 1 := by simpa only [dotProduct, sq] using hv1
    have hle : (1 : ℝ) ≤ (Fintype.card V : ℝ) * v i₀ ^ 2 := by
      calc (1 : ℝ) = ∑ i : V, v i ^ 2 := hsum1.symm
        _ ≤ ∑ _i : V, v i₀ ^ 2 := Finset.sum_le_sum fun i _ ↦ hi₀_max i (Finset.mem_univ i)
        _ = (Fintype.card V : ℝ) * v i₀ ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [div_le_iff₀ hm_pos]; linarith
  let lam := G.adjMinEigenvalue
  let a := v i₀
  let R : ℝ := (lam - Real.sqrt (lam ^ 2 + 4 * a ^ 2)) / 2
  have hR_quad : R ^ 2 = lam * R + a ^ 2 := by
    have hsq := Real.sq_sqrt (by positivity : 0 ≤ lam ^ 2 + 4 * a ^ 2)
    have hexpand : R ^ 2 =
        (lam ^ 2 - 2 * lam * Real.sqrt (lam ^ 2 + 4 * a ^ 2) +
          Real.sqrt (lam ^ 2 + 4 * a ^ 2) ^ 2) / 4 := by
      dsimp [R]; ring
    rw [hexpand, hsq]
    dsimp [R]; ring
  let c : V ⊕ Fin 1 → ℝ := Sum.elim (R • v) (fun _ ↦ a)
  have hc_dot : c ⬝ᵥ c = R ^ 2 + a ^ 2 := by
    simp only [dotProduct, Fintype.sum_sum_type, c, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply,
      smul_eq_mul, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    have h1 : ∑ x : V, R * v x * (R * v x) = R ^ 2 * ∑ x : V, v x * v x := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    have hnorm : ∑ i : V, v i * v i = 1 := hv1
    rw [h1, hnorm]; ring
  have hc_pos : 0 < c ⬝ᵥ c := by
    rw [hc_dot]; have : 0 < a ^ 2 := lt_of_lt_of_le (by positivity) ha_sq; positivity
  have hquad : c ⬝ᵥ ((addPendantVertex G i₀).adjMatrix ℝ *ᵥ c) =
      R ^ 2 * lam + 2 * R * a ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, c, Sum.elim_inl, Sum.elim_inr,
      Pi.smul_apply, smul_eq_mul, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    have hv_ray : ∑ x : V, v x * ∑ y : V, G.adjMatrix ℝ x y * v y = lam := by
      have := congrArg (v ⬝ᵥ ·) hv_eig
      rwa [dotProduct_smul, smul_eq_mul, hv1, mul_one] at this
    have h00 : (addPendantVertex G i₀).adjMatrix ℝ (Sum.inr 0) (Sum.inr 0) = 0 := by
      simp [SimpleGraph.adjMatrix_apply]
    have hxy : ∀ x y : V,
        (addPendantVertex G i₀).adjMatrix ℝ (Sum.inl x) (Sum.inl y) = G.adjMatrix ℝ x y :=
      fun x y ↦ by simp [SimpleGraph.adjMatrix_apply, addPendantVertex_adj]
    have hx_0 : ∀ x : V, (addPendantVertex G i₀).adjMatrix ℝ (Sum.inl x) (Sum.inr 0) * a =
        if x = i₀ then a else 0 := fun x ↦ by
      by_cases hx : x = i₀ <;> simp [SimpleGraph.adjMatrix_apply, addPendantVertex_adj, hx]
    have h0_y : ∀ y : V, (addPendantVertex G i₀).adjMatrix ℝ (Sum.inr 0) (Sum.inl y) * (R * v y) =
        if y = i₀ then R * v i₀ else 0 := fun y ↦ by
      by_cases hy : y = i₀ <;> simp [SimpleGraph.adjMatrix_apply, addPendantVertex_adj, hy]
    simp_rw [hxy, hx_0, h0_y, h00, zero_mul, add_zero]
    rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ i₀) h]
    have hsum1 : ∑ x : V, (R * v x) *
        ((∑ y : V, G.adjMatrix ℝ x y * (R * v y)) + if x = i₀ then a else 0) =
        R ^ 2 * lam + R * a ^ 2 := by
      calc ∑ x : V, (R * v x) *
            ((∑ y : V, G.adjMatrix ℝ x y * (R * v y)) + if x = i₀ then a else 0)
          = ∑ x : V, (R ^ 2 * (v x * ∑ y : V, G.adjMatrix ℝ x y * v y) +
              (if x = i₀ then R * v i₀ * a else 0)) := by
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [show ∑ y : V, G.adjMatrix ℝ x y * (R * v y) =
                  R * ∑ y : V, G.adjMatrix ℝ x y * v y by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring]
              by_cases hx : x = i₀
              · have h1 : (if x = i₀ then a else 0) = a :=
                  ite_eq_left_iff.mpr fun h ↦ absurd hx h
                have h2 : (if x = i₀ then R * v i₀ * a else 0) = R * v i₀ * a :=
                  ite_eq_left_iff.mpr fun h ↦ absurd hx h
                rw [h1, h2, hx]; ring
              · have h1 : (if x = i₀ then a else 0) = 0 :=
                  ite_eq_right_iff.mpr fun h ↦ absurd h hx
                have h2 : (if x = i₀ then R * v i₀ * a else 0) = 0 :=
                  ite_eq_right_iff.mpr fun h ↦ absurd h hx
                rw [h1, h2]; ring
        _ = R ^ 2 * (∑ x : V, v x * ∑ y : V, G.adjMatrix ℝ x y * v y) + R * v i₀ * a := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum,
                Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ i₀) h]
        _ = R ^ 2 * lam + R * a ^ 2 := by rw [hv_ray]; dsimp [a]; ring
    rw [hsum1]; dsimp [a]; ring
  have hle_R : (addPendantVertex G i₀).adjMinEigenvalue ≤ R := by
    refine le_of_mul_le_mul_right ?_ hc_pos
    have hray := (addPendantVertex G i₀).adjMinEigenvalue_mul_dotProduct_le c
    rw [hquad, hc_dot] at hray
    rw [hc_dot]
    have heq : R ^ 2 * lam + 2 * R * a ^ 2 = R * (R ^ 2 + a ^ 2) := by
      calc R ^ 2 * lam + 2 * R * a ^ 2 = R * (lam * R + a ^ 2 + a ^ 2) := by ring
        _ = R * (R ^ 2 + a ^ 2) := by rw [hR_quad]
    exact hray.trans_eq heq
  have hsqrt_le := Real.sqrt_le_sqrt (by
    have h4eq : 4 / (Fintype.card V : ℝ) = 4 * (1 / (Fintype.card V : ℝ)) := by ring
    have : 4 / (Fintype.card V : ℝ) ≤ 4 * a ^ 2 := by dsimp [a]; linarith
    linarith : lam ^ 2 + 4 / (Fintype.card V : ℝ) ≤ lam ^ 2 + 4 * a ^ 2)
  exact ⟨i₀, hle_R.trans (by dsimp [R]; linarith)⟩

end VertexExtensions

/-! ### 6. Caporossi–Cvetković–Gutman–Hansen Minimal Spectral-Power Bound -/

section MinimalSpectralPower

private lemma card_edgeFinset_completeBipartiteGraph_fin (r s : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin r) (Fin s)).Adj] :
    (completeBipartiteGraph (Fin r) (Fin s)).edgeFinset.card = r * s := by
  have henc := SimpleGraph.encard_edgeSet_completeBipartiteGraph (W₁ := Fin r) (W₂ := Fin s)
  rw [ENat.card_eq_coe_natCard, ENat.card_eq_coe_natCard, Nat.card_fin, Nat.card_fin,
    ← Nat.cast_mul, ← SimpleGraph.coe_edgeFinset, Set.encard_coe_eq_coe_finsetCard] at henc
  exact Nat.cast_injective henc

/-- Every connected finite simple graph `G` satisfies `2 * √(|V| - 1) ≤ spectralPower G`. -/
theorem two_mul_sqrt_card_sub_one_le_spectralPower {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) :
    2 * Real.sqrt ((Fintype.card V : ℝ) - 1) ≤ spectralPower G := by
  classical
  have : Nonempty V := hconn.nonempty
  obtain ⟨T, hTG, hT⟩ := hconn.exists_isTree_le
  have hT_edges : T.edgeFinset.card + 1 = Fintype.card V := hT.card_edgeFinset
  have hle_edges : Fintype.card V - 1 ≤ G.edgeFinset.card := by
    rw [← hT_edges, Nat.add_sub_cancel]
    exact Finset.card_le_card (SimpleGraph.edgeFinset_mono hTG)
  have hreal_le : (Fintype.card V : ℝ) - 1 ≤ (G.edgeFinset.card : ℝ) := by
    have h1 : ((Fintype.card V - 1 : ℕ) : ℝ) ≤ (G.edgeFinset.card : ℝ) := by
      exact_mod_cast hle_edges
    rwa [Nat.cast_sub Fintype.card_pos, Nat.cast_one] at h1
  rw [spectralPower_eq_energy]
  exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hreal_le) (by norm_num)).trans
    G.two_mul_sqrt_card_edgeFinset_le_energy

private lemma spectralPower_completeBipartiteGraph_star {m : ℕ} (hm : 2 ≤ m)
    [DecidableRel (completeBipartiteGraph (Fin (m - 1)) (Fin 1)).Adj] :
    spectralPower (completeBipartiteGraph (Fin (m - 1)) (Fin 1)) =
      2 * Real.sqrt ((m : ℝ) - 1) := by
  let K := completeBipartiteGraph (Fin (m - 1)) (Fin 1)
  have hK_card : Fintype.card (Fin (m - 1) ⊕ Fin 1) = m := by simp; omega
  have hK_supp : K.support = Set.univ := by
    ext x; simp only [Set.mem_univ, iff_true]
    rcases x with a | b
    · exact ⟨Sum.inr 0, by simp [K]⟩
    · exact ⟨Sum.inl ⟨0, by omega⟩, by simp [K]⟩
  have hiso_supp : K.induce K.support ≃g K :=
    { toFun := Subtype.val, invFun := fun v ↦ ⟨v, hK_supp ▸ Set.mem_univ v⟩,
      left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
  have hcard1 : (Finset.univ.filter fun i ↦ 0 < K.adjEigenvalues i).card = 1 :=
    (SimpleGraph.card_pos_adjEigenvalues_eq_one_iff K).mpr
      ⟨⟨Sum.inr 0, hK_supp ▸ Set.mem_univ _⟩,
        hiso_supp.isCompleteMultipartite_iff.mpr
          (SimpleGraph.IsCompleteMultipartite.completeBipartiteGraph _ _)⟩
  have h0_pos : 0 < K.adjEigenvalues ⟨0, by rw [hK_card]; omega⟩ := by
    obtain ⟨j, hj⟩ := Finset.card_pos.mp
      (by omega : 0 < (Finset.univ.filter fun i ↦ 0 < K.adjEigenvalues i).card)
    exact lt_of_lt_of_le (Finset.mem_filter.mp hj).2 (K.adjEigenvalues_antitone (Fin.zero_le j))
  have hfilt : (Finset.univ.filter fun i ↦ 0 < K.adjEigenvalues i) =
      {⟨0, by rw [hK_card]; omega⟩} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0_pos⟩, fun i hi ↦ ?_⟩
    by_contra hne
    have h2 : ({⟨0, by rw [hK_card]; omega⟩, i} : Finset _).card ≤
        (Finset.univ.filter fun j ↦ 0 < K.adjEigenvalues j).card := by
      refine Finset.card_le_card fun j hj ↦ ?_
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0_pos⟩
      · exact Finset.mem_singleton.mp hj' ▸ hi
    rw [Finset.card_pair (Ne.symm hne), hcard1] at h2
    omega
  have hsum : ∑ i : Fin (Fintype.card (Fin (m - 1) ⊕ Fin 1)),
      (if 0 < K.adjEigenvalues i then K.adjEigenvalues i else 0) =
      K.adjEigenvalues ⟨0, by rw [hK_card]; omega⟩ := by
    rw [← Finset.sum_filter (p := fun i ↦ 0 < K.adjEigenvalues i), hfilt, Finset.sum_singleton]
  rw [spectralPower_eq_two_mul_sum_pos, hsum, ← K.adjSpectralRadius_eq_adjEigenvalues_zero,
    SimpleGraph.adjSpectralRadius_completeBipartiteGraph_fin, Nat.cast_sub (by omega : 1 ≤ m),
    Nat.cast_one]
  simp

/-- Among connected graphs on `|V| ≥ 2` vertices, equality `spectralPower G = 2 * √(|V| - 1)` holds
if and only if `G` is isomorphic to the star graph `completeBipartiteGraph (Fin (|V| - 1)) (Fin 1)`.
-/
theorem spectralPower_eq_two_mul_sqrt_card_sub_one_iff_iso_star {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hcard : 2 ≤ Fintype.card V) :
    spectralPower G = 2 * Real.sqrt ((Fintype.card V : ℝ) - 1) ↔
      Nonempty (G ≃g completeBipartiteGraph (Fin (Fintype.card V - 1)) (Fin 1)) := by
  classical
  refine ⟨fun heq ↦ ?_, fun ⟨e⟩ ↦ (iso_spectralPower_eq e).trans
    (spectralPower_completeBipartiteGraph_star hcard)⟩
  obtain ⟨T, hTG, hT⟩ := hconn.exists_isTree_le
  have hT_edges : T.edgeFinset.card + 1 = Fintype.card V := hT.card_edgeFinset
  have hle_edges : Fintype.card V - 1 ≤ G.edgeFinset.card := by
    rw [← hT_edges, Nat.add_sub_cancel]
    exact Finset.card_le_card (SimpleGraph.edgeFinset_mono hTG)
  have hsqrt_le : 2 * Real.sqrt ((Fintype.card V : ℝ) - 1) ≤
      2 * Real.sqrt (G.edgeFinset.card : ℝ) := by
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
    have h1 : ((Fintype.card V - 1 : ℕ) : ℝ) ≤ (G.edgeFinset.card : ℝ) := by
      exact_mod_cast hle_edges
    rwa [Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one] at h1
  have hcap := G.two_mul_sqrt_card_edgeFinset_le_energy
  rw [← spectralPower_eq_energy, heq] at hcap
  have hreal_edges : (G.edgeFinset.card : ℝ) = (Fintype.card V : ℝ) - 1 :=
    (Real.sqrt_inj (by positivity) (by
      have : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast (by omega : 1 ≤ Fintype.card V)
      linarith)).mp (by linarith)
  have hedge_card : G.edgeFinset.card = Fintype.card V - 1 := by
    rw [← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ Fintype.card V)] at hreal_edges
    exact_mod_cast hreal_edges
  have hedge_eq : T.edgeFinset = G.edgeFinset :=
    Finset.eq_of_subset_of_card_le (SimpleGraph.edgeFinset_mono hTG) (by omega)
  have hTG_eq : T = G := by
    ext u v
    have := congrArg (s(u, v) ∈ ·) hedge_eq
    exact iff_of_eq
      (by simpa only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using this)
  let P := Finset.univ.filter fun i : Fin (Fintype.card V) ↦ 0 < G.adjEigenvalues i
  let N := Finset.univ.filter fun i : Fin (Fintype.card V) ↦ G.adjEigenvalues i < 0
  have hE_sq : G.energy ^ 2 = 4 * (G.edgeFinset.card : ℝ) := by
    rw [← spectralPower_eq_energy, heq, mul_pow, Real.sq_sqrt (by
      have : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast (by omega : 1 ≤ Fintype.card V)
      linarith), hreal_edges]
    ring
  have hSpos : (∑ i ∈ P, G.adjEigenvalues i) ^ 2 = (G.edgeFinset.card : ℝ) := by
    have h1 := spectralPower_eq_two_mul_sum_pos G
    rw [← Finset.sum_filter (p := fun i ↦ 0 < G.adjEigenvalues i), spectralPower_eq_energy] at h1
    change G.energy = 2 * ∑ i ∈ P, G.adjEigenvalues i at h1
    calc (∑ i ∈ P, G.adjEigenvalues i) ^ 2 = (G.energy / 2) ^ 2 := by rw [h1]; ring
      _ = (G.edgeFinset.card : ℝ) := by rw [div_pow, hE_sq]; ring
  have hSneg : (∑ i ∈ N, (-G.adjEigenvalues i)) ^ 2 = (G.edgeFinset.card : ℝ) := by
    have h1 := spectralPower_eq_two_mul_sum_neg G
    rw [← Finset.sum_filter (p := fun i ↦ G.adjEigenvalues i < 0), spectralPower_eq_energy] at h1
    change G.energy = 2 * ∑ i ∈ N, (-G.adjEigenvalues i) at h1
    calc (∑ i ∈ N, (-G.adjEigenvalues i)) ^ 2 = (G.energy / 2) ^ 2 := by rw [h1]; ring
      _ = (G.edgeFinset.card : ℝ) := by rw [div_pow, hE_sq]; ring
  have hP_sq_le : ∑ i ∈ P, G.adjEigenvalues i ^ 2 ≤ (∑ i ∈ P, G.adjEigenvalues i) ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [← Finset.add_sum_erase P (fun j ↦ G.adjEigenvalues i * G.adjEigenvalues j) hi, sq]
    have hrest : 0 ≤ ∑ j ∈ P.erase i, G.adjEigenvalues i * G.adjEigenvalues j :=
      Finset.sum_nonneg fun j hj ↦ mul_nonneg (Finset.mem_filter.mp hi).2.le
        (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2.le
    linarith
  have hN_sq_le : ∑ i ∈ N, G.adjEigenvalues i ^ 2 ≤ (∑ i ∈ N, (-G.adjEigenvalues i)) ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [← Finset.add_sum_erase N (fun j ↦ (-G.adjEigenvalues i) * (-G.adjEigenvalues j)) hi]
    have hrest : 0 ≤ ∑ j ∈ N.erase i, (-G.adjEigenvalues i) * (-G.adjEigenvalues j) :=
      Finset.sum_nonneg fun j hj ↦ mul_nonneg
        (neg_nonneg.mpr (Finset.mem_filter.mp hi).2.le)
        (neg_nonneg.mpr (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2.le)
    nlinarith
  have hsum_sq_PN : ∑ i ∈ P, G.adjEigenvalues i ^ 2 + ∑ i ∈ N, G.adjEigenvalues i ^ 2 =
      2 * (G.edgeFinset.card : ℝ) := by
    rw [← G.sum_adjEigenvalues_sq_eq_two_mul_card_edgeFinset, ← Finset.sum_union
      (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1.not_gt h2),
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ i ∈ P ∪ N)]
    have hzero : ∑ i ∈ Finset.univ.filter (fun i ↦ i ∉ P ∪ N), G.adjEigenvalues i ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have hmem := (Finset.mem_filter.mp hi).2
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, P, N,
          not_or, not_lt] at hmem
        simp [le_antisymm hmem.1 hmem.2]
    rw [show Finset.univ.filter (fun i ↦ i ∈ P ∪ N) = P ∪ N by ext i; simp, hzero, add_zero]
  have hcross_zero : ∑ i ∈ P, ∑ j ∈ P.erase i, G.adjEigenvalues i * G.adjEigenvalues j = 0 := by
    have hsplit : (∑ i ∈ P, G.adjEigenvalues i) ^ 2 = ∑ i ∈ P, G.adjEigenvalues i ^ 2 +
        ∑ i ∈ P, ∑ j ∈ P.erase i, G.adjEigenvalues i * G.adjEigenvalues j := by
      rw [sq, Finset.sum_mul_sum]
      refine (Finset.sum_congr rfl fun i hi ↦ ?_).trans Finset.sum_add_distrib
      rw [← Finset.add_sum_erase P (fun j ↦ G.adjEigenvalues i * G.adjEigenvalues j) hi, sq]
    linarith
  have hP_card_le1 : P.card ≤ 1 := by
    by_contra hgt
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < P.card)
    have hpos_ij : 0 < G.adjEigenvalues i * G.adjEigenvalues j :=
      mul_pos (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
    have hterm_zero : ∑ y ∈ P.erase i, G.adjEigenvalues i * G.adjEigenvalues y = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun x hxP ↦ Finset.sum_nonneg fun y hy ↦
        mul_nonneg (Finset.mem_filter.mp hxP).2.le
          (Finset.mem_filter.mp (Finset.mem_erase.mp hy).2).2.le).mp hcross_zero i hi
    have hij_zero := (Finset.sum_eq_zero_iff_of_nonneg fun y hy ↦
      mul_nonneg (Finset.mem_filter.mp hi).2.le
        (Finset.mem_filter.mp (Finset.mem_erase.mp hy).2).2.le).mp hterm_zero j
      (Finset.mem_erase.mpr ⟨hij.symm, hj⟩)
    linarith
  have hP_pos : 1 ≤ P.card := by
    obtain ⟨_, i, rfl, hr⟩ := posSpectrum_nonempty_of_connected hconn hcard
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hr⟩⟩
  obtain ⟨-, hcm_supp⟩ := (SimpleGraph.card_pos_adjEigenvalues_eq_one_iff G).mp
    (le_antisymm hP_card_le1 hP_pos)
  have hsupp : G.support = Set.univ := support_eq_univ_of_connected hconn hcard
  have hiso_supp : G.induce G.support ≃g G :=
    { toFun := Subtype.val, invFun := fun v ↦ ⟨v, hsupp ▸ Set.mem_univ v⟩,
      left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
  have hcm : G.IsCompleteMultipartite := hiso_supp.isCompleteMultipartite_iff.mp hcm_supp
  obtain ⟨r, s, hr, hs, ⟨e⟩⟩ :=
    (isCompleteMultipartite_iff_exists_iso_completeBipartiteGraph hconn
      (hTG_eq ▸ hT).isBipartite hcard).mp hcm
  have hrs_sum : r + s = Fintype.card V := by
    simpa using (Fintype.card_congr e.toEquiv).symm
  have hrs_prod : r * s = Fintype.card V - 1 := by
    have hed := SimpleGraph.Iso.card_edgeFinset_eq e
    rw [hedge_card, card_edgeFinset_completeBipartiteGraph_fin] at hed
    exact hed.symm
  have hprod0 : (r - 1) * (s - 1) = 0 := by
    zify [hr, hs, show 1 ≤ Fintype.card V by omega] at hrs_sum hrs_prod ⊢
    nlinarith
  rcases mul_eq_zero.mp hprod0 with hr1 | hs1
  · have : r = 1 := by omega
    have : s = Fintype.card V - 1 := by omega
    subst this; subst ‹r = 1›
    exact ⟨e.trans (completeBipartiteGraphComm _ _)⟩
  · have : s = 1 := by omega
    have : r = Fintype.card V - 1 := by omega
    subst this; subst ‹s = 1›
    exact ⟨e⟩

end MinimalSpectralPower

end Papers.arxiv_2306_06860
