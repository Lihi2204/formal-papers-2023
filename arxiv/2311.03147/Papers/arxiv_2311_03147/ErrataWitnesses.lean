module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amal S. Alali, Shahbaz Ali, Muhammad Adnan,
   Delfim F. M. Torres, "On Sharp Bounds of Local Fractional Metric Dimension for Certain
   Symmetrical Algebraic Structure Graphs", arXiv:2311.03147 (v1),
   https://arxiv.org/abs/2311.03147, DOI: https://doi.org/10.3390/sym15101911. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_03147.Basic
public import PaperLib.NumberTheory.PseudoCographsPolar.ZeroDivisorGraph

/-!
# Counterexample Witnesses for Compiled Source Discrepancies (`arXiv:2311.03147v1`)

This module formalizes compiling Lean 4 counterexamples on genuine connected and algebraic domain
graphs for all six compiled source discrepancies of `arXiv:2311.03147v1` under standard Lean axioms:

1. **Theorem NT (`\label{NT}`, `lines 257–266`)**: A 134-vertex connected blowup
   `theoremNT_baseGraph.blowup theoremNT_mult` of the 12-vertex graph `theoremNT_baseGraph` has
   `maxLocalResolvingCard = 89` and `localFracMetricDim ≤ 3 / 2 < 134 / 89`
   (`theoremNT_counterexample`).
2. **Theorem 3, Case 5 (`lines 493–494, 1106`)**: `T_7⟨1, 2, 6⟩` (`7 ≡ 3 (mod 4)`) is connected
   and satisfies `7 / 4 < 2 ≤ ldim_f(T_7⟨1, 2, 6⟩)` (`theorem3_case5_counterexample`).
3. **Theorem 4 (`lines 1111–1324`)**: `T_8⟨1, 2, 4⟩` (`k = 3`) is connected and satisfies
   `ldim_f(T_8⟨1, 2, 4⟩) = 5 / 3`, exceeding both `2^3 / 8 = 1` and `2^3 / (2^3 - 2) = 4 / 3`
   (`theorem4_counterexample`).
4. **Theorem 6 (`lines 1403–1425`)**: At `p = 2`, `T_6⟨3, 2⟩` is connected with
   `5 / 4 ≤ ldim_f(T_6⟨3, 2⟩) ≠ 1` (`theorem6_counterexample_two`); at `p = 3`, `T_9⟨3, 3⟩` is
   three disjoint `P_3` components with `ldim_f(T_9⟨3, 3⟩) = 3 ≠ 1`
   (`theorem6_counterexample_three`).
5. **Theorem 7 (`\label{mt:02}`, `lines 1439–1498`)**: Counterexamples on
   `SimpleGraph.zeroDivisorGraph (ZMod n)`: `ZMod 4` has `ldim_f = 0 ≠ 1`
   (`theorem7_counterexample_four`), `ZMod 18` has `3 / 2 ≤ ldim_f ≠ 1`
   (`theorem7_counterexample_eighteen`), `ZMod 25` has `ldim_f = 2 ≠ 1`
   (`theorem7_counterexample_twentyFive`), `ZMod 30` (`n = 6 * 5`, coprime and squarefree)
   has `3 / 2 ≤ ldim_f ≠ 1` (`theorem7_counterexample_thirty`), and `ZMod 125` has
   `ldim_f ≤ 5 / 2 ≠ (5^(3-1) - 1)/2 = 12` (`theorem7_counterexample_cube125`).
6. **Theorem 8 (`\label{thm:07}`, `lines 1597–1689`)**: `unitComplementZeroDivisorGraph 9`
   (`n = 3^2`) is connected and satisfies `ldim_f ≤ 3 / 2 < (3^2 - 1) / (3^(2-1) + 1) = 2`
   (`theorem8_counterexample_nine`).

## Main declarations

* `Papers.«arxiv-2311.03147».theoremNT_edgeList`
* `Papers.«arxiv-2311.03147».theoremNT_baseGraph`
* `Papers.«arxiv-2311.03147».theoremNT_mult`
* `Papers.«arxiv-2311.03147».theoremNT_counterexample`
* `Papers.«arxiv-2311.03147».theorem3_case5_counterexample`
* `Papers.«arxiv-2311.03147».theorem4_counterexample`
* `Papers.«arxiv-2311.03147».theorem6_counterexample_two`
* `Papers.«arxiv-2311.03147».theorem6_counterexample_three`
* `Papers.«arxiv-2311.03147».theorem7_counterexample_four`
* `Papers.«arxiv-2311.03147».theorem7_counterexample_eighteen`
* `Papers.«arxiv-2311.03147».theorem7_counterexample_twentyFive`
* `Papers.«arxiv-2311.03147».theorem7_counterexample_thirty`
* `Papers.«arxiv-2311.03147».theorem7_counterexample_cube125`
* `Papers.«arxiv-2311.03147».theorem8_counterexample_nine`
-/

@[expose] public section

namespace Papers.arxiv_2311_03147

/-! ### Shared finite-certificate and LP helpers -/

section SharedHelpers

private lemma connected_and_dist_of_geodesic {n : ℕ} (hn : 0 < n) {G : SimpleGraph (Fin n)}
    (d : Fin n → Fin n → ℕ)
    (h0 : ∀ u, d u u = 0)
    (h0_imp : ∀ u v, d u v = 0 → u = v)
    (hlip : ∀ u w v, G.Adj u w → d u v ≤ d w v + 1)
    (hstep : ∀ u v, 0 < d u v → ∃ w, G.Adj u w ∧ d w v + 1 ≤ d u v) :
    G.Connected ∧ ∀ u v : Fin n, G.dist u v = d u v :=
  let h := dist_eq_of_geodesic d h0 h0_imp hlip hstep
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  ⟨SimpleGraph.Connected.mk h.1, h.2⟩

private lemma localResolvingFinset_eq_filter_dist {n : ℕ} {G : SimpleGraph (Fin n)}
    (hconn : G.Connected) {d : Fin n → Fin n → ℕ} (hdist : ∀ u v : Fin n, G.dist u v = d u v)
    (u w : Fin n) :
    G.localResolvingFinset s(u, w) = Finset.univ.filter fun v : Fin n ↦ d v u ≠ d v w := by
  ext v
  simp only [SimpleGraph.mem_localResolvingFinset_iff,
    SimpleGraph.edgeLocalResolvingNeighborhood_mk,
    hconn.mem_localResolvingNeighborhood_iff_dist, hdist, Finset.mem_filter, Finset.mem_univ,
    true_and]

private lemma localFracMetricDim_le_of_finset_div {n : ℕ} {G : SimpleGraph (Fin n)}
    (hconn : G.Connected) {d : Fin n → Fin n → ℕ} (hdist : ∀ u v : Fin n, G.dist u v = d u v)
    (S : Finset (Fin n)) (k : ℕ) (hk : 1 ≤ k)
    (hres : ∀ u w : Fin n, G.Adj u w → k ≤ (S.filter fun v ↦ d v u ≠ d v w).card) :
    G.localFracMetricDim ≤ (S.card : ℝ) / (k : ℝ) := by
  classical
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  let ζ : Fin n → ℝ := fun v ↦ if v ∈ S then (1 : ℝ) / (k : ℝ) else 0
  have hζ : G.IsLocalResolvingFun ζ := by
    rw [SimpleGraph.isLocalResolvingFun_iff]
    refine ⟨fun v ↦ ?_, fun u w huw ↦ ?_⟩
    · dsimp [ζ]
      split_ifs
      · refine ⟨by positivity, ?_⟩
        rw [div_le_one hk_pos]
        exact_mod_cast hk
      · exact ⟨le_rfl, zero_le_one⟩
    · let T : Finset (Fin n) := S.filter fun v ↦ d v u ≠ d v w
      have hT_sub : T ⊆ G.localResolvingFinset s(u, w) := by
        intro v hv
        simp only [T, Finset.mem_filter] at hv
        rw [localResolvingFinset_eq_filter_dist hconn hdist]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv.2⟩
      have hsum_T : (1 : ℝ) ≤ ∑ v ∈ T, ζ v := by
        have hconst : ∀ v ∈ T, ζ v = (1 : ℝ) / (k : ℝ) := fun v hv ↦ by
          have hvS : v ∈ S := (Finset.mem_filter.mp hv).1
          dsimp [ζ]
          exact ite_eq_left_iff.mpr fun h ↦ absurd hvS h
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_one_div,
          le_div_iff₀ hk_pos, one_mul]
        exact_mod_cast hres u w huw
      exact hsum_T.trans (Finset.sum_le_sum_of_subset_of_nonneg hT_sub fun v _ _ ↦ by
        dsimp [ζ]; split_ifs <;> positivity)
  have htot : ∑ v : Fin n, ζ v = (S.card : ℝ) / (k : ℝ) := by
    have hfilt : (Finset.univ.filter fun v : Fin n ↦ v ∈ S) = S := by ext v; simp
    dsimp [ζ]
    rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  exact htot ▸ G.localFracMetricDim_le_of_isLocalResolvingFun hζ

private lemma le_localFracMetricDim_of_dual_finset_div {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj]
    (hconn : G.Connected) {d : Fin n → Fin n → ℕ} (hdist : ∀ u v : Fin n, G.dist u v = d u v)
    (E : Finset (Sym2 (Fin n))) (k : ℕ) (hk : 0 < k)
    (hE : ∀ s ∈ E, s ∈ G.edgeFinset)
    (hbound : ∀ v : Fin n,
      (E.filter fun s ↦ s.lift ⟨fun u w ↦ decide (d v u ≠ d v w),
        fun u w ↦ by simp [ne_comm]⟩ = true).card ≤ k) :
    (E.card : ℝ) / (k : ℝ) ≤ G.localFracMetricDim := by
  classical
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  let P : Sym2 (Fin n) → Fin n → Bool := fun s v ↦
    s.lift ⟨fun u w ↦ decide (d v u ≠ d v w), fun u w ↦ by simp [ne_comm]⟩
  refine G.le_localFracMetricDim_of_forall fun ζ hζ ↦ ?_
  have hEdge : ∀ s ∈ E, (1 : ℝ) ≤ ∑ v : Fin n, if P s v = true then ζ v else 0 := by
    intro s hs
    have hs_edge : s ∈ G.edgeSet := G.mem_edgeFinset.mp (hE s hs)
    have h1 := hζ.one_le_sum ⟨s, hs_edge⟩
    have hset : G.localResolvingFinset s = Finset.univ.filter fun v : Fin n ↦ P s v = true := by
      induction s using Sym2.ind with
      | _ u w =>
        rw [localResolvingFinset_eq_filter_dist hconn hdist]
        ext v
        simp [P]
    rwa [hset, Finset.sum_filter] at h1
  have hsum1 : (E.card : ℝ) ≤ ∑ s ∈ E, ∑ v : Fin n, if P s v = true then ζ v else 0 := by
    calc (E.card : ℝ) = ∑ _ ∈ E, (1 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ∑ s ∈ E, ∑ v : Fin n, if P s v = true then ζ v else 0 := Finset.sum_le_sum hEdge
  have hcomm : (∑ s ∈ E, ∑ v : Fin n, if P s v = true then ζ v else 0) =
      ∑ v : Fin n, ((E.filter fun s ↦ P s v = true).card : ℝ) * ζ v := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hle_k : ∑ v : Fin n, ((E.filter fun s ↦ P s v = true).card : ℝ) * ζ v ≤
      (k : ℝ) * ∑ v : Fin n, ζ v := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hbound v) (hζ.nonneg v)
  rw [div_le_iff₀ hk_pos, mul_comm]
  linarith

private lemma three_half_le_of_triangle {V : Type*} [Fintype V] {G : SimpleGraph V}
    {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c) :
    (3 : ℝ) / 2 ≤ G.localFracMetricDim := by
  classical
  have h_edist_le : ∀ v x z : V, G.Adj x z → G.edist v x ≤ G.edist v z + 1 := by
    intro v x z hxz
    simpa [SimpleGraph.edist_eq_one_iff_adj.mpr hxz.symm] using
      SimpleGraph.edist_triangle (G := G) (u := v) (v := z) (w := x)
  have h_tri : ∀ v : V,
      G.edist v a = G.edist v b ∨ G.edist v b = G.edist v c ∨ G.edist v a = G.edist v c := by
    intro v
    have h1 := h_edist_le v a b hab; have h2 := h_edist_le v b a hab.symm
    have h3 := h_edist_le v b c hbc; have h4 := h_edist_le v c b hbc.symm
    have h5 := h_edist_le v a c hac; have h6 := h_edist_le v c a hac.symm
    rcases eq_or_ne (G.edist v a) ⊤ with ha | ha
    · rw [ha] at h1
      have hb : G.edist v b = ⊤ := by
        by_contra hb
        lift G.edist v b to ℕ using hb with db
        simp at h1
      exact Or.inl (ha.trans hb.symm)
    · lift G.edist v a to ℕ using ha with da
      have hb_ne : G.edist v b ≠ ⊤ := fun hb ↦ by rw [hb] at h2; simp at h2
      have hc_ne : G.edist v c ≠ ⊤ := fun hc ↦ by rw [hc] at h6; simp at h6
      lift G.edist v b to ℕ using hb_ne with db
      lift G.edist v c to ℕ using hc_ne with dc
      norm_cast at h1 h2 h3 h4 h5 h6
      rcases (by omega : da = db ∨ db = dc ∨ da = dc) with h | h | h
      · exact Or.inl (congrArg Nat.cast h)
      · exact Or.inr (Or.inl (congrArg Nat.cast h))
      · exact Or.inr (Or.inr (congrArg Nat.cast h))
  refine G.le_localFracMetricDim_of_forall fun ζ hζ ↦ ?_
  let R1 := G.localResolvingFinset s(a, b)
  let R2 := G.localResolvingFinset s(b, c)
  let R3 := G.localResolvingFinset s(a, c)
  have hsum_eq : ∀ T : Finset V, (∑ v : V, if v ∈ T then ζ v else 0) = ∑ v ∈ T, ζ v := by
    intro T
    have hfilt : Finset.univ.filter (· ∈ T) = T := by ext v; simp
    rw [← Finset.sum_filter, hfilt]
  have hsum1 : (1 : ℝ) ≤ ∑ v : V, if v ∈ R1 then ζ v else 0 :=
    (hsum_eq R1).symm ▸ hζ.one_le_sum ⟨s(a, b), hab⟩
  have hsum2 : (1 : ℝ) ≤ ∑ v : V, if v ∈ R2 then ζ v else 0 :=
    (hsum_eq R2).symm ▸ hζ.one_le_sum ⟨s(b, c), hbc⟩
  have hsum3 : (1 : ℝ) ≤ ∑ v : V, if v ∈ R3 then ζ v else 0 :=
    (hsum_eq R3).symm ▸ hζ.one_le_sum ⟨s(a, c), hac⟩
  have hnot_mem : ∀ {v a b : V}, G.edist v a = G.edist v b →
      v ∉ G.localResolvingFinset s(a, b) := fun {v a b} h hm ↦ by
    simp only [SimpleGraph.mem_localResolvingFinset_iff,
      SimpleGraph.edgeLocalResolvingNeighborhood_mk,
      SimpleGraph.mem_localResolvingNeighborhood_iff] at hm
    exact hm h
  have hpt : ∀ v : V,
      (if v ∈ R1 then ζ v else 0) + (if v ∈ R2 then ζ v else 0) +
        (if v ∈ R3 then ζ v else 0) ≤ 2 * ζ v := fun v ↦ by
    have hv0 : 0 ≤ ζ v := hζ.nonneg v
    rcases h_tri v with h | h | h
    · simp only [R1, hnot_mem h, ↓reduceIte, zero_add]; split_ifs <;> linarith
    · simp only [R2, hnot_mem h, ↓reduceIte, add_zero]; split_ifs <;> linarith
    · simp only [R3, hnot_mem h, ↓reduceIte, add_zero]; split_ifs <;> linarith
  have htot : (3 : ℝ) ≤ 2 * ∑ v : V, ζ v := by
    calc (3 : ℝ) ≤ (∑ v : V, if v ∈ R1 then ζ v else 0) +
          (∑ v : V, if v ∈ R2 then ζ v else 0) +
          (∑ v : V, if v ∈ R3 then ζ v else 0) := by linarith
      _ = ∑ v : V, ((if v ∈ R1 then ζ v else 0) + (if v ∈ R2 then ζ v else 0) +
            (if v ∈ R3 then ζ v else 0)) := by simp only [Finset.sum_add_distrib]
      _ ≤ ∑ v : V, 2 * ζ v := Finset.sum_le_sum fun v _ ↦ hpt v
      _ = 2 * ∑ v : V, ζ v := by rw [← Finset.mul_sum]
  linarith

end SharedHelpers

/-! ### 1. Erratum 1: Theorem NT (`\label{NT}`, `lines 257–266`) -/

section ErratumTheoremNT

/-- Undirected edge list of the 12-vertex base graph `theoremNT_baseGraph` used in the blowup
counterexample to Theorem NT (`\label{NT}`). -/
def theoremNT_edgeList : List (Fin 12 × Fin 12) :=
  [(0, 5), (0, 7), (0, 9), (0, 10), (1, 6), (1, 7), (1, 8), (1, 10), (2, 3), (2, 6), (2, 9),
   (2, 10), (3, 4), (3, 7), (4, 5), (4, 8), (4, 11), (5, 6), (6, 8), (8, 9), (10, 11)]

/-- Definitional expansion of `theoremNT_edgeList`. -/
theorem theoremNT_edgeList_def :
    theoremNT_edgeList =
      [(0, 5), (0, 7), (0, 9), (0, 10), (1, 6), (1, 7), (1, 8), (1, 10), (2, 3), (2, 6), (2, 9),
       (2, 10), (3, 4), (3, 7), (4, 5), (4, 8), (4, 11), (5, 6), (6, 8), (8, 9), (10, 11)] := rfl

/-- The 12-vertex connected base graph `G₀` on `Fin 12` whose vertex blowup refutes the
unrestricted `n / β(G) ≤ ldim_f(G)` claim of Theorem NT (`\label{NT}`). -/
def theoremNT_baseGraph : SimpleGraph (Fin 12) where
  Adj u v := u ≠ v ∧ ((u, v) ∈ theoremNT_edgeList ∨ (v, u) ∈ theoremNT_edgeList)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional characterization of adjacency in `theoremNT_baseGraph`. -/
theorem theoremNT_baseGraph_def (u v : Fin 12) :
    theoremNT_baseGraph.Adj u v =
      (u ≠ v ∧ ((u, v) ∈ theoremNT_edgeList ∨ (v, u) ∈ theoremNT_edgeList)) := rfl

/-- Logical characterization of adjacency in `theoremNT_baseGraph`. -/
@[simp, grind =] theorem theoremNT_baseGraph_adj {u v : Fin 12} :
    theoremNT_baseGraph.Adj u v ↔
      u ≠ v ∧ ((u, v) ∈ theoremNT_edgeList ∨ (v, u) ∈ theoremNT_edgeList) := Iff.rfl

/-- Computable adjacency decidability for `theoremNT_baseGraph`. -/
instance instDecidableRelTheoremNTBaseGraphAdj : DecidableRel theoremNT_baseGraph.Adj :=
  fun _ _ ↦ inferInstanceAs <| Decidable (_ ∧ _)

/-- Vertex blowup multiplicities on `Fin 12` (total order `134`) for the Theorem NT
counterexample. -/
def theoremNT_mult : Fin 12 → ℕ := ![21, 12, 12, 18, 15, 9, 1, 9, 18, 9, 9, 1]

/-- Definitional expansion of `theoremNT_mult`. -/
theorem theoremNT_mult_def :
    theoremNT_mult = ![21, 12, 12, 18, 15, 9, 1, 9, 18, 9, 9, 1] := rfl

private def h12DistMat : Vector (Vector ℕ 12) 12 := #v[
  #v[0,2,2,2,2,1,2,1,2,1,1,2], #v[2,0,2,2,2,2,1,1,1,2,1,2], #v[2,2,0,1,2,2,1,2,2,1,1,2],
  #v[2,2,1,0,1,2,2,1,2,2,2,2], #v[2,2,2,1,0,1,2,2,1,2,2,1], #v[1,2,2,2,1,0,1,2,2,2,2,2],
  #v[2,1,1,2,2,1,0,2,1,2,2,3], #v[1,1,2,1,2,2,2,0,2,2,2,3], #v[2,1,2,2,1,2,1,2,0,1,2,2],
  #v[1,2,1,2,2,2,2,2,1,0,2,3], #v[1,1,1,2,2,2,2,2,2,2,0,1], #v[2,2,2,2,1,2,3,3,2,3,1,0]]

private def ntDist (u v : Fin 12) : ℕ := (h12DistMat[u.val])[v.val]

/-- **Erratum 1 counterexample (`\label{NT}`, `lines 257–266`)**: the 134-vertex connected blowup
`B = theoremNT_baseGraph.blowup theoremNT_mult` has `maxLocalResolvingCard = 89` and
`ldim_f(B) ≤ 3 / 2 < 134 / 89 = |V(B)| / β(B)`, refuting the unrestricted bound of Theorem NT. -/
theorem theoremNT_counterexample :
    theoremNT_baseGraph.Connected ∧
    (theoremNT_baseGraph.blowup theoremNT_mult).Connected ∧
    1 ≤ Fintype.card ((v : Fin 12) × Fin (theoremNT_mult v)) ∧
    Fintype.card ((v : Fin 12) × Fin (theoremNT_mult v)) = 134 ∧
    (∃ u w : (v : Fin 12) × Fin (theoremNT_mult v),
      (theoremNT_baseGraph.blowup theoremNT_mult).Adj u w) ∧
    theoremNT_baseGraph.localFracMetricDim ≤ 3 / 2 ∧
    (theoremNT_baseGraph.blowup theoremNT_mult).localFracMetricDim ≤ 3 / 2 ∧
    (theoremNT_baseGraph.blowup theoremNT_mult).maxLocalResolvingCard = 89 ∧
    (theoremNT_baseGraph.blowup theoremNT_mult).localFracMetricDim <
      (Fintype.card ((v : Fin 12) × Fin (theoremNT_mult v)) : ℝ) /
        ((theoremNT_baseGraph.blowup theoremNT_mult).maxLocalResolvingCard : ℝ) := by
  have ⟨hconn0, hdist0⟩ := connected_and_dist_of_geodesic (n := 12) (by omega)
    (G := theoremNT_baseGraph) ntDist (by decide) (by decide) (by decide) (by decide)
  have hm : ∀ v : Fin 12, 0 < theoremNT_mult v := by decide
  let B := theoremNT_baseGraph.blowup theoremNT_mult
  have hBconn : B.Connected := hconn0.blowup hm
  have hcard134 : Fintype.card ((v : Fin 12) × Fin (theoremNT_mult v)) = 134 := by
    rw [Fintype.card_sigma]; simp only [Fintype.card_fin]; decide
  have hcard1 : 1 ≤ Fintype.card ((v : Fin 12) × Fin (theoremNT_mult v)) := by omega
  have h17 : theoremNT_baseGraph.Adj 1 7 := by decide
  have hadjB : ∃ u w : (v : Fin 12) × Fin (theoremNT_mult v), B.Adj u w :=
    ⟨⟨1, ⟨0, hm 1⟩⟩, ⟨7, ⟨0, hm 7⟩⟩, h17⟩
  have hS41011 : theoremNT_baseGraph.localFracMetricDim ≤ 3 / 2 := by
    have hle := localFracMetricDim_le_of_finset_div hconn0 hdist0 ({4, 10, 11} : Finset (Fin 12))
      2 (by omega) (by decide)
    have hcardS : (({4, 10, 11} : Finset (Fin 12)).card : ℝ) = 3 := by
      exact_mod_cast (by decide : ({4, 10, 11} : Finset (Fin 12)).card = 3)
    simpa [hcardS] using hle
  have hB_le : B.localFracMetricDim ≤ 3 / 2 :=
    (hconn0.localFracMetricDim_blowup_le hm).trans hS41011
  have hB_ge89 : 89 ≤ B.maxLocalResolvingCard := by
    let e0 : B.edgeSet := ⟨s(⟨1, ⟨0, hm 1⟩⟩, ⟨7, ⟨0, hm 7⟩⟩), h17⟩
    have hcard_e0 : B.localResolvingCard e0.1 = 89 := by
      change B.localResolvingCard s(⟨1, ⟨0, hm 1⟩⟩, ⟨7, ⟨0, hm 7⟩⟩) = 89
      rw [hconn0.localResolvingCard_blowup hm h17 ⟨0, hm 1⟩ ⟨0, hm 7⟩,
        localResolvingFinset_eq_filter_dist hconn0 hdist0]
      decide
    exact hcard_e0 ▸ B.le_maxLocalResolvingCard e0
  have hB_le89 : B.maxLocalResolvingCard ≤ 89 := by
    obtain ⟨e, he⟩ := B.exists_edge_localResolvingCard_eq_max hadjB
    rw [← he]; rcases e with ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ x y =>
      rcases x with ⟨u, i⟩; rcases y with ⟨v, j⟩
      have huv : theoremNT_baseGraph.Adj u v := B.mem_edgeSet.mp hs
      rw [hconn0.localResolvingCard_blowup hm huv i j,
        localResolvingFinset_eq_filter_dist hconn0 hdist0]
      exact (by decide : ∀ a b : Fin 12, theoremNT_baseGraph.Adj a b →
        ∑ w ∈ Finset.univ.filter (fun w : Fin 12 ↦ ntDist w a ≠ ntDist w b),
          theoremNT_mult w ≤ 89) u v huv
  have hB_eq89 : B.maxLocalResolvingCard = 89 := le_antisymm hB_le89 hB_ge89
  have hlt : B.localFracMetricDim <
      (Fintype.card ((v : Fin 12) × Fin (theoremNT_mult v)) : ℝ) /
        (B.maxLocalResolvingCard : ℝ) := by
    rw [hcard134, hB_eq89]; norm_num at *; linarith
  exact ⟨hconn0, hBconn, hcard1, hcard134, hadjB, hS41011, hB_le, hB_eq89, hlt⟩

end ErratumTheoremNT

/-! ### 2. Erratum 2: Theorem 3, Case 5 (`lines 493–494, 1106`) -/

section ErratumTheoremThreeCaseFive

private def t7DistMat : Vector (Vector ℕ 7) 7 := #v[
  #v[0,1,1,2,2,2,1], #v[1,0,1,1,2,2,2], #v[1,1,0,1,1,2,2], #v[2,1,1,0,1,1,2],
  #v[2,2,1,1,0,1,1], #v[2,2,2,1,1,0,1], #v[1,2,2,2,1,1,0]]

private def t7Dist (u v : Fin 7) : ℕ := (t7DistMat[u.val])[v.val]

/-- **Erratum 2 counterexample (Theorem 3, Case 5, `lines 493–494, 1106`)**: for `w = 7`
(`7 ≡ 3 (mod 4)`), `T_7⟨1, 2, 6⟩` is connected and satisfies
`(4 * 7) / (3 * 7 - 5) = 7 / 4 < 2 ≤ ldim_f(T_7⟨1, 2, 6⟩)`. -/
theorem theorem3_case5_counterexample :
    (toeplitzGraph 7 ({1, 2, 6} : Set ℕ)).Connected ∧
    (2 : ℝ) ≤ (toeplitzGraph 7 ({1, 2, 6} : Set ℕ)).localFracMetricDim ∧
    (4 * (7 : ℝ)) / (3 * 7 - 5) < (toeplitzGraph 7 ({1, 2, 6} : Set ℕ)).localFracMetricDim := by
  let G := toeplitzGraph 7 ({1, 2, 6} : Set ℕ)
  have ⟨hconn, hdist⟩ := connected_and_dist_of_geodesic (n := 7) (by omega)
    (G := G) t7Dist (by decide) (by decide) (by decide) (by decide)
  let E : Finset (Sym2 (Fin 7)) := {s(0, 1), s(1, 2), s(4, 5), s(5, 6)}
  have hlb := le_localFracMetricDim_of_dual_finset_div hconn hdist E 2 (by omega)
    (by decide) (by decide)
  have hcardE : (E.card : ℝ) = 4 := by exact_mod_cast (by decide : E.card = 4)
  rw [hcardE] at hlb
  exact ⟨hconn, by linarith, by linarith⟩

end ErratumTheoremThreeCaseFive

/-! ### 3. Erratum 3: Theorem 4 (`lines 1111–1324`) -/

section ErratumTheoremFour

private def t8DistMat : Vector (Vector ℕ 8) 8 := #v[
  #v[0,1,1,2,1,2,2,3], #v[1,0,1,1,2,1,2,2], #v[1,1,0,1,1,2,1,2], #v[2,1,1,0,1,1,2,1],
  #v[1,2,1,1,0,1,1,2], #v[2,1,2,1,1,0,1,1], #v[2,2,1,2,1,1,0,1], #v[3,2,2,1,2,1,1,0]]

private def t8Dist (u v : Fin 8) : ℕ := (t8DistMat[u.val])[v.val]

/-- **Erratum 3 counterexample (Theorem 4, `lines 1111–1324`)**: at `k = 3`, `T_8⟨1, 2, 4⟩` is
connected with exact `ldim_f(T_8⟨1, 2, 4⟩) = 5 / 3`, refuting the claimed upper bound
`2^k / 8 = 1` and strictly exceeding the repaired lower bound `2^3 / (2^3 - 2) = 4 / 3`. -/
theorem theorem4_counterexample :
    (toeplitzGraph 8 ({1, 2, 4} : Set ℕ)).Connected ∧
    (toeplitzGraph 8 ({1, 2, 4} : Set ℕ)).localFracMetricDim = 5 / 3 ∧
    (2 ^ 3 : ℝ) / 8 < (toeplitzGraph 8 ({1, 2, 4} : Set ℕ)).localFracMetricDim ∧
    ((2 ^ 3 : ℕ) : ℝ) / ((2 ^ 3 - 2 : ℕ) : ℝ) <
      (toeplitzGraph 8 ({1, 2, 4} : Set ℕ)).localFracMetricDim := by
  let G := toeplitzGraph 8 ({1, 2, 4} : Set ℕ)
  have ⟨hconn, hdist⟩ := connected_and_dist_of_geodesic (n := 8) (by omega)
    (G := G) t8Dist (by decide) (by decide) (by decide) (by decide)
  let S : Finset (Fin 8) := {0, 2, 3, 4, 5}
  have hub := localFracMetricDim_le_of_finset_div hconn hdist S 3 (by omega) (by decide)
  have hcardS : (S.card : ℝ) = 5 := by exact_mod_cast (by decide : S.card = 5)
  rw [hcardS] at hub
  let E : Finset (Sym2 (Fin 8)) := {s(0, 2), s(1, 2), s(1, 3), s(3, 5), s(5, 7)}
  have hlb := le_localFracMetricDim_of_dual_finset_div hconn hdist E 3 (by omega)
    (by decide) (by decide)
  have hcardE : (E.card : ℝ) = 5 := by exact_mod_cast (by decide : E.card = 5)
  rw [hcardE] at hlb
  have heq : G.localFracMetricDim = 5 / 3 := le_antisymm hub hlb
  refine ⟨hconn, heq, ?_, ?_⟩ <;> rw [heq] <;> norm_num

end ErratumTheoremFour

/-! ### 4. Erratum 4: Theorem 6 (`lines 1403–1425`) -/

section ErratumTheoremSix

private def t6DistMat : Vector (Vector ℕ 6) 6 := #v[
  #v[0,2,1,1,2,2], #v[2,0,2,1,1,2], #v[1,2,0,2,1,1],
  #v[1,1,2,0,2,1], #v[2,1,1,2,0,2], #v[2,2,1,1,2,0]]

private def t6Dist (u v : Fin 6) : ℕ := (t6DistMat[u.val])[v.val]

/-- **Erratum 4 counterexample (`p = 2`, Theorem 6, `lines 1403–1425`)**: `T_6⟨3, 2⟩` is
connected and contains the 5-cycle `0 - 3 - 1 - 4 - 2 - 0`, giving
`5 / 4 ≤ ldim_f(T_6⟨3, 2⟩) ≠ 1`. -/
theorem theorem6_counterexample_two :
    Nat.Prime 2 ∧
    (toeplitzGraph 6 ({3, 2} : Set ℕ)).Connected ∧
    (5 : ℝ) / 4 ≤ (toeplitzGraph 6 ({3, 2} : Set ℕ)).localFracMetricDim ∧
    (toeplitzGraph 6 ({3, 2} : Set ℕ)).localFracMetricDim ≠ 1 := by
  let G := toeplitzGraph 6 ({3, 2} : Set ℕ)
  have ⟨hconn, hdist⟩ := connected_and_dist_of_geodesic (n := 6) (by omega)
    (G := G) t6Dist (by decide) (by decide) (by decide) (by decide)
  let E : Finset (Sym2 (Fin 6)) := {s(0, 3), s(3, 1), s(1, 4), s(4, 2), s(2, 0)}
  have hlb := le_localFracMetricDim_of_dual_finset_div hconn hdist E 4 (by omega)
    (by decide) (by decide)
  have hcardE : (E.card : ℝ) = 5 := by exact_mod_cast (by decide : E.card = 5)
  rw [hcardE] at hlb
  exact ⟨Nat.prime_two, hconn, hlb, by linarith⟩

private lemma t9_reach_mod {u v : Fin 9}
    (h : (toeplitzGraph 9 ({3, 3} : Set ℕ)).Reachable u v) : u.val % 3 = v.val % 3 := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | @cons a b _ hab _ ih =>
    have hstep : a.val % 3 = b.val % 3 := by
      obtain ⟨_, hmem⟩ := toeplitzGraph_adj.mp hab
      have hd3 : Nat.dist a.val b.val = 3 := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_self] at hmem
        exact hmem
      rcases le_total a.val b.val with hle | hle
      · rw [Nat.dist_eq_sub_of_le hle] at hd3; omega
      · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hle] at hd3; omega
    exact hstep.trans ih

/-- **Erratum 4 counterexample (`p = 3`, Theorem 6, `lines 1403–1425`)**: `T_9⟨3, 3⟩` splits into
three `P_3` components modulo `3`, giving `ldim_f(T_9⟨3, 3⟩) = 3 ≠ 1`. -/
theorem theorem6_counterexample_three :
    Nat.Prime 3 ∧
    (toeplitzGraph 9 ({3, 3} : Set ℕ)).localFracMetricDim = 3 ∧
    (toeplitzGraph 9 ({3, 3} : Set ℕ)).localFracMetricDim ≠ 1 := by
  classical
  let G := toeplitzGraph 9 ({3, 3} : Set ℕ)
  let ζ : Fin 9 → ℝ := fun v ↦ if v.val < 3 then 1 else 0
  have hζ : G.IsLocalResolvingFun ζ := by
    rw [SimpleGraph.isLocalResolvingFun_iff]
    refine ⟨fun v ↦ ?_, fun u w huw ↦ ?_⟩
    · dsimp [ζ]; split_ifs <;> norm_num
    · obtain ⟨hne, hmem⟩ := toeplitzGraph_adj.mp huw
      have hd3 : Nat.dist u.val w.val = 3 := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_self] at hmem
        exact hmem
      have huv_diff : u.val + 3 = w.val ∨ w.val + 3 = u.val := by
        rcases le_total u.val w.val with hle | hle
        · rw [Nat.dist_eq_sub_of_le hle] at hd3; omega
        · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hle] at hd3; omega
      let r : Fin 9 := ⟨u.val % 3, by omega⟩
      have hr_val : r.val = u.val % 3 := rfl
      have hr_lt : r.val < 3 := Nat.mod_lt _ (by omega)
      have hruw : r ∈ G.localResolvingFinset s(u, w) := by
        have hadj_case : ∀ {a b : Fin 9}, a ≠ b → a.val + 3 = b.val → a.val % 3 = r.val →
            r ∈ G.localResolvingFinset s(a, b) := fun {a b} hab hsum hmod ↦ by
          rw [SimpleGraph.mem_localResolvingFinset_iff,
            SimpleGraph.edgeLocalResolvingNeighborhood_mk,
            SimpleGraph.mem_localResolvingNeighborhood_iff]
          by_cases hra : r = a
          · rw [hra, SimpleGraph.edist_self]; exact Ne.symm (SimpleGraph.edist_pos_of_ne hab).ne'
          · have hr_ne : r.val ≠ a.val := Fin.val_ne_of_ne hra
            have ha_lt := a.isLt; have hb_lt := b.isLt
            have ha_eq : a.val = r.val + 3 := by omega
            have hadj : G.Adj r a :=
              toeplitzGraph_adj_of_add (d := 3) (by omega) (by simp) (by omega)
            have hnot : ¬ G.Adj r b := fun hadj' ↦ by
              obtain ⟨_, hm'⟩ := toeplitzGraph_adj.mp hadj'
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_self] at hm'
              rw [Nat.dist_eq_sub_of_le (by omega : r.val ≤ b.val)] at hm'; omega
            rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj]
            exact fun heq ↦ hnot (SimpleGraph.edist_eq_one_iff_adj.mp heq.symm)
        rcases huv_diff with h | h
        · exact hadj_case hne h hr_val.symm
        · rw [Sym2.eq_swap]; exact hadj_case hne.symm h (by omega)
      have h1 : (1 : ℝ) = ζ r := by dsimp [ζ]; simp [hr_lt]
      exact h1 ▸ Finset.single_le_sum (fun x _ ↦ by dsimp [ζ]; split_ifs <;> norm_num) hruw
  have hub : G.localFracMetricDim ≤ 3 := by
    have hsum : ∑ v : Fin 9, ζ v = 3 := by
      dsimp [ζ]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast (by decide : (Finset.univ.filter fun v : Fin 9 ↦ v.val < 3).card = 3)
    exact hsum ▸ G.localFracMetricDim_le_of_isLocalResolvingFun hζ
  have hlb : (3 : ℝ) ≤ G.localFracMetricDim := by
    refine G.le_localFracMetricDim_of_forall fun η hη ↦ ?_
    let F0 : Finset (Fin 9) := Finset.univ.filter fun v ↦ v.val % 3 = 0
    let F1 : Finset (Fin 9) := Finset.univ.filter fun v ↦ v.val % 3 = 1
    let F2 : Finset (Fin 9) := Finset.univ.filter fun v ↦ v.val % 3 = 2
    have h1 : ∀ a b : Fin 9, ∀ k : ℕ, G.Adj a b → a.val % 3 = k → b.val % 3 = k →
        (1 : ℝ) ≤ ∑ v ∈ Finset.univ.filter (fun v : Fin 9 ↦ v.val % 3 = k), η v := by
      intro a b k hab ha hb
      refine (hη.one_le_sum ⟨s(a, b), hab⟩).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (fun v hv ↦ ?_) fun _ _ _ ↦ hη.nonneg _)
      simp only [SimpleGraph.mem_localResolvingFinset_iff,
        SimpleGraph.edgeLocalResolvingNeighborhood_mk,
        SimpleGraph.mem_localResolvingNeighborhood_iff] at hv
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩
      by_contra hne
      have hna : ¬ G.Reachable v a := fun hr ↦ hne ((t9_reach_mod hr).trans ha)
      have hnb : ¬ G.Reachable v b := fun hr ↦ hne ((t9_reach_mod hr).trans hb)
      rw [SimpleGraph.edist_eq_top_of_not_reachable hna,
        SimpleGraph.edist_eq_top_of_not_reachable hnb] at hv
      exact hv rfl
    have h1_0 := h1 0 3 0 (by decide) rfl rfl
    have h1_1 := h1 1 4 1 (by decide) rfl rfl
    have h1_2 := h1 2 5 2 (by decide) rfl rfl
    have hd01 : Disjoint F0 F1 := Finset.disjoint_left.mpr fun v hv0 hv1 ↦ by
      simp only [F0, F1, Finset.mem_filter] at hv0 hv1; omega
    have hd012 : Disjoint (F0 ∪ F1) F2 := Finset.disjoint_left.mpr fun v hv01 hv2 ↦ by
      simp only [Finset.mem_union, F0, F1, F2, Finset.mem_filter] at hv01 hv2; omega
    calc (3 : ℝ) ≤ (∑ v ∈ F0, η v) + (∑ v ∈ F1, η v) + (∑ v ∈ F2, η v) := by linarith
      _ = ∑ v ∈ (F0 ∪ F1) ∪ F2, η v := by rw [← Finset.sum_union hd01, ← Finset.sum_union hd012]
      _ ≤ ∑ v : Fin 9, η v := Finset.sum_le_univ_sum_of_nonneg hη.nonneg
  have heq : G.localFracMetricDim = 3 := le_antisymm hub hlb
  exact ⟨Nat.prime_three, heq, by linarith⟩

end ErratumTheoremSix

/-! ### 5. Erratum 5: Theorem 7 (`\label{mt:02}`, `lines 1439–1498`) -/

section ErratumTheoremSeven

/-- Local computable membership decidability for `Ring.nonZeroZeroDivisors (ZMod n)`. -/
local instance instDecidablePredMemNonZeroZeroDivisorsZMod (n : ℕ) [NeZero n] :
    DecidablePred (· ∈ Ring.nonZeroZeroDivisors (ZMod n)) :=
  fun x ↦ decidable_of_iff (1 < Nat.gcd x.val n ∧ Nat.gcd x.val n < n)
    ZMod.mem_nonZeroZeroDivisors_iff_gcd.symm

private lemma isLocalResolvingFun_half_of_core {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (P : V → Prop) [DecidablePred P] (v₀ : V) (hv₀ : ¬ P v₀)
    (hedge : ∀ ⦃u w : V⦄, G.Adj u w → P u ∨ P w)
    (hanchor : ∀ ⦃u w : V⦄, P u → ¬ P w → G.Adj v₀ u ∧ ¬ G.Adj v₀ w) :
    G.IsLocalResolvingFun (fun x : V ↦ if P x ∨ x = v₀ then (1 : ℝ) / 2 else 0) := by
  let ζ : V → ℝ := fun x ↦ if P x ∨ x = v₀ then (1 : ℝ) / 2 else 0
  rw [SimpleGraph.isLocalResolvingFun_iff]
  refine ⟨fun x ↦ by split_ifs <;> norm_num, fun u w huw ↦ ?_⟩
  have hpair : ∀ a b : V, a ≠ b →
      a ∈ G.localResolvingFinset s(u, w) → b ∈ G.localResolvingFinset s(u, w) →
      (P a ∨ a = v₀) → (P b ∨ b = v₀) →
      (1 : ℝ) ≤ ∑ x ∈ G.localResolvingFinset s(u, w), ζ x := by
    intro a b hab haR hbR haP hbP
    have hsub : ({a, b} : Finset V) ⊆ G.localResolvingFinset s(u, w) := fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have h1 : (1 : ℝ) ≤ ∑ x ∈ ({a, b} : Finset V), ζ x := by
      rw [Finset.sum_pair hab]; dsimp [ζ]; simp [haP, hbP]; norm_num
    exact h1.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ ↦ by
      dsimp [ζ]; split_ifs <;> norm_num)
  have hmemL : u ∈ G.localResolvingFinset s(u, w) := by
    rw [SimpleGraph.mem_localResolvingFinset_iff, SimpleGraph.edgeLocalResolvingNeighborhood_mk]
    exact SimpleGraph.left_mem_localResolvingNeighborhood huw.ne
  have hmemR : w ∈ G.localResolvingFinset s(u, w) := by
    rw [SimpleGraph.mem_localResolvingFinset_iff, SimpleGraph.edgeLocalResolvingNeighborhood_mk]
    exact SimpleGraph.right_mem_localResolvingNeighborhood huw.ne
  have hv₀_res : ∀ a b : V, P a → ¬ P b → v₀ ∈ G.localResolvingFinset s(a, b) := by
    intro a b hPa hnPb
    obtain ⟨h1, hnot⟩ := hanchor hPa hnPb
    rw [SimpleGraph.mem_localResolvingFinset_iff, SimpleGraph.edgeLocalResolvingNeighborhood_mk,
      SimpleGraph.mem_localResolvingNeighborhood_iff, SimpleGraph.edist_eq_one_iff_adj.mpr h1]
    by_cases hvb : v₀ = b
    · rw [← hvb, SimpleGraph.edist_self]; simp
    · exact fun heq ↦ hnot (SimpleGraph.edist_eq_one_iff_adj.mp heq.symm)
  by_cases hPu : P u <;> by_cases hPw : P w
  · exact hpair u w huw.ne hmemL hmemR (Or.inl hPu) (Or.inl hPw)
  · exact hpair v₀ u (fun h ↦ hv₀ (h ▸ hPu)) (hv₀_res u w hPu hPw) hmemL (Or.inr rfl) (Or.inl hPu)
  · have hv₀_R : v₀ ∈ G.localResolvingFinset s(u, w) := by
      rw [Sym2.eq_swap]; exact hv₀_res w u hPw hPu
    exact hpair v₀ w (fun h ↦ hv₀ (h ▸ hPw)) hv₀_R hmemR (Or.inr rfl) (Or.inl hPw)
  · exact absurd (hedge huw) (by tauto)

/-- **Erratum 5 counterexample (`n = 4`, Theorem 7, `\label{mt:02}`, `lines 1439–1498`)**:
`SimpleGraph.zeroDivisorGraph (ZMod 4)` (`n = 2 * 2`) has a single vertex, is connected, and
satisfies `ldim_f(Γ(ℤ_4)) = 0 ≠ 1`. -/
theorem theorem7_counterexample_four :
    (SimpleGraph.zeroDivisorGraph (ZMod 4)).Connected ∧
    (SimpleGraph.zeroDivisorGraph (ZMod 4)).localFracMetricDim = 0 ∧
    (SimpleGraph.zeroDivisorGraph (ZMod 4)).localFracMetricDim ≠ 1 := by
  let G := SimpleGraph.zeroDivisorGraph (ZMod 4)
  have hv2 : (2 : ZMod 4) ∈ Ring.nonZeroZeroDivisors (ZMod 4) :=
    ZMod.natCast_mem_nonZeroZeroDivisors ⟨2, rfl⟩ (by decide) (by decide)
  have hsub : Subsingleton (Ring.nonZeroZeroDivisors (ZMod 4)) := by
    refine ⟨fun x y ↦ Subtype.ext (ZMod.val_injective 4 ?_)⟩
    have hval : ∀ z : Ring.nonZeroZeroDivisors (ZMod 4), z.1.val = 2 := fun z ↦
      (by decide : ∀ a : ℕ, a < 4 → 1 < Nat.gcd a 4 → Nat.gcd a 4 < 4 → a = 2)
        z.1.val (ZMod.val_lt z.1) (ZMod.mem_nonZeroZeroDivisors_iff_gcd.mp z.2).1
        (ZMod.mem_nonZeroZeroDivisors_iff_gcd.mp z.2).2
    rw [hval x, hval y]
  have hconn : G.Connected :=
    { nonempty := ⟨⟨2, hv2⟩⟩
      preconnected := fun x y ↦ Subsingleton.elim x y ▸ SimpleGraph.Reachable.refl _ }
  have hζ : G.IsLocalResolvingFun (fun _ ↦ (0 : ℝ)) := by
    rw [SimpleGraph.isLocalResolvingFun_iff]
    exact ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun u w huw ↦ absurd (Subsingleton.elim u w) huw.ne⟩
  have hub : G.localFracMetricDim ≤ 0 := by
    simpa using G.localFracMetricDim_le_of_isLocalResolvingFun hζ
  have heq : G.localFracMetricDim = 0 := le_antisymm hub G.localFracMetricDim_nonneg
  exact ⟨hconn, heq, by linarith⟩

/-- **Erratum 5 counterexample (`n = 18`, Theorem 7, `\label{mt:02}`, `lines 1439–1498`)**:
`SimpleGraph.zeroDivisorGraph (ZMod 18)` (`n = 6 * 3`, `k = 6 > 2`, `p = 3 > 2`) is connected
and contains the triangle `{3, 6, 12}`, giving `3 / 2 ≤ ldim_f(Γ(ℤ_{18})) ≠ 1`. -/
theorem theorem7_counterexample_eighteen :
    (SimpleGraph.zeroDivisorGraph (ZMod 18)).Connected ∧
    (3 : ℝ) / 2 ≤ (SimpleGraph.zeroDivisorGraph (ZMod 18)).localFracMetricDim ∧
    (SimpleGraph.zeroDivisorGraph (ZMod 18)).localFracMetricDim ≠ 1 := by
  let G := SimpleGraph.zeroDivisorGraph (ZMod 18)
  let v3 : Ring.nonZeroZeroDivisors (ZMod 18) :=
    ⟨3, ZMod.natCast_mem_nonZeroZeroDivisors ⟨6, rfl⟩ (by decide) (by decide)⟩
  let v6 : Ring.nonZeroZeroDivisors (ZMod 18) :=
    ⟨6, ZMod.natCast_mem_nonZeroZeroDivisors ⟨3, rfl⟩ (by decide) (by decide)⟩
  let v9 : Ring.nonZeroZeroDivisors (ZMod 18) :=
    ⟨9, ZMod.natCast_mem_nonZeroZeroDivisors ⟨2, rfl⟩ (by decide) (by decide)⟩
  let v12 : Ring.nonZeroZeroDivisors (ZMod 18) :=
    ⟨12, ZMod.mem_nonZeroZeroDivisors_iff_gcd.mpr (by decide)⟩
  have h69 : G.Adj v6 v9 := SimpleGraph.zeroDivisorGraph_adj_iff_val_ne.mpr (by decide)
  have hreach9 : ∀ x : Ring.nonZeroZeroDivisors (ZMod 18), G.Reachable v9 x := fun x ↦ by
    obtain ⟨hd, hgt, hlt⟩ := ZMod.mem_proper_divisors_of_zeroDivisor x
    rcases (by decide : ∀ g : ℕ, g < 18 → g ∣ 18 → 1 < g → 2 ∣ g ∨ 3 ∣ g)
        (Nat.gcd x.1.val 18) hlt hd hgt with h2 | h3
    · by_cases hxv9 : x = v9
      · subst hxv9; exact SimpleGraph.Reachable.refl _
      · have hadj : G.Adj v9 x := by
          rw [ZMod.zeroDivisorGraph_adj_iff_dvd_val_mul (Ne.symm hxv9)]
          obtain ⟨q, hq⟩ := h2.trans (Nat.gcd_dvd_left _ _)
          exact ⟨q, by rw [show v9.1.val = 9 from ZMod.val_natCast_of_lt (by decide), hq]; ring⟩
        exact hadj.reachable
    · by_cases hxv6 : x = v6
      · subst hxv6; exact h69.symm.reachable
      · have hadj : G.Adj v6 x := by
          rw [ZMod.zeroDivisorGraph_adj_iff_dvd_val_mul (Ne.symm hxv6)]
          obtain ⟨q, hq⟩ := h3.trans (Nat.gcd_dvd_left _ _)
          exact ⟨q, by rw [show v6.1.val = 6 from ZMod.val_natCast_of_lt (by decide), hq]; ring⟩
        exact h69.symm.reachable.trans hadj.reachable
  have hconn : G.Connected :=
    { nonempty := ⟨v9⟩, preconnected := fun x y ↦ (hreach9 x).symm.trans (hreach9 y) }
  have h36 : G.Adj v3 v6 := SimpleGraph.zeroDivisorGraph_adj_iff_val_ne.mpr (by decide)
  have h612 : G.Adj v6 v12 := SimpleGraph.zeroDivisorGraph_adj_iff_val_ne.mpr (by decide)
  have h312 : G.Adj v3 v12 := SimpleGraph.zeroDivisorGraph_adj_iff_val_ne.mpr (by decide)
  have h32 := three_half_le_of_triangle h36 h612 h312
  exact ⟨hconn, h32, by linarith⟩

/-- **Erratum 5 counterexample (`n = 25`, Theorem 7, `\label{mt:02}`, `lines 1439–1498`)**:
`SimpleGraph.zeroDivisorGraph (ZMod 25)` (`n = 5 * 5`, `k = 5 > 2`, `p = 5 > 2`) is isomorphic
to `K_4` on `{5, 10, 15, 20}`, giving `ldim_f(Γ(ℤ_{25})) = 2 ≠ 1`. -/
theorem theorem7_counterexample_twentyFive :
    (SimpleGraph.zeroDivisorGraph (ZMod 25)).Connected ∧
    (SimpleGraph.zeroDivisorGraph (ZMod 25)).localFracMetricDim = 2 ∧
    (SimpleGraph.zeroDivisorGraph (ZMod 25)).localFracMetricDim ≠ 1 := by
  classical
  let G := SimpleGraph.zeroDivisorGraph (ZMod 25)
  let v5 : Ring.nonZeroZeroDivisors (ZMod 25) :=
    ⟨5, ZMod.natCast_mem_nonZeroZeroDivisors ⟨5, rfl⟩ (by decide) (by decide)⟩
  let v10 : Ring.nonZeroZeroDivisors (ZMod 25) :=
    ⟨10, ZMod.mem_nonZeroZeroDivisors_iff_gcd.mpr (by decide)⟩
  let v15 : Ring.nonZeroZeroDivisors (ZMod 25) :=
    ⟨15, ZMod.mem_nonZeroZeroDivisors_iff_gcd.mpr (by decide)⟩
  let v20 : Ring.nonZeroZeroDivisors (ZMod 25) :=
    ⟨20, ZMod.mem_nonZeroZeroDivisors_iff_gcd.mpr (by decide)⟩
  have h5_dvd : ∀ x : Ring.nonZeroZeroDivisors (ZMod 25), 5 ∣ x.1.val := fun x ↦ by
    obtain ⟨hd, hgt, hlt⟩ := ZMod.mem_proper_divisors_of_zeroDivisor x
    exact ((by decide : ∀ g : ℕ, g < 25 → g ∣ 25 → 1 < g → 5 ∣ g)
      (Nat.gcd x.1.val 25) hlt hd hgt).trans (Nat.gcd_dvd_left _ _)
  have hadj_all : ∀ x y : Ring.nonZeroZeroDivisors (ZMod 25), x ≠ y → G.Adj x y := fun x y hxy ↦ by
    rw [ZMod.zeroDivisorGraph_adj_iff_dvd_val_mul hxy]
    exact dvd_trans ⟨1, by ring⟩ (mul_dvd_mul (h5_dvd x) (h5_dvd y))
  have hconn : G.Connected :=
    { nonempty := ⟨v5⟩
      preconnected := fun x y ↦ by
        by_cases hxy : x = y
        · subst hxy; exact SimpleGraph.Reachable.refl _
        · exact (hadj_all x y hxy).reachable }
  have huniv : (Finset.univ : Finset (Ring.nonZeroZeroDivisors (ZMod 25))) =
      {v5, v10, v15, v20} := by
    ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    obtain ⟨q, hq⟩ := h5_dvd x
    have hx0 : 0 < x.1.val := Nat.pos_of_ne_zero fun h0 ↦ x.2.1 ((ZMod.val_eq_zero x.1).mp h0)
    have hxlt : x.1.val < 25 := ZMod.val_lt x.1
    rcases (by omega : q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4) with rfl | rfl | rfl | rfl
    · left; exact Subtype.ext (ZMod.val_injective 25 (by
        rw [hq, show v5.1.val = 5 from ZMod.val_natCast_of_lt (by decide)]))
    · right; left; exact Subtype.ext (ZMod.val_injective 25 (by
        rw [hq, show v10.1.val = 10 from ZMod.val_natCast_of_lt (by decide)]))
    · right; right; left; exact Subtype.ext (ZMod.val_injective 25 (by
        rw [hq, show v15.1.val = 15 from ZMod.val_natCast_of_lt (by decide)]))
    · right; right; right; exact Subtype.ext (ZMod.val_injective 25 (by
        rw [hq, show v20.1.val = 20 from ZMod.val_natCast_of_lt (by decide)]))
  have hcard_le4 : Fintype.card (Ring.nonZeroZeroDivisors (ZMod 25)) ≤ 4 := by
    rw [← Finset.card_univ, huniv]
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)))
  have hζ : G.IsLocalResolvingFun (fun _ ↦ (1 : ℝ) / 2) := by
    refine ⟨fun _ ↦ by norm_num, fun e ↦ ?_⟩
    rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : (2 : ℝ) ≤ (G.localResolvingCard e.1 : ℝ) := by
      exact_mod_cast SimpleGraph.two_le_localResolvingCard (G := G) (e := e)
    rw [SimpleGraph.localResolvingCard_def] at h2; linarith
  have hub : G.localFracMetricDim ≤ 2 := by
    have hle := G.localFracMetricDim_le_of_isLocalResolvingFun hζ
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hle
    have hc4 : (Fintype.card (Ring.nonZeroZeroDivisors (ZMod 25)) : ℝ) ≤ 4 := by
      exact_mod_cast hcard_le4
    linarith
  have hR_pair : ∀ x y : Ring.nonZeroZeroDivisors (ZMod 25), x ≠ y →
      G.localResolvingFinset s(x, y) = {x, y} := fun x y hxy ↦ by
    ext v
    simp only [SimpleGraph.mem_localResolvingFinset_iff,
      SimpleGraph.edgeLocalResolvingNeighborhood_mk,
      SimpleGraph.mem_localResolvingNeighborhood_iff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hne ↦ ?_, ?_⟩
    · by_contra hnot; push Not at hnot
      rw [SimpleGraph.edist_eq_one_iff_adj.mpr (hadj_all v x hnot.1),
        SimpleGraph.edist_eq_one_iff_adj.mpr (hadj_all v y hnot.2)] at hne
      exact hne rfl
    · rintro (rfl | rfl)
      · exact SimpleGraph.left_mem_localResolvingNeighborhood hxy
      · exact SimpleGraph.right_mem_localResolvingNeighborhood hxy
  have hne_val : ∀ a b : Ring.nonZeroZeroDivisors (ZMod 25), a.1.val ≠ b.1.val → a ≠ b :=
    fun _ _ h hab ↦ h (congrArg (fun z ↦ z.1.val) hab)
  have h5_10 := hne_val v5 v10 (by decide); have h5_15 := hne_val v5 v15 (by decide)
  have h5_20 := hne_val v5 v20 (by decide); have h10_15 := hne_val v10 v15 (by decide)
  have h10_20 := hne_val v10 v20 (by decide); have h15_20 := hne_val v15 v20 (by decide)
  have hlb : (2 : ℝ) ≤ G.localFracMetricDim := by
    refine G.le_localFracMetricDim_of_forall fun η hη ↦ ?_
    have ha := hη.one_le_sum ⟨s(v5, v10), hadj_all v5 v10 h5_10⟩
    have hb := hη.one_le_sum ⟨s(v15, v20), hadj_all v15 v20 h15_20⟩
    rw [hR_pair v5 v10 h5_10, Finset.sum_pair h5_10] at ha
    rw [hR_pair v15 v20 h15_20, Finset.sum_pair h15_20] at hb
    have hsum_univ : (∑ x : Ring.nonZeroZeroDivisors (ZMod 25), η x) =
        ∑ x ∈ ({v5, v10, v15, v20} : Finset _), η x := by rw [← huniv]
    rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
      at hsum_univ
    · linarith
    · simp [h15_20]
    · simp [h10_15, h10_20]
    · simp [h5_10, h5_15, h5_20]
  have heq : G.localFracMetricDim = 2 := le_antisymm hub hlb
  exact ⟨hconn, heq, by linarith⟩

/-- **Erratum 5 counterexample (`n = 30`, Theorem 7, `\label{mt:02}`, `lines 1439–1498`)**:
`SimpleGraph.zeroDivisorGraph (ZMod 30)` (`n = 6 * 5`, coprime `gcd(6, 5) = 1` and squarefree
`30 = 2 * 3 * 5`) is connected and contains the triangle `{6, 10, 15}`, giving
`3 / 2 ≤ ldim_f(Γ(ℤ_{30})) ≠ 1`. -/
theorem theorem7_counterexample_thirty :
    Nat.Coprime 6 5 ∧ Squarefree (30 : ℕ) ∧
    (SimpleGraph.zeroDivisorGraph (ZMod 30)).Connected ∧
    (3 : ℝ) / 2 ≤ (SimpleGraph.zeroDivisorGraph (ZMod 30)).localFracMetricDim ∧
    (SimpleGraph.zeroDivisorGraph (ZMod 30)).localFracMetricDim ≠ 1 := by
  have hcop : Nat.Coprime 6 5 := by decide
  have hsqf : Squarefree (30 : ℕ) := by
    rintro x ⟨q, hq⟩
    have hx_le : x * x ≤ 30 := by
      have hq0 : 0 < q := by
        by_contra hlt
        have h0 : q = 0 := by omega
        rw [h0, mul_zero] at hq
        omega
      calc x * x ≤ x * x * q := Nat.le_mul_of_pos_right _ hq0
        _ = 30 := hq.symm
    have hlt6 : x < 6 := by nlinarith
    rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · omega
    · exact isUnit_one
    · omega
    · omega
    · omega
    · omega
  let G := SimpleGraph.zeroDivisorGraph (ZMod 30)
  let v6 : Ring.nonZeroZeroDivisors (ZMod 30) :=
    ⟨6, ZMod.mem_nonZeroZeroDivisors_iff_gcd.mpr (by decide)⟩
  let v10 : Ring.nonZeroZeroDivisors (ZMod 30) :=
    ⟨10, ZMod.mem_nonZeroZeroDivisors_iff_gcd.mpr (by decide)⟩
  let v15 : Ring.nonZeroZeroDivisors (ZMod 30) :=
    ⟨15, ZMod.mem_nonZeroZeroDivisors_iff_gcd.mpr (by decide)⟩
  have h6_10 : G.Adj v6 v10 := SimpleGraph.zeroDivisorGraph_adj_iff_val_ne.mpr (by decide)
  have h10_15 : G.Adj v10 v15 := SimpleGraph.zeroDivisorGraph_adj_iff_val_ne.mpr (by decide)
  have h6_15 : G.Adj v6 v15 := SimpleGraph.zeroDivisorGraph_adj_iff_val_ne.mpr (by decide)
  have hreach15 : ∀ x : Ring.nonZeroZeroDivisors (ZMod 30), G.Reachable v15 x := fun x ↦ by
    obtain ⟨hd, hgt, hlt⟩ := ZMod.mem_proper_divisors_of_zeroDivisor x
    rcases (by decide : ∀ g : ℕ, g < 30 → g ∣ 30 → 1 < g → 2 ∣ g ∨ 3 ∣ g ∨ 5 ∣ g)
        (Nat.gcd x.1.val 30) hlt hd hgt with h2 | h3 | h5
    · have hne : v15 ≠ x := fun h ↦ by
        have hv : v15.1.val = x.1.val := congrArg (fun z ↦ z.1.val) h
        have h2x := h2.trans (Nat.gcd_dvd_left x.1.val 30)
        rw [← hv, show v15.1.val = 15 from ZMod.val_natCast_of_lt (by decide)] at h2x
        omega
      have hadj : G.Adj v15 x := by
        rw [ZMod.zeroDivisorGraph_adj_iff_dvd_val_mul hne]
        obtain ⟨q, hq⟩ := h2.trans (Nat.gcd_dvd_left _ _)
        exact ⟨q, by rw [show v15.1.val = 15 from ZMod.val_natCast_of_lt (by decide), hq]; ring⟩
      exact hadj.reachable
    · have hne : v10 ≠ x := fun h ↦ by
        have hv : v10.1.val = x.1.val := congrArg (fun z ↦ z.1.val) h
        have h3x := h3.trans (Nat.gcd_dvd_left x.1.val 30)
        rw [← hv, show v10.1.val = 10 from ZMod.val_natCast_of_lt (by decide)] at h3x
        omega
      have hadj : G.Adj v10 x := by
        rw [ZMod.zeroDivisorGraph_adj_iff_dvd_val_mul hne]
        obtain ⟨q, hq⟩ := h3.trans (Nat.gcd_dvd_left _ _)
        exact ⟨q, by rw [show v10.1.val = 10 from ZMod.val_natCast_of_lt (by decide), hq]; ring⟩
      exact h10_15.symm.reachable.trans hadj.reachable
    · have hne : v6 ≠ x := fun h ↦ by
        have hv : v6.1.val = x.1.val := congrArg (fun z ↦ z.1.val) h
        have h5x := h5.trans (Nat.gcd_dvd_left x.1.val 30)
        rw [← hv, show v6.1.val = 6 from ZMod.val_natCast_of_lt (by decide)] at h5x
        omega
      have hadj : G.Adj v6 x := by
        rw [ZMod.zeroDivisorGraph_adj_iff_dvd_val_mul hne]
        obtain ⟨q, hq⟩ := h5.trans (Nat.gcd_dvd_left _ _)
        exact ⟨q, by rw [show v6.1.val = 6 from ZMod.val_natCast_of_lt (by decide), hq]; ring⟩
      exact h6_15.symm.reachable.trans hadj.reachable
  have hconn : G.Connected :=
    { nonempty := ⟨v15⟩, preconnected := fun x y ↦ (hreach15 x).symm.trans (hreach15 y) }
  have h32 := three_half_le_of_triangle h6_10 h10_15 h6_15
  exact ⟨hcop, hsqf, hconn, h32, by linarith⟩

/-- **Erratum 5 counterexample (`n = 125`, Theorem 7, `\label{mt:02}`, `lines 1439–1498`)**:
`SimpleGraph.zeroDivisorGraph (ZMod 125)` (`n = 5^3`, `p = 5 > 3`, `k = 3`) is connected and
satisfies `ldim_f(Γ(ℤ_{125})) ≤ 5 / 2 < (5^(3 - 1) - 1) / 2 = 12`. -/
theorem theorem7_counterexample_cube125 :
    (SimpleGraph.zeroDivisorGraph (ZMod 125)).Connected ∧
    (SimpleGraph.zeroDivisorGraph (ZMod 125)).localFracMetricDim ≤ 5 / 2 ∧
    (SimpleGraph.zeroDivisorGraph (ZMod 125)).localFracMetricDim ≠
      ((5 ^ (3 - 1) - 1 : ℕ) : ℝ) / 2 := by
  classical
  let G := SimpleGraph.zeroDivisorGraph (ZMod 125)
  have h5p : Nat.Prime 5 := Nat.prime_five
  have hpos : ∀ x : Ring.nonZeroZeroDivisors (ZMod 125), 0 < x.1.val := fun x ↦
    Nat.pos_of_ne_zero fun h0 ↦ x.2.1 ((ZMod.val_eq_zero x.1).mp h0)
  have h5d : ∀ x : Ring.nonZeroZeroDivisors (ZMod 125), 5 ∣ x.1.val := fun x ↦ by
    obtain ⟨hd, hgt, _⟩ := ZMod.mem_proper_divisors_of_zeroDivisor x
    obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow h5p).mp (hd.trans (by norm_num : 125 ∣ 5 ^ 3))
    rcases (by omega : m = 0 ∨ 1 ≤ m) with rfl | hm1
    · rw [pow_zero] at hm; omega
    · exact (hm ▸ dvd_pow_self 5 (by omega)).trans (Nat.gcd_dvd_left _ _)
  have hf1 : ∀ x : Ring.nonZeroZeroDivisors (ZMod 125), 1 ≤ x.1.val.factorization 5 := fun x ↦
    (h5p.dvd_iff_one_le_factorization (hpos x).ne').mp (h5d x)
  have hf3 : ∀ x : Ring.nonZeroZeroDivisors (ZMod 125), x.1.val.factorization 5 < 3 := fun x ↦ by
    by_contra hge
    have hdvd : 5 ^ 3 ∣ x.1.val := (h5p.pow_dvd_iff_le_factorization (hpos x).ne').mpr (by omega)
    exact not_le_of_gt (ZMod.val_lt x.1) (Nat.le_of_dvd (hpos x) hdvd)
  have h25 : ∀ x : Ring.nonZeroZeroDivisors (ZMod 125),
      25 ∣ x.1.val ↔ 2 ≤ x.1.val.factorization 5 := fun x ↦ by
    simpa only [show (5 ^ 2 : ℕ) = 25 from rfl] using
      h5p.pow_dvd_iff_le_factorization (k := 2) (hpos x).ne'
  have hadj_iff : ∀ {x y : Ring.nonZeroZeroDivisors (ZMod 125)}, x ≠ y →
      (G.Adj x y ↔ 3 ≤ x.1.val.factorization 5 + y.1.val.factorization 5) :=
    fun {x y} hxy ↦ SimpleGraph.zeroDivisorGraph_zmod_prime_pow_adj_iff_le_add (p := 5) (k := 3)
      h5p hxy
  let v5 : Ring.nonZeroZeroDivisors (ZMod 125) :=
    ⟨5, ZMod.natCast_mem_nonZeroZeroDivisors ⟨25, rfl⟩ (by decide) (by decide)⟩
  let v25 : Ring.nonZeroZeroDivisors (ZMod 125) :=
    ⟨25, ZMod.natCast_mem_nonZeroZeroDivisors ⟨5, rfl⟩ (by decide) (by decide)⟩
  let v50 : Ring.nonZeroZeroDivisors (ZMod 125) :=
    ⟨50, ZMod.mem_nonZeroZeroDivisors_iff_gcd.mpr (by decide)⟩
  let v75 : Ring.nonZeroZeroDivisors (ZMod 125) :=
    ⟨75, ZMod.mem_nonZeroZeroDivisors_iff_gcd.mpr (by decide)⟩
  let v100 : Ring.nonZeroZeroDivisors (ZMod 125) :=
    ⟨100, ZMod.mem_nonZeroZeroDivisors_iff_gcd.mpr (by decide)⟩
  have hv5 : v5.1.val = 5 := ZMod.val_natCast_of_lt (by decide)
  have hv25 : v25.1.val = 25 := ZMod.val_natCast_of_lt (by decide)
  have hv50 : v50.1.val = 50 := ZMod.val_natCast_of_lt (by decide)
  have hv75 : v75.1.val = 75 := ZMod.val_natCast_of_lt (by decide)
  have hv100 : v100.1.val = 100 := ZMod.val_natCast_of_lt (by decide)
  have hv5f : v5.1.val.factorization 5 = 1 := by rw [hv5]; exact h5p.factorization_self
  have hv25f : 2 ≤ v25.1.val.factorization 5 := (h25 v25).mp (by rw [hv25])
  have hreach25 : ∀ x : Ring.nonZeroZeroDivisors (ZMod 125), G.Reachable x v25 := fun x ↦ by
    by_cases hxv : x = v25
    · subst hxv; exact SimpleGraph.Reachable.refl _
    · exact ((hadj_iff hxv).mpr (by have := hf1 x; omega)).reachable
  have hconn : G.Connected :=
    { nonempty := ⟨v25⟩, preconnected := fun x y ↦ (hreach25 x).trans (hreach25 y).symm }
  have hζ := isLocalResolvingFun_half_of_core (G := G) (fun x ↦ 25 ∣ x.1.val) v5
    (by rw [hv5]; decide)
    (fun u w huw ↦ by
      have h3 := (hadj_iff huw.ne).mp huw
      have hu3 := hf3 u; have hw3 := hf3 w
      rcases (by omega : 2 ≤ u.1.val.factorization 5 ∨ 2 ≤ w.1.val.factorization 5) with h | h
      · exact Or.inl ((h25 u).mpr h)
      · exact Or.inr ((h25 w).mpr h))
    (fun u w hPu hnPw ↦ by
      have hu2 := (h25 u).mp hPu
      have hw1 := hf1 w
      have hw2 : ¬ 2 ≤ w.1.val.factorization 5 := fun h ↦ hnPw ((h25 w).mpr h)
      have hv5u : v5 ≠ u := fun h ↦ by
        have := congrArg (fun z : Ring.nonZeroZeroDivisors (ZMod 125) ↦ z.1.val.factorization 5) h
        rw [hv5f] at this; omega
      refine ⟨(hadj_iff hv5u).mpr (by omega), fun hadj ↦ ?_⟩
      have hle := (hadj_iff hadj.ne).mp hadj
      omega)
  let S5 : Finset (Ring.nonZeroZeroDivisors (ZMod 125)) := {v5, v25, v50, v75, v100}
  have hS5 : (Finset.univ.filter fun x : Ring.nonZeroZeroDivisors (ZMod 125) ↦
      25 ∣ x.1.val ∨ x = v5) = S5 := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S5, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro (⟨q, hq⟩ | rfl)
      · have hx0 := hpos x; have hxlt := ZMod.val_lt x.1
        rcases (by omega : q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4) with rfl | rfl | rfl | rfl
        · right; left; exact Subtype.ext (ZMod.val_injective 125 (by rw [hq, hv25]))
        · right; right; left; exact Subtype.ext (ZMod.val_injective 125 (by rw [hq, hv50]))
        · right; right; right; left; exact Subtype.ext (ZMod.val_injective 125 (by rw [hq, hv75]))
        · right; right; right; right; exact Subtype.ext (ZMod.val_injective 125 (by rw [hq, hv100]))
      · left; rfl
    · rcases hx with rfl | rfl | rfl | rfl | rfl
      · right; rfl
      · left; rw [hv25]
      · left; rw [hv50]; exact ⟨2, by norm_num⟩
      · left; rw [hv75]; exact ⟨3, by norm_num⟩
      · left; rw [hv100]; exact ⟨4, by norm_num⟩
  have hS5_le : S5.card ≤ 5 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
        (Nat.succ_le_succ Finset.card_le_two)))))
  have hsum_le : ∑ x : Ring.nonZeroZeroDivisors (ZMod 125),
      (if 25 ∣ x.1.val ∨ x = v5 then (1 : ℝ) / 2 else 0) ≤ 5 / 2 := by
    rw [← Finset.sum_filter, hS5, Finset.sum_const, nsmul_eq_mul]
    have h5r : (S5.card : ℝ) ≤ 5 := by exact_mod_cast hS5_le
    linarith
  have hub : G.localFracMetricDim ≤ 5 / 2 :=
    (G.localFracMetricDim_le_of_isLocalResolvingFun hζ).trans hsum_le
  have hne : G.localFracMetricDim ≠ ((5 ^ (3 - 1) - 1 : ℕ) : ℝ) / 2 := by
    have h12 : ((5 ^ (3 - 1) - 1 : ℕ) : ℝ) / 2 = 12 := by norm_num
    linarith
  exact ⟨hconn, hub, hne⟩

end ErratumTheoremSeven

/-! ### 6. Erratum 6: Theorem 8 (`\label{thm:07}`, `lines 1597–1689`) -/

section ErratumTheoremEight

/-- **Erratum 6 counterexample (`n = 9`, Theorem 8, `\label{thm:07}`, `lines 1597–1689`)**:
`unitComplementZeroDivisorGraph 9` (`n = 3^2`, `k = 2 > 1`) is connected and satisfies
`ldim_f(G(ℤ_9^*)) ≤ 3 / 2 < (3^2 - 1) / (3^(2 - 1) + 1) = 2`. -/
theorem theorem8_counterexample_nine :
    (unitComplementZeroDivisorGraph 9).Connected ∧
    (unitComplementZeroDivisorGraph 9).localFracMetricDim ≤ 3 / 2 ∧
    (unitComplementZeroDivisorGraph 9).localFracMetricDim <
      ((3 ^ 2 - 1 : ℕ) : ℝ) / ((3 ^ (2 - 1) + 1 : ℕ) : ℝ) := by
  classical
  let G := unitComplementZeroDivisorGraph 9
  have h3_nu : ¬ IsUnit ((3 : ZMod 9)) := by decide
  let v3 : {x : ZMod 9 // x ≠ 0} := ⟨3, by decide⟩
  have hadj3 : ∀ x : {x : ZMod 9 // x ≠ 0}, x ≠ v3 → G.Adj x v3 := fun x hne ↦
    unitComplementZeroDivisorGraph_adj_iff_not_isUnit_or.mpr ⟨hne, Or.inr h3_nu⟩
  have hreach3 : ∀ x : {x : ZMod 9 // x ≠ 0}, G.Reachable x v3 := fun x ↦ by
    by_cases hx : x = v3
    · subst hx; exact SimpleGraph.Reachable.refl _
    · exact (hadj3 x hx).reachable
  have hconn : G.Connected :=
    { nonempty := ⟨v3⟩, preconnected := fun x y ↦ (hreach3 x).trans (hreach3 y).symm }
  let v1 : {x : ZMod 9 // x ≠ 0} := ⟨1, by decide⟩
  have hv1_u : IsUnit v1.1 := by simp [v1]
  have hζ := isLocalResolvingFun_half_of_core (G := G) (fun x ↦ ¬ IsUnit x.1) v1
    (by simp [hv1_u])
    (fun u w huw ↦ (unitComplementZeroDivisorGraph_adj_iff_not_isUnit_or.mp huw).2)
    (fun u w hPu hnPw ↦ by
      rw [not_not] at hnPw
      have hne : v1 ≠ u := fun h ↦ hPu (h ▸ hv1_u)
      refine ⟨unitComplementZeroDivisorGraph_adj_iff_not_isUnit_or.mpr ⟨hne, Or.inr hPu⟩, ?_⟩
      rw [unitComplementZeroDivisorGraph_adj_iff_not_isUnit_or]; tauto)
  have hcount : (Finset.univ.filter fun x : {x : ZMod 9 // x ≠ 0} ↦
      ¬ IsUnit x.1 ∨ x = v1).card = 3 := by decide
  have hsum : ∑ x : {x : ZMod 9 // x ≠ 0},
      (if ¬ IsUnit x.1 ∨ x = v1 then (1 : ℝ) / 2 else 0) = 3 / 2 := by
    rw [← Finset.sum_filter, Finset.sum_const, hcount, nsmul_eq_mul]; norm_num
  have hub : G.localFracMetricDim ≤ 3 / 2 :=
    (G.localFracMetricDim_le_of_isLocalResolvingFun hζ).trans_eq hsum
  have hlt : G.localFracMetricDim < ((3 ^ 2 - 1 : ℕ) : ℝ) / ((3 ^ (2 - 1) + 1 : ℕ) : ℝ) := by
    have h2 : ((3 ^ 2 - 1 : ℕ) : ℝ) / ((3 ^ (2 - 1) + 1 : ℕ) : ℝ) = 2 := by norm_num
    linarith
  exact ⟨hconn, hub, hlt⟩

end ErratumTheoremEight

end Papers.arxiv_2311_03147
