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

public import PaperLib.Combinatorics.SimpleGraph.LocalFractionalMetric
public import PaperLib.NumberTheory.PseudoCographsPolar.ZeroDivisorGraph
public import Mathlib.Data.Nat.Dist
public import Mathlib.Data.ZMod.Basic

/-!
# Base Graph Families, General Bounds, and Worked Examples (`arXiv:2311.03147v1`)

This module introduces the Toeplitz and unit-complement zero-divisor graph constructions for
`arXiv:2311.03147v1` (Alali–Ali–Adnan–Torres, *Symmetry* 15 (2023), Art. 1911) on canonical
`Mathlib` and `PaperLib` carriers, together with general distance-certification and local
fractional metric dimension helpers used across all subsequent sections:

1. **Graph constructions**: `toeplitzGraph w S` on `Fin w` (0-indexed vertices `0, ..., w - 1`
   corresponding to `{1, ..., w}` via `i ↦ i.val + 1`), `SimpleGraph.zeroDivisorGraph (ZMod n)`
   (imported directly for `G(ℤ_n)` per Section 1 and Figures `w1`, `z22`, `z33`), and
   `unitComplementZeroDivisorGraph n` on `{x : ZMod n // x ≠ 0}` (`G(ℤ_n^*)` from Section 5 and
   Figure `Z12`).
2. **Geodesic certificate & lower-bound bridges**: `dist_eq_of_geodesic` for certifying exact
   shortest-walk distances and connectedness, plus non-bipartite and non-2-resolvable lower bounds
   derived from Lemma 1 (`card_div_sub_localMetricDim_le_localFracMetricDim`) and the bipartite
   characterization (`Connected.localFracMetricDim_eq_one_iff_isBipartite`).
3. **Section 1 & Section 5 worked examples**: `lemma1_inequalities`, `lemma1_bipartite_iff`,
   repaired Theorem 1 bounds (`theoremNT_vertexTransitive`, `theoremNT_resolvingDegree`), the
   worked Toeplitz example `T_{16}<1, 4, 8>` (`8/7 ≤ ldim_f ≤ 2`), and the worked zero-divisor
   example `G(ℤ_{12}^*)` (`11/5 ≤ ldim_f ≤ 11/2`, with exact value `4`).

## Main declarations

* `Papers.arxiv_2311_03147.toeplitzGraph`
* `Papers.arxiv_2311_03147.unitComplementZeroDivisorGraph`
* `Papers.arxiv_2311_03147.dist_eq_of_geodesic`
* `Papers.arxiv_2311_03147.lemma1_inequalities`
* `Papers.arxiv_2311_03147.lemma1_bipartite_iff`
* `Papers.arxiv_2311_03147.theoremNT_vertexTransitive`
* `Papers.arxiv_2311_03147.theoremNT_resolvingDegree`
* `Papers.arxiv_2311_03147.toeplitz16_localFracMetricDim_bounds`
* `Papers.arxiv_2311_03147.unitComplement12_localFracMetricDim_bounds`

## Source correspondence

* Section 1 (`lines 198–216`): `toeplitzGraph`, `SimpleGraph.zeroDivisorGraph (ZMod n)`.
* Section 1, Lemma 1 (`lines 244–255`): `lemma1_inequalities`, `lemma1_bipartite_iff`.
* Section 1, Theorem 1 (`lines 257–266`): `theoremNT_vertexTransitive`,
  `theoremNT_resolvingDegree`.
* Section 1, Figure 3 (`lines 269–343`): `toeplitz16_localFracMetricDim_bounds`.
* Section 5, worked example `G(ℤ_{12}^*)` (`lines 1505–1595`): `unitComplementZeroDivisorGraph`,
  `unitComplement12_localFracMetricDim_bounds`.

## Formalization notes

* Theorem 1 (`lines 257–266`) omits the regularity / vertex-transitivity hypothesis required for
  `n / β(G) ≤ ldim_f(G)` to hold (counterexample proved in `ErrataWitnesses`).
* Figure 3 caption (`line 272`) prints `T_{16}<{1, 2, 8}>` instead of
  `T_{16}<{1, 4, 8}>` (matching the text, figure, and listed neighborhoods).
* Section 4 (`line 1435`) prose writes "product is a zero divisor" in place of "product is zero"
  from Section 1 (`line 200`), contradicting Figure 1 and the Section 4 figures.
-/

@[expose] public section

namespace Papers.arxiv_2311_03147

/-! ### 1. Graph definitions: Toeplitz graphs and `G(ℤ_n^*)` -/

section GraphDefs

/-- The Toeplitz graph `T_w⟨S⟩` on `Fin w` (`0`-indexed vertices `{0, ..., w - 1}` corresponding
to `{1, ..., w}` via `i ↦ i.val + 1`), in which distinct vertices `u ≠ v` are adjacent iff
`Nat.dist u.val v.val ∈ S`. -/
def toeplitzGraph (w : ℕ) (S : Set ℕ) : SimpleGraph (Fin w) where
  Adj u v := u ≠ v ∧ Nat.dist u.val v.val ∈ S
  symm := ⟨fun _ _ ⟨hne, hmem⟩ ↦ ⟨hne.symm, Nat.dist_comm _ _ ▸ hmem⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional characterization of adjacency in `toeplitzGraph`. -/
theorem toeplitzGraph_def (w : ℕ) (S : Set ℕ) (u v : Fin w) :
    (toeplitzGraph w S).Adj u v = (u ≠ v ∧ Nat.dist u.val v.val ∈ S) := rfl

/-- Logical characterization of adjacency in `toeplitzGraph`. -/
@[simp, grind =] theorem toeplitzGraph_adj {w : ℕ} {S : Set ℕ} {u v : Fin w} :
    (toeplitzGraph w S).Adj u v ↔ u ≠ v ∧ Nat.dist u.val v.val ∈ S := Iff.rfl

/-- Characterization of `toeplitzGraph` adjacency using integer absolute difference
`|(u : ℤ) - (v : ℤ)|`. -/
theorem toeplitzGraph_adj_iff_natAbs {w : ℕ} {S : Set ℕ} {u v : Fin w} :
    (toeplitzGraph w S).Adj u v ↔
      u ≠ v ∧ Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) ∈ S := by
  have hdist : Nat.dist u.val v.val = Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) := by
    rcases le_total u.val v.val with h | h
    · rw [Nat.dist_eq_sub_of_le h]; omega
    · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le h]; omega
  rw [toeplitzGraph_adj, hdist]

/-- Computable adjacency decidability for `toeplitzGraph w S`. -/
instance instDecidableRelToeplitzGraphAdj (w : ℕ) (S : Set ℕ) [DecidablePred (· ∈ S)] :
    DecidableRel (toeplitzGraph w S).Adj := fun _ _ ↦ inferInstanceAs <| Decidable (_ ∧ _)

/-- Step-`d` adjacency in `toeplitzGraph w S` from `i + d = j`. -/
theorem toeplitzGraph_adj_of_add {w : ℕ} {S : Set ℕ} {i j : Fin w} {d : ℕ}
    (hd0 : 0 < d) (hdS : d ∈ S) (hadd : i.val + d = j.val) :
    (toeplitzGraph w S).Adj i j := by
  refine ⟨Fin.ne_of_val_ne (by omega), ?_⟩
  have hdist : Nat.dist i.val j.val = d := by
    rw [Nat.dist_eq_sub_of_le (by omega)]
    omega
  rwa [hdist]

/-- Step-`d` adjacency in `toeplitzGraph w S` from `j + d = i`. -/
theorem toeplitzGraph_adj_of_sub {w : ℕ} {S : Set ℕ} {i j : Fin w} {d : ℕ}
    (hd0 : 0 < d) (hdS : d ∈ S) (hsub : j.val + d = i.val) :
    (toeplitzGraph w S).Adj i j :=
  (toeplitzGraph_adj_of_add hd0 hdS hsub).symm

/-- Whenever `1 ∈ S` and `0 < w`, `toeplitzGraph w S` is connected. -/
theorem toeplitzGraph_connected_of_one_mem {w : ℕ} {S : Set ℕ} (hw : 0 < w) (h1 : 1 ∈ S) :
    (toeplitzGraph w S).Connected := by
  have : Nonempty (Fin w) := ⟨⟨0, hw⟩⟩
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  have hzero : ∀ k : ℕ, (hk : k < w) → (toeplitzGraph w S).Reachable ⟨0, hw⟩ ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      intro hkw
      have hk_lt : k < w := by omega
      have hadj : (toeplitzGraph w S).Adj ⟨k, hk_lt⟩ ⟨k + 1, hkw⟩ :=
        toeplitzGraph_adj_of_add (by omega) h1 rfl
      exact (ih hk_lt).trans hadj.reachable
  exact (hzero u.val u.isLt).symm.trans (hzero v.val v.isLt)

/-- Whenever every difference in `S` is odd, `toeplitzGraph w S` is bipartite via parity
coloring `i ↦ (i.val % 2 : Fin 2)`. -/
theorem toeplitzGraph_isBipartite_of_forall_odd {w : ℕ} {S : Set ℕ}
    (hodd : ∀ d ∈ S, d % 2 = 1) : (toeplitzGraph w S).IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk (fun i : Fin w ↦ if i.val % 2 = 0 then (0 : Fin 2) else 1)
    fun {u v} huv ↦ ?_⟩
  obtain ⟨_, hmem⟩ := toeplitzGraph_adj.mp huv
  have hparity := hodd (Nat.dist u.val v.val) hmem
  rcases le_total u.val v.val with h | h
  · rw [Nat.dist_eq_sub_of_le h] at hparity
    split_ifs with hu hv
    · omega
    · decide
    · decide
    · omega
  · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le h] at hparity
    split_ifs with hu hv
    · omega
    · decide
    · decide
    · omega

/-- The zero-divisor graph `G(ℤ_n^*)` on nonzero elements `{x : ZMod n // x ≠ 0}`, where distinct
`x ≠ y` are adjacent iff `x * y` is a zero divisor in `ZMod n` (equivalently `¬ IsUnit (x.1 * y.1)`
for `2 ≤ n`). -/
def unitComplementZeroDivisorGraph (n : ℕ) : SimpleGraph {x : ZMod n // x ≠ 0} where
  Adj x y := x ≠ y ∧ ¬ IsUnit (x.1 * y.1)
  symm := ⟨fun x y ⟨hne, hnu⟩ ↦ ⟨hne.symm, mul_comm y.1 x.1 ▸ hnu⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional characterization of adjacency in `unitComplementZeroDivisorGraph`. -/
theorem unitComplementZeroDivisorGraph_def (n : ℕ) (x y : {x : ZMod n // x ≠ 0}) :
    (unitComplementZeroDivisorGraph n).Adj x y = (x ≠ y ∧ ¬ IsUnit (x.1 * y.1)) := rfl

/-- Logical characterization of adjacency in `unitComplementZeroDivisorGraph`. -/
@[simp, grind =] theorem unitComplementZeroDivisorGraph_adj {n : ℕ}
    {x y : {x : ZMod n // x ≠ 0}} :
    (unitComplementZeroDivisorGraph n).Adj x y ↔ x ≠ y ∧ ¬ IsUnit (x.1 * y.1) := Iff.rfl

/-- Equivalently, `x ≠ y` are adjacent in `unitComplementZeroDivisorGraph n` iff at least one
endpoint fails to be a unit in `ZMod n`. -/
theorem unitComplementZeroDivisorGraph_adj_iff_not_isUnit_or {n : ℕ}
    {x y : {x : ZMod n // x ≠ 0}} :
    (unitComplementZeroDivisorGraph n).Adj x y ↔ x ≠ y ∧ (¬ IsUnit x.1 ∨ ¬ IsUnit y.1) := by
  rw [unitComplementZeroDivisorGraph_adj, IsUnit.mul_iff, not_and_or]

/-- Computable adjacency decidability for `unitComplementZeroDivisorGraph n` when `NeZero n`. -/
instance instDecidableRelUnitComplementZeroDivisorGraphAdj (n : ℕ) [NeZero n] :
    DecidableRel (unitComplementZeroDivisorGraph n).Adj := fun x y ↦
  decidable_of_iff (x ≠ y ∧ (x.1.val * y.1.val).gcd n ≠ 1) <| by
    rw [unitComplementZeroDivisorGraph_adj, and_congr_right_iff]
    intro _
    have hmul : x.1 * y.1 = ((x.1.val * y.1.val : ℕ) : ZMod n) := by
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [hmul, ZMod.isUnit_iff_coprime, Nat.coprime_iff_gcd_eq_one]

end GraphDefs

/-! ### 2. Geodesic distance certificates and lower-bound helpers -/

section Helpers

/-- A computable or closed-form distance certificate `d : V → V → ℕ` satisfying zero on the
diagonal (`d u v = 0 ↔ u = v`), `1`-Lipschitzness across edges, and a one-step decreasing neighbor
property proves global reachability and exact graph distances `G.dist u v = d u v`. -/
theorem dist_eq_of_geodesic {V : Type*} {G : SimpleGraph V} (d : V → V → ℕ)
    (h0 : ∀ u, d u u = 0)
    (h0_imp : ∀ u v, d u v = 0 → u = v)
    (hlip : ∀ u w v, G.Adj u w → d u v ≤ d w v + 1)
    (hstep : ∀ u v, 0 < d u v → ∃ w, G.Adj u w ∧ d w v + 1 ≤ d u v) :
    (∀ u v, G.Reachable u v) ∧ (∀ u v, G.dist u v = d u v) := by
  have hwalk_le : ∀ {u v : V} (p : G.Walk u v), d u v ≤ p.length := by
    intro u v p
    induction p with
    | nil => simp [h0]
    | @cons a b c hab _ ih =>
      have := hlip a b c hab
      rw [SimpleGraph.Walk.length_cons]
      omega
  have hwalk_ex : ∀ k : ℕ, ∀ u v : V, d u v ≤ k →
      ∃ p : G.Walk u v, p.length ≤ k := by
    intro k
    induction k with
    | zero =>
      intro u v hle
      obtain rfl : u = v := h0_imp u v (Nat.le_zero.mp hle)
      exact ⟨SimpleGraph.Walk.nil, le_rfl⟩
    | succ k ih =>
      intro u v hle
      by_cases hzero : d u v = 0
      · obtain rfl : u = v := h0_imp u v hzero
        exact ⟨SimpleGraph.Walk.nil, Nat.zero_le _⟩
      · obtain ⟨w, huw, hdw⟩ := hstep u v (Nat.pos_of_ne_zero hzero)
        obtain ⟨p, hp⟩ := ih w v (by omega)
        exact ⟨SimpleGraph.Walk.cons huw p, by simp [hp]⟩
  have hreach : ∀ u v : V, G.Reachable u v := fun u v ↦
    let ⟨p, _⟩ := hwalk_ex (d u v) u v le_rfl
    ⟨p⟩
  refine ⟨hreach, fun u v ↦ le_antisymm ?_ ?_⟩
  · obtain ⟨p, hp⟩ := hwalk_ex (d u v) u v le_rfl
    exact (SimpleGraph.dist_le p).trans hp
  · obtain ⟨p, hp⟩ := (hreach u v).exists_walk_length_eq_dist
    exact hp ▸ hwalk_le p

/-- A finite connected graph with at least two vertices has at least one edge. -/
theorem exists_adj_of_connected_two_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) : ∃ u w : V, G.Adj u w := by
  have h1lt : 1 < Fintype.card V := by omega
  obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.mp h1lt
  obtain ⟨p⟩ := hconn u v
  cases p with
  | nil => exact (huv rfl).elim
  | cons hab _ => exact ⟨u, _, hab⟩

/-- On any finite connected non-bipartite graph with `2 ≤ |V|`, `2 ≤ G.localMetricDim`. -/
theorem two_le_localMetricDim_of_not_isBipartite {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) (hnobip : ¬ G.IsBipartite) :
    2 ≤ G.localMetricDim := by
  have hadj := exists_adj_of_connected_two_le hconn hcard
  have h1 : 1 ≤ G.localMetricDim := G.one_le_localMetricDim_of_exists_adj hadj
  by_contra hlt
  have heq1 : G.localMetricDim = 1 := by omega
  obtain ⟨S, hScard, hS⟩ := G.exists_finset_card_eq_localMetricDim
  rw [heq1, Finset.card_eq_one] at hScard
  obtain ⟨v₀, hv₀⟩ := hScard
  rw [hv₀, hconn.isLocalMetricGenerator_iff_dist] at hS
  apply hnobip
  refine ⟨SimpleGraph.Coloring.mk (fun x : V ↦ if G.dist v₀ x % 2 = 0 then (0 : Fin 2) else 1)
    fun {u w} huw ↦ ?_⟩
  obtain ⟨v, hv, hne⟩ := hS huw
  simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hv
  rw [hv] at hne
  have hdiff := huw.diff_dist_adj (u := v₀)
  have hcases : G.dist v₀ u = G.dist v₀ w + 1 ∨ G.dist v₀ w = G.dist v₀ u + 1 := by
    rcases hdiff with h | h | h
    · exact absurd h.symm hne
    · omega
    · omega
  rcases hcases with h | h <;> rw [h] <;> split_ifs with h1 h2 <;> simp_all <;> omega

/-- On any finite connected non-bipartite graph with `2 ≤ |V|`,
`n / (n - 1) ≤ G.localFracMetricDim` follows directly from Lemma 1. -/
theorem card_div_pred_le_localFracMetricDim_of_not_isBipartite {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V)
    (hnobip : ¬ G.IsBipartite) :
    (Fintype.card V : ℝ) / ((Fintype.card V - 1 : ℕ) : ℝ) ≤ G.localFracMetricDim := by
  have hadj := exists_adj_of_connected_two_le hconn hcard
  have h2 : 2 ≤ G.localMetricDim := two_le_localMetricDim_of_not_isBipartite hconn hcard hnobip
  have hle_n : G.localMetricDim ≤ Fintype.card V := G.localMetricDim_le_card
  have hbound := G.card_div_sub_localMetricDim_le_localFracMetricDim hadj
  have hden_pos : (0 : ℝ) < ((Fintype.card V - G.localMetricDim + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < Fintype.card V - G.localMetricDim + 1)
  have hden_le : ((Fintype.card V - G.localMetricDim + 1 : ℕ) : ℝ) ≤
      ((Fintype.card V - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : Fintype.card V - G.localMetricDim + 1 ≤ Fintype.card V - 1)
  exact (div_le_div_of_nonneg_left (by positivity) hden_pos hden_le).trans hbound

/-- If no pair `{u, v}` is a local metric generator of a finite connected graph with `2 ≤ |V|`,
then `3 ≤ G.localMetricDim`. -/
theorem three_le_localMetricDim_of_no_pair_generator {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V)
    (hnopair : ∀ u v : V, ¬ G.IsLocalMetricGenerator ({u, v} : Set V)) :
    3 ≤ G.localMetricDim := by
  classical
  have hadj := exists_adj_of_connected_two_le hconn hcard
  have h1 : 1 ≤ G.localMetricDim := G.one_le_localMetricDim_of_exists_adj hadj
  obtain ⟨S, hScard, hS⟩ := G.exists_finset_card_eq_localMetricDim
  by_contra hlt
  have hle2 : S.card ≤ 2 := by omega
  rcases (by omega : S.card = 1 ∨ S.card = 2) with hs1 | hs2
  · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hs1
    rw [hu] at hS
    exact hnopair u u (by simpa using hS)
  · obtain ⟨u, v, _, huv⟩ := Finset.card_eq_two.mp hs2
    rw [huv] at hS
    exact hnopair u v (by simpa using hS)

/-- If no pair `{u, v}` is a local metric generator of a finite connected graph with `3 ≤ |V|`,
then `n / (n - 2) ≤ G.localFracMetricDim` follows directly from Lemma 1. -/
theorem card_div_sub_two_le_localFracMetricDim_of_no_pair_generator {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (hcard : 3 ≤ Fintype.card V)
    (hnopair : ∀ u v : V, ¬ G.IsLocalMetricGenerator ({u, v} : Set V)) :
    (Fintype.card V : ℝ) / ((Fintype.card V - 2 : ℕ) : ℝ) ≤ G.localFracMetricDim := by
  have hadj := exists_adj_of_connected_two_le hconn (by omega)
  have h3 : 3 ≤ G.localMetricDim :=
    three_le_localMetricDim_of_no_pair_generator hconn (by omega) hnopair
  have hle_n : G.localMetricDim ≤ Fintype.card V := G.localMetricDim_le_card
  have hbound := G.card_div_sub_localMetricDim_le_localFracMetricDim hadj
  have hden_pos : (0 : ℝ) < ((Fintype.card V - G.localMetricDim + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < Fintype.card V - G.localMetricDim + 1)
  have hden_le : ((Fintype.card V - G.localMetricDim + 1 : ℕ) : ℝ) ≤
      ((Fintype.card V - 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : Fintype.card V - G.localMetricDim + 1 ≤ Fintype.card V - 2)
  exact (div_le_div_of_nonneg_left (by positivity) hden_pos hden_le).trans hbound

/-- Any two-element local metric generator `{u, v}` implies `G.localFracMetricDim ≤ 2`. -/
theorem localFracMetricDim_le_two_of_pair_generator {V : Type*} [Fintype V]
    {G : SimpleGraph V} {u v : V} (hgen : G.IsLocalMetricGenerator ({u, v} : Set V)) :
    G.localFracMetricDim ≤ 2 := by
  classical
  have hle := G.localFracMetricDim_le_localMetricDim
  have hfin : G.IsLocalMetricGenerator (({u, v} : Finset V) : Set V) := by simpa using hgen
  have hldim : (G.localMetricDim : ℝ) ≤ (({u, v} : Finset V).card : ℝ) := by
    exact_mod_cast G.localMetricDim_le_of_isLocalMetricGenerator hfin
  have hcard : (({u, v} : Finset V).card : ℝ) ≤ 2 := by
    exact_mod_cast Finset.card_le_two
  exact hle.trans (hldim.trans hcard)

end Helpers

/-! ### 3. Section 1 general bounds and worked examples -/

section SectionOneAndFive

/-- **Lemma 1 inequalities** (`\label{lemma}`): for any finite graph `G` with at least one edge,
`n / (n - ldim(G) + 1) ≤ ldim_f(G) ≤ n / ℓ(G)`. -/
theorem lemma1_inequalities {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hadj : ∃ u w : V, G.Adj u w) :
    (Fintype.card V : ℝ) / ((Fintype.card V - G.localMetricDim + 1 : ℕ) : ℝ) ≤
      G.localFracMetricDim ∧
    G.localFracMetricDim ≤ (Fintype.card V : ℝ) / (G.minLocalResolvingCard : ℝ) :=
  ⟨G.card_div_sub_localMetricDim_le_localFracMetricDim hadj,
    G.localFracMetricDim_le_card_div_minLocalResolvingCard hadj⟩

/-- **Lemma 1 bipartite criterion** (`\label{lemma}`): on a finite connected graph with
`2 ≤ |V|`, `G.localFracMetricDim = 1` iff `G.IsBipartite`. -/
theorem lemma1_bipartite_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    G.localFracMetricDim = 1 ↔ G.IsBipartite :=
  hconn.localFracMetricDim_eq_one_iff_isBipartite hcard

/-- **Theorem NT (vertex-transitive form)** (`\label{NT}`): on any finite vertex-transitive
graph with an edge, `n / β(G) ≤ G.localFracMetricDim`. -/
theorem theoremNT_vertexTransitive {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hadj : ∃ u w : V, G.Adj u w)
    (hvt : ∀ u v : V, ∃ φ : G ≃g G, φ u = v) :
    (Fintype.card V : ℝ) / (G.maxLocalResolvingCard : ℝ) ≤ G.localFracMetricDim :=
  G.card_div_maxLocalResolvingCard_le_localFracMetricDim_of_vertexTransitive hadj hvt

/-- **Theorem NT (general resolving-degree form)** (`\label{NT}`): on any finite graph with an
edge, `(min_v rdeg(v) / max_v rdeg(v)) * (n / β(G)) ≤ G.localFracMetricDim`. -/
theorem theoremNT_resolvingDegree {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hadj : ∃ u w : V, G.Adj u w) :
    ∀ v_min : V, (∀ v : V, G.resolvingDegree v_min ≤ G.resolvingDegree v) →
    ∀ v_max : V, (∀ v : V, G.resolvingDegree v ≤ G.resolvingDegree v_max) →
      ((G.resolvingDegree v_min : ℝ) / (G.resolvingDegree v_max : ℝ)) *
        ((Fintype.card V : ℝ) / (G.maxLocalResolvingCard : ℝ)) ≤ G.localFracMetricDim :=
  G.resolvingDegree_ratio_mul_le_localFracMetricDim hadj

private def toeplitz16DistMat : Vector (Vector ℕ 16) 16 :=
  #v[
    #v[0,1,2,2,1,2,3,2,1,2,3,3,2,3,4,3],
    #v[1,0,1,2,2,1,2,3,2,1,2,3,3,2,3,4],
    #v[2,1,0,1,2,2,1,2,3,2,1,2,3,3,2,3],
    #v[2,2,1,0,1,2,2,1,2,3,2,1,2,3,3,2],
    #v[1,2,2,1,0,1,2,2,1,2,3,2,1,2,3,3],
    #v[2,1,2,2,1,0,1,2,2,1,2,3,2,1,2,3],
    #v[3,2,1,2,2,1,0,1,2,2,1,2,3,2,1,2],
    #v[2,3,2,1,2,2,1,0,1,2,2,1,2,3,2,1],
    #v[1,2,3,2,1,2,2,1,0,1,2,2,1,2,3,2],
    #v[2,1,2,3,2,1,2,2,1,0,1,2,2,1,2,3],
    #v[3,2,1,2,3,2,1,2,2,1,0,1,2,2,1,2],
    #v[3,3,2,1,2,3,2,1,2,2,1,0,1,2,2,1],
    #v[2,3,3,2,1,2,3,2,1,2,2,1,0,1,2,2],
    #v[3,2,3,3,2,1,2,3,2,1,2,2,1,0,1,2],
    #v[4,3,2,3,3,2,1,2,3,2,1,2,2,1,0,1],
    #v[3,4,3,2,3,3,2,1,2,3,2,1,2,2,1,0]
  ]

private def t16d (u v : Fin 16) : ℕ := (toeplitz16DistMat[u.val])[v.val]

private lemma t16_dist_eq :
    ∀ u v : Fin 16, (toeplitzGraph 16 ({1, 4, 8} : Set ℕ)).dist u v = t16d u v := by
  have hconn_dist := dist_eq_of_geodesic (G := toeplitzGraph 16 ({1, 4, 8} : Set ℕ)) t16d
    (by decide)
    (by decide)
    (by decide)
    (by decide)
  exact hconn_dist.2

/-- **Section 1 worked example** (`lines 269–343`, Figure `T16`): the Toeplitz graph
`T_{16}⟨1, 4, 8⟩` satisfies `8 / 7 ≤ ldim_f(T_{16}⟨1, 4, 8⟩) ≤ 2` (with exact minimum
local resolving cardinality `8` and maximum `14`). -/
theorem toeplitz16_localFracMetricDim_bounds :
    (8 : ℝ) / 7 ≤ (toeplitzGraph 16 ({1, 4, 8} : Set ℕ)).localFracMetricDim ∧
      (toeplitzGraph 16 ({1, 4, 8} : Set ℕ)).localFracMetricDim ≤ 2 := by
  classical
  let G := toeplitzGraph 16 ({1, 4, 8} : Set ℕ)
  have hconn : G.Connected :=
    toeplitzGraph_connected_of_one_mem (by omega) (by simp)
  have hmem_iff : ∀ u w v : Fin 16,
      v ∈ G.localResolvingNeighborhood u w ↔ t16d v u ≠ t16d v w := by
    intro u w v
    rw [hconn.mem_localResolvingNeighborhood_iff_dist, t16_dist_eq v u, t16_dist_eq v w]
  have h8_le : ∀ e : G.edgeSet, 8 ≤ G.localResolvingCard e.1 := by
    intro ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ u w =>
      have hadj : G.Adj u w := G.mem_edgeSet.mp hs
      have hcard_eq : G.localResolvingCard s(u, w) =
          (Finset.univ.filter fun v : Fin 16 ↦ t16d v u ≠ t16d v w).card := by
        rw [SimpleGraph.localResolvingCard_def]
        congr 1
        ext v
        simp [SimpleGraph.mem_localResolvingFinset_iff,
          SimpleGraph.edgeLocalResolvingNeighborhood_mk, hmem_iff u w v]
      rw [hcard_eq]
      have hdec : ∀ a b : Fin 16, G.Adj a b →
          8 ≤ (Finset.univ.filter fun v : Fin 16 ↦ t16d v a ≠ t16d v b).card := by decide
      exact hdec u w hadj
  have hℓ8 : 8 ≤ G.minLocalResolvingCard := by
    refine le_csInf ⟨_, ⟨⟨s(0, 1), by decide⟩, rfl⟩⟩ ?_
    rintro k ⟨e, rfl⟩
    exact h8_le e
  have hadj01 : ∃ u w : Fin 16, G.Adj u w := ⟨0, 1, by decide⟩
  have hub : G.localFracMetricDim ≤ 2 := by
    have h1 := G.localFracMetricDim_le_card_div_minLocalResolvingCard hadj01
    have hcard : (Fintype.card (Fin 16) : ℝ) = 16 := by simp
    have h8r : (8 : ℝ) ≤ (G.minLocalResolvingCard : ℝ) := by exact_mod_cast hℓ8
    have hdiv : (16 : ℝ) / (G.minLocalResolvingCard : ℝ) ≤ 16 / 8 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) h8r
    linarith [h1, hcard ▸ hdiv]
  -- `T_{16}⟨1, 4, 8⟩` has 35 edges and maximum resolving degree 29 (`35 / 29 ≥ 8 / 7`).
  let y : G.edgeSet → ℝ := fun _ ↦ (1 : ℝ) / 29
  have hrdeg_le : ∀ v : Fin 16, G.resolvingDegree v ≤ 29 := by
    intro v
    have hcard_eq : G.resolvingDegree v =
        (Finset.univ.filter fun e : G.edgeSet ↦
          e.1.lift ⟨fun u w ↦ decide (t16d v u ≠ t16d v w), fun u w ↦ by simp [ne_comm]⟩ =
            true).card := by
      rw [SimpleGraph.resolvingDegree_def]
      congr 1
      ext ⟨s, hs⟩
      induction s using Sym2.ind with
      | _ u w =>
        simp [SimpleGraph.mem_resolvingEdgeFinset_iff,
          SimpleGraph.edgeLocalResolvingNeighborhood_mk, hmem_iff u w v]
    rw [hcard_eq]
    have hdec : ∀ w : Fin 16,
        (Finset.univ.filter fun p : Sym2 (Fin 16) ↦
          p ∈ G.edgeFinset ∧
            p.lift ⟨fun a b ↦ decide (t16d w a ≠ t16d w b), fun a b ↦ by simp [ne_comm]⟩ =
              true).card ≤ 29 := by decide
    have hsub : (Finset.univ.filter fun e : G.edgeSet ↦
        e.1.lift ⟨fun u w ↦ decide (t16d v u ≠ t16d v w), fun u w ↦ by simp [ne_comm]⟩ =
          true).card ≤
        (Finset.univ.filter fun p : Sym2 (Fin 16) ↦
          p ∈ G.edgeFinset ∧
            p.lift ⟨fun a b ↦ decide (t16d v a ≠ t16d v b), fun a b ↦ by simp [ne_comm]⟩ =
              true).card := by
      refine Finset.card_le_card_of_injOn Subtype.val (fun e he ↦ ?_)
        (fun _ _ _ _ h ↦ Subtype.ext h)
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      exact ⟨G.mem_edgeFinset.mpr e.2, he⟩
    exact hsub.trans (hdec v)
  have hy : G.IsLocalResolvingDual y := by
    refine ⟨fun _ ↦ by norm_num, fun v ↦ ?_⟩
    rw [Finset.sum_const, nsmul_eq_mul, ← SimpleGraph.resolvingDegree_def]
    have hle : (G.resolvingDegree v : ℝ) ≤ 29 := by exact_mod_cast hrdeg_le v
    change (G.resolvingDegree v : ℝ) * ((1 : ℝ) / 29) ≤ 1
    linarith
  have hecard : 35 ≤ Fintype.card G.edgeSet := by
    have heq : G.edgeFinset.card = Fintype.card G.edgeSet := by
      rw [← Set.toFinset_card G.edgeSet]
      rfl
    have h35 : 35 ≤ G.edgeFinset.card := by decide
    exact h35.trans_eq heq
  have hlb := G.le_localFracMetricDim_of_isLocalResolvingDual hy
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hlb
  have h35r : (35 : ℝ) ≤ (Fintype.card G.edgeSet : ℝ) := by exact_mod_cast hecard
  have hval : (35 : ℝ) * ((1 : ℝ) / 29) ≤ (Fintype.card G.edgeSet : ℝ) * ((1 : ℝ) / 29) :=
    mul_le_mul_of_nonneg_right h35r (by norm_num)
  have hlb' : (Fintype.card G.edgeSet : ℝ) * ((1 : ℝ) / 29) ≤ G.localFracMetricDim := hlb
  exact ⟨by linarith, hub⟩

/-- **Section 5 worked example** (`lines 1511–1595`, Figure `Z12`): `G(ℤ_{12}^*)` satisfies
`11 / 5 ≤ ldim_f(G(ℤ_{12}^*)) ≤ 11 / 2` (in fact `ldim_f(G(ℤ_{12}^*)) = 4`). -/
theorem unitComplement12_localFracMetricDim_bounds :
    (11 : ℝ) / 5 ≤ (unitComplementZeroDivisorGraph 12).localFracMetricDim ∧
      (unitComplementZeroDivisorGraph 12).localFracMetricDim ≤ 11 / 2 := by
  classical
  let G := unitComplementZeroDivisorGraph 12
  have h2_not_unit : ¬ IsUnit ((2 : ZMod 12)) := by decide
  let v2 : {x : ZMod 12 // x ≠ 0} := ⟨2, by decide⟩
  have hadj2 : ∀ x : {x : ZMod 12 // x ≠ 0}, x ≠ v2 → G.Adj x v2 := by
    intro x hne
    rw [unitComplementZeroDivisorGraph_adj_iff_not_isUnit_or]
    exact ⟨hne, Or.inr h2_not_unit⟩
  have : Nonempty {x : ZMod 12 // x ≠ 0} := ⟨v2⟩
  have hconn : G.Connected := by
    refine SimpleGraph.Connected.mk fun x y ↦ ?_
    by_cases hx : x = v2
    · subst hx
      by_cases hy : y = v2
      · subst hy; exact SimpleGraph.Reachable.refl _
      · exact (hadj2 y hy).symm.reachable
    · by_cases hy : y = v2
      · subst hy; exact (hadj2 x hx).reachable
      · exact (hadj2 x hx).reachable.trans (hadj2 y hy).symm.reachable
  let ζ : {x : ZMod 12 // x ≠ 0} → ℝ :=
    fun x ↦ if ¬ IsUnit x.1 ∨ x.1 = (1 : ZMod 12) then (1 : ℝ) / 2 else 0
  have hdist_two : ∀ x y : {x : ZMod 12 // x ≠ 0}, x ≠ y → ¬ IsUnit x.1 → G.dist x y = 1 := by
    intro x y hne hnu
    exact SimpleGraph.dist_eq_one_iff_adj.mpr
      (unitComplementZeroDivisorGraph_adj_iff_not_isUnit_or.mpr ⟨hne, Or.inl hnu⟩)
  have hdist_units : ∀ x y : {x : ZMod 12 // x ≠ 0}, x ≠ y → IsUnit x.1 → IsUnit y.1 →
      G.dist x y = 2 := by
    intro x y hne hx hy
    have hnot : ¬ G.Adj x y := by
      rw [unitComplementZeroDivisorGraph_adj_iff_not_isUnit_or]
      tauto
    have hne1 : G.dist x y ≠ 1 := fun h1 ↦ hnot (SimpleGraph.dist_eq_one_iff_adj.mp h1)
    have hpos : 0 < G.dist x y := hconn.pos_dist_of_ne hne
    have hxv2 : x ≠ v2 := fun h ↦ h2_not_unit (by rw [h] at hx; exact hx)
    have hyv2 : y ≠ v2 := fun h ↦ h2_not_unit (by rw [h] at hy; exact hy)
    let hp : G.Walk x y := SimpleGraph.Walk.cons (hadj2 x hxv2)
      (SimpleGraph.Walk.cons (hadj2 y hyv2).symm SimpleGraph.Walk.nil)
    have hle2 : G.dist x y ≤ 2 := (SimpleGraph.dist_le hp).trans_eq (by simp [hp])
    omega
  have hζ : G.IsLocalResolvingFun ζ := by
    rw [SimpleGraph.isLocalResolvingFun_iff]
    refine ⟨fun x ↦ ?_, fun u w huw ↦ ?_⟩
    · dsimp [ζ]; split_ifs <;> norm_num
    · rw [unitComplementZeroDivisorGraph_adj_iff_not_isUnit_or] at huw
      obtain ⟨hne, hnu⟩ := huw
      let v1 : {x : ZMod 12 // x ≠ 0} := ⟨1, by decide⟩
      have hv1_unit : IsUnit v1.1 := by simp [v1]
      have h1 : v1 ∈ G.localResolvingFinset s(u, w) ∨ (¬ IsUnit u.1 ∧ ¬ IsUnit w.1) := by
        by_cases hu : IsUnit u.1 <;> by_cases hw : IsUnit w.1
        · exact absurd ⟨hu, hw⟩ (not_and_or.mpr hnu)
        · left
          rw [SimpleGraph.mem_localResolvingFinset_iff,
            SimpleGraph.edgeLocalResolvingNeighborhood_mk,
            hconn.mem_localResolvingNeighborhood_iff_dist]
          have hv1w : v1 ≠ w := fun h ↦ hw (h ▸ hv1_unit)
          nth_rw 2 [SimpleGraph.dist_comm]
          rw [hdist_two w v1 hv1w.symm hw]
          by_cases hv1u : v1 = u
          · subst hv1u; simp
          · rw [hdist_units v1 u hv1u hv1_unit hu]; decide
        · left
          rw [SimpleGraph.mem_localResolvingFinset_iff,
            SimpleGraph.edgeLocalResolvingNeighborhood_mk,
            hconn.mem_localResolvingNeighborhood_iff_dist]
          have hv1u : v1 ≠ u := fun h ↦ hu (h ▸ hv1_unit)
          rw [SimpleGraph.dist_comm, hdist_two u v1 hv1u.symm hu]
          by_cases hv1w : v1 = w
          · subst hv1w; simp
          · rw [hdist_units v1 w hv1w hv1_unit hw]; decide
        · right; exact ⟨hu, hw⟩
      rcases h1 with hv1_mem | ⟨hu_nu, hw_nu⟩
      · have hu_or_w : u ∈ G.localResolvingFinset s(u, w) ∧
            w ∈ G.localResolvingFinset s(u, w) := by
          rw [SimpleGraph.mem_localResolvingFinset_iff,
            SimpleGraph.edgeLocalResolvingNeighborhood_mk,
            SimpleGraph.mem_localResolvingFinset_iff,
            SimpleGraph.edgeLocalResolvingNeighborhood_mk]
          exact SimpleGraph.mem_localResolvingNeighborhood_of_adj
            (unitComplementZeroDivisorGraph_adj_iff_not_isUnit_or.mpr ⟨hne, hnu⟩)
        rcases hnu with hu_nu | hw_nu
        · have hv1_ne_u : v1 ≠ u := fun h ↦ hu_nu (h ▸ hv1_unit)
          have hpair : ({v1, u} : Finset {x : ZMod 12 // x ≠ 0}) ⊆
              G.localResolvingFinset s(u, w) := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact hv1_mem
            · exact hu_or_w.1
          have hsum_pair : (1 : ℝ) ≤
              ∑ x ∈ ({v1, u} : Finset {x : ZMod 12 // x ≠ 0}), ζ x := by
            rw [Finset.sum_pair hv1_ne_u]
            dsimp [ζ, v1]
            simp [hu_nu]
            norm_num
          exact hsum_pair.trans (Finset.sum_le_sum_of_subset_of_nonneg hpair fun x _ _ ↦ by
            dsimp [ζ]; split_ifs <;> norm_num)
        · have hv1_ne_w : v1 ≠ w := fun h ↦ hw_nu (h ▸ hv1_unit)
          have hpair : ({v1, w} : Finset {x : ZMod 12 // x ≠ 0}) ⊆
              G.localResolvingFinset s(u, w) := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact hv1_mem
            · exact hu_or_w.2
          have hsum_pair : (1 : ℝ) ≤
              ∑ x ∈ ({v1, w} : Finset {x : ZMod 12 // x ≠ 0}), ζ x := by
            rw [Finset.sum_pair hv1_ne_w]
            dsimp [ζ, v1]
            simp [hw_nu]
            norm_num
          exact hsum_pair.trans (Finset.sum_le_sum_of_subset_of_nonneg hpair fun x _ _ ↦ by
            dsimp [ζ]; split_ifs <;> norm_num)
      · have hpair : ({u, w} : Finset {x : ZMod 12 // x ≠ 0}) ⊆ G.localResolvingFinset s(u, w) := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [SimpleGraph.mem_localResolvingFinset_iff,
            SimpleGraph.edgeLocalResolvingNeighborhood_mk]
          rcases hx with rfl | rfl
          · exact SimpleGraph.left_mem_localResolvingNeighborhood hne
          · exact SimpleGraph.right_mem_localResolvingNeighborhood hne
        have hsum_pair : (1 : ℝ) ≤ ∑ x ∈ ({u, w} : Finset {x : ZMod 12 // x ≠ 0}), ζ x := by
          rw [Finset.sum_pair hne]
          dsimp [ζ]
          simp [hu_nu, hw_nu]
          norm_num
        exact hsum_pair.trans (Finset.sum_le_sum_of_subset_of_nonneg hpair fun x _ _ ↦ by
          dsimp [ζ]; split_ifs <;> norm_num)
  have hζ_sum : ∑ x : {x : ZMod 12 // x ≠ 0}, ζ x = 4 := by
    have hcount : (Finset.univ.filter fun x : {x : ZMod 12 // x ≠ 0} ↦
        ¬ IsUnit x.1 ∨ x.1 = (1 : ZMod 12)).card = 8 := by decide
    have hsum : ∑ x : {x : ZMod 12 // x ≠ 0}, ζ x =
        ∑ _ ∈ Finset.univ.filter (fun x : {x : ZMod 12 // x ≠ 0} ↦
          ¬ IsUnit x.1 ∨ x.1 = (1 : ZMod 12)), ((1 : ℝ) / 2) := by
      dsimp [ζ]
      rw [← Finset.sum_filter]
    rw [hsum, Finset.sum_const, hcount, nsmul_eq_mul]
    norm_num
  have hub : G.localFracMetricDim ≤ 11 / 2 := by
    have := G.localFracMetricDim_le_of_isLocalResolvingFun hζ
    linarith
  let e1 : {x : ZMod 12 // x ≠ 0} × {x : ZMod 12 // x ≠ 0} := (⟨2, by decide⟩, ⟨3, by decide⟩)
  let e2 : {x : ZMod 12 // x ≠ 0} × {x : ZMod 12 // x ≠ 0} := (⟨4, by decide⟩, ⟨6, by decide⟩)
  let e3 : {x : ZMod 12 // x ≠ 0} × {x : ZMod 12 // x ≠ 0} := (⟨8, by decide⟩, ⟨9, by decide⟩)
  let e4 : {x : ZMod 12 // x ≠ 0} × {x : ZMod 12 // x ≠ 0} := (⟨1, by decide⟩, ⟨10, by decide⟩)
  let s1 : Sym2 {x : ZMod 12 // x ≠ 0} := s(e1.1, e1.2)
  let s2 : Sym2 {x : ZMod 12 // x ≠ 0} := s(e2.1, e2.2)
  let s3 : Sym2 {x : ZMod 12 // x ≠ 0} := s(e3.1, e3.2)
  let s4 : Sym2 {x : ZMod 12 // x ≠ 0} := s(e4.1, e4.2)
  let dualSet : Finset (Sym2 {x : ZMod 12 // x ≠ 0}) := {s1, s2, s3, s4}
  let y : G.edgeSet → ℝ := fun e ↦ if e.1 ∈ dualSet then 1 else 0
  have hR_pair : ∀ x w : {x : ZMod 12 // x ≠ 0}, x ≠ w → ¬ IsUnit x.1 → ¬ IsUnit w.1 →
      ∀ v : {x : ZMod 12 // x ≠ 0},
        v ∈ G.edgeLocalResolvingNeighborhood s(x, w) ↔ v = x ∨ v = w := by
    intro x w hxw hxnu hwnu v
    rw [SimpleGraph.edgeLocalResolvingNeighborhood_mk,
      hconn.mem_localResolvingNeighborhood_iff_dist]
    by_cases hvx : v = x
    · subst hvx
      have hne0 : (0 : ℕ) ≠ G.dist v w := (hconn.pos_dist_of_ne hxw).ne
      simp [hne0]
    · by_cases hvw : v = w
      · subst hvw
        have hne0 : G.dist v x ≠ 0 := (hconn.pos_dist_of_ne hxw.symm).ne'
        simp [hne0]
      · have h1 : G.dist v x = 1 := by
          rw [SimpleGraph.dist_comm]; exact hdist_two x v (Ne.symm hvx) hxnu
        have h2 : G.dist v w = 1 := by
          rw [SimpleGraph.dist_comm]; exact hdist_two w v (Ne.symm hvw) hwnu
        simp [hvx, hvw, h1, h2]
  have hR_mix : ∀ x w : {x : ZMod 12 // x ≠ 0}, x ≠ w → IsUnit x.1 → ¬ IsUnit w.1 →
      ∀ v : {x : ZMod 12 // x ≠ 0},
        v ∈ G.edgeLocalResolvingNeighborhood s(x, w) ↔ IsUnit v.1 ∨ v = w := by
    intro x w hxw hxu hwnu v
    rw [SimpleGraph.edgeLocalResolvingNeighborhood_mk,
      hconn.mem_localResolvingNeighborhood_iff_dist]
    by_cases hvw : v = w
    · subst hvw
      have hv1 : G.dist v x = 1 := hdist_two v x hxw.symm hwnu
      simp [hv1, hwnu]
    · have h2 : G.dist v w = 1 := by
        rw [SimpleGraph.dist_comm]; exact hdist_two w v (Ne.symm hvw) hwnu
      by_cases hvu : IsUnit v.1
      · by_cases hvx : v = x
        · subst hvx; simp [hvu, h2]
        · have h1 : G.dist v x = 2 := hdist_units v x hvx hvu hxu
          simp [hvu, h1, h2]
      · have h1 : G.dist v x = 1 := hdist_two v x (fun h ↦ hvu (h ▸ hxu)) hvu
        simp [hvu, hvw, h1, h2]
  have hdisj_v : ∀ v : {x : ZMod 12 // x ≠ 0},
      ∀ a ∈ dualSet, ∀ b ∈ dualSet,
        v ∈ G.edgeLocalResolvingNeighborhood a →
        v ∈ G.edgeLocalResolvingNeighborhood b → a = b := by
    intro v a ha b hb hva hvb
    have ha_cases : a = s1 ∨ a = s2 ∨ a = s3 ∨ a = s4 := by
      simpa [dualSet] using ha
    have hb_cases : b = s1 ∨ b = s2 ∨ b = s3 ∨ b = s4 := by
      simpa [dualSet] using hb
    have h2n : ¬ IsUnit e1.1.1 := by decide
    have h3n : ¬ IsUnit e1.2.1 := by decide
    have h4n : ¬ IsUnit e2.1.1 := by decide
    have h6n : ¬ IsUnit e2.2.1 := by decide
    have h8n : ¬ IsUnit e3.1.1 := by decide
    have h9n : ¬ IsUnit e3.2.1 := by decide
    have h1u : IsUnit e4.1.1 := by decide
    have h10n : ¬ IsUnit e4.2.1 := by decide
    rcases ha_cases with rfl | rfl | rfl | rfl
    · rw [hR_pair _ _ (by decide) h2n h3n] at hva
      rcases hb_cases with rfl | rfl | rfl | rfl
      · rfl
      · rw [hR_pair _ _ (by decide) h4n h6n] at hvb
        rcases hva with rfl | rfl <;> rcases hvb with h | h <;> exact absurd h (by decide)
      · rw [hR_pair _ _ (by decide) h8n h9n] at hvb
        rcases hva with rfl | rfl <;> rcases hvb with h | h <;> exact absurd h (by decide)
      · rw [hR_mix _ _ (by decide) h1u h10n] at hvb
        rcases hva with rfl | rfl <;> rcases hvb with h | h
        · exact absurd h h2n
        · exact absurd h (by decide)
        · exact absurd h h3n
        · exact absurd h (by decide)
    · rw [hR_pair _ _ (by decide) h4n h6n] at hva
      rcases hb_cases with rfl | rfl | rfl | rfl
      · rw [hR_pair _ _ (by decide) h2n h3n] at hvb
        rcases hva with rfl | rfl <;> rcases hvb with h | h <;> exact absurd h (by decide)
      · rfl
      · rw [hR_pair _ _ (by decide) h8n h9n] at hvb
        rcases hva with rfl | rfl <;> rcases hvb with h | h <;> exact absurd h (by decide)
      · rw [hR_mix _ _ (by decide) h1u h10n] at hvb
        rcases hva with rfl | rfl <;> rcases hvb with h | h
        · exact absurd h h4n
        · exact absurd h (by decide)
        · exact absurd h h6n
        · exact absurd h (by decide)
    · rw [hR_pair _ _ (by decide) h8n h9n] at hva
      rcases hb_cases with rfl | rfl | rfl | rfl
      · rw [hR_pair _ _ (by decide) h2n h3n] at hvb
        rcases hva with rfl | rfl <;> rcases hvb with h | h <;> exact absurd h (by decide)
      · rw [hR_pair _ _ (by decide) h4n h6n] at hvb
        rcases hva with rfl | rfl <;> rcases hvb with h | h <;> exact absurd h (by decide)
      · rfl
      · rw [hR_mix _ _ (by decide) h1u h10n] at hvb
        rcases hva with rfl | rfl <;> rcases hvb with h | h
        · exact absurd h h8n
        · exact absurd h (by decide)
        · exact absurd h h9n
        · exact absurd h (by decide)
    · rw [hR_mix _ _ (by decide) h1u h10n] at hva
      rcases hb_cases with rfl | rfl | rfl | rfl
      · rw [hR_pair _ _ (by decide) h2n h3n] at hvb
        rcases hvb with rfl | rfl <;> rcases hva with h | h
        · exact absurd h h2n
        · exact absurd h (by decide)
        · exact absurd h h3n
        · exact absurd h (by decide)
      · rw [hR_pair _ _ (by decide) h4n h6n] at hvb
        rcases hvb with rfl | rfl <;> rcases hva with h | h
        · exact absurd h h4n
        · exact absurd h (by decide)
        · exact absurd h h6n
        · exact absurd h (by decide)
      · rw [hR_pair _ _ (by decide) h8n h9n] at hvb
        rcases hvb with rfl | rfl <;> rcases hva with h | h
        · exact absurd h h8n
        · exact absurd h (by decide)
        · exact absurd h h9n
        · exact absurd h (by decide)
      · rfl
  have hy : G.IsLocalResolvingDual y := by
    refine ⟨fun _ ↦ by dsimp [y]; split_ifs <;> norm_num, fun v ↦ ?_⟩
    have hcard_le : ((G.resolvingEdgeFinset v).filter fun e ↦ e.1 ∈ dualSet).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      simp only [Finset.mem_filter, SimpleGraph.mem_resolvingEdgeFinset_iff] at ha hb
      exact Subtype.ext (hdisj_v v a.1 ha.2 b.1 hb.2 ha.1 hb.1)
    have hsum_eq : ∑ e ∈ G.resolvingEdgeFinset v, y e =
        (((G.resolvingEdgeFinset v).filter fun e ↦ e.1 ∈ dualSet).card : ℝ) := by
      dsimp [y]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum_eq]
    exact_mod_cast hcard_le
  have h12 : (⟨s1, by decide⟩ : G.edgeSet) ≠ ⟨s2, by decide⟩ := by decide
  have h13 : (⟨s1, by decide⟩ : G.edgeSet) ≠ ⟨s3, by decide⟩ := by decide
  have h14 : (⟨s1, by decide⟩ : G.edgeSet) ≠ ⟨s4, by decide⟩ := by decide
  have h23 : (⟨s2, by decide⟩ : G.edgeSet) ≠ ⟨s3, by decide⟩ := by decide
  have h24 : (⟨s2, by decide⟩ : G.edgeSet) ≠ ⟨s4, by decide⟩ := by decide
  have h34 : (⟨s3, by decide⟩ : G.edgeSet) ≠ ⟨s4, by decide⟩ := by decide
  let E4 : Finset G.edgeSet :=
    {⟨s1, by decide⟩, ⟨s2, by decide⟩, ⟨s3, by decide⟩, ⟨s4, by decide⟩}
  have hE4_sum : ∑ e ∈ E4, y e = 4 := by
    have hs : ∀ e ∈ E4, y e = 1 := by
      intro e he
      dsimp [E4] at he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;> simp [y, dualSet]
    rw [Finset.sum_congr rfl hs, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard4 : E4.card = 4 := by
      dsimp [E4]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simpa using h34
      · simp [h23, h24]
      · simp [h12, h13, h14]
    rw [hcard4]
    norm_num
  have htot : (4 : ℝ) ≤ ∑ e : G.edgeSet, y e := by
    calc (4 : ℝ) = ∑ e ∈ E4, y e := hE4_sum.symm
      _ ≤ ∑ e : G.edgeSet, y e :=
        Finset.sum_le_univ_sum_of_nonneg fun e ↦ by dsimp [y]; split_ifs <;> norm_num
  have hlb := G.le_localFracMetricDim_of_isLocalResolvingDual hy
  exact ⟨by linarith, hub⟩

end SectionOneAndFive

end Papers.arxiv_2311_03147
