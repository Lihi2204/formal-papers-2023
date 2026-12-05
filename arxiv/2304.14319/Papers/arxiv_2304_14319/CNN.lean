module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niklas Hahn, Michalis Xefteris, "The
   Covering Canadian Traveller Problem Revisited", arXiv:2304.14319,
   https://arxiv.org/abs/2304.14319. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2304_14319.Christofides
public import Papers.arxiv_2304_14319.HurkensPlus
public import Papers.arxiv_2304_14319.Reduction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The `CNN` Algorithm: `O(log k)` Competitiveness (Corollary 1) and `Ω(log k)` Tightness (Theorem 2)

This module formalizes the algorithm `CNN` (`CompressAndExplore` instantiated with Christofides'
algorithm and Nearest Neighbor) and proves both main consequences from Section 4 of Niklas Hahn
and Michalis Xefteris, *The Covering Canadian Traveller Problem Revisited* (`arXiv:2304.14319`):

* `cnnAlg` and `cnnAlgOf`: `CompressAndExplore` combining Christofides' `3/2`-approximation with
  `nearestNeighborAlg`.
* `cnn_isCompetitive`, `cnn_isCompetitive_log`, `cnn_competitive_isBigO_log` (**Corollary 1**):
  every valid instantiation of `CNN` is `(Real.log (k + 1) + 7 / 2)`-competitive for all `k : ℕ`,
  hence `9 * Real.log k`-competitive for all `k ≥ 2` and `O(log k)`-competitive for `k`-CCTP.
* `cnnTightAlg` and `cnn_tightness_lower_bound` (**Theorem 2**): a single deterministic causal
  `CNN` instantiation (proved to satisfy Corollary 1's `O(log k)` upper bound) whose competitive
  ratio on `G_p^+` is `(p + 4) * 2^(p - 1) / (6 * 2^(p - 1) - 1) ≥ (p + 4) / 6`, achieving
  `≥ (1 / (12 * Real.log 2)) * Real.log k_p` (`Ω(log k)`) and
  `≥ (1 / (6 * Real.log 2)) * Real.log n_p` (`Ω(log n)`) for all `p ≥ 1`.
-/

public section

namespace Papers.arxiv_2304_14319

open SimpleGraph Cslib.Algorithms.Lean.Kruskal Cslib.Algorithms.Lean.Euler
  Cslib.Algorithms.Lean.TSP Cslib.Algorithms.Lean.VertexCover Cslib.DataStructure
  Cslib.DataStructure.DisjointSet

/-! ### Part A: `CNN` and Corollary 1 (`O(log k)` competitive ratio) -/

/-- `CNN` instantiated with any valid Christofides tour selector `f` and deterministic online
Nearest Neighbor exploration (`nearestNeighborAlg`). -/
noncomputable def cnnAlgOf
    (f : ∀ {n : ℕ}, CompleteMetricGraph (Fin n) → Fin n → List (Fin n))
    (hf : ∀ {n : ℕ} (M : CompleteMetricGraph (Fin n)) (s : Fin n),
      IsChristofidesTour M s (f M s)) : OnlineCCTPAlg :=
  compressAndExplore (metricTSPAlgOfChristofides f hf) nearestNeighborAlg

/-- Default instantiation of `CNN` using `christofidesAlg` and `nearestNeighborAlg`. -/
noncomputable def cnnAlg : OnlineCCTPAlg :=
  compressAndExplore christofidesAlg nearestNeighborAlg

/-- **Corollary 1 (explicit constant form, arbitrary Christofides tie-breaking)**:
for every `k : ℕ`, `cnnAlgOf f hf` is `(Real.log (k + 1) + 7 / 2)`-competitive for `k`-CCTP. -/
theorem cnnAlgOf_isCompetitive
    (f : ∀ {n : ℕ}, CompleteMetricGraph (Fin n) → Fin n → List (Fin n))
    (hf : ∀ {n : ℕ} (M : CompleteMetricGraph (Fin n)) (s : Fin n),
      IsChristofidesTour M s (f M s))
    (k : ℕ) :
    (cnnAlgOf f hf).IsCompetitive k (Real.log (k + 1 : ℕ) + 7 / 2) := by
  have h := compressAndExplore_isCompetitive (metricTSPAlgOfChristofides f hf) nearestNeighborAlg
    (f := fun k ↦ Real.log (k + 1 : ℕ) + 1 / 2) (α := 3 / 2)
    (nearestNeighborAlg_isCompetitiveOn (k + 1) (Nat.succ_pos k))
    (metricTSPAlgOfChristofides_isApprox f hf)
  have heq : (Real.log (k + 1 : ℕ) + 1 / 2) + 2 * (3 / 2 : ℝ) =
      Real.log (k + 1 : ℕ) + 7 / 2 := by ring
  simpa only [cnnAlgOf, heq] using h

/-- Elementary lower bound `1 / 2 ≤ Real.log 2`. -/
private theorem half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (2 : ℝ)⁻¹ by norm_num)
  rw [Real.log_inv] at h
  linarith

/-- Explicit logarithmic bound: for all `k ≥ 2`, `Real.log (k + 1) + 7 / 2 ≤ 9 * Real.log k`. -/
theorem log_succ_add_seven_halves_le (k : ℕ) (hk : 2 ≤ k) :
    Real.log (k + 1 : ℕ) + 7 / 2 ≤ 9 * Real.log k := by
  have hlog2_le : Real.log 2 ≤ Real.log k :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hk)
  have hsq : ((k + 1 : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 := by
    have hnat : k + 1 ≤ k * k := by nlinarith
    have hcast : ((k + 1 : ℕ) : ℝ) ≤ ((k * k : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hcast ⊢
    linarith
  have hlog_succ : Real.log (k + 1 : ℕ) ≤ 2 * Real.log k := by
    calc Real.log (k + 1 : ℕ)
        ≤ Real.log ((k : ℝ) ^ 2) := Real.log_le_log (by positivity) hsq
      _ = 2 * Real.log k := by rw [Real.log_pow]; norm_num
  linarith [half_le_log_two]

/-- **Corollary 1 (`O(log k)` form, arbitrary Christofides tie-breaking)**:
for all `k ≥ 2`, `cnnAlgOf f hf` is `(9 * Real.log k)`-competitive for `k`-CCTP. -/
theorem cnnAlgOf_isCompetitive_log
    (f : ∀ {n : ℕ}, CompleteMetricGraph (Fin n) → Fin n → List (Fin n))
    (hf : ∀ {n : ℕ} (M : CompleteMetricGraph (Fin n)) (s : Fin n),
      IsChristofidesTour M s (f M s))
    (k : ℕ) (hk : 2 ≤ k) :
    (cnnAlgOf f hf).IsCompetitive k (9 * Real.log k) := by
  have h := cnnAlgOf_isCompetitive f hf k
  have hle := log_succ_add_seven_halves_le k hk
  refine ⟨by linarith [h.1], fun I hblk ↦ ?_⟩
  calc (cnnAlgOf f hf).cost I
      ≤ (Real.log (k + 1 : ℕ) + 7 / 2) * I.opt := h.2 I hblk
    _ ≤ (9 * Real.log k) * I.opt := mul_le_mul_of_nonneg_right hle I.opt_nonneg

/-- **Corollary 1 (Hahn–Xefteris `arXiv:2304.14319`)**: `cnnAlg` is
`(Real.log (k + 1) + 7 / 2)`-competitive for every `k : ℕ`. -/
theorem cnn_isCompetitive (k : ℕ) :
    cnnAlg.IsCompetitive k (Real.log (k + 1 : ℕ) + 7 / 2) := by
  have h := compressAndExplore_isCompetitive christofidesAlg nearestNeighborAlg
    (f := fun k ↦ Real.log (k + 1 : ℕ) + 1 / 2) (α := 3 / 2)
    (nearestNeighborAlg_isCompetitiveOn (k + 1) (Nat.succ_pos k))
    christofidesAlg_isApprox
  have heq : (Real.log (k + 1 : ℕ) + 1 / 2) + 2 * (3 / 2 : ℝ) =
      Real.log (k + 1 : ℕ) + 7 / 2 := by ring
  simpa only [cnnAlg, heq] using h

/-- **Corollary 1 (explicit `9 * log k` form)**: `cnnAlg` is `(9 * Real.log k)`-competitive for
every `k ≥ 2`. -/
theorem cnn_isCompetitive_log (k : ℕ) (hk : 2 ≤ k) :
    cnnAlg.IsCompetitive k (9 * Real.log k) := by
  have h := cnn_isCompetitive k
  have hle := log_succ_add_seven_halves_le k hk
  refine ⟨by linarith [h.1], fun I hblk ↦ ?_⟩
  calc cnnAlg.cost I
      ≤ (Real.log (k + 1 : ℕ) + 7 / 2) * I.opt := h.2 I hblk
    _ ≤ (9 * Real.log k) * I.opt := mul_le_mul_of_nonneg_right hle I.opt_nonneg

/-- **Corollary 1 (asymptotic `O(log k)` form)**: the competitive ratio bound of `CNN` is
`O(log k)` as `k → ∞`. -/
theorem cnn_competitive_isBigO_log :
    (fun k : ℕ ↦ Real.log (k + 1 : ℕ) + 7 / 2) =O[Filter.atTop] (fun k : ℕ ↦ Real.log k) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨9, Filter.eventually_atTop.mpr ⟨2, fun k hk ↦ ?_⟩⟩
  have hlog_nn : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
  have hpos : 0 ≤ Real.log (k + 1 : ℕ) + 7 / 2 := by
    have : 0 ≤ Real.log (k + 1 : ℕ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k + 1))
    linarith
  rw [Real.norm_of_nonneg hpos, Real.norm_of_nonneg hlog_nn]
  exact log_succ_add_seven_halves_le k hk

/-! ### Part B: Zig-zag MST, Matching, Euler Circuit, and `cnnTightAlg` -/

/-- The zig-zag vertex order `u, b_0, a_0, b_1, a_1, ..., a_{2^p-2}, b_{2^p-1} = r_p` of `G_p^+`.
-/
noncomputable def zigZagVert (p : ℕ) (hp : 1 ≤ p) (t : Fin (2 ^ (p + 1))) :
    Fin (2 ^ (p + 1)) :=
  have hpow : 2 ^ (p + 1) = 2 * 2 ^ p := by rw [pow_succ]; ring
  if h0 : t.1 = 0 then hpU p
  else if hodd : t.1 % 2 = 1 then
    hpEmbed p hp (.lower ⟨(t.1 - 1) / 2, by have := t.2; omega⟩)
  else
    hpEmbed p hp (.upper ⟨(t.1 - 2) / 2, by have := t.2; omega⟩)

theorem zigZagVert_zero (p : ℕ) (hp : 1 ≤ p) :
    zigZagVert p hp ⟨0, Nat.two_pow_pos (p + 1)⟩ = hpU p := by
  simp [zigZagVert]

theorem zigZagVert_one (p : ℕ) (hp : 1 ≤ p) :
    zigZagVert p hp ⟨1, by rw [pow_succ]; have := Nat.one_le_two_pow (n := p); omega⟩ =
      hpStart p := by
  simp only [zigZagVert, Nat.one_ne_zero, ↓reduceDIte, Nat.one_mod, Nat.sub_self, Nat.zero_div]
  exact hpEmbed_left p hp

theorem zigZagVert_last (p : ℕ) (hp : 1 ≤ p) :
    zigZagVert p hp ⟨2 ^ (p + 1) - 1, Nat.sub_lt (Nat.two_pow_pos (p + 1)) Nat.one_pos⟩ =
      hpEmbed p hp (hurkensRight p) := by
  have hpos : 1 ≤ 2 ^ p := Nat.one_le_two_pow
  have hpow : 2 ^ (p + 1) = 2 * 2 ^ p := by rw [pow_succ]; ring
  have hne0 : 2 ^ (p + 1) - 1 ≠ 0 := by omega
  have hodd : (2 ^ (p + 1) - 1) % 2 = 1 := by omega
  simp only [zigZagVert, hne0, ↓reduceDIte, hodd]
  congr 1; congr 1; exact Fin.ext (by dsimp; omega)

theorem zigZagVert_injective (p : ℕ) (hp : 1 ≤ p) : Function.Injective (zigZagVert p hp) := by
  intro t₁ t₂ h
  unfold zigZagVert at h
  split_ifs at h with h0₁ hodd₁ h0₂ hodd₂ h0₂' hodd₂'
  · exact Fin.ext (by omega)
  · exact absurd h.symm (hpEmbed_ne_hpU p hp _)
  · exact absurd h.symm (hpEmbed_ne_hpU p hp _)
  · exact absurd h (hpEmbed_ne_hpU p hp _)
  · have h1 := hpEmbed_injective p hp h
    simp only [HurkensVert.lower.injEq, Fin.ext_iff] at h1
    exact Fin.ext (by omega)
  · exact absurd (hpEmbed_injective p hp h) (by simp)
  · exact absurd h (hpEmbed_ne_hpU p hp _)
  · exact absurd (hpEmbed_injective p hp h) (by simp)
  · have h1 := hpEmbed_injective p hp h
    simp only [HurkensVert.upper.injEq, Fin.ext_iff] at h1
    exact Fin.ext (by omega)

theorem zigZagVert_surjective (p : ℕ) (hp : 1 ≤ p) : Function.Surjective (zigZagVert p hp) :=
  Finite.injective_iff_surjective.mp (zigZagVert_injective p hp)

theorem zigZagVert_step_unblocked (p : ℕ) (hp : 1 ≤ p) (t : ℕ) (ht : t + 1 < 2 ^ (p + 1)) :
    (hurkensPlusUnblocked p hp).Adj
      (zigZagVert p hp ⟨t, by omega⟩) (zigZagVert p hp ⟨t + 1, ht⟩) := by
  have hpow : 2 ^ (p + 1) = 2 * 2 ^ p := by rw [pow_succ]; ring
  by_cases h0 : t = 0
  · subst h0
    rw [zigZagVert_zero, zigZagVert_one]
    exact hpUnblocked_adj_u_start p hp
  · by_cases hodd : t % 2 = 1
    · have h1 : ¬ (t + 1 = 0) := by omega
      have h2 : ¬ ((t + 1) % 2 = 1) := by omega
      simp only [zigZagVert, h0, hodd, h1, h2, ↓reduceDIte]
      exact hpUnblocked_adj_embed p hp (Or.inl (by dsimp; omega))
    · have h1 : ¬ (t + 1 = 0) := by omega
      have h2 : (t + 1) % 2 = 1 := by omega
      simp only [zigZagVert, h0, hodd, h1, h2, ↓reduceDIte]
      exact hpUnblocked_adj_embed p hp (Or.inr (by dsimp; omega))

/-- Reverse tail `[zigZagVert (m + 1), zigZagVert m, ..., zigZagVert 2]` built structurally. -/
private noncomputable def revZigZag (p : ℕ) (hp : 1 ≤ p) :
    (m : ℕ) → m + 2 ≤ 2 ^ (p + 1) → List (Fin (2 ^ (p + 1)))
  | 0, _ => []
  | k + 1, hk => zigZagVert p hp ⟨k + 2, by omega⟩ :: revZigZag p hp k (by omega)

private theorem mem_revZigZag (p : ℕ) (hp : 1 ≤ p) :
    ∀ (m : ℕ) (hm : m + 2 ≤ 2 ^ (p + 1)) (x : Fin (2 ^ (p + 1))),
      x ∈ revZigZag p hp m hm ↔
        ∃ (j : ℕ) (hj : j < m), x = zigZagVert p hp ⟨j + 2, by omega⟩
  | 0, _, _ => by simp [revZigZag]
  | k + 1, hk, x => by
    simp only [revZigZag, List.mem_cons, mem_revZigZag p hp k (by omega)]
    constructor
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨k, Nat.lt_succ_self k, rfl⟩
      · exact ⟨j, by omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      by_cases hjk : j = k
      · subst hjk; exact Or.inl rfl
      · exact Or.inr ⟨j, by omega, rfl⟩

private theorem nodup_revZigZag (p : ℕ) (hp : 1 ≤ p) :
    ∀ (m : ℕ) (hm : m + 2 ≤ 2 ^ (p + 1)), (revZigZag p hp m hm).Nodup
  | 0, _ => List.nodup_nil
  | k + 1, hk => by
    refine List.nodup_cons.mpr ⟨?_, nodup_revZigZag p hp k (by omega)⟩
    intro h
    obtain ⟨j, hj, heq⟩ := (mem_revZigZag p hp k (by omega) _).mp h
    have := congrArg Fin.val (zigZagVert_injective p hp heq)
    dsimp at this; omega

/-- Pairs `(zigZagVert (k + 2), zigZagVert (k + 1))` down to `(zigZagVert 2, zigZagVert 1)`. -/
private noncomputable def revZigZagEdges (p : ℕ) (hp : 1 ≤ p) :
    (m : ℕ) → m + 2 ≤ 2 ^ (p + 1) → List (Fin (2 ^ (p + 1)) × Fin (2 ^ (p + 1)))
  | 0, _ => []
  | k + 1, hk =>
    (zigZagVert p hp ⟨k + 2, by omega⟩, zigZagVert p hp ⟨k + 1, by omega⟩) ::
      revZigZagEdges p hp k (by omega)

private theorem consecutivePairs_revZigZag_append_start (p : ℕ) (hp : 1 ≤ p) :
    ∀ (m : ℕ) (hm : m + 2 ≤ 2 ^ (p + 1)),
      (revZigZag p hp m hm ++ [hpStart p]).consecutivePairs = revZigZagEdges p hp m hm
  | 0, _ => by simp [revZigZag, revZigZagEdges]
  | 1, h1 => by
    simp only [revZigZag, revZigZagEdges, List.cons_append, List.nil_append,
      List.consecutivePairs_cons_cons, List.consecutivePairs_singleton, List.cons.injEq,
      Prod.mk.injEq, and_true, true_and]
    exact (zigZagVert_one p hp).symm
  | k + 2, hk => by
    have ih := consecutivePairs_revZigZag_append_start p hp (k + 1) (by omega)
    simp only [revZigZag, revZigZagEdges, List.cons_append] at ih ⊢
    rw [List.consecutivePairs_cons_cons, ih]

/-- Forward spanning-tree edges `(zigZagVert t, zigZagVert (t + 1), 1)` for `0 ≤ t < m`. -/
private noncomputable def zigZagTreeAux (p : ℕ) (hp : 1 ≤ p) :
    (m : ℕ) → m < 2 ^ (p + 1) → List (WeightedEdge (2 ^ (p + 1)) ℝ)
  | 0, _ => []
  | k + 1, hk =>
    zigZagTreeAux p hp k (by omega) ++
      [⟨zigZagVert p hp ⟨k, by omega⟩, zigZagVert p hp ⟨k + 1, hk⟩, 1⟩]

/-- The zig-zag spanning tree edge list `T_zz` of `G_p^+` (`2^(p+1) - 1` edges of weight `1`). -/
noncomputable def zigZagTree (p : ℕ) (hp : 1 ≤ p) :
    List (WeightedEdge (2 ^ (p + 1)) ℝ) :=
  (List.finRange (2 ^ (p + 1) - 1)).map fun t ↦
    ⟨zigZagVert p hp ⟨t.1, by omega⟩, zigZagVert p hp ⟨t.1 + 1, by omega⟩, 1⟩

/-- The Hamiltonian cycle `l_p → u → r_p → zigZag(N-2) → ... → zigZag(2)` on `G_p^+`. -/
noncomputable def zigZagTour (p : ℕ) (hp : 1 ≤ p) : List (Fin (2 ^ (p + 1))) :=
  have hN : 2 ≤ 2 ^ (p + 1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := p); omega
  hpStart p :: hpU p :: revZigZag p hp (2 ^ (p + 1) - 2) (by omega)

/-- The Eulerian circuit `zigZagTour p hp ++ [hpStart p]` of `T_zz ⊎ [(u, r_p)]`. -/
noncomputable def zigZagCircuit (p : ℕ) (hp : 1 ≤ p) : List (Fin (2 ^ (p + 1))) :=
  zigZagTour p hp ++ [hpStart p]

private theorem zigZagTree_isMinSpanningTree (p : ℕ) (hp : 1 ≤ p) :
    IsMinSpanningTree (completeEdgesReal (hurkensPlusMetric p hp)) (zigZagTree p hp) := by
  have hN : 2 ≤ 2 ^ (p + 1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := p); omega
  have hlen : (zigZagTree p hp).length = 2 ^ (p + 1) - 1 := by simp [zigZagTree]
  have hnd : (zigZagTree p hp).Nodup := by
    unfold zigZagTree
    refine (List.nodup_finRange _).map ?_
    intro a b hab
    have hu : zigZagVert p hp ⟨a.1, by omega⟩ = zigZagVert p hp ⟨b.1, by omega⟩ :=
      congrArg WeightedEdge.u hab
    have hval : (⟨a.1, by omega⟩ : Fin (2 ^ (p + 1))).1 =
        (⟨b.1, by omega⟩ : Fin (2 ^ (p + 1))).1 := congrArg Fin.val (zigZagVert_injective p hp hu)
    exact Fin.ext hval
  have hsub : (zigZagTree p hp).Subperm (completeEdgesReal (hurkensPlusMetric p hp)) := by
    refine hnd.subperm fun e he ↦ ?_
    rw [mem_completeEdgesReal]
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp he
    exact (hurkensPlusMetric_of_unblocked p hp
      (zigZagVert_step_unblocked p hp t.1 (by omega))).symm
  have hrel_all : ∀ x y : Fin (2 ^ (p + 1)), (edgePartition (zigZagTree p hp)).rel x y = true := by
    have hreach : ∀ t : ℕ, (ht : t < 2 ^ (p + 1)) →
        Relation.EqvGen (fun a b ↦ ∃ e ∈ zigZagTree p hp, a = e.u ∧ b = e.v)
          (zigZagVert p hp ⟨0, Nat.two_pow_pos (p + 1)⟩) (zigZagVert p hp ⟨t, ht⟩) := by
      intro t
      induction t with
      | zero => intro _; exact .refl _
      | succ k ih =>
        intro hk
        refine (ih (by omega)).trans _ _ _ (.rel _ _ ?_)
        refine ⟨⟨zigZagVert p hp ⟨k, by omega⟩, zigZagVert p hp ⟨k + 1, hk⟩, 1⟩, ?_, rfl, rfl⟩
        exact List.mem_map.mpr ⟨⟨k, by omega⟩, List.mem_finRange _, rfl⟩
    intro x y
    rw [rel_edgePartition_iff_eqvGen]
    obtain ⟨tx, rfl⟩ := zigZagVert_surjective p hp x
    obtain ⟨ty, rfl⟩ := zigZagVert_surjective p hp y
    exact (hreach tx.1 tx.2).symm.trans _ _ _ (hreach ty.1 ty.2)
  have hcomp : (edgePartition (zigZagTree p hp)).numComponents = 1 := by
    have h1 : (edgePartition (zigZagTree p hp)).components =
        {(edgePartition (zigZagTree p hp)).classOf (hpStart p)} := by
      ext c
      simp only [Finset.mem_singleton]
      constructor
      · intro hc
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hc
        exact Partition.classOf_eq_iff.mpr (hrel_all x (hpStart p))
      · rintro rfl
        exact Partition.classOf_mem_components _ _
    unfold Partition.numComponents
    rw [h1, Finset.card_singleton]
  have hacyc : IsAcyclic (zigZagTree p hp) := by
    rw [isAcyclic_iff, hcomp, hlen]; omega
  refine ⟨⟨hsub, hacyc, hcomp⟩, fun T' hT' ↦ ?_⟩
  have hT'_len : T'.length = 2 ^ (p + 1) - 1 := by
    have := (isAcyclic_iff T').mp hT'.2.1
    rw [hT'.2.2] at this
    omega
  have hzz_wt : totalWeight (zigZagTree p hp) = ((2 ^ (p + 1) - 1 : ℕ) : ℝ) := by
    have hmap : (zigZagTree p hp).map WeightedEdge.weight =
        List.replicate (2 ^ (p + 1) - 1) (1 : ℝ) := by
      unfold zigZagTree
      rw [List.map_map]
      apply List.ext_getElem (by simp)
      intro i hi1 hi2
      simp
    unfold totalWeight
    rw [hmap, List.sum_replicate, nsmul_eq_mul, mul_one]
  have hT'_ge : ((2 ^ (p + 1) - 1 : ℕ) : ℝ) ≤ totalWeight T' := by
    have h1 : ∀ e ∈ T', (1 : ℝ) ≤ e.weight := by
      intro e he
      have hmem := hT'.1.subset he
      rw [mem_completeEdgesReal] at hmem
      rw [hmem]
      exact hurkensPlusMetric_ge_one p hp (IsAcyclic.ne_of_mem hT'.2.1 he)
    have hsum : ∀ (L : List (WeightedEdge (2 ^ (p + 1)) ℝ)),
        (∀ e ∈ L, (1 : ℝ) ≤ e.weight) → (L.length : ℝ) ≤ totalWeight L := by
      intro L
      induction L with
      | nil => intro _; simp [totalWeight]
      | cons e rest ih =>
        intro h
        have h1 := h e List.mem_cons_self
        have h2 := ih fun x hx ↦ h x (List.mem_cons_of_mem e hx)
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one, totalWeight, List.map_cons,
          List.sum_cons] at h2 ⊢
        linarith
    rw [← hT'_len]
    exact hsum T' h1
  linarith

private theorem zigZagTree_oddVertices_perm (p : ℕ) (hp : 1 ≤ p) :
    (endpoints [(hpU p, hpEmbed p hp (hurkensRight p))]).Perm
      (oddVertices (zigZagTree p hp)) := by
  have hN : 2 ≤ 2 ^ (p + 1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := p); omega
  have hdeg : ∀ v : Fin (2 ^ (p + 1)),
      Cslib.Algorithms.Lean.Euler.degree ((zigZagTree p hp).map WeightedEdge.endpoints) v =
        if v = hpU p ∨ v = hpEmbed p hp (hurkensRight p) then 1 else 2 := by
    intro v
    obtain ⟨t, rfl⟩ := zigZagVert_surjective p hp v
    have hcnt_u : ((zigZagTree p hp).map WeightedEdge.endpoints).countP
        (fun e ↦ e.1 == zigZagVert p hp t) = if t.1 < 2 ^ (p + 1) - 1 then 1 else 0 := by
      unfold zigZagTree
      rw [List.map_map, List.countP_map]
      have hpred : (fun x : Fin (2 ^ (p + 1) - 1) ↦
          zigZagVert p hp ⟨x.1, by omega⟩ == zigZagVert p hp t) =
          fun x ↦ x.1 == t.1 := by
        funext x
        rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
        exact ⟨fun h ↦ congrArg Fin.val (zigZagVert_injective p hp h),
          fun h ↦ congrArg (zigZagVert p hp) (Fin.ext h)⟩
      change (List.finRange (2 ^ (p + 1) - 1)).countP
        (fun x ↦ zigZagVert p hp ⟨x.1, by omega⟩ == zigZagVert p hp t) = _
      rw [hpred]
      by_cases ht : t.1 < 2 ^ (p + 1) - 1
      · rw [ite_eq_left ht]
        have hperm : (List.finRange (2 ^ (p + 1) - 1)).Perm
            (⟨t.1, ht⟩ :: (List.finRange (2 ^ (p + 1) - 1)).erase ⟨t.1, ht⟩) :=
          List.perm_cons_erase (List.mem_finRange _)
        rw [hperm.countP_eq, List.countP_cons_of_pos (by exact beq_self_eq_true t.1)]
        have h0 : ((List.finRange (2 ^ (p + 1) - 1)).erase ⟨t.1, ht⟩).countP
            (fun x : Fin (2 ^ (p + 1) - 1) ↦ x.1 == t.1) = 0 := by
          rw [List.countP_eq_zero]
          intro x hx
          have hne := (List.nodup_finRange _).not_mem_erase (a := ⟨t.1, ht⟩)
          simp only [beq_iff_eq]
          intro heq
          have hx_eq : x = ⟨t.1, ht⟩ := Fin.ext heq
          exact hne (hx_eq ▸ hx)
        rw [h0]
      · rw [ite_eq_right ht, List.countP_eq_zero]
        intro x _
        simp only [beq_iff_eq]
        omega
    have hcnt_v : ((zigZagTree p hp).map WeightedEdge.endpoints).countP
        (fun e ↦ e.2 == zigZagVert p hp t) = if 0 < t.1 then 1 else 0 := by
      unfold zigZagTree
      rw [List.map_map, List.countP_map]
      have hpred : (fun x : Fin (2 ^ (p + 1) - 1) ↦
          zigZagVert p hp ⟨x.1 + 1, by omega⟩ == zigZagVert p hp t) =
          fun x ↦ x.1 + 1 == t.1 := by
        funext x
        rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
        exact ⟨fun h ↦ congrArg Fin.val (zigZagVert_injective p hp h),
          fun h ↦ congrArg (zigZagVert p hp) (Fin.ext h)⟩
      change (List.finRange (2 ^ (p + 1) - 1)).countP
        (fun x ↦ zigZagVert p hp ⟨x.1 + 1, by omega⟩ == zigZagVert p hp t) = _
      rw [hpred]
      by_cases ht : 0 < t.1
      · rw [ite_eq_left ht]
        have ht' : t.1 - 1 < 2 ^ (p + 1) - 1 := by omega
        have hperm : (List.finRange (2 ^ (p + 1) - 1)).Perm
            (⟨t.1 - 1, ht'⟩ :: (List.finRange (2 ^ (p + 1) - 1)).erase ⟨t.1 - 1, ht'⟩) :=
          List.perm_cons_erase (List.mem_finRange _)
        rw [hperm.countP_eq,
          List.countP_cons_of_pos (by exact beq_iff_eq.mpr (show t.1 - 1 + 1 = t.1 by omega))]
        have h0 : ((List.finRange (2 ^ (p + 1) - 1)).erase ⟨t.1 - 1, ht'⟩).countP
            (fun x : Fin (2 ^ (p + 1) - 1) ↦ x.1 + 1 == t.1) = 0 := by
          rw [List.countP_eq_zero]
          intro x hx
          have hne := (List.nodup_finRange _).not_mem_erase (a := ⟨t.1 - 1, ht'⟩)
          simp only [beq_iff_eq]
          intro heq
          have hx_eq : x = ⟨t.1 - 1, ht'⟩ := Fin.ext (by dsimp; omega)
          exact hne (hx_eq ▸ hx)
        rw [h0]
      · rw [ite_eq_right ht, List.countP_eq_zero]
        intro x _
        simp only [beq_iff_eq]
        omega
    have hdeg_split : ∀ (es : List (Fin (2 ^ (p + 1)) × Fin (2 ^ (p + 1))))
        (v : Fin (2 ^ (p + 1))),
        Cslib.Algorithms.Lean.Euler.degree es v =
          es.countP (fun e ↦ e.1 == v) + es.countP (fun e ↦ e.2 == v) := by
      intro es v
      induction es with
      | nil => simp [Cslib.Algorithms.Lean.Euler.degree_nil]
      | cons e rest ih =>
        rw [Cslib.Algorithms.Lean.Euler.degree_cons, List.countP_cons, List.countP_cons, ih]
        unfold Cslib.Algorithms.Lean.Euler.ends
        by_cases h1 : e.1 = v <;> by_cases h2 : e.2 = v
        · simp [h1, h2]; omega
        · have h2' : v ≠ e.2 := Ne.symm h2; simp [h1, h2, h2']; omega
        · have h1' : v ≠ e.1 := Ne.symm h1; simp [h1, h1', h2]; omega
        · have h1' : v ≠ e.1 := Ne.symm h1; have h2' : v ≠ e.2 := Ne.symm h2
          simp [h1, h1', h2, h2']
    rw [hdeg_split, hcnt_u, hcnt_v]
    have hiff0 : zigZagVert p hp t = hpU p ↔ t.1 = 0 := by
      rw [← zigZagVert_zero p hp]
      exact ⟨fun h ↦ congrArg Fin.val (zigZagVert_injective p hp h),
        fun h ↦ congrArg (zigZagVert p hp) (Fin.ext h)⟩
    have hiffLast : zigZagVert p hp t = hpEmbed p hp (hurkensRight p) ↔
        t.1 = 2 ^ (p + 1) - 1 := by
      rw [← zigZagVert_last p hp]
      exact ⟨fun h ↦ congrArg Fin.val (zigZagVert_injective p hp h),
        fun h ↦ congrArg (zigZagVert p hp) (Fin.ext h)⟩
    have ht_lt : t.1 < 2 ^ (p + 1) := t.2
    simp only [hiff0, hiffLast]
    split_ifs <;> omega
  have hnd_ep : (endpoints [(hpU p, hpEmbed p hp (hurkensRight p))]).Nodup := by
    simp [endpoints, (hpEmbed_ne_hpU p hp (hurkensRight p)).symm]
  have hnd_odd : (oddVertices (zigZagTree p hp)).Nodup := by
    unfold oddVertices
    exact (List.nodup_finRange _).filter _
  rw [List.perm_ext_iff_of_nodup hnd_ep hnd_odd]
  intro v
  unfold oddVertices
  simp only [endpoints, List.mem_cons, List.not_mem_nil, or_false, List.mem_filter,
    List.mem_finRange, true_and, hdeg v]
  split_ifs with h <;> simp [h]

private theorem revZigZagEdges_perm_finRange (p : ℕ) (hp : 1 ≤ p) :
    ∀ (m : ℕ) (hm : m + 2 ≤ 2 ^ (p + 1)),
      ((revZigZagEdges p hp m hm).map undirected).Perm
        ((List.finRange m).map fun t ↦
          undirected (zigZagVert p hp ⟨t.1 + 1, by omega⟩, zigZagVert p hp ⟨t.1 + 2, by omega⟩))
  | 0, _ => by simp [revZigZagEdges]
  | k + 1, hk => by
    rw [revZigZagEdges, List.map_cons, List.finRange_succ_last, List.map_append, List.map_singleton]
    have hswap : undirected (zigZagVert p hp ⟨k + 2, by omega⟩, zigZagVert p hp ⟨k + 1, by omega⟩) =
        undirected (zigZagVert p hp ⟨(Fin.last k).1 + 1, by omega⟩,
          zigZagVert p hp ⟨(Fin.last k).1 + 2, by omega⟩) :=
      Sym2.eq_swap
    rw [hswap]
    have hcast : ((List.finRange k).map Fin.castSucc).map (fun t : Fin (k + 1) ↦
        undirected (zigZagVert p hp ⟨t.1 + 1, by omega⟩, zigZagVert p hp ⟨t.1 + 2, by omega⟩)) =
        (List.finRange k).map (fun t : Fin k ↦
          undirected (zigZagVert p hp ⟨t.1 + 1, by omega⟩,
            zigZagVert p hp ⟨t.1 + 2, by omega⟩)) := by
      rw [List.map_map]; rfl
    rw [hcast]
    exact ((revZigZagEdges_perm_finRange p hp k (by omega)).cons _).trans
      (List.perm_append_singleton _ _).symm

private theorem zigZagTour_isChristofidesTour (p : ℕ) (hp : 1 ≤ p) :
    IsChristofidesTour (hurkensPlusMetric p hp) (hpStart p) (zigZagTour p hp) := by
  have hN : 2 ≤ 2 ^ (p + 1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := p); omega
  have hN4 : 4 ≤ 2 ^ (p + 1) := by
    have hpow : 2 ^ (p + 1) = 2 * 2 ^ p := by rw [pow_succ]; ring
    have hp2 : 2 ≤ 2 ^ p := by
      conv_lhs => rw [show (2 : ℕ) = 2 ^ 1 by rfl]
      exact Nat.pow_le_pow_right (by omega) hp
    omega
  set T := zigZagTree p hp
  set PM : List (Fin (2 ^ (p + 1)) × Fin (2 ^ (p + 1))) :=
    [(hpU p, hpEmbed p hp (hurkensRight p))]
  set w := zigZagCircuit p hp
  have hP_nd : (zigZagTour p hp).Nodup := by
    unfold zigZagTour
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, nodup_revZigZag p hp _ _⟩⟩
    · intro h
      rcases List.mem_cons.mp h with hsu | hmem
      · exact hpU_ne_hpStart p hsu.symm
      · obtain ⟨j, hj, heq⟩ := (mem_revZigZag p hp _ _ _).mp hmem
        rw [← zigZagVert_one p hp] at heq
        have := congrArg Fin.val (zigZagVert_injective p hp heq)
        dsimp at this; omega
    · intro h
      obtain ⟨j, hj, heq⟩ := (mem_revZigZag p hp _ _ _).mp h
      rw [← zigZagVert_zero p hp] at heq
      have := congrArg Fin.val (zigZagVert_injective p hp heq)
      dsimp at this; omega
  have hP_cov : ∀ v : Fin (2 ^ (p + 1)), v ∈ zigZagTour p hp := by
    intro v
    obtain ⟨t, rfl⟩ := zigZagVert_surjective p hp v
    simp only [zigZagTour, List.mem_cons]
    by_cases h0 : t.1 = 0
    · right; left
      rw [show t = ⟨0, Nat.two_pow_pos (p + 1)⟩ from Fin.ext h0, zigZagVert_zero]
    · by_cases h1 : t.1 = 1
      · left
        rw [show t = ⟨1, by omega⟩ from Fin.ext h1, zigZagVert_one]
      · right; right
        rw [mem_revZigZag]
        exact ⟨t.1 - 2, by omega, congrArg (zigZagVert p hp) (Fin.ext (by dsimp; omega))⟩
  have hP_ham : IsHamiltonianTour (hpStart p) (zigZagTour p hp) := ⟨hP_nd, hP_cov, rfl⟩
  have hPM := zigZagTree_oddVertices_perm p hp
  have hmin : ∀ PM' : List (Fin (2 ^ (p + 1)) × Fin (2 ^ (p + 1))),
      (endpoints PM').Perm (oddVertices T) →
        matchingCost (hurkensPlusMetric p hp) PM ≤ matchingCost (hurkensPlusMetric p hp) PM' := by
    intro PM' hPM'
    have hperm2 : (endpoints PM').Perm [hpU p, hpEmbed p hp (hurkensRight p)] :=
      hPM'.trans hPM.symm
    have hlen_ep : ∀ L : List (Fin (2 ^ (p + 1)) × Fin (2 ^ (p + 1))),
        (endpoints L).length = 2 * L.length := by
      intro L; induction L with
      | nil => rfl
      | cons e r ih => simp only [endpoints, List.length_cons, ih]; omega
    have hlen : PM'.length = 1 := by
      have hl := hperm2.length_eq
      rw [hlen_ep] at hl
      simp at hl; omega
    rcases hPM'_eq : PM' with _ | ⟨⟨a, b⟩, _ | _⟩
    · simp [hPM'_eq] at hlen
    · rw [hPM'_eq] at hperm2
      simp only [endpoints] at hperm2
      have hab : a ≠ b := by
        have hnd2 : [a, b].Nodup :=
          hperm2.nodup_iff.mpr (by simp [(hpEmbed_ne_hpU p hp (hurkensRight p)).symm])
        exact (List.nodup_cons.mp hnd2).1 ∘ fun h ↦ by simp [h]
      dsimp only [PM]
      rw [matchingCost_cons, matchingCost_nil, add_zero, matchingCost_cons, matchingCost_nil,
        add_zero]
      rw [hurkensPlusMetric_hpU p hp (hpEmbed_ne_hpU p hp (hurkensRight p)).symm]
      exact hurkensPlusMetric_ge_one p hp hab
    · simp [hPM'_eq] at hlen
  have hw_head : w.head? = some (hpStart p) := rfl
  have hw_last : w.getLast? = some (hpStart p) := by simp [w, zigZagCircuit]
  have hw_perm : (w.consecutivePairs.map undirected).Perm
      ((T.map WeightedEdge.endpoints ++ PM).map undirected) := by
    set m := 2 ^ (p + 1) - 2
    have hm_eq : m = (m - 1) + 1 := by omega
    have hrev_cons : revZigZag p hp m (by omega) =
        hpEmbed p hp (hurkensRight p) :: revZigZag p hp (m - 1) (by omega) := by
      have h1 : revZigZag p hp m (by omega) = revZigZag p hp ((m - 1) + 1) (by omega) := by
        congr 1
      rw [h1, revZigZag]
      congr 1
      rw [← zigZagVert_last p hp]
      exact congrArg (zigZagVert p hp) (Fin.ext (by dsimp [m]; omega))
    have hw_cp : w.consecutivePairs =
        (hpStart p, hpU p) :: (hpU p, hpEmbed p hp (hurkensRight p)) ::
          revZigZagEdges p hp m (by omega) := by
      dsimp only [w, zigZagCircuit, zigZagTour]
      rw [List.cons_append, List.cons_append, List.consecutivePairs_cons_cons, hrev_cons,
        List.cons_append, List.consecutivePairs_cons_cons, ← List.cons_append, ← hrev_cons,
        consecutivePairs_revZigZag_append_start p hp m (by omega)]
    have hT_split : (T.map WeightedEdge.endpoints).map undirected =
        undirected (hpU p, hpStart p) ::
          ((List.finRange m).map fun t ↦
            undirected (zigZagVert p hp ⟨t.1 + 1, by omega⟩,
              zigZagVert p hp ⟨t.1 + 2, by omega⟩)) := by
      unfold T zigZagTree
      rw [List.map_map, List.map_map]
      apply List.ext_getElem
      · simp [m]; omega
      · intro i hi1 hi2
        cases i with
        | zero =>
          simp only [List.getElem_map, List.getElem_finRange, List.getElem_cons_zero,
            Function.comp_apply, WeightedEdge.endpoints, Fin.val_cast]
          rw [zigZagVert_zero, zigZagVert_one]
        | succ j =>
          simp only [List.getElem_map, List.getElem_finRange, List.getElem_cons_succ,
            Function.comp_apply, WeightedEdge.endpoints, Fin.val_cast]
    rw [hw_cp, List.map_cons, List.map_cons, List.map_append, hT_split]
    have hfirst : undirected (hpStart p, hpU p) = undirected (hpU p, hpStart p) := Sym2.eq_swap
    rw [hfirst]
    simp only [PM, List.map_singleton, List.cons_append]
    refine List.Perm.cons _ ?_
    exact ((revZigZagEdges_perm_finRange p hp m (by omega)).cons _).trans
      (List.perm_append_singleton _ _).symm
  have hsub : (zigZagTour p hp).Sublist w.dropLast := by
    have hdrop : w.dropLast = zigZagTour p hp := by
      simp [w, zigZagCircuit, List.dropLast_append_of_ne_nil]
    rw [hdrop]
  exact ⟨hP_ham, Or.inr ⟨T, PM, w, zigZagTree_isMinSpanningTree p hp, hPM, hmin,
    ⟨hw_head, hw_last, hw_perm⟩, hsub⟩⟩

/-- Christofides tour selector returning the valid zig-zag Christofides tour on `G_p^+` and
`christofidesTourReal` on all other instances. Depends ONLY on `(M, s)`, never on `blocked`. -/
noncomputable def cnnTightChristofidesTour {n : ℕ} (M : CompleteMetricGraph (Fin n))
    (s : Fin n) : List (Fin n) := by
  classical
  exact if h : ∃ (p : ℕ) (hp : 1 ≤ p) (hn : n = 2 ^ (p + 1)),
      hn ▸ M = hurkensPlusMetric p hp ∧ hn ▸ s = hpStart p then
    let p := Classical.choose h
    let hp := Classical.choose (Classical.choose_spec h)
    let hn := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
    hn.symm ▸ zigZagTour p hp
  else
    christofidesTourReal M s

private theorem isChristofidesTour_cast {n m : ℕ} (h : n = m)
    {M₁ : CompleteMetricGraph (Fin n)} {M₂ : CompleteMetricGraph (Fin m)}
    {s₁ : Fin n} {s₂ : Fin m} {P : List (Fin m)}
    (hM : h ▸ M₁ = M₂) (hs : h ▸ s₁ = s₂) (hC : IsChristofidesTour M₂ s₂ P) :
    IsChristofidesTour M₁ s₁ (h.symm ▸ P) := by
  subst h; subst hM; subst hs; exact hC

private theorem cnnTightChristofidesTour_isChristofidesTour {n : ℕ}
    (M : CompleteMetricGraph (Fin n)) (s : Fin n) :
    IsChristofidesTour M s (cnnTightChristofidesTour M s) := by
  classical
  unfold cnnTightChristofidesTour
  split_ifs with h
  · obtain ⟨hM, hs⟩ := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))
    exact isChristofidesTour_cast _ hM hs (zigZagTour_isChristofidesTour _ _)
  · exact christofidesTourReal_isChristofidesTour M s

private theorem zigZagTour_eq_cast {p p' : ℕ} (hp : 1 ≤ p) (hp' : 1 ≤ p')
    (hn : 2 ^ (p + 1) = 2 ^ (p' + 1)) :
    hn.symm ▸ zigZagTour p' hp' = zigZagTour p hp := by
  have hp_eq : p = p' := by
    have h1 : p + 1 = p' + 1 := Nat.pow_right_injective (by omega : 2 ≤ 2) hn
    omega
  subst hp_eq
  rfl

theorem cnnTightChristofidesTour_hurkensPlus (p : ℕ) (hp : 1 ≤ p) :
    cnnTightChristofidesTour (hurkensPlusMetric p hp) (hpStart p) = zigZagTour p hp := by
  classical
  have hex : ∃ (p' : ℕ) (hp' : 1 ≤ p') (hn : 2 ^ (p + 1) = 2 ^ (p' + 1)),
      hn ▸ hurkensPlusMetric p hp = hurkensPlusMetric p' hp' ∧
      hn ▸ hpStart p = hpStart p' := ⟨p, hp, rfl, rfl, rfl⟩
  unfold cnnTightChristofidesTour
  rw [dite_eq_left hex]
  dsimp only
  exact zigZagTour_eq_cast hp (Classical.choose (Classical.choose_spec hex))
    (Classical.choose (Classical.choose_spec (Classical.choose_spec hex)))

/-- Concrete deterministic online `CNN` algorithm realizing Theorem 2's tightness lower bound while
also satisfying Corollary 1's `O(log k)` upper bound for all `k`. -/
noncomputable def cnnTightAlg : OnlineCCTPAlg :=
  cnnAlgOf (fun M s ↦ cnnTightChristofidesTour M s)
    (fun M s ↦ cnnTightChristofidesTour_isChristofidesTour M s)

theorem cnnTightAlg_isCompetitive (k : ℕ) :
    cnnTightAlg.IsCompetitive k (Real.log (k + 1 : ℕ) + 7 / 2) :=
  cnnAlgOf_isCompetitive _ _ k

theorem cnnTightAlg_isCompetitive_log (k : ℕ) (hk : 2 ≤ k) :
    cnnTightAlg.IsCompetitive k (9 * Real.log k) :=
  cnnAlgOf_isCompetitive_log _ _ k hk

/-! ### Part C: Exact Execution of `cnnTightAlg` on `G_p^+` and Theorem 2 -/

private theorem shortCutScan_all_blocked_from_u (p : ℕ) (hp : 1 ≤ p)
    (w : (hurkensPlusInstance p hp).unblockedGraph.Walk (hurkensPlusInstance p hp).start (hpU p)) :
    ∀ (L : List (Fin (2 ^ (p + 1)))), (∀ v ∈ L, v ≠ hpU p ∧ v ≠ hpStart p) →
      shortCutScan (hurkensPlusInstance p hp) (hpU p) w L = (⟨hpU p, w⟩, L.map (hpU p, ·))
  | [], _ => shortCutScan_nil _ _ _
  | v :: rest, hL => by
    have hv := hL v List.mem_cons_self
    have hnot : ¬ (hurkensPlusInstance p hp).unblockedGraph.Adj (hpU p) v := by
      rw [hurkensPlusInstance_unblockedGraph, hurkensPlusUnblocked_adj_iff]
      rintro (⟨_, h2⟩ | ⟨h1, _⟩ | ⟨a, _, h1, _, _⟩)
      · exact hv.2 h2
      · exact hpU_ne_hpStart p h1
      · exact hpEmbed_ne_hpU p hp a h1.symm
    rw [shortCutScan_cons_of_not_adj _ _ _ _ _ hnot,
      shortCutScan_all_blocked_from_u p hp w rest
        (fun x hx ↦ hL x (List.mem_cons_of_mem v hx))]
    rfl

/-- On `G_p^+`, `ShortCut` traverses only `l_p → u → l_p` (cost `2`) and leaves all `2^(p+1) - 1`
vertices of `G_p` in `U_s`. -/
private theorem shortCut_hurkensPlus (p : ℕ) (hp : 1 ≤ p) :
    walkLength (hurkensPlusInstance p hp).edgeWeight
        (shortCutWalk (hurkensPlusInstance p hp) (zigZagTour p hp).tail) = 2 ∧
    shortCutUnvisited (hurkensPlusInstance p hp) (zigZagTour p hp).tail =
      Finset.univ.erase (hpU p) := by
  have hN : 2 ≤ 2 ^ (p + 1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := p); omega
  set I := hurkensPlusInstance p hp
  set tail0 := revZigZag p hp (2 ^ (p + 1) - 2) (by omega)
  have htail : (zigZagTour p hp).tail = hpU p :: tail0 := rfl
  have hst : I.start = hpStart p := hurkensPlusInstance_start p hp
  have hadj_su : I.unblockedGraph.Adj I.start (hpU p) := by
    rw [hurkensPlusInstance_unblockedGraph, hst]
    exact hpUnblocked_adj_start_u p hp
  have hadj_us : I.unblockedGraph.Adj (hpU p) I.start := hadj_su.symm
  have htail0_ne : ∀ v ∈ tail0, v ≠ hpU p ∧ v ≠ hpStart p := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := (mem_revZigZag p hp _ _ _).mp hv
    constructor
    · intro h
      rw [← zigZagVert_zero p hp] at h
      have := congrArg Fin.val (zigZagVert_injective p hp h)
      dsimp at this; omega
    · intro h
      rw [← zigZagVert_one p hp] at h
      have := congrArg Fin.val (zigZagVert_injective p hp h)
      dsimp at this; omega
  have hscan : shortCutScan I I.start Walk.nil (hpU p :: tail0) =
      (⟨hpU p, Walk.nil.concat hadj_su⟩, tail0.map (hpU p, ·)) := by
    rw [shortCutScan_cons_of_adj I I.start Walk.nil (hpU p) tail0 hadj_su]
    exact shortCutScan_all_blocked_from_u p hp (Walk.nil.concat hadj_su) tail0 htail0_ne
  constructor
  · have hret : I.unblockedGraph.Adj
        (shortCutScan I I.start Walk.nil (zigZagTour p hp).tail).1.1 I.start := by
      rw [htail, hscan]; exact hadj_us
    rw [shortCutWalk_of_adj I _ hret]
    have hw_eq : (shortCutScan I I.start Walk.nil (zigZagTour p hp).tail).1 =
        ⟨hpU p, Walk.nil.concat hadj_su⟩ := by rw [htail, hscan]
    have hcongr : ∀ {s₁ s₂ : Σ x : Fin (2 ^ (p + 1)), I.unblockedGraph.Walk I.start x}
        (heq : s₁ = s₂)
        (h1 : I.unblockedGraph.Adj s₁.1 I.start) (h2 : I.unblockedGraph.Adj s₂.1 I.start),
        walkLength I.edgeWeight (s₁.2.concat h1) = walkLength I.edgeWeight (s₂.2.concat h2) := by
      rintro s _ rfl _ _; rfl
    rw [hcongr hw_eq hret hadj_us, walkLength_concat, walkLength_concat, walkLength_nil]
    dsimp only
    rw [hst,
      hurkensPlusInstance_edgeWeight_of_unblocked p hp (hpUnblocked_adj_start_u p hp),
      hurkensPlusInstance_edgeWeight_of_unblocked p hp (hpUnblocked_adj_u_start p hp)]
    ring
  · rw [shortCutUnvisited_eq_insert, htail, hscan]
    dsimp only
    rw [List.map_map]
    have hmap_id : (Prod.snd ∘ fun x : Fin (2 ^ (p + 1)) ↦ (hpU p, x)) = id := rfl
    rw [hmap_id, List.map_id, hst]
    ext x
    simp only [Finset.mem_insert, List.mem_toFinset, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro (rfl | hx)
      · exact (hpU_ne_hpStart p).symm
      · exact (htail0_ne x hx).1
    · intro hne
      obtain ⟨t, rfl⟩ := zigZagVert_surjective p hp x
      have ht0 : t.1 ≠ 0 := by
        intro h0
        apply hne
        rw [show t = ⟨0, Nat.two_pow_pos (p + 1)⟩ from Fin.ext h0, zigZagVert_zero]
      by_cases ht1 : t.1 = 1
      · left
        rw [show t = ⟨1, by omega⟩ from Fin.ext ht1, zigZagVert_one]
      · right
        rw [mem_revZigZag]
        exact ⟨t.1 - 2, by omega, congrArg (zigZagVert p hp) (Fin.ext (by dsimp; omega))⟩

/-- Exact cost of `cnnTightAlg` on `G_p^+`: `(p + 4) * 2^(p - 1)`. -/
theorem cnnTightAlg_cost_hurkensPlus (p : ℕ) (hp : 1 ≤ p) :
    cnnTightAlg.cost (hurkensPlusInstance p hp) = (p + 4 : ℝ) * (2 : ℝ) ^ (p - 1) := by
  set I := hurkensPlusInstance p hp
  have hcost := compressAndExplore_cost_eq
    (metricTSPAlgOfChristofides (fun M s ↦ cnnTightChristofidesTour M s)
      (fun M s ↦ cnnTightChristofidesTour_isChristofidesTour M s))
    nearestNeighborAlg I
  change cnnTightAlg.cost I = _ at hcost
  have hst : I.start = hpStart p := hurkensPlusInstance_start p hp
  have hmet : I.metric = hurkensPlusMetric p hp := hurkensPlusInstance_metric p hp
  have htour : (metricTSPAlgOfChristofides (fun M s ↦ cnnTightChristofidesTour M s)
      (fun M s ↦ cnnTightChristofidesTour_isChristofidesTour M s)).tour I.metric I.start =
      zigZagTour p hp := by
    rw [metricTSPAlgOfChristofides_tour, hmet, hst]
    exact cnnTightChristofidesTour_hurkensPlus p hp
  rw [htour] at hcost
  obtain ⟨hsc_len, hU_eq⟩ := shortCut_hurkensPlus p hp
  rw [hcost, hsc_len]
  set U := Finset.univ.erase (hpU p)
  have hcardU : U.card = 2 ^ (p + 1) - 1 := by simp [U]
  have hU_start : I.start ∈ U := by
    rw [hst]
    exact Finset.mem_erase.mpr ⟨(hpU_ne_hpStart p).symm, Finset.mem_univ _⟩
  have hexp_congr : ∀ {U₁ U₂ : Finset (Fin (2 ^ (p + 1)))} (hU : U₁ = U₂)
      (hs₁ : I.start ∈ U₁) (hs₂ : I.start ∈ U₂),
      nearestNeighborAlg.cost (compressedInstance I U₁ hs₁) =
      nearestNeighborAlg.cost (compressedInstance I U₂ hs₂) := by
    intro U₁ U₂ hU _ _; subst hU; rfl
  rw [hexp_congr hU_eq (start_mem_shortCutUnvisited I _) hU_start]
  set J := compressedInstance I U hU_start
  have huval : ∀ x : Fin U.card, (unvisitedVal U x).1 = x.1 := by
    have hlt_all : ∀ x : Fin U.card, (unvisitedVal U x).1 < 2 ^ (p + 1) - 1 := by
      intro x
      have hm := unvisitedVal_mem U x
      simp only [U, Finset.mem_erase, Finset.mem_univ, and_true] at hm
      have hne : (unvisitedVal U x).1 ≠ 2 ^ (p + 1) - 1 := fun h ↦ hm (Fin.ext h)
      have := (unvisitedVal U x).2
      omega
    have hmono : ∀ a b : Fin U.card, a.1 < b.1 → (unvisitedVal U a).1 < (unvisitedVal U b).1 :=
      fun a b hab ↦ (U.orderIsoOfFin rfl).strictMono (Fin.lt_def.mpr hab)
    have hge : ∀ k : ℕ, (hk : k < U.card) → k ≤ (unvisitedVal U ⟨k, hk⟩).1 := by
      intro k
      induction k with
      | zero => intro _; omega
      | succ j ih =>
        intro hj
        have h1 := ih (by omega)
        have h2 := hmono ⟨j, by omega⟩ ⟨j + 1, hj⟩ (Nat.lt_succ_self j)
        omega
    have hle : ∀ d : ℕ, ∀ k : ℕ, (hk : k < U.card) → k + d = U.card - 1 →
        (unvisitedVal U ⟨k, hk⟩).1 + d ≤ 2 ^ (p + 1) - 2 := by
      intro d
      induction d with
      | zero =>
        intro k hk _
        have := hlt_all ⟨k, hk⟩; omega
      | succ d' ih =>
        intro k hk hsum
        have h1 := ih (k + 1) (by omega) (by omega)
        have h2 := hmono ⟨k, hk⟩ ⟨k + 1, by omega⟩ (Nat.lt_succ_self k)
        omega
    rintro ⟨k, hk⟩
    have hN : 2 ≤ 2 ^ (p + 1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := p); omega
    have h1 := hge k hk
    have h2 := hle (2 ^ (p + 1) - 2 - k) k hk (by omega)
    dsimp only
    omega
  have hknown_no_short : ∀ x y : Fin U.card, x ≠ y →
      ¬ (knownGraph I U).Reachable (unvisitedVal U x) (unvisitedVal U y) := by
    intro x y hxy ⟨W⟩
    have hstep : ∀ {a b : Fin (2 ^ (p + 1))}, (knownGraph I U).Adj a b →
        (a = hpU p ∧ b = hpStart p) ∨ (a = hpStart p ∧ b = hpU p) := by
      intro a b hab
      have h1 : (hurkensPlusUnblocked p hp).Adj a b :=
        hurkensPlusInstance_unblockedGraph p hp ▸ hab.1
      rw [hurkensPlusUnblocked_adj_iff] at h1
      have hnot : ¬ (a ∈ U ∧ b ∈ U) := hab.2
      have hu : a = hpU p ∨ b = hpU p := by
        by_contra h
        push Not at h
        exact hnot ⟨Finset.mem_erase.mpr ⟨h.1, Finset.mem_univ a⟩,
          Finset.mem_erase.mpr ⟨h.2, Finset.mem_univ b⟩⟩
      rcases h1 with h2 | h2 | ⟨va, vb, rfl, rfl, _⟩
      · exact Or.inl h2
      · exact Or.inr h2
      · rcases hu with hu' | hu'
        · exact absurd hu' (hpEmbed_ne_hpU p hp va)
        · exact absurd hu' (hpEmbed_ne_hpU p hp vb)
    have hwalk_in : ∀ {a b : Fin (2 ^ (p + 1))} (P : (knownGraph I U).Walk a b),
        a = b ∨ (a = hpU p ∨ a = hpStart p) ∧ (b = hpU p ∨ b = hpStart p) := by
      intro a b P
      induction P with
      | nil => exact Or.inl rfl
      | @cons a1 b1 c1 h1 q ih =>
        have hs := hstep h1
        rcases ih with rfl | ⟨hb1, hc1⟩
        · rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr ⟨Or.inl rfl, Or.inr rfl⟩
          · exact Or.inr ⟨Or.inr rfl, Or.inl rfl⟩
        · rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr ⟨Or.inl rfl, hc1⟩
          · exact Or.inr ⟨Or.inr rfl, hc1⟩
    rcases hwalk_in W with heq | ⟨hx, hy⟩
    · exact hxy (unvisitedVal_injective U heq)
    · have hxu : unvisitedVal U x ≠ hpU p := (Finset.mem_erase.mp (unvisitedVal_mem U x)).1
      have hyu : unvisitedVal U y ≠ hpU p := (Finset.mem_erase.mp (unvisitedVal_mem U y)).1
      have hx' : unvisitedVal U x = hpStart p := hx.resolve_left hxu
      have hy' : unvisitedVal U y = hpStart p := hy.resolve_left hyu
      exact hxy (unvisitedVal_injective U (hx'.trans hy'.symm))
  let e : Fin U.card ≃ HurkensVert p := (finCongr hcardU).trans (hurkensIdx p hp)
  have huval_eq_embed : ∀ x : Fin U.card, unvisitedVal U x = hpEmbed p hp (e x) := by
    intro x
    apply Fin.ext
    rw [huval x, hpEmbed_val]
    simp [e]
  have hJ_adj : ∀ x y : Fin U.card, J.graph.Adj x y ↔ (hurkensGraph p).Adj (e x) (e y) := by
    intro x y
    change (I.unblockedGraph.Adj (unvisitedVal U x) (unvisitedVal U y) ∨
      (x ≠ y ∧ (knownGraph I U).Reachable (unvisitedVal U x) (unvisitedVal U y))) ↔ _
    constructor
    · rintro (hadj | ⟨hne, hr⟩)
      · rw [hurkensPlusInstance_unblockedGraph, huval_eq_embed, huval_eq_embed,
          hurkensPlusUnblocked_adj_iff] at hadj
        rcases hadj with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨a, b, ha, hb, hab⟩
        · exact absurd h1 (hpEmbed_ne_hpU p hp _)
        · exact absurd h2 (hpEmbed_ne_hpU p hp _)
        · rw [hpEmbed_injective p hp ha, hpEmbed_injective p hp hb]; exact hab
      · exact absurd hr (hknown_no_short x y hne)
    · intro hab
      left
      rw [hurkensPlusInstance_unblockedGraph, huval_eq_embed, huval_eq_embed]
      exact hpUnblocked_adj_embed p hp hab
  have hJ_wt : ∀ ⦃x y : Fin U.card⦄, J.graph.Adj x y → J.weight s(x, y) = 1 := by
    intro x y hxy
    have hunb : I.unblockedGraph.Adj (unvisitedVal U x) (unvisitedVal U y) := by
      rw [hurkensPlusInstance_unblockedGraph, huval_eq_embed, huval_eq_embed]
      exact hpUnblocked_adj_embed p hp ((hJ_adj x y).mp hxy)
    change compressedWeight I U s(x, y) = 1
    rw [compressedWeight_of_adj I U hunb]
    exact hurkensPlusInstance_edgeWeight_of_unblocked p hp
      (hurkensPlusInstance_unblockedGraph p hp ▸ hunb)
  have hJ_dist : ∀ x y : Fin U.card,
      vertexDist J.graph J.weight x y = (hurkensDist p (e x) (e y) : ℝ) := by
    let iso : J.graph ≃g hurkensGraph p :=
      { toEquiv := e
        map_rel_iff' := fun {x y} ↦ (hJ_adj x y).symm }
    have hmap_len : ∀ {x y : Fin U.card} (W : J.graph.Walk x y),
        walkLength (fun _ ↦ (1 : ℝ)) (W.map iso.toHom) = walkLength J.weight W := by
      intro x y W
      induction W with
      | nil => rfl
      | @cons a b c hab q ih =>
        rw [Walk.map_cons, walkLength_cons, walkLength_cons, hJ_wt hab, ih]
    have hmap_symm_len : ∀ {a b : HurkensVert p} (W : (hurkensGraph p).Walk a b),
        walkLength J.weight (W.map iso.symm.toHom) = walkLength (fun _ ↦ (1 : ℝ)) W := by
      intro a b W
      induction W with
      | nil => rfl
      | @cons u v w huv q ih =>
        have huv' : J.graph.Adj (iso.symm.toHom u) (iso.symm.toHom v) :=
          iso.symm.map_rel_iff.mpr huv
        rw [Walk.map_cons, walkLength_cons, walkLength_cons, hJ_wt huv', ih]
    intro x y
    rw [← vertexDist_hurkensGraph p (e x) (e y)]
    apply le_antisymm
    · obtain ⟨W, -, hW⟩ := exists_isPath_walkLength_eq_vertexDist
        (w := fun _ ↦ (1 : ℝ)) (fun _ _ _ ↦ zero_le_one) (hurkensGraph_connected p (e x) (e y))
      rw [← hW, ← hmap_symm_len W]
      have hx : iso.symm.toHom (e x) = x := e.symm_apply_apply x
      have hy : iso.symm.toHom (e y) = y := e.symm_apply_apply y
      rw [← walkLength_copy J.weight (W.map iso.symm.toHom) hx hy]
      exact vertexDist_le J.weight_nonneg _
    · obtain ⟨W, -, hW⟩ := exists_isPath_walkLength_eq_vertexDist J.weight_nonneg (J.connected x y)
      rw [← hW, ← hmap_len W]
      exact vertexDist_le (w := fun _ ↦ (1 : ℝ)) (fun _ _ _ ↦ zero_le_one) _
  have hJ_start : J.start.1 = 0 := by
    have hval := huval J.start
    have hst' : unvisitedVal U J.start = hpStart p := by
      change (U.orderIsoOfFin rfl ((U.orderIsoOfFin rfl).symm ⟨I.start, hU_start⟩)).1 = hpStart p
      simpa using hst
    rw [hst'] at hval
    exact hval.symm
  have he_apply : ∀ x : Fin U.card,
      e x = (hurkensNNSeq p hp)[x.1]'(by rw [hurkensNNSeq_length]; omega) := by
    intro x
    change hurkensIdx p hp (finCongr hcardU x) = _
    rw [hurkensIdx_apply]
    rfl
  have hJ_nn : ∀ (i j : Fin U.card), (hi : i.1 + 1 < U.card) → i.1 < j.1 →
      vertexDist J.graph J.weight i ⟨i.1 + 1, hi⟩ ≤ vertexDist J.graph J.weight i j := by
    intro i j hi hlt
    rw [hJ_dist, hJ_dist, he_apply, he_apply, he_apply]
    have hord := hurkensNNSeq_isNearestNeighborOrder p hp
    have hlen := hurkensNNSeq_length p hp
    have h1 := hord.2 i.1 j.1 (by omega) (by omega) hlt
    change vertexDist (hurkensGraph p) (fun _ ↦ (1 : ℝ)) _ _ ≤
      vertexDist (hurkensGraph p) (fun _ ↦ (1 : ℝ)) _ _ at h1
    rw [vertexDist_hurkensGraph, vertexDist_hurkensGraph] at h1
    exact h1
  have hnn_cost := nearestNeighborAlg_cost_of_finRange_nnOrder J
    (fun a b hab ↦ by rw [hJ_wt hab]; exact zero_lt_one) hJ_start hJ_nn
  have hmap_seq : (List.finRange U.card).map e = hurkensNNSeq p hp := by
    apply List.ext_getElem
    · simp [hcardU, hurkensNNSeq_length p hp]
    · intro i hi1 hi2
      rw [List.getElem_map, he_apply]
      simp
  have htc_eq : tourCost J.shortestPathMetric (List.finRange U.card) =
      tourCost (hurkensInstance p).shortestPathMetric (hurkensNNSeq p hp) := by
    rw [← hmap_seq]
    refine tourCost_map J.shortestPathMetric (hurkensInstance p).shortestPathMetric e (fun u v ↦ ?_)
      (List.finRange U.card)
    change vertexDist J.graph J.weight u v =
      vertexDist (hurkensGraph p) (fun _ ↦ (1 : ℝ)) (e u) (e v)
    rw [hJ_dist, vertexDist_hurkensGraph]
  rw [hnn_cost, htc_eq, tourCost_hurkensNNSeq p hp]
  ring

/-- **Theorem 2** (Hahn–Xefteris `arXiv:2304.14319`):
There exists a single deterministic causal `CNN` algorithm (`cnnTightAlg`, proved in
`cnnTightAlg_isCompetitive` to satisfy Corollary 1's `O(log k)` upper bound) and an infinite family
of instances `G_p^+` (`p ≥ 1`, `n_p = 2^(p+1)` vertices, `k_p = 2 * (2^p - 1)^2` blocked edges,
unbounded as `p → ∞`) on which `CNN` achieves competitive ratio
`≥ (p + 4) / 6 ≥ (1 / (12 * Real.log 2)) * Real.log k_p` (`Ω(log k)`) and
`≥ (1 / (6 * Real.log 2)) * Real.log n_p` (`Ω(log n)`). -/
theorem cnn_tightness_lower_bound :
    ∀ p : ℕ, (hp : 1 ≤ p) →
      let I := hurkensPlusInstance p hp
      let k := 2 * (2 ^ p - 1) ^ 2
      I.blocked.edgeSet.ncard = k ∧
      0 < I.opt ∧
      cnnTightAlg.cost I = (p + 4 : ℝ) * (2 : ℝ) ^ (p - 1) ∧
      I.opt = 6 * (2 : ℝ) ^ (p - 1) - 1 ∧
      ((p + 4 : ℝ) / 6) * I.opt ≤ cnnTightAlg.cost I ∧
      (1 / (12 * Real.log 2) * Real.log k) * I.opt ≤ cnnTightAlg.cost I ∧
      (1 / (6 * Real.log 2) * Real.log (2 ^ (p + 1) : ℕ)) * I.opt ≤ cnnTightAlg.cost I := by
  intro p hp
  dsimp only
  have hblk := hurkensPlusInstance_blocked_ncard p hp
  have hcost := cnnTightAlg_cost_hurkensPlus p hp
  have hopt := hurkensPlusInstance_opt p hp
  have hpow : (2 : ℝ) ^ p = 2 * (2 : ℝ) ^ (p - 1) := by
    conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ]
    ring
  have hopt2 : (hurkensPlusInstance p hp).opt = 6 * (2 : ℝ) ^ (p - 1) - 1 := by
    rw [hopt, hpow]; ring
  have h2pos : (1 : ℝ) ≤ (2 : ℝ) ^ (p - 1) := by
    exact_mod_cast (Nat.one_le_two_pow (n := p - 1))
  have hopt_pos : 0 < (hurkensPlusInstance p hp).opt := by linarith
  have hratio : ((p + 4 : ℝ) / 6) * (hurkensPlusInstance p hp).opt ≤
      cnnTightAlg.cost (hurkensPlusInstance p hp) := by
    rw [hopt2, hcost]
    have hp_nn : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    nlinarith
  have hlog2_pos : 0 < Real.log 2 := by linarith [half_le_log_two]
  have hk_le : ((2 * (2 ^ p - 1) ^ 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * p + 1) := by
    have hnat : 2 * (2 ^ p - 1) ^ 2 ≤ 2 ^ (2 * p + 1) := by
      have h1 : 2 ^ p - 1 ≤ 2 ^ p := Nat.sub_le _ _
      calc 2 * (2 ^ p - 1) ^ 2
          ≤ 2 * (2 ^ p) ^ 2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left h1 2)
        _ = 2 ^ (2 * p + 1) := by
            rw [← pow_mul, mul_comm p 2, pow_succ, mul_comm]
    exact_mod_cast hnat
  have hk_pos : (0 : ℝ) < ((2 * (2 ^ p - 1) ^ 2 : ℕ) : ℝ) := by
    have h2p : 2 ≤ 2 ^ p := by
      conv_lhs => rw [show (2 : ℕ) = 2 ^ 1 by rfl]
      exact Nat.pow_le_pow_right (by omega) hp
    have hsub : 1 ≤ 2 ^ p - 1 := by omega
    have hpos_nat : 0 < 2 * (2 ^ p - 1) ^ 2 := by nlinarith
    exact_mod_cast hpos_nat
  have hlogk : 1 / (12 * Real.log 2) * Real.log ((2 * (2 ^ p - 1) ^ 2 : ℕ) : ℝ) ≤
      (p + 4 : ℝ) / 6 := by
    have h1 : Real.log ((2 * (2 ^ p - 1) ^ 2 : ℕ) : ℝ) ≤ (2 * p + 1 : ℝ) * Real.log 2 := by
      calc Real.log ((2 * (2 ^ p - 1) ^ 2 : ℕ) : ℝ)
          ≤ Real.log ((2 : ℝ) ^ (2 * p + 1)) := Real.log_le_log hk_pos hk_le
        _ = ((2 * p + 1 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (2 * p + 1)
        _ = (2 * p + 1 : ℝ) * Real.log 2 := by push_cast; rfl
    have h2 : 1 / (12 * Real.log 2) * Real.log ((2 * (2 ^ p - 1) ^ 2 : ℕ) : ℝ) ≤
        (2 * p + 1 : ℝ) / 12 := by
      have hmul := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 / (12 * Real.log 2) by positivity)
      have hsimp : 1 / (12 * Real.log 2) * ((2 * p + 1 : ℝ) * Real.log 2) =
          (2 * p + 1 : ℝ) / 12 := by field_simp
      linarith
    linarith
  have hlogn : 1 / (6 * Real.log 2) * Real.log ((2 ^ (p + 1) : ℕ) : ℝ) ≤
      (p + 4 : ℝ) / 6 := by
    have h1 : Real.log ((2 ^ (p + 1) : ℕ) : ℝ) = (p + 1 : ℝ) * Real.log 2 := by
      have hc : ((2 ^ (p + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (p + 1) := by push_cast; rfl
      rw [hc, Real.log_pow]
      push_cast; rfl
    rw [h1]
    have hsimp : 1 / (6 * Real.log 2) * ((p + 1 : ℝ) * Real.log 2) = (p + 1 : ℝ) / 6 := by
      field_simp
    linarith
  refine ⟨hblk, hopt_pos, hcost, hopt2, hratio, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right hlogk hopt_pos.le).trans hratio
  · exact (mul_le_mul_of_nonneg_right hlogn hopt_pos.le).trans hratio

/-- The number of blocked edges `k_p = 2 * (2^p - 1)^2` in Theorem 2 grows unboundedly with `p`. -/
theorem hurkensPlus_blocked_unbounded (K : ℕ) :
    ∃ p : ℕ, ∃ hp : 1 ≤ p, K ≤ (hurkensPlusInstance p hp).blocked.edgeSet.ncard := by
  refine ⟨K + 1, by omega, ?_⟩
  rw [hurkensPlusInstance_blocked_ncard (K + 1) (by omega)]
  have hlt : K + 1 < 2 ^ (K + 1) := Nat.lt_two_pow_self
  have h1 : K ≤ 2 ^ (K + 1) - 1 := by omega
  nlinarith

end Papers.arxiv_2304_14319
