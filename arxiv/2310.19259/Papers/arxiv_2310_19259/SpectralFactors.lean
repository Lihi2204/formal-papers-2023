module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tingyan Ma, Ligong Wang, "Distance spectral
   conditions for $ID$-factor-critical and fractional $[a, b]$-factor of graphs",
   arXiv:2310.19259, https://arxiv.org/abs/2310.19259. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.DistanceSpectrum.SpectralRadius
public import PaperLib.Combinatorics.GraphFactor.FractionalFactor
public import PaperLib.Combinatorics.GraphFactor.KFactor
public import Mathlib.Basic.Real.Basic

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Papers.arxiv_2310_19259.EdgeCountFactors

/-!
# Direct Distance Spectral Conditions for Graph Factors (`arXiv:2310.19259`)

Formalization of the direct distance spectral radius and distance signless Laplacian spectral
radius sufficient conditions for fractional $[a, b]$-factors, fractional $[a, b]$-deleted graphs,
and $k$-factors on connected finite simple graphs in Ma and Wang (`arXiv:2310.19259`), proved under
standard Lean axioms inside `namespace Papers.arxiv_2310_19259`.

## Main declarations

- `fractionalABFactor_of_distMatrixSpectralRadius_le`: distance spectral radius condition for
  fractional `[a, b]`-factors (without an `Even (n * a)` parity hypothesis when `a = b`).
- `fractionalABFactor_of_distSignlessLapSpectralRadius_le`: distance signless Laplacian condition
  for fractional `[a, b]`-factors (likewise without parity).
- `fractionalABDeleted_of_distMatrixSpectralRadius_le`: distance spectral radius condition for
  fractional `[a, b]`-deleted graphs.
- `fractionalABDeleted_of_distSignlessLapSpectralRadius_le`: distance signless Laplacian condition
  for fractional `[a, b]`-deleted graphs.
- `hasKFactor_of_distMatrixSpectralRadius_lt`: distance spectral radius condition for
  `k`-factors.
- `hasKFactor_of_distSignlessLapSpectralRadius_lt`: distance signless Laplacian condition for
  `k`-factors.
- `k7MinusEdge` and `witness_k7MinusEdge_th2_part_i` through `witness_k7MinusEdge_th4_part_ii`:
  non-complete joint non-vacuity checks on `K₇ - e`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2310.19259`):
- (i)–(ii): `fractionalABFactor_of_distMatrixSpectralRadius_le`,
  `fractionalABFactor_of_distSignlessLapSpectralRadius_le` (with tacit `G.Connected`).
- (i)–(ii): `fractionalABDeleted_of_distMatrixSpectralRadius_le`,
  `fractionalABDeleted_of_distSignlessLapSpectralRadius_le` (with tacit `G.Connected` and
  `max a 3 ≤ b`, `max (a + 2) 7 ≤ |V|`).
- (i)–(ii): `hasKFactor_of_distMatrixSpectralRadius_lt`,
  `hasKFactor_of_distSignlessLapSpectralRadius_lt` (with tacit `G.Connected`).

## Formalization notes

Parts (iii)–(iv) of , , and  are false as stated and are
refuted in `Papers.arxiv_2310_19259.ComplementDisproofs`. Parts (i)–(ii) of  hold
even without an `Even (n * a)` parity hypothesis when `a = b` because equality in the spectral
reduction forces `G` to be regular of degree `d` with `n * d = (n - 1) * (n - 2) + a + 1`, which
is impossible when `Odd (n * a)` and `a + 1 ≤ n`.
-/

public section

namespace Papers.arxiv_2310_19259

open SimpleGraph

/-! ### 1. Wiener-to-Edge Arithmetic and Regularity Dichotomy -/

section Helpers

private lemma two_mul_choose_two (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  rw [Nat.choose_two_right]
  exact Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd

private lemma two_mul_choose_two_sub_one_real (n : ℕ) (hn : 1 ≤ n) :
    2 * ((n - 1).choose 2 : ℝ) = ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
  have hc := two_mul_choose_two (n - 1)
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · simp
  · have h1 : ((2 * (n - 1).choose 2 : ℕ) : ℝ) = (((n - 1) * (n - 2) : ℕ) : ℝ) := by
      rw [hc, show n - 1 - 1 = n - 2 by omega]
    push_cast [Nat.cast_sub hn, Nat.cast_sub hn2] at h1
    exact h1

private lemma card_mul_sub_one_le_edge_add_wiener_real {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) ≤
      (G.edgeFinset.card : ℝ) + (G.distanceWienerIndex : ℝ) := by
  have : Nonempty V := hG.nonempty
  have hn1 : 1 ≤ Fintype.card V := Fintype.card_pos
  have hW_lb := hG.card_mul_sub_one_sub_card_edgeFinset_le_distanceWienerIndex
  have hW_nat : Fintype.card V * (Fintype.card V - 1) ≤
      G.edgeFinset.card + G.distanceWienerIndex := by omega
  have h1 : ((Fintype.card V * (Fintype.card V - 1) : ℕ) : ℝ) ≤
      ((G.edgeFinset.card + G.distanceWienerIndex : ℕ) : ℝ) := by exact_mod_cast hW_nat
  push_cast [Nat.cast_sub hn1] at h1
  exact h1

private lemma two_mul_card_sub_one_le_degree_add_transmission {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (u : V) :
    2 * (Fintype.card V - 1) ≤ G.degree u + G.transmission u := by
  classical
  have hdeg : G.degree u = ∑ v ∈ Finset.univ.erase u, if G.Adj u v then 1 else 0 := by
    have hf : (Finset.univ.erase u).filter (fun v ↦ G.Adj u v) = G.neighborFinset u := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_erase, mem_neighborFinset, Finset.mem_univ,
        and_true]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨(G.ne_of_adj h).symm, h⟩⟩
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
      mul_one, hf, card_neighborFinset_eq_degree]
  have htr : G.transmission u = ∑ v ∈ Finset.univ.erase u, G.dist u v := by
    rw [transmission_def, ← Finset.add_sum_erase Finset.univ (fun v ↦ G.dist u v)
      (Finset.mem_univ u), dist_self, zero_add]
  rw [hdeg, htr, ← Finset.sum_add_distrib]
  calc 2 * (Fintype.card V - 1)
      = ∑ _v ∈ Finset.univ.erase u, 2 := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ,
          smul_eq_mul, mul_comm]
    _ ≤ ∑ v ∈ Finset.univ.erase u, ((if G.Adj u v then 1 else 0) + G.dist u v) := by
        refine Finset.sum_le_sum fun v hv ↦ ?_
        have hne : u ≠ v := (Finset.mem_erase.mp hv).1.symm
        by_cases hadj : G.Adj u v
        · simp [hadj, dist_eq_one_iff_adj.mpr hadj]
        · have hd : 1 < G.dist u v := hG.one_lt_dist_of_ne_of_not_adj hne hadj
          simp only [hadj, ↓reduceIte, zero_add]; omega

private lemma degree_eq_const_of_wiener_eq_of_transmissionRegular {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    (hW : Fintype.card V * (Fintype.card V - 1) = G.edgeFinset.card + G.distanceWienerIndex)
    (hreg : ∀ u v : V, G.transmission u = G.transmission v) :
    ∃ d : ℕ, (∀ v : V, G.degree v = d) ∧ Fintype.card V * d = 2 * G.edgeFinset.card ∧
      d ≤ Fintype.card V - 1 := by
  classical
  have hsum_eq : ∑ u : V, (2 * (Fintype.card V - 1)) =
      ∑ u : V, (G.degree u + G.transmission u) := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Finset.sum_add_distrib,
      sum_degrees_eq_twice_card_edges, ← two_mul_distanceWienerIndex_eq_sum_transmission]
    calc Fintype.card V * (2 * (Fintype.card V - 1))
        = 2 * (Fintype.card V * (Fintype.card V - 1)) := by ring
      _ = 2 * (G.edgeFinset.card + G.distanceWienerIndex) := by rw [hW]
      _ = 2 * G.edgeFinset.card + 2 * G.distanceWienerIndex := by ring
  have hpt : ∀ u ∈ (Finset.univ : Finset V),
      2 * (Fintype.card V - 1) = G.degree u + G.transmission u :=
    (Finset.sum_eq_sum_iff_of_le (s := (Finset.univ : Finset V))
      (fun u _ ↦ two_mul_card_sub_one_le_degree_add_transmission hG u)).mp hsum_eq
  let v₀ : V := hG.nonempty.some
  refine ⟨G.degree v₀, fun u ↦ ?_, ?_, ?_⟩
  · have hu := hpt u (Finset.mem_univ u)
    have hv₀ := hpt v₀ (Finset.mem_univ v₀)
    have htr := hreg u v₀
    omega
  · have hdeg : ∀ u : V, G.degree u = G.degree v₀ := fun u ↦ by
      have hu := hpt u (Finset.mem_univ u)
      have hv₀ := hpt v₀ (Finset.mem_univ v₀)
      have htr := hreg u v₀
      omega
    calc Fintype.card V * G.degree v₀
        = ∑ _u : V, G.degree v₀ := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ = ∑ u : V, G.degree u := Finset.sum_congr rfl fun u _ ↦ (hdeg u).symm
      _ = 2 * G.edgeFinset.card := sum_degrees_eq_twice_card_edges G
  · rw [← G.card_neighborFinset_eq_degree]
    have hsub : G.neighborFinset v₀ ⊆ Finset.univ.erase v₀ := fun w hw ↦
      Finset.mem_erase.mpr ⟨((G.mem_neighborFinset v₀ w).mp hw).ne.symm, Finset.mem_univ w⟩
    calc (G.neighborFinset v₀).card ≤ (Finset.univ.erase v₀).card := Finset.card_le_card hsub
      _ = Fintype.card V - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ]

private lemma not_regular_edge_eq_of_odd_mul {n a d e : ℕ}
    (ha : 1 ≤ a) (hn : a + 1 ≤ n) (hodd : Odd (n * a)) (hd_le : d ≤ n - 1)
    (hnd : n * d = 2 * e) (he : 2 * e = (n - 1) * (n - 2) + a + 1) : False := by
  have hodd_n : Odd n := (Nat.odd_mul.mp hodd).1
  have hn3 : 3 ≤ n := by
    have hn2 : 2 ≤ n := by omega
    rcases Nat.eq_or_lt_of_le hn2 with rfl | hgt
    · exact absurd hodd_n (by decide)
    · omega
  by_cases hd_lt : d ≤ n - 3
  · have hmul : n * d ≤ n * (n - 3) := Nat.mul_le_mul_left n hd_lt
    have hid : n * (n - 3) + 2 = (n - 1) * (n - 2) := by
      zify [show 3 ≤ n by omega, show 2 ≤ n by omega, show 1 ≤ n by omega]
      ring
    omega
  · by_cases hd2 : d = n - 2
    · obtain ⟨m, rfl⟩ := hodd_n
      have hd_odd : Odd d := by
        rw [hd2, show 2 * m + 1 - 2 = 2 * (m - 1) + 1 by omega]
        exact ⟨m - 1, rfl⟩
      have hnd_odd : Odd ((2 * m + 1) * d) := Nat.odd_mul.mpr ⟨⟨m, rfl⟩, hd_odd⟩
      rw [hnd] at hnd_odd
      exact (Nat.not_odd_iff_even.mpr ⟨e, by ring⟩) hnd_odd
    · have hd1 : d = n - 1 := by omega
      rw [hd1] at hnd
      have hid : n * (n - 1) - (n - 1) * (n - 2) = 2 * (n - 1) := by
        have hle : (n - 1) * (n - 2) ≤ n * (n - 1) := by
          rw [mul_comm (n - 1) (n - 2)]
          exact Nat.mul_le_mul_right (n - 1) (by omega)
        zify [hle, show 2 ≤ n by omega, show 1 ≤ n by omega]
        ring
      have ha_eq : 2 * (n - 1) = a + 1 := by omega
      have ha1 : a = 1 := by omega
      have hn2 : n = 2 := by omega
      rw [hn2] at hodd_n
      exact absurd hodd_n (by decide)

private lemma card_edgeFinset_ge_of_wiener_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {c : ℕ} (hc : 2 ≤ c)
    (hW_ub : 2 * (G.distanceWienerIndex : ℝ) / (Fintype.card V : ℝ) ≤
      (Fintype.card V : ℝ) + 1 - (c : ℝ) / (Fintype.card V : ℝ)) :
    ((Fintype.card V - 1).choose 2 : ℝ) + ((c : ℝ) - 2) / 2 ≤ (G.edgeFinset.card : ℝ) ∧
      (2 * G.edgeFinset.card = (Fintype.card V - 1) * (Fintype.card V - 2) + (c - 2) →
        2 * (G.distanceWienerIndex : ℝ) / (Fintype.card V : ℝ) =
          (Fintype.card V : ℝ) + 1 - (c : ℝ) / (Fintype.card V : ℝ) ∧
        Fintype.card V * (Fintype.card V - 1) = G.edgeFinset.card + G.distanceWienerIndex) := by
  have : Nonempty V := hG.nonempty
  have hn1 : 1 ≤ Fintype.card V := Fintype.card_pos
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hn1
  have hW_mul : 2 * (G.distanceWienerIndex : ℝ) ≤
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) + 1) - (c : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hW_ub hn_pos.le
    rw [div_mul_cancel₀ _ hn_pos.ne', add_sub_assoc, add_mul, sub_mul,
      div_mul_cancel₀ _ hn_pos.ne'] at hmul
    linarith
  have hW_lb_r := card_mul_sub_one_le_edge_add_wiener_real hG
  have hchoose := two_mul_choose_two_sub_one_real (Fintype.card V) hn1
  refine ⟨by linarith, fun heq ↦ ?_⟩
  have heq_r : 2 * (G.edgeFinset.card : ℝ) =
      ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 2) + ((c : ℝ) - 2) := by
    have h1 : ((2 * G.edgeFinset.card : ℕ) : ℝ) =
        ((2 * (Fintype.card V - 1).choose 2 + (c - 2) : ℕ) : ℝ) := by
      exact_mod_cast (by rw [two_mul_choose_two,
        show Fintype.card V - 1 - 1 = Fintype.card V - 2 by omega]; exact heq)
    push_cast [Nat.cast_sub hc] at h1
    linarith
  have hW_eq_r : 2 * (G.distanceWienerIndex : ℝ) =
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) + 1) - (c : ℝ) := by linarith
  refine ⟨?_, ?_⟩
  · rw [hW_eq_r, div_eq_iff hn_pos.ne', add_sub_assoc, add_mul, sub_mul,
      div_mul_cancel₀ _ hn_pos.ne']
    ring
  · have hsum_r : (G.edgeFinset.card : ℝ) + (G.distanceWienerIndex : ℝ) =
        (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by linarith
    have hsum_nat_r : ((G.edgeFinset.card + G.distanceWienerIndex : ℕ) : ℝ) =
        ((Fintype.card V * (Fintype.card V - 1) : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub hn1]
      exact hsum_r
    exact (Nat.cast_injective hsum_nat_r).symm

private lemma card_edgeFinset_gt_of_wiener_lt {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {k : ℕ}
    (hn : k + 1 ≤ Fintype.card V)
    (hW_lt : 2 * (G.distanceWienerIndex : ℝ) / (Fintype.card V : ℝ) <
      (Fintype.card V : ℝ) + 1 - ((k : ℝ) + 3) / (Fintype.card V : ℝ)) :
    ((Fintype.card V - 1).choose 2 : ℝ) + ((k : ℝ) + 1) / 2 < (G.edgeFinset.card : ℝ) := by
  have : Nonempty V := hG.nonempty
  have hn1 : 1 ≤ Fintype.card V := Fintype.card_pos
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hn1
  have hW_mul : 2 * (G.distanceWienerIndex : ℝ) <
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) + 1) - ((k : ℝ) + 3) := by
    have hmul := mul_lt_mul_of_pos_right hW_lt hn_pos
    rw [div_mul_cancel₀ _ hn_pos.ne', add_sub_assoc, add_mul, sub_mul,
      div_mul_cancel₀ _ hn_pos.ne'] at hmul
    linarith
  have hW_lb_r := card_mul_sub_one_le_edge_add_wiener_real hG
  have hchoose := two_mul_choose_two_sub_one_real (Fintype.card V) hn1
  have _ := hn
  linarith

private lemma fractionalABFactor_of_wiener_le_dichotomy {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a b : ℕ}
    (hG : G.Connected) (ha : 1 ≤ a) (hab : a ≤ b) (hn : a + 1 ≤ Fintype.card V)
    (hdeg : ∀ v : V, a ≤ G.degree v)
    (hW_ub : 2 * (G.distanceWienerIndex : ℝ) / (Fintype.card V : ℝ) ≤
      (Fintype.card V : ℝ) + 1 - ((a : ℝ) + 3) / (Fintype.card V : ℝ))
    (hreg_of_eq :
      2 * (G.distanceWienerIndex : ℝ) / (Fintype.card V : ℝ) =
        (Fintype.card V : ℝ) + 1 - ((a : ℝ) + 3) / (Fintype.card V : ℝ) →
      ∀ u v : V, G.transmission u = G.transmission v) :
    G.HasFractionalABFactor a b := by
  have hW_cast : 2 * (G.distanceWienerIndex : ℝ) / (Fintype.card V : ℝ) ≤
      (Fintype.card V : ℝ) + 1 - ((a + 3 : ℕ) : ℝ) / (Fintype.card V : ℝ) := by
    push_cast; exact hW_ub
  obtain ⟨hedge_r, heq_imp⟩ := card_edgeFinset_ge_of_wiener_le hG (by omega : 2 ≤ a + 3) hW_cast
  have hedge : ((Fintype.card V - 1).choose 2 : ℝ) + ((a : ℝ) + 1) / 2 ≤
      (G.edgeFinset.card : ℝ) := by
    push_cast at hedge_r; linarith
  by_cases hlt : ((Fintype.card V - 1).choose 2 : ℝ) + ((a : ℝ) + 1) / 2 <
      (G.edgeFinset.card : ℝ)
  · exact fractionalABFactor_of_card_edgeFinset_gt ha hab hn hdeg hlt
  · have hedge_eq_r : ((Fintype.card V - 1).choose 2 : ℝ) + ((a : ℝ) + 1) / 2 =
        (G.edgeFinset.card : ℝ) := le_antisymm hedge (not_lt.mp hlt)
    have hedge_eq_nat : 2 * G.edgeFinset.card =
        (Fintype.card V - 1) * (Fintype.card V - 2) + (a + 3 - 2) := by
      have h1 : ((2 * G.edgeFinset.card : ℕ) : ℝ) =
          ((2 * (Fintype.card V - 1).choose 2 + (a + 1) : ℕ) : ℝ) := by
        push_cast; linarith
      have hnat : 2 * G.edgeFinset.card = 2 * (Fintype.card V - 1).choose 2 + (a + 1) :=
        Nat.cast_injective h1
      rw [two_mul_choose_two, show Fintype.card V - 1 - 1 = Fintype.card V - 2 by omega] at hnat
      omega
    obtain ⟨hW_eq, hsum_eq⟩ := heq_imp hedge_eq_nat
    have hW_eq' : 2 * (G.distanceWienerIndex : ℝ) / (Fintype.card V : ℝ) =
        (Fintype.card V : ℝ) + 1 - ((a : ℝ) + 3) / (Fintype.card V : ℝ) := by
      push_cast at hW_eq; exact hW_eq
    obtain ⟨d, _, hnd, hd_le⟩ :=
      degree_eq_const_of_wiener_eq_of_transmissionRegular hG hsum_eq (hreg_of_eq hW_eq')
    refine fractionalABFactor_of_card_edgeFinset_ge ha hab hn hdeg (fun _ ↦ ?_) hedge
    by_contra hnot_even
    have hodd : Odd (Fintype.card V * a) := Nat.not_even_iff_odd.mp hnot_even
    exact not_regular_edge_eq_of_odd_mul ha hn hodd hd_le hnd (by omega)

private lemma wiener_div_half_eq {V : Type*} [Fintype V] (G : SimpleGraph V) (c : ℕ) :
    2 * (G.distanceWienerIndex : ℝ) / (Fintype.card V : ℝ) =
      (4 * (G.distanceWienerIndex : ℝ) / (Fintype.card V : ℝ)) / 2 ∧
    (2 * (c : ℝ) + 6) / (Fintype.card V : ℝ) =
      2 * (((c : ℝ) + 3) / (Fintype.card V : ℝ)) := by
  constructor <;> ring

end Helpers

/-! ### 2. Direct Spectral Conditions for Fractional `[a, b]`-Factors -/

section FractionalABFactorSpectral

/-- **Distance spectral radius condition for fractional `[a, b]`-factors**: any connected finite
graph `G` of order `n ≥ a + 1` with `1 ≤ a ≤ b`, `∀ v, a ≤ G.degree v`, and
`ρ_D(G) ≤ n + 1 - (a + 3) / n` admits a fractional `[a, b]`-factor (without requiring
`Even (n * a)` when `a = b`). -/
theorem fractionalABFactor_of_distMatrixSpectralRadius_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a b : ℕ}
    (hG : G.Connected) (ha : 1 ≤ a) (hab : a ≤ b) (hn : a + 1 ≤ Fintype.card V)
    (hdeg : ∀ v : V, a ≤ G.degree v)
    (hρ : G.distMatrixSpectralRadius ≤
      (Fintype.card V : ℝ) + 1 - ((a : ℝ) + 3) / (Fintype.card V : ℝ)) :
    G.HasFractionalABFactor a b := by
  have : Nonempty V := hG.nonempty
  refine fractionalABFactor_of_wiener_le_dichotomy hG ha hab hn hdeg
    (G.two_mul_distanceWienerIndex_div_le_distMatrixSpectralRadius.trans hρ) fun hW_eq ↦ ?_
  by_contra hnot
  push Not at hnot
  have hlt :=
    G.two_mul_distanceWienerIndex_div_lt_distMatrixSpectralRadius_of_not_transmissionRegular hnot
  linarith [hlt, hρ, hW_eq]

/-- **Distance signless Laplacian condition for fractional `[a, b]`-factors**: any connected
finite graph `G` of order `n ≥ a + 1` with `1 ≤ a ≤ b`, `∀ v, a ≤ G.degree v`, and
`μ₁(D^Q(G)) ≤ 2n + 2 - (2a + 6) / n` admits a fractional `[a, b]`-factor (without requiring
`Even (n * a)` when `a = b`). -/
theorem fractionalABFactor_of_distSignlessLapSpectralRadius_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a b : ℕ}
    (hG : G.Connected) (ha : 1 ≤ a) (hab : a ≤ b) (hn : a + 1 ≤ Fintype.card V)
    (hdeg : ∀ v : V, a ≤ G.degree v)
    (hμ : G.distSignlessLapSpectralRadius ≤
      2 * (Fintype.card V : ℝ) + 2 - (2 * (a : ℝ) + 6) / (Fintype.card V : ℝ)) :
    G.HasFractionalABFactor a b := by
  obtain ⟨hXing_le, hXing_eq⟩ := four_mul_wienerIndex_div_le_distSignlessLapSpectralRadius hG
  obtain ⟨hdiv, hfrac⟩ := wiener_div_half_eq G a
  have hW_ub : 2 * (G.distanceWienerIndex : ℝ) / (Fintype.card V : ℝ) ≤
      (Fintype.card V : ℝ) + 1 - ((a : ℝ) + 3) / (Fintype.card V : ℝ) := by
    have h1 := hXing_le.trans hμ
    rw [hdiv, hfrac] at *
    linarith
  refine fractionalABFactor_of_wiener_le_dichotomy hG ha hab hn hdeg hW_ub fun hW_eq ↦ ?_
  have h4W_eq : 4 * (G.distanceWienerIndex : ℝ) / (Fintype.card V : ℝ) =
      G.distSignlessLapSpectralRadius := by
    rw [hdiv] at hW_eq
    rw [hfrac] at hμ
    linarith [hXing_le, hμ, hW_eq]
  exact hXing_eq.mp h4W_eq

end FractionalABFactorSpectral

/-! ### 3. Direct Spectral Conditions for Fractional `[a, b]`-Deleted Graphs and `k`-Factors -/

section DeletedAndKFactorSpectral

/-- **Distance spectral radius condition for fractional `[a, b]`-deleted graphs**: any connected
finite graph `G` of order `n ≥ max (a + 2) 7` with `1 ≤ a`, `max a 3 ≤ b`,
`∀ v, a + 1 ≤ G.degree v`, and `ρ_D(G) ≤ n + 1 - (a + 4) / n` is fractional `[a, b]`-deleted. -/
theorem fractionalABDeleted_of_distMatrixSpectralRadius_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a b : ℕ}
    (hG : G.Connected) (ha : 1 ≤ a) (hb : max a 3 ≤ b) (hn : max (a + 2) 7 ≤ Fintype.card V)
    (hdeg : ∀ v : V, a + 1 ≤ G.degree v)
    (hρ : G.distMatrixSpectralRadius ≤
      (Fintype.card V : ℝ) + 1 - ((a : ℝ) + 4) / (Fintype.card V : ℝ)) :
    G.IsFractionalABDeleted a b := by
  have : Nonempty V := hG.nonempty
  have hW_le := G.two_mul_distanceWienerIndex_div_le_distMatrixSpectralRadius.trans hρ
  have hW_cast : 2 * (G.distanceWienerIndex : ℝ) / (Fintype.card V : ℝ) ≤
      (Fintype.card V : ℝ) + 1 - ((a + 4 : ℕ) : ℝ) / (Fintype.card V : ℝ) := by
    push_cast; exact hW_le
  obtain ⟨hedge_r, _⟩ := card_edgeFinset_ge_of_wiener_le hG (by omega : 2 ≤ a + 4) hW_cast
  have hedge : ((Fintype.card V - 1).choose 2 : ℝ) + ((a : ℝ) + 2) / 2 ≤
      (G.edgeFinset.card : ℝ) := by
    push_cast at hedge_r; linarith
  exact fractionalABDeleted_of_card_edgeFinset_ge ha hb hn hdeg hedge

/-- **Distance signless Laplacian condition for fractional `[a, b]`-deleted graphs**: any connected
finite graph `G` of order `n ≥ max (a + 2) 7` with `1 ≤ a`, `max a 3 ≤ b`,
`∀ v, a + 1 ≤ G.degree v`, and `μ₁(D^Q(G)) ≤ 2n + 2 - (2a + 8) / n` is fractional
`[a, b]`-deleted. -/
theorem fractionalABDeleted_of_distSignlessLapSpectralRadius_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a b : ℕ}
    (hG : G.Connected) (ha : 1 ≤ a) (hb : max a 3 ≤ b) (hn : max (a + 2) 7 ≤ Fintype.card V)
    (hdeg : ∀ v : V, a + 1 ≤ G.degree v)
    (hμ : G.distSignlessLapSpectralRadius ≤
      2 * (Fintype.card V : ℝ) + 2 - (2 * (a : ℝ) + 8) / (Fintype.card V : ℝ)) :
    G.IsFractionalABDeleted a b := by
  obtain ⟨hXing_le, _⟩ := four_mul_wienerIndex_div_le_distSignlessLapSpectralRadius hG
  have hdiv : 2 * (G.distanceWienerIndex : ℝ) / (Fintype.card V : ℝ) =
      (4 * (G.distanceWienerIndex : ℝ) / (Fintype.card V : ℝ)) / 2 := by ring
  have hfrac : (2 * (a : ℝ) + 8) / (Fintype.card V : ℝ) =
      2 * (((a : ℝ) + 4) / (Fintype.card V : ℝ)) := by ring
  have hW_cast : 2 * (G.distanceWienerIndex : ℝ) / (Fintype.card V : ℝ) ≤
      (Fintype.card V : ℝ) + 1 - ((a + 4 : ℕ) : ℝ) / (Fintype.card V : ℝ) := by
    push_cast
    have h1 := hXing_le.trans hμ
    rw [hdiv, hfrac] at *
    linarith
  obtain ⟨hedge_r, _⟩ := card_edgeFinset_ge_of_wiener_le hG (by omega : 2 ≤ a + 4) hW_cast
  have hedge : ((Fintype.card V - 1).choose 2 : ℝ) + ((a : ℝ) + 2) / 2 ≤
      (G.edgeFinset.card : ℝ) := by
    push_cast at hedge_r; linarith
  exact fractionalABDeleted_of_card_edgeFinset_ge ha hb hn hdeg hedge

/-- **Distance spectral radius condition for `k`-factors**: any connected finite graph `G` of
order `n ≥ k + 1` with `1 ≤ k`, `Even (k * n)`, `∀ v, k ≤ G.degree v`, and
`ρ_D(G) < n + 1 - (k + 3) / n` has a `k`-factor. -/
theorem hasKFactor_of_distMatrixSpectralRadius_lt {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hG : G.Connected) (hk : 1 ≤ k) (hn : k + 1 ≤ Fintype.card V)
    (heven : Even (k * Fintype.card V)) (hdeg : ∀ v : V, k ≤ G.degree v)
    (hρ : G.distMatrixSpectralRadius <
      (Fintype.card V : ℝ) + 1 - ((k : ℝ) + 3) / (Fintype.card V : ℝ)) :
    G.HasKFactor k := by
  have : Nonempty V := hG.nonempty
  have hW_lt := lt_of_le_of_lt G.two_mul_distanceWienerIndex_div_le_distMatrixSpectralRadius hρ
  exact hasKFactor_of_card_edgeFinset_gt hk hn heven hdeg
    (card_edgeFinset_gt_of_wiener_lt hG hn hW_lt)

/-- **Distance signless Laplacian condition for `k`-factors**: any connected finite graph `G` of
order `n ≥ k + 1` with `1 ≤ k`, `Even (k * n)`, `∀ v, k ≤ G.degree v`, and
`μ₁(D^Q(G)) < 2n + 2 - (2k + 6) / n` has a `k`-factor. -/
theorem hasKFactor_of_distSignlessLapSpectralRadius_lt {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hG : G.Connected) (hk : 1 ≤ k) (hn : k + 1 ≤ Fintype.card V)
    (heven : Even (k * Fintype.card V)) (hdeg : ∀ v : V, k ≤ G.degree v)
    (hμ : G.distSignlessLapSpectralRadius <
      2 * (Fintype.card V : ℝ) + 2 - (2 * (k : ℝ) + 6) / (Fintype.card V : ℝ)) :
    G.HasKFactor k := by
  obtain ⟨hXing_le, _⟩ := four_mul_wienerIndex_div_le_distSignlessLapSpectralRadius hG
  obtain ⟨hdiv, hfrac⟩ := wiener_div_half_eq G k
  have hW_lt : 2 * (G.distanceWienerIndex : ℝ) / (Fintype.card V : ℝ) <
      (Fintype.card V : ℝ) + 1 - ((k : ℝ) + 3) / (Fintype.card V : ℝ) := by
    have h1 := lt_of_le_of_lt hXing_le hμ
    rw [hdiv, hfrac] at *
    linarith
  exact hasKFactor_of_card_edgeFinset_gt hk hn heven hdeg
    (card_edgeFinset_gt_of_wiener_lt hG hn hW_lt)

end DeletedAndKFactorSpectral

/-! ### 4. Non-Complete Joint Non-Vacuity Witnesses (`K₇ - e`) -/

section Witnesses

/-- Complete graph `K₇` on `Fin 7` with the single edge `s(0, 1)` deleted. -/
@[expose] def k7MinusEdge : SimpleGraph (Fin 7) :=
  (⊤ : SimpleGraph (Fin 7)).deleteEdges {s((0 : Fin 7), (1 : Fin 7))}

/-- Definitional unfolding of `k7MinusEdge`. -/
theorem k7MinusEdge_def :
    k7MinusEdge = (⊤ : SimpleGraph (Fin 7)).deleteEdges {s((0 : Fin 7), (1 : Fin 7))} := rfl

private lemma k7MinusEdge_adj_iff (u v : Fin 7) :
    k7MinusEdge.Adj u v ↔ u ≠ v ∧ s(u, v) ≠ s(0, 1) := by
  simp [k7MinusEdge_def, deleteEdges_adj]

private lemma k7MinusEdge_connected : k7MinusEdge.Connected := by
  have hreach : ∀ x : Fin 7, k7MinusEdge.Reachable x 2 := fun x ↦ by
    by_cases hx2 : x = 2
    · subst hx2; exact Reachable.refl 2
    · refine Adj.reachable ?_
      rw [k7MinusEdge_adj_iff]
      refine ⟨hx2, fun heq ↦ ?_⟩
      rcases Sym2.eq_iff.mp heq with ⟨_, h21⟩ | ⟨_, h20⟩
      · exact absurd h21 (by decide)
      · exact absurd h20 (by decide)
  exact Connected.mk fun x y ↦ (hreach x).trans (hreach y).symm

private lemma k7MinusEdge_not_complete : k7MinusEdge ≠ ⊤ := fun h ↦ by
  have hadj : k7MinusEdge.Adj 0 1 := by rw [h]; decide
  rw [k7MinusEdge_adj_iff] at hadj
  exact hadj.2 rfl

private lemma k7MinusEdge_five_le_degree [DecidableRel k7MinusEdge.Adj] (v : Fin 7) :
    5 ≤ k7MinusEdge.degree v := by
  classical
  let bad : Fin 7 := if v = 0 then 1 else 0
  have hsub : (Finset.univ.erase v).erase bad ⊆
      Finset.univ.filter fun w : Fin 7 ↦ k7MinusEdge.Adj v w := fun w hw ↦ by
    have hwb : w ≠ bad := (Finset.mem_erase.mp hw).1
    have hwv : w ≠ v := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩
    rw [k7MinusEdge_adj_iff]
    refine ⟨hwv.symm, fun heq ↦ ?_⟩
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hwb (by simp [bad])
    · exact hwb (by simp [bad])
  have hcard_er : 5 ≤ ((Finset.univ.erase v).erase bad).card := by
    fin_cases v <;> decide
  have hfilt : (Finset.univ.filter fun w : Fin 7 ↦ k7MinusEdge.Adj v w) =
      k7MinusEdge.neighborFinset v := by
    ext w; simp [mem_neighborFinset]
  rw [← card_neighborFinset_eq_degree, ← hfilt]
  exact hcard_er.trans (Finset.card_le_card hsub)

private lemma k7MinusEdge_maxTransmission_le : k7MinusEdge.maxTransmission ≤ 7 := by
  classical
  rw [maxTransmission_def]
  refine Finset.sup_le fun u _ ↦ ?_
  have hdist_le : ∀ v : Fin 7,
      k7MinusEdge.dist u v ≤ if u = v then 0 else if k7MinusEdge.Adj u v then 1 else 2 := by
    intro v
    by_cases huv : u = v
    · subst huv; simp
    · by_cases hadj : k7MinusEdge.Adj u v
      · simp [huv, hadj, dist_eq_one_iff_adj.mpr hadj]
      · simp only [huv, ↓reduceIte, hadj]
        have hu01 : s(u, v) = s((0 : Fin 7), (1 : Fin 7)) := by
          by_contra hne
          exact hadj ((k7MinusEdge_adj_iff u v).mpr ⟨huv, hne⟩)
        have hu_ne2 : u ≠ 2 := fun h ↦ by
          rcases Sym2.eq_iff.mp hu01 with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact absurd (h.symm.trans h1) (by decide)
          · exact absurd (h.symm.trans h1) (by decide)
        have hv_ne2 : v ≠ 2 := fun h ↦ by
          rcases Sym2.eq_iff.mp hu01 with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact absurd (h.symm.trans h2) (by decide)
          · exact absurd (h.symm.trans h2) (by decide)
        have hu2 : k7MinusEdge.Adj u 2 := (k7MinusEdge_adj_iff u 2).mpr ⟨hu_ne2, fun heq ↦ by
          rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h⟩
          · exact absurd h (by decide)
          · exact absurd h (by decide)⟩
        have h2v : k7MinusEdge.Adj 2 v := (k7MinusEdge_adj_iff 2 v).mpr ⟨hv_ne2.symm, fun heq ↦ by
          rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
          · exact absurd h (by decide)
          · exact absurd h (by decide)⟩
        have hw : (Walk.cons hu2 (Walk.cons h2v Walk.nil) : k7MinusEdge.Walk u v).length = 2 :=
          rfl
        exact hw ▸ dist_le _
  have hsum_le : k7MinusEdge.transmission u ≤
      ∑ v : Fin 7, if u = v then 0 else if k7MinusEdge.Adj u v then 1 else 2 := by
    rw [transmission_def]
    exact Finset.sum_le_sum fun v _ ↦ hdist_le v
  have hbound : ∑ v : Fin 7,
      (if u = v then 0 else if k7MinusEdge.Adj u v then 1 else 2) ≤ 7 := by
    have hpt : ∀ v : Fin 7,
        (if u = v then 0 else if k7MinusEdge.Adj u v then 1 else 2) ≤
          if u = v then 0 else if s(u, v) = s((0 : Fin 7), (1 : Fin 7)) then 2 else 1 := by
      intro v
      by_cases huv : u = v
      · subst huv; simp
      · by_cases hadj : k7MinusEdge.Adj u v
        · have hne : s(u, v) ≠ s((0 : Fin 7), (1 : Fin 7)) :=
            (k7MinusEdge_adj_iff u v).mp hadj |>.2
          simp [huv, hadj, hne]
        · have heq : s(u, v) = s((0 : Fin 7), (1 : Fin 7)) := by
            by_contra hne
            exact hadj ((k7MinusEdge_adj_iff u v).mpr ⟨huv, hne⟩)
          simp [huv, hadj, heq]
    refine (Finset.sum_le_sum fun v _ ↦ hpt v).trans ?_
    fin_cases u <;> decide
  exact hsum_le.trans hbound

private lemma k7MinusEdge_distMatrixSpectralRadius_le :
    k7MinusEdge.distMatrixSpectralRadius ≤ 7 := by
  have h1 := k7MinusEdge.distMatrixSpectralRadius_le_maxTransmission
  have h2 : (k7MinusEdge.maxTransmission : ℝ) ≤ 7 := by
    exact_mod_cast k7MinusEdge_maxTransmission_le
  exact h1.trans h2

private lemma k7MinusEdge_distSignlessLapSpectralRadius_le :
    k7MinusEdge.distSignlessLapSpectralRadius ≤ 14 := by
  have h1 := k7MinusEdge.distSignlessLapSpectralRadius_le_two_mul_maxTransmission
  have h2 : 2 * (k7MinusEdge.maxTransmission : ℝ) ≤ 14 := by
    have h := k7MinusEdge_maxTransmission_le
    have : (k7MinusEdge.maxTransmission : ℝ) ≤ 7 := by exact_mod_cast h
    linarith
  exact h1.trans h2

/-- Non-complete joint non-vacuity witness for `fractionalABFactor_of_distMatrixSpectralRadius_le`
on `K₇ - e` with `a = b = 1` (demonstrating the parity-free `Odd (7 * 1)` regime). -/
theorem witness_k7MinusEdge_th2_part_i :
    k7MinusEdge ≠ ⊤ ∧ k7MinusEdge.HasFractionalABFactor 1 1 := by
  classical
  refine ⟨k7MinusEdge_not_complete,
    fractionalABFactor_of_distMatrixSpectralRadius_le k7MinusEdge_connected
      (by decide) (by decide) (by simp)
      (fun v ↦ (by omega : 1 ≤ 5).trans (k7MinusEdge_five_le_degree v)) ?_⟩
  have hρ := k7MinusEdge_distMatrixSpectralRadius_le
  rw [Fintype.card_fin]
  norm_num at hρ ⊢
  linarith

/-- Non-complete joint non-vacuity witness for
`fractionalABFactor_of_distSignlessLapSpectralRadius_le` on `K₇ - e` with `a = b = 1`. -/
theorem witness_k7MinusEdge_th2_part_ii :
    k7MinusEdge ≠ ⊤ ∧ k7MinusEdge.HasFractionalABFactor 1 1 := by
  classical
  refine ⟨k7MinusEdge_not_complete,
    fractionalABFactor_of_distSignlessLapSpectralRadius_le k7MinusEdge_connected
      (by decide) (by decide) (by simp)
      (fun v ↦ (by omega : 1 ≤ 5).trans (k7MinusEdge_five_le_degree v)) ?_⟩
  have hμ := k7MinusEdge_distSignlessLapSpectralRadius_le
  rw [Fintype.card_fin]
  norm_num at hμ ⊢
  linarith

/-- Non-complete joint non-vacuity witness for
`fractionalABDeleted_of_distMatrixSpectralRadius_le` on `K₇ - e` with `a = 1, b = 3`. -/
theorem witness_k7MinusEdge_th3_part_i :
    k7MinusEdge ≠ ⊤ ∧ k7MinusEdge.IsFractionalABDeleted 1 3 := by
  classical
  refine ⟨k7MinusEdge_not_complete,
    fractionalABDeleted_of_distMatrixSpectralRadius_le k7MinusEdge_connected
      (by decide) (by decide) (by simp)
      (fun v ↦ (by omega : 1 + 1 ≤ 5).trans (k7MinusEdge_five_le_degree v)) ?_⟩
  have hρ := k7MinusEdge_distMatrixSpectralRadius_le
  rw [Fintype.card_fin]
  norm_num at hρ ⊢
  linarith

/-- Non-complete joint non-vacuity witness for
`fractionalABDeleted_of_distSignlessLapSpectralRadius_le` on `K₇ - e` with `a = 1, b = 3`. -/
theorem witness_k7MinusEdge_th3_part_ii :
    k7MinusEdge ≠ ⊤ ∧ k7MinusEdge.IsFractionalABDeleted 1 3 := by
  classical
  refine ⟨k7MinusEdge_not_complete,
    fractionalABDeleted_of_distSignlessLapSpectralRadius_le k7MinusEdge_connected
      (by decide) (by decide) (by simp)
      (fun v ↦ (by omega : 1 + 1 ≤ 5).trans (k7MinusEdge_five_le_degree v)) ?_⟩
  have hμ := k7MinusEdge_distSignlessLapSpectralRadius_le
  rw [Fintype.card_fin]
  norm_num at hμ ⊢
  linarith

/-- Non-complete joint non-vacuity witness for `hasKFactor_of_distMatrixSpectralRadius_lt` on
`K₇ - e` with `k = 2`. -/
theorem witness_k7MinusEdge_th4_part_i :
    k7MinusEdge ≠ ⊤ ∧ k7MinusEdge.HasKFactor 2 := by
  classical
  refine ⟨k7MinusEdge_not_complete,
    hasKFactor_of_distMatrixSpectralRadius_lt k7MinusEdge_connected
      (by decide) (by simp) (by simp only [Fintype.card_fin, Nat.reduceMul]; decide)
      (fun v ↦ (by omega : 2 ≤ 5).trans (k7MinusEdge_five_le_degree v)) ?_⟩
  have hρ := k7MinusEdge_distMatrixSpectralRadius_le
  rw [Fintype.card_fin]
  norm_num at hρ ⊢
  linarith

/-- Non-complete joint non-vacuity witness for `hasKFactor_of_distSignlessLapSpectralRadius_lt`
on `K₇ - e` with `k = 2`. -/
theorem witness_k7MinusEdge_th4_part_ii :
    k7MinusEdge ≠ ⊤ ∧ k7MinusEdge.HasKFactor 2 := by
  classical
  refine ⟨k7MinusEdge_not_complete,
    hasKFactor_of_distSignlessLapSpectralRadius_lt k7MinusEdge_connected
      (by decide) (by simp) (by simp only [Fintype.card_fin, Nat.reduceMul]; decide)
      (fun v ↦ (by omega : 2 ≤ 5).trans (k7MinusEdge_five_le_degree v)) ?_⟩
  have hμ := k7MinusEdge_distSignlessLapSpectralRadius_le
  rw [Fintype.card_fin]
  norm_num at hμ ⊢
  linarith

end Witnesses

end Papers.arxiv_2310_19259
