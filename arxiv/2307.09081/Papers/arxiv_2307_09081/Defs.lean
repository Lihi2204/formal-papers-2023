module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Bašić, Aleksandar Ilić, Aleksandar
   Stamenković, "Maximal diameter of integral circulant graphs", arXiv:2307.09081,
   https://arxiv.org/abs/2307.09081v1, DOI: https://doi.org/10.1016/j.ic.2024.105208. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.PseudoCographsPolar.UnitaryCayley
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.Divisors

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Integral Circulant Graphs, Connectedness, and Congruence Walks

This module formalizes the foundational definitions, preliminary characterizations, and
congruence-walk distance correspondence from Sections 2 and 3 of Milan Bašić, Aleksandar Ilić,
and Aleksandar Stamenković, *Maximal diameter of integral circulant graphs* (`arXiv:2307.09081v1`,
`arXiv:2307.09081`), on top of canonical `SimpleGraph.icgGraph`, `SimpleGraph.circulantGraph`, and
`SimpleGraph.diam` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_09081.gcdLayer`: the gcd jump layer
  `G_n(d) = {x : ZMod n | x ≠ 0 ∧ Nat.gcd x.val n = d}`.
* `Papers.arxiv_2307_09081.degree_icgGraph_eq_sum_totient`: Euler-totient degree formula
  `deg ICG_n(D) = ∑ d ∈ D, φ(n / d)`.
* `Papers.arxiv_2307_09081.icgGraph_connected_iff_gcd_eq_one`: connectedness criterion
  `(icgGraph n D).Connected ↔ D.gcd id = 1` for `2 ≤ n` and `D ⊆ n.properDivisors`.
* `Papers.arxiv_2307_09081.dist_zero_le_iff_exists_int_steps`: equivalence between graph
  distance `dist 0 l ≤ q` in `icgGraph n D` and integer congruence sums `∑ i, x_i ≡ l (mod n)`
  with `Int.gcd x_i n ∈ D`.

## Source correspondence

* `elsarticle-template-1-num.tex`, Section 2 (lines 359–414):
  `gcdLayer`, `icgGraph_eq_circulantGraph_iUnion_gcdLayer`, `degree_circulantGraph_eq_card`,
  `degree_icgGraph_eq_sum_totient`, `icgGraph_connected_iff_gcd_eq_one`.
* Section 3, Equations `\label{congruence n}`–`\label{congruence gcd}` (lines 421–505):
  `diam_icgGraph_le_of_subset`, `diam_icgGraph_le_iff_forall_dist_zero_le`,
  `diam_icgGraph_eq_iff`, `dist_zero_le_iff_exists_int_steps`,
  `le_dist_zero_of_forall_lt_int_steps`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2307_09081

open SimpleGraph

/-! ### 1. GCD Jump Layers and Euler-Totient Degree Formula -/

/-- The gcd jump layer `G_n(d) = {x : ZMod n | x ≠ 0 ∧ Nat.gcd x.val n = d}` consisting of
nonzero residues modulo `n` whose greatest common divisor with `n` equals `d`. -/
def gcdLayer (n d : ℕ) : Set (ZMod n) :=
  {x : ZMod n | x ≠ 0 ∧ Nat.gcd x.val n = d}

theorem gcdLayer_def (n d : ℕ) :
    gcdLayer n d = {x : ZMod n | x ≠ 0 ∧ Nat.gcd x.val n = d} := by rfl

@[simp, grind =]
theorem mem_gcdLayer_iff {n d : ℕ} {x : ZMod n} :
    x ∈ gcdLayer n d ↔ x ≠ 0 ∧ Nat.gcd x.val n = d := by rfl

/-- An integral circulant graph `icgGraph n D` is the circulant graph on `ZMod n` with symbol set
`⋃ d ∈ D, gcdLayer n d`. -/
theorem icgGraph_eq_circulantGraph_iUnion_gcdLayer (n : ℕ) [NeZero n] (D : Set ℕ) :
    icgGraph n D = circulantGraph (⋃ d ∈ D, gcdLayer n d) := by
  rw [icgGraph_eq_circulantGraph,
    circulantGraph_eq_erase_zero (s := {z : ZMod n | z.val.gcd n ∈ D})]
  congr 1
  ext x
  simp [and_comm]

/-- In a loopless symmetric circulant graph `circulantGraph (S : Set (ZMod n))` (`0 ∉ S` and
`∀ s ∈ S, -s ∈ S`), every vertex has degree `S.card`. -/
theorem degree_circulantGraph_eq_card {n : ℕ} [NeZero n] (S : Finset (ZMod n))
    (h0 : (0 : ZMod n) ∉ S) (hsym : ∀ s ∈ S, -s ∈ S) (v : ZMod n) :
    (circulantGraph (S : Set (ZMod n))).degree v = S.card := by
  classical
  have hset : (circulantGraph (S : Set (ZMod n))).neighborFinset v =
      S.image (fun s ↦ v - s) := by
    ext w
    simp only [mem_neighborFinset, circulantGraph_adj, Finset.mem_coe, Finset.mem_image]
    constructor
    · rintro ⟨_, hvw | hwv⟩
      · exact ⟨v - w, hvw, sub_sub_cancel v w⟩
      · refine ⟨-(w - v), hsym _ hwv, ?_⟩
        ring
    · rintro ⟨s, hs, rfl⟩
      have hs0 : s ≠ 0 := fun h ↦ h0 (h ▸ hs)
      refine ⟨fun h ↦ hs0 (sub_eq_self.mp h.symm), Or.inl ?_⟩
      simpa using hs
  rw [← card_neighborFinset_eq_degree, hset, Finset.card_image_of_injective]
  exact (Equiv.subLeft v).injective

private lemma card_filter_gcd_eq_totient {n d : ℕ} (hn : 2 ≤ n) [NeZero n]
    (hd : d ∈ n.properDivisors) :
    (Finset.univ.filter (fun x : ZMod n ↦ x ≠ 0 ∧ Nat.gcd x.val n = d)).card =
      Nat.totient (n / d) := by
  obtain ⟨hd_dvd, hd_lt⟩ := Nat.mem_properDivisors.mp hd
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
  have hnq : d * (n / d) = n := Nat.mul_div_cancel' hd_dvd
  rw [Nat.totient_eq_card_coprime]
  refine Finset.card_bij (fun (x : ZMod n) _ ↦ x.val / d) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [Finset.mem_filter, Finset.mem_range]
    have hx_lt : x.val < d * (n / d) := by rw [hnq]; exact x.val_lt
    have hd_vx : d ∣ x.val := hx.2 ▸ Nat.gcd_dvd_left x.val n
    refine ⟨Nat.div_lt_of_lt_mul hx_lt, ?_⟩
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm]
    have hmul : d * Nat.gcd (x.val / d) (n / d) = d * 1 := by
      rw [mul_one, ← Nat.gcd_mul_left, Nat.mul_div_cancel' hd_vx, hnq]
      exact hx.2
    exact Nat.eq_of_mul_eq_mul_left hd_pos hmul
  · intro x₁ hx₁ x₂ hx₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
    have hd₁ : d ∣ x₁.val := hx₁.2 ▸ Nat.gcd_dvd_left x₁.val n
    have hd₂ : d ∣ x₂.val := hx₂.2 ▸ Nat.gcd_dvd_left x₂.val n
    apply ZMod.val_injective
    rw [← Nat.mul_div_cancel' hd₁, ← Nat.mul_div_cancel' hd₂, heq]
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    have hk_pos : 0 < k := by
      rcases eq_or_ne k 0 with rfl | hk0
      · exfalso
        have hq1 : n / d = 1 := (Nat.coprime_zero_right (n / d)).mp hk.2
        have hnd : n = d := by rw [← hnq, hq1, mul_one]
        exact hd_lt.ne hnd.symm
      · omega
    have hdk_lt : d * k < n :=
      calc
        d * k < d * (n / d) := Nat.mul_lt_mul_of_pos_left hk.1 hd_pos
        _ = n := hnq
    let x : ZMod n := ((d * k : ℕ) : ZMod n)
    have hx_val : x.val = d * k := ZMod.val_natCast_of_lt hdk_lt
    refine ⟨x, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · intro hx0
        rw [hx0, ZMod.val_zero] at hx_val
        have : 0 < d * k := Nat.mul_pos hd_pos hk_pos
        omega
      · rw [hx_val, ← hnq, Nat.gcd_mul_left, hk.2.symm.gcd_eq_one, mul_one]
    · rw [hx_val, Nat.mul_div_right _ hd_pos]

/-- Euler-totient degree formula for an integral circulant graph: for `2 ≤ n` and
`D ⊆ n.properDivisors`, every vertex of `icgGraph n D` has degree `∑ d ∈ D, φ(n / d)`. -/
theorem degree_icgGraph_eq_sum_totient {n : ℕ} (hn : 2 ≤ n) [NeZero n] {D : Finset ℕ}
    (hD : D ⊆ n.properDivisors) (v : ZMod n) :
    let _ : DecidableRel (icgGraph n (D : Set ℕ)).Adj := by classical infer_instance
    (icgGraph n (D : Set ℕ)).degree v = ∑ d ∈ D, Nat.totient (n / d) := by
  classical
  intro _
  have hset : (icgGraph n (D : Set ℕ)).neighborFinset v =
      D.biUnion (fun d ↦ Finset.univ.filter
        (fun w : ZMod n ↦ w ≠ v ∧ Nat.gcd (v - w).val n = d)) := by
    ext w
    simp only [mem_neighborFinset, icgGraph_adj, Finset.mem_coe, Finset.mem_biUnion,
      Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hne, hd⟩ ↦ ⟨_, hd, hne.symm, rfl⟩,
      fun ⟨d, hd, hne, heq⟩ ↦ ⟨hne.symm, heq ▸ hd⟩⟩
  rw [← card_neighborFinset_eq_degree, hset, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [← card_filter_gcd_eq_totient hn (hD hd)]
    refine Finset.card_bij (fun w _ ↦ v - w) ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact ⟨sub_ne_zero.mpr hw.1.symm, hw.2⟩
    · intro w₁ _ w₂ _ heq
      exact (Equiv.subLeft v).injective heq
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      refine ⟨v - x, ?_, sub_sub_cancel v x⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, sub_sub_cancel]
      exact ⟨fun h ↦ hx.1 (sub_eq_self.mp h), hx.2⟩
  · intro d₁ _ d₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
    exact hne (hw₁.2.symm.trans hw₂.2)

/-! ### 2. Connectedness, Subgraph Monotonicity, and Congruence Walks -/

/-- For any integer `z` and `n ≠ 0`, `Nat.gcd (z : ZMod n).val n = Int.gcd z n`. -/
theorem nat_gcd_zmod_intCast {n : ℕ} [NeZero n] (z : ℤ) :
    Nat.gcd (z : ZMod n).val n = Int.gcd z n := by
  have hval : ((z : ZMod n).val : ℤ) = z % (n : ℤ) := ZMod.val_intCast z
  have hgcd : ((Nat.gcd (z : ZMod n).val n : ℕ) : ℤ) = ((Int.gcd z n : ℕ) : ℤ) := by
    rw [← Int.gcd_natCast_natCast, hval, Int.gcd_emod]
  exact Int.ofNat_inj.mp hgcd

/-- Adding jump divisors yields a supergraph: `D₁ ⊆ D₂ → icgGraph n D₁ ≤ icgGraph n D₂`. -/
theorem icgGraph_mono {n : ℕ} [NeZero n] {D₁ D₂ : Set ℕ} (h : D₁ ⊆ D₂) :
    icgGraph n D₁ ≤ icgGraph n D₂ :=
  fun _ _ ⟨hne, hd⟩ ↦ ⟨hne, h hd⟩

/-- Monotonicity of diameter under connected divisor subsets: if `D' ⊆ D` and `icgGraph n D'` is
connected, then `(icgGraph n D).diam ≤ (icgGraph n D').diam`. -/
theorem diam_icgGraph_le_of_subset {n : ℕ} [NeZero n] {D' D : Set ℕ} (hsub : D' ⊆ D)
    (hconn : (icgGraph n D').Connected) :
    (icgGraph n D).diam ≤ (icgGraph n D').diam :=
  diam_anti_of_ediam_ne_top (icgGraph_mono hsub) (connected_iff_ediam_ne_top.mp hconn)

/-- Translation invariance of graph distance in `icgGraph n D`. -/
theorem dist_icgGraph_add_right {n : ℕ} [NeZero n] (D : Set ℕ) (u v c : ZMod n) :
    (icgGraph n D).dist (u + c) (v + c) = (icgGraph n D).dist u v := by
  let iso : icgGraph n D ≃g icgGraph n D :=
    { toEquiv := Equiv.addRight c
      map_rel_iff' := by
        intro x y
        simp [icgGraph_adj, add_sub_add_right_eq_sub] }
  exact iso.dist_eq u v

/-- Every pairwise distance in `icgGraph n D` reduces to a distance from `0`. -/
theorem dist_icgGraph_eq_dist_zero {n : ℕ} [NeZero n] (D : Set ℕ) (u v : ZMod n) :
    (icgGraph n D).dist u v = (icgGraph n D).dist 0 (v - u) := by
  have h := dist_icgGraph_add_right D 0 (v - u) u
  simpa [sub_add_cancel] using h

/-- For a connected `icgGraph n D`, the diameter is bounded by `B` if and only if every residue `l`
has distance at most `B` from `0`. -/
theorem diam_icgGraph_le_iff_forall_dist_zero_le {n : ℕ} [NeZero n] {D : Set ℕ}
    (hconn : (icgGraph n D).Connected) (B : ℕ) :
    (icgGraph n D).diam ≤ B ↔ ∀ l : ZMod n, (icgGraph n D).dist 0 l ≤ B := by
  constructor
  · intro hB l
    exact (dist_le_diam (connected_iff_ediam_ne_top.mp hconn)).trans hB
  · intro hall
    obtain ⟨u, v, huv⟩ := (icgGraph n D).exists_dist_eq_diam
    rw [← huv, dist_icgGraph_eq_dist_zero]
    exact hall (v - u)

/-- Characterization of exact diameter `B` for a connected `icgGraph n D` via distances from
`0`. -/
theorem diam_icgGraph_eq_iff {n : ℕ} [NeZero n] {D : Set ℕ}
    (hconn : (icgGraph n D).Connected) (B : ℕ) :
    (icgGraph n D).diam = B ↔
      (∀ l : ZMod n, (icgGraph n D).dist 0 l ≤ B) ∧
        ∃ l₀ : ZMod n, B ≤ (icgGraph n D).dist 0 l₀ := by
  constructor
  · rintro rfl
    obtain ⟨u, v, huv⟩ := (icgGraph n D).exists_dist_eq_diam
    refine ⟨(diam_icgGraph_le_iff_forall_dist_zero_le hconn _).mp le_rfl, v - u, ?_⟩
    rw [← dist_icgGraph_eq_dist_zero, huv]
  · rintro ⟨hle, l₀, hl₀⟩
    exact le_antisymm ((diam_icgGraph_le_iff_forall_dist_zero_le hconn B).mpr hle)
      (hl₀.trans (dist_le_diam (connected_iff_ediam_ne_top.mp hconn)))

/-- Any tuple `x : Fin m → ℤ` with `Int.gcd (x i) n ∈ D` (`n ∉ D`) summing to `l` in `ZMod n`
yields a walk of length at most `m` from `0` to `l` in `icgGraph n D`. -/
theorem reachable_and_dist_zero_le_of_int_steps {n : ℕ} [NeZero n] {D : Set ℕ} (hnD : n ∉ D) :
    ∀ {m : ℕ} (x : Fin m → ℤ) {l : ZMod n},
      (∑ i, (x i : ZMod n)) = l → (∀ i, Int.gcd (x i) n ∈ D) →
      (icgGraph n D).Reachable 0 l ∧ (icgGraph n D).dist 0 l ≤ m
  | 0, x, l, hl, _ => by
    subst hl
    simp
  | m + 1, x, l, hl, hgcd => by
    let u : ZMod n := ∑ i : Fin m, (x i.succ : ZMod n)
    obtain ⟨hreach, hdist⟩ :=
      reachable_and_dist_zero_le_of_int_steps hnD (fun i : Fin m ↦ x i.succ) rfl
        (fun i ↦ hgcd i.succ)
    have hl_eq : l = (x 0 : ZMod n) + u := by
      rw [← hl, Fin.sum_univ_succ]
    have hx0_ne : (x 0 : ZMod n) ≠ 0 := by
      intro h0
      have hval : (x 0 : ZMod n).val = 0 := by simp [h0]
      have hg0 : Int.gcd (x 0) n = n := by
        rw [← nat_gcd_zmod_intCast (n := n) (x 0), hval, Nat.gcd_zero_left]
      exact hnD (hg0 ▸ hgcd 0)
    have hadj_vu : (icgGraph n D).Adj l u := by
      rw [icgGraph_adj]
      have hdiff : l - u = (x 0 : ZMod n) := by rw [hl_eq]; ring
      refine ⟨fun hlu ↦ hx0_ne (by rw [← hdiff, hlu, sub_self]), ?_⟩
      rw [hdiff, nat_gcd_zmod_intCast]
      exact hgcd 0
    have hadj : (icgGraph n D).Adj u l := hadj_vu.symm
    obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
    let p' : (icgGraph n D).Walk 0 l := p.concat hadj
    refine ⟨⟨p'⟩, ?_⟩
    calc
      (icgGraph n D).dist 0 l ≤ p'.length := dist_le p'
      _ = p.length + 1 := Walk.length_concat p hadj
      _ = (icgGraph n D).dist 0 u + 1 := by rw [hp]
      _ ≤ m + 1 := Nat.add_le_add_right hdist 1

private lemma exists_fin_steps_of_walk {n : ℕ} [NeZero n] {D : Set ℕ} :
    ∀ {u v : ZMod n} (p : (icgGraph n D).Walk u v),
      ∃ x : Fin p.length → ℤ,
        u + (∑ i, (x i : ZMod n)) = v ∧ ∀ i, Int.gcd (x i) n ∈ D
  | u, _, Walk.nil => by
    change ∃ x : Fin 0 → ℤ, u + (∑ i : Fin 0, (x i : ZMod n)) = u ∧ ∀ i : Fin 0, Int.gcd (x i) n ∈ D
    exact ⟨Fin.elim0, by simp, fun i ↦ Fin.elim0 i⟩
  | u, v, Walk.cons (v := w) hadj p => by
    obtain ⟨x', hsum', hgcd'⟩ := exists_fin_steps_of_walk p
    let step : ℤ := ((w - u).val : ℤ)
    have hstep : Int.gcd step n ∈ D := by
      have hadj_wu : (icgGraph n D).Adj w u := hadj.symm
      have hg : Nat.gcd (w - u).val n ∈ D := hadj_wu.2
      dsimp only [step]
      rwa [Int.gcd_natCast_natCast]
    change ∃ x : Fin (p.length + 1) → ℤ,
      u + (∑ i : Fin (p.length + 1), (x i : ZMod n)) = v ∧ ∀ i, Int.gcd (x i) n ∈ D
    refine ⟨Fin.cons step x', ?_, ?_⟩
    · rw [Fin.sum_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ]
      have hcast : (step : ZMod n) = w - u := by
        simp [step]
      rw [hcast, ← add_assoc, add_sub_cancel, hsum']
    · intro i
      exact Fin.cases hstep (fun j ↦ hgcd' j) i

/-- Every reachable vertex `l` in `icgGraph n D` admits an integer step representation of exact
length `m = dist 0 l` with `Int.gcd (x i) n ∈ D`. -/
theorem exists_int_steps_eq_dist_of_reachable {n : ℕ} [NeZero n] {D : Set ℕ} {l : ZMod n}
    (hr : (icgGraph n D).Reachable 0 l) :
    ∃ x : Fin ((icgGraph n D).dist 0 l) → ℤ,
      (∑ i, (x i : ZMod n)) = l ∧ ∀ i, Int.gcd (x i) n ∈ D := by
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  obtain ⟨x, hsum, hgcd⟩ := exists_fin_steps_of_walk p
  let e : Fin ((icgGraph n D).dist 0 l) ≃ Fin p.length := finCongr hp.symm
  refine ⟨x ∘ e, ?_, fun i ↦ hgcd (e i)⟩
  have hsum_eq : (∑ i, ((x (e i) : ℤ) : ZMod n)) = ∑ j, (x j : ZMod n) :=
    Fintype.sum_equiv e _ _ fun _ ↦ rfl
  change (∑ i, ((x (e i) : ℤ) : ZMod n)) = l
  rw [hsum_eq]
  simpa using hsum

/-- Equivalence between `dist 0 l ≤ q` in a connected `icgGraph n D` (`n ∉ D`) and existence of at
most `q` integer steps summing to `l` modulo `n` with `Int.gcd (x i) n ∈ D`. -/
theorem dist_zero_le_iff_exists_int_steps {n : ℕ} [NeZero n] {D : Set ℕ} (hnD : n ∉ D)
    (hconn : (icgGraph n D).Connected) (l : ZMod n) (q : ℕ) :
    (icgGraph n D).dist 0 l ≤ q ↔
      ∃ m ≤ q, ∃ x : Fin m → ℤ, (∑ i, (x i : ZMod n)) = l ∧ ∀ i, Int.gcd (x i) n ∈ D := by
  constructor
  · intro hle
    obtain ⟨x, hsum, hgcd⟩ := exists_int_steps_eq_dist_of_reachable (hconn 0 l)
    exact ⟨_, hle, x, hsum, hgcd⟩
  · rintro ⟨m, hm, x, hsum, hgcd⟩
    exact (reachable_and_dist_zero_le_of_int_steps hnD x hsum hgcd).2.trans hm

/-- Lower-bound dual for congruence walks: if no tuple of fewer than `q` valid integer steps sums
to `l` in `ZMod n`, then `q ≤ (icgGraph n D).dist 0 l`. -/
theorem le_dist_zero_of_forall_lt_int_steps {n : ℕ} [NeZero n] {D : Set ℕ}
    (hconn : (icgGraph n D).Connected) {l : ZMod n} {q : ℕ}
    (hno : ∀ m < q, ∀ x : Fin m → ℤ, (∀ i, Int.gcd (x i) n ∈ D) → (∑ i, (x i : ZMod n)) ≠ l) :
    q ≤ (icgGraph n D).dist 0 l := by
  by_contra hlt
  push Not at hlt
  obtain ⟨x, hsum, hgcd⟩ := exists_int_steps_eq_dist_of_reachable (hconn 0 l)
  exact hno _ hlt x hgcd hsum

/-- Connectedness criterion for integral circulant graphs: for `2 ≤ n` and `D ⊆ n.properDivisors`,
`icgGraph n D` is connected if and only if `D.gcd id = 1`. -/
theorem icgGraph_connected_iff_gcd_eq_one {n : ℕ} (hn : 2 ≤ n) [NeZero n] {D : Finset ℕ}
    (hD : D ⊆ n.properDivisors) :
    (icgGraph n (D : Set ℕ)).Connected ↔ D.gcd id = 1 := by
  have hnD : n ∉ (D : Set ℕ) := by
    intro hmem
    exact (Nat.mem_properDivisors.mp (hD hmem)).2.ne rfl
  have hd_dvd_n : ∀ d ∈ D, d ∣ n := fun d hd ↦ (Nat.mem_properDivisors.mp (hD hd)).1
  constructor
  · intro hconn
    obtain ⟨x, hsum, hgcd⟩ := exists_int_steps_eq_dist_of_reachable (hconn 0 1)
    let g : ℕ := D.gcd id
    rcases D.eq_empty_or_nonempty with rfl | ⟨d₀, hd₀⟩
    · exfalso
      have hne01 : (0 : ZMod n) ≠ 1 := by
        let _ : Fact (1 < n) := ⟨by omega⟩
        exact zero_ne_one
      have hm_pos : 0 < (icgGraph n ((∅ : Finset ℕ) : Set ℕ)).dist 0 1 :=
        hconn.pos_dist_of_ne hne01
      have i0 : Fin ((icgGraph n ((∅ : Finset ℕ) : Set ℕ)).dist 0 1) := ⟨0, hm_pos⟩
      have := hgcd i0
      simp at this
    · have hg_dvd_n : (g : ℤ) ∣ (n : ℤ) :=
        Int.natCast_dvd_natCast.mpr ((Finset.gcd_dvd hd₀).trans (hd_dvd_n d₀ hd₀))
      have hg_dvd_x : ∀ i, (g : ℤ) ∣ x i := by
        intro i
        have hgi : g ∣ Int.gcd (x i) n := Finset.gcd_dvd (hgcd i)
        exact (Int.natCast_dvd_natCast.mpr hgi).trans (Int.gcd_dvd_left (x i) n)
      have hg_dvd_sum : (g : ℤ) ∣ ∑ i, x i := Finset.dvd_sum fun i _ ↦ hg_dvd_x i
      have hmod : ((∑ i, x i : ℤ) : ZMod n) = 1 := by simpa using hsum
      have hsub : (n : ℤ) ∣ (∑ i, x i) - 1 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hmod, Int.cast_one, sub_self]
      have hg_one : (g : ℤ) ∣ 1 := by
        have h := dvd_sub hg_dvd_sum (hg_dvd_n.trans hsub)
        simpa using h
      exact Nat.eq_one_of_dvd_one (Int.natCast_dvd_natCast.mp hg_one)
  · intro hgcd
    rw [connected_iff_exists_forall_reachable]
    refine ⟨0, fun l ↦ ?_⟩
    have hadj_d : ∀ d ∈ D, (icgGraph n (D : Set ℕ)).Reachable 0 (d : ZMod n) := by
      intro d hd
      obtain ⟨hd_dvd, _⟩ := Nat.mem_properDivisors.mp (hD hd)
      have hd_gcd : Int.gcd (d : ℤ) n ∈ (D : Set ℕ) := by
        have hge : Int.gcd (d : ℤ) n = d := by
          rw [Int.gcd_natCast_natCast, Nat.gcd_eq_left hd_dvd]
        simpa [hge] using hd
      exact (reachable_and_dist_zero_le_of_int_steps hnD (fun _ : Fin 1 ↦ (d : ℤ)) (by simp)
        (fun _ ↦ hd_gcd)).1
    have hreach_add : ∀ a b : ZMod n,
        (icgGraph n (D : Set ℕ)).Reachable 0 a →
        (icgGraph n (D : Set ℕ)).Reachable 0 b →
        (icgGraph n (D : Set ℕ)).Reachable 0 (a + b) := by
      intro a b ha hb
      let iso : icgGraph n (D : Set ℕ) ≃g icgGraph n (D : Set ℕ) :=
        { toEquiv := Equiv.addLeft a
          map_rel_iff' := by intro x y; simp [icgGraph_adj] }
      obtain ⟨p⟩ := hb
      have hp : (icgGraph n (D : Set ℕ)).Reachable (iso 0) (iso b) := ⟨p.map iso.toHom⟩
      have hp' : (icgGraph n (D : Set ℕ)).Reachable a (a + b) := by
        simpa [iso] using hp
      exact ha.trans hp'
    have hreach_neg : ∀ a : ZMod n,
        (icgGraph n (D : Set ℕ)).Reachable 0 a →
        (icgGraph n (D : Set ℕ)).Reachable 0 (-a) := by
      intro a ha
      let iso : icgGraph n (D : Set ℕ) ≃g icgGraph n (D : Set ℕ) :=
        { toEquiv := Equiv.neg (ZMod n)
          map_rel_iff' := by
            intro x y
            have hsym := adj_comm (icgGraph n (D : Set ℕ)) x y
            simp only [Equiv.neg_apply, icgGraph_adj] at hsym ⊢
            refine ⟨fun ⟨hne, hg⟩ ↦ ?_, fun ⟨hne, hg⟩ ↦ ?_⟩
            · have hsub : -x - -y = y - x := by ring
              rw [hsub] at hg
              exact hsym.mpr ⟨fun h ↦ hne (by rw [h]), hg⟩
            · have hsub : -x - -y = y - x := by ring
              rw [hsub]
              exact ⟨fun h ↦ hne (neg_inj.mp h), (hsym.mp ⟨hne, hg⟩).2⟩ }
      obtain ⟨p⟩ := ha
      have hp : (icgGraph n (D : Set ℕ)).Reachable (iso 0) (iso a) := ⟨p.map iso.toHom⟩
      simpa [iso] using hp
    let R : AddSubgroup (ZMod n) :=
      { carrier := {x : ZMod n | (icgGraph n (D : Set ℕ)).Reachable 0 x}
        zero_mem' := Reachable.refl 0
        add_mem' := fun ha hb ↦ hreach_add _ _ ha hb
        neg_mem' := fun ha ↦ hreach_neg _ ha }
    have hgcd_mem : ∀ S : Finset ℕ, S ⊆ D → ((S.gcd id : ℕ) : ZMod n) ∈ R := by
      intro S
      classical
      refine Finset.induction_on S (fun _ ↦ by simp) fun a T _ ih hsub ↦ ?_
      rw [Finset.gcd_insert]
      let b : ℕ := T.gcd id
      have ha_mem : (a : ZMod n) ∈ R := hadj_d a (hsub (Finset.mem_insert_self a T))
      have hb_mem : (b : ZMod n) ∈ R :=
        ih ((Finset.subset_insert a T).trans hsub)
      have hbez : ((Nat.gcd a b : ℕ) : ℤ) =
          (a : ℤ) * Int.gcdA (a : ℤ) (b : ℤ) + (b : ℤ) * Int.gcdB (a : ℤ) (b : ℤ) := by
        rw [← Int.gcd_natCast_natCast, Int.gcd_eq_gcd_ab]
      have hcast := congrArg (Int.cast : ℤ → ZMod n) hbez
      simp only [Int.cast_natCast, Int.cast_add, Int.cast_mul] at hcast
      change ((Nat.gcd a b : ℕ) : ZMod n) ∈ R
      rw [hcast, mul_comm (a : ZMod n), mul_comm (b : ZMod n), ← zsmul_eq_mul, ← zsmul_eq_mul]
      exact R.add_mem (R.zsmul_mem ha_mem _) (R.zsmul_mem hb_mem _)
    have h1_mem : (1 : ZMod n) ∈ R := by
      simpa [hgcd] using hgcd_mem D subset_rfl
    have hl_mem : (l.val : ZMod n) ∈ R := by
      simpa using R.nsmul_mem h1_mem l.val
    rwa [ZMod.natCast_zmod_val] at hl_mem

end Papers.arxiv_2307_09081
