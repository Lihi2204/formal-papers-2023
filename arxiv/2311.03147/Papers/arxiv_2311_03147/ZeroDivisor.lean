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
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Units

/-!
# Zero-Divisor Graphs: Theorems 7 and 8 (`arXiv:2311.03147v1`)

This module formalizes Section 4 (Theorem 7, `\label{mt:02}`, `lines 1429–1498`) and Section 5
(Theorem 8, `\label{thm:07}`, `lines 1597–1689`) of `arXiv:2311.03147v1` (Alali–Ali–Adnan–Torres,
*Symmetry* 15 (2023), Art. 1911) on `SimpleGraph.zeroDivisorGraph (ZMod n)` and
`unitComplementZeroDivisorGraph n`:

1. **General complete and split-complete-join exact formulas**:
   `completeGraph_localFracMetricDim` establishes `G.localFracMetricDim = |V| / 2` for complete
   graphs with `2 ≤ |V|`, and `splitCompleteJoin_localFracMetricDim` establishes
   `G.localFracMetricDim = (|K| + 1) / 2` for every split-complete-join graph `K ∨ I` with
   `K` nonempty and `I = V \ K` nonempty.
2. **Theorem 7 (`\label{mt:02}`, zero-divisor graphs `G(ℤ_n)`)**:
   * `n = 2p` and base `n = kp` cases (`p ≥ 3` prime): `theorem7_zeroDivisor_two_mul_prime`,
     `zeroDivisorGraph_zmod_mul_primes_localFracMetricDim`, `theorem7_zeroDivisor_four_mul_prime`,
     and `theorem7_zeroDivisor_nine` establish `ldim_f = 1` for distinct primes `p ≠ q`, `n = 4p`,
     and `n = 9` (the complete `n = kp` iff characterization and general `n = p ^ k` for `k ≥ 2`
     are proved in `ZeroDivisorPowers.lean`).
   * Prime square `n = p ^ 2` (`3 ≤ p` prime): `theorem7_zeroDivisor_prime_sq` identifies the
     graph with `K_{p-1}`, yielding `ldim_f = (p - 1) / 2`.
   * Prime cube `n = p ^ 3` (`p` prime): `theorem7_zeroDivisor_prime_cube` applies the
     split-complete-join formula with `K = {x | p ^ 2 ∣ x.val}` (`|K| = p - 1`), yielding the
     exact value `ldim_f(G(ℤ_{p^3})) = p / 2`.
3. **Theorem 8 (`\label{thm:07}`, zero-divisor graphs `G(ℤ_n^*)`)**:
   * `unitComplement_isSplitCompleteJoin` and `unitComplementZeroDivisorGraph_localFracMetricDim`
     show that for every composite `4 ≤ n`, `G(ℤ_n^*)` is a split-complete-join on non-units
     and units with exact value `(n - φ(n)) / 2`.
   * Specializations and sharp bounds: `theorem8_pow_two_exact` and `theorem8_pow_two_bounds`
     (`n = 2 ^ k`, `3 ≤ k`), `theorem8_pow_three_exact` and `theorem8_pow_three_repaired_bounds`
     (`n = 3 ^ k`, `2 ≤ k`, repairing the lower-bound denominator from `3^{k-1} + 1` to
     `2 * 3^{k-1} + 1`), and `theorem8_prime_sq_exact` and `theorem8_prime_sq_bounds` (`n = p ^ 2`).

## Main declarations

* `Papers.arxiv_2311_03147.completeGraph_localFracMetricDim`
* `Papers.arxiv_2311_03147.splitCompleteJoin_localFracMetricDim`
* `Papers.arxiv_2311_03147.completeBipartiteGraph_connected`
* `Papers.arxiv_2311_03147.zeroDivisorGraph_zmod_mul_primes_localFracMetricDim`
* `Papers.arxiv_2311_03147.theorem7_zeroDivisor_two_mul_prime`
* `Papers.arxiv_2311_03147.theorem7_zeroDivisor_four_mul_prime`
* `Papers.arxiv_2311_03147.theorem7_zeroDivisor_nine`
* `Papers.arxiv_2311_03147.theorem7_zeroDivisor_prime_sq`
* `Papers.arxiv_2311_03147.theorem7_zeroDivisor_prime_cube`
* `Papers.arxiv_2311_03147.unitComplement_isSplitCompleteJoin`
* `Papers.arxiv_2311_03147.unitComplementZeroDivisorGraph_localFracMetricDim`
* `Papers.arxiv_2311_03147.theorem8_pow_two_exact`
* `Papers.arxiv_2311_03147.theorem8_pow_two_bounds`
* `Papers.arxiv_2311_03147.theorem8_pow_three_exact`
* `Papers.arxiv_2311_03147.theorem8_pow_three_repaired_bounds`
* `Papers.arxiv_2311_03147.theorem8_prime_sq_exact`
* `Papers.arxiv_2311_03147.theorem8_prime_sq_bounds`

## Source correspondence

* Section 4, Theorem 7 (`lines 1429–1498`):
  `zeroDivisorGraph_zmod_mul_primes_localFracMetricDim`, `theorem7_zeroDivisor_two_mul_prime`,
  `theorem7_zeroDivisor_four_mul_prime`, `theorem7_zeroDivisor_nine`,
  `theorem7_zeroDivisor_prime_sq`, `theorem7_zeroDivisor_prime_cube`.
* Section 5, Theorem 8 (`lines 1597–1689`):
  `unitComplementZeroDivisorGraph_localFracMetricDim`, `theorem8_pow_two_exact`,
  `theorem8_pow_two_bounds`, `theorem8_pow_three_exact`, `theorem8_pow_three_repaired_bounds`,
  `theorem8_prime_sq_exact`, `theorem8_prime_sq_bounds`.

## Formalization notes

* Section 4, Theorem 7 (`lines 1449–1450`): for `n = kp` (`p > 2` prime, `k > 2`),
  `G(ℤ_{kp})` has `ldim_f = 1` iff `k` is a prime `≠ p`, `k = 4`, or `k = p = 3`; coprimality and
  squarefreeness are neither sufficient (`n = 30 = 6 * 5` contains triangle `{6, 10, 15}`) nor
  necessary (`n = 4p` and `n = 9`). For `n = p^k` (`k > 2`), the proof asserts
  `|R{α, β}| = 2` for every edge and `ldim_f(G(ℤ_{p^k})) = (p^{k-1} - 1) / 2`,
  whereas for `p ≥ 3` and `k ≥ 2` the exact value is `(p^{k/2} - 1) / 2` for even `k` and
  `p^{(k-1)/2} / 2` for odd `k` (e.g., `ldim_f = 5 / 2 ≠ 12` at `n = 125`, `12 ≠ 62` at `n = 625`).
* Section 5, Theorem 8 (`line 1608`): for `n = 3^k` (`k ≥ 2`), the lower-bound
  denominator prints `3^{k-1} + 1` instead of `2 * 3^{k-1} + 1`, giving `8 / 4 = 2 > 3 / 2` at
  `k = 2` (`n = 9`).
-/

@[expose] public section

namespace Papers.arxiv_2311_03147

/-! ### 1. Complete graphs and split-complete-join graphs -/

section ExactFamilies

/-- Exact local fractional metric dimension of any complete finite graph with `2 ≤ |V|`:
`G.localFracMetricDim = |V| / 2`. -/
theorem completeGraph_localFracMetricDim {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hcard : 2 ≤ Fintype.card V) (hcomp : ∀ u v : V, u ≠ v → G.Adj u v) :
    G.localFracMetricDim = (Fintype.card V : ℝ) / 2 := by
  classical
  let : Fintype G.edgeSet := Fintype.ofFinite _
  have hne_V : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hconn : G.Connected := SimpleGraph.Connected.mk fun u v ↦
    if h : u = v then h ▸ SimpleGraph.Reachable.refl u else (hcomp u v h).reachable
  have hdist : ∀ u v : V, G.dist u v = if u = v then 0 else 1 := fun u v ↦ by
    by_cases h : u = v
    · subst h; simp
    · simp [h, SimpleGraph.dist_eq_one_iff_adj.mpr (hcomp u v h)]
  have hR : ∀ {u w : V}, u ≠ w → ∀ v : V,
      v ∈ G.localResolvingNeighborhood u w ↔ v = u ∨ v = w := by
    intro u w huw v
    rw [hconn.mem_localResolvingNeighborhood_iff_dist, hdist v u, hdist v w]
    by_cases hvu : v = u <;> by_cases hvw : v = w <;> simp_all
  let ζ : V → ℝ := fun _ ↦ 1 / 2
  have hζ : G.IsLocalResolvingFun ζ := by
    rw [SimpleGraph.isLocalResolvingFun_iff]
    refine ⟨fun _ ↦ by norm_num, fun u w huw ↦ ?_⟩
    have hfin : G.localResolvingFinset s(u, w) = ({u, w} : Finset V) := by
      ext v
      simp [SimpleGraph.mem_localResolvingFinset_iff,
        SimpleGraph.edgeLocalResolvingNeighborhood_mk, hR huw.ne]
    rw [hfin, Finset.sum_pair huw.ne]
    dsimp [ζ]
    norm_num
  have hub : G.localFracMetricDim ≤ (Fintype.card V : ℝ) / 2 := by
    have hle := G.localFracMetricDim_le_of_isLocalResolvingFun hζ
    have hsum : ∑ v : V, ζ v = (Fintype.card V : ℝ) / 2 := by
      dsimp [ζ]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    linarith
  have hresEdge_eq : ∀ v : V,
      G.resolvingEdgeFinset v = Finset.univ.filter fun e : G.edgeSet ↦ v ∈ e.1 := by
    intro v
    ext ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ u w =>
      have huw : u ≠ w := (G.mem_edgeSet.mp hs).ne
      simp [SimpleGraph.mem_resolvingEdgeFinset_iff,
        SimpleGraph.edgeLocalResolvingNeighborhood_mk, hR huw, Sym2.mem_iff]
  have hresDeg : ∀ v : V, (G.resolvingEdgeFinset v).card = Fintype.card V - 1 := by
    intro v
    rw [hresEdge_eq v]
    have hbij : (Finset.univ.erase v).card =
        (Finset.univ.filter fun e : G.edgeSet ↦ v ∈ e.1).card := by
      refine Finset.card_bij
        (fun w hw ↦ (⟨s(v, w), hcomp v w (Ne.symm (Finset.ne_of_mem_erase hw))⟩ : G.edgeSet))
        (fun w hw ↦ ?_) (fun w₁ hw₁ w₂ hw₂ heq ↦ ?_) (fun e he ↦ ?_)
      · simp
      · have hsym : s(v, w₁) = s(v, w₂) := congrArg Subtype.val heq
        rcases Sym2.eq_iff.mp hsym with ⟨_, h⟩ | ⟨hvw, _⟩
        · exact h
        · exact absurd hvw.symm (Finset.ne_of_mem_erase hw₂)
      · rcases e with ⟨s, hs⟩
        induction s using Sym2.ind with
        | _ a b =>
          have hab : G.Adj a b := G.mem_edgeSet.mp hs
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mem_iff] at he
          rcases he with rfl | rfl
          · refine ⟨b, Finset.mem_erase.mpr ⟨hab.ne.symm, Finset.mem_univ _⟩, rfl⟩
          · refine ⟨a, Finset.mem_erase.mpr ⟨hab.ne, Finset.mem_univ _⟩,
              Subtype.ext (Sym2.eq_swap)⟩
    rw [← hbij, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
  have hden_pos : (0 : ℝ) < ((Fintype.card V - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < Fintype.card V - 1)
  let y : G.edgeSet → ℝ := fun _ ↦ 1 / ((Fintype.card V - 1 : ℕ) : ℝ)
  have hy : G.IsLocalResolvingDual y := by
    refine ⟨fun _ ↦ by positivity, fun v ↦ ?_⟩
    dsimp [y]
    rw [Finset.sum_const, nsmul_eq_mul, hresDeg v, mul_one_div, div_self hden_pos.ne']
  have hdouble : Fintype.card V * (Fintype.card V - 1) = 2 * Fintype.card G.edgeSet := by
    have h1 : Fintype.card V * (Fintype.card V - 1) =
        ∑ v : V, (G.resolvingEdgeFinset v).card := by
      simp_rw [hresDeg, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have h2 : ∑ v : V, (G.resolvingEdgeFinset v).card =
        ∑ v : V, ∑ e : G.edgeSet, if v ∈ e.1 then (1 : ℕ) else 0 := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [hresEdge_eq v, Finset.card_filter]
    have h3 : (∑ v : V, ∑ e : G.edgeSet, if v ∈ e.1 then (1 : ℕ) else 0) =
        ∑ e : G.edgeSet, (Finset.univ.filter fun v : V ↦ v ∈ e.1).card := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [Finset.card_filter]
    have h4 : ∀ e : G.edgeSet, (Finset.univ.filter fun v : V ↦ v ∈ e.1).card = 2 := by
      rintro ⟨s, hs⟩
      induction s using Sym2.ind with
      | _ a b =>
        have hne : a ≠ b := (G.mem_edgeSet.mp hs).ne
        have heq : (Finset.univ.filter fun v : V ↦ v ∈ s(a, b)) = ({a, b} : Finset V) := by
          ext v; simp [Sym2.mem_iff]
        rw [heq, Finset.card_pair hne]
    rw [h1, h2, h3]
    simp_rw [h4, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  have hlb_dual := G.le_localFracMetricDim_of_isLocalResolvingDual hy
  have hsum_y : ∑ e : G.edgeSet, y e =
      (Fintype.card G.edgeSet : ℝ) / ((Fintype.card V - 1 : ℕ) : ℝ) := by
    dsimp [y]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div]
  have hdouble_r : (Fintype.card V : ℝ) * ((Fintype.card V - 1 : ℕ) : ℝ) =
      2 * (Fintype.card G.edgeSet : ℝ) := by
    exact_mod_cast hdouble
  have hlb : (Fintype.card V : ℝ) / 2 ≤ G.localFracMetricDim := by
    have hdiv : (Fintype.card V : ℝ) / 2 =
        (Fintype.card G.edgeSet : ℝ) / ((Fintype.card V - 1 : ℕ) : ℝ) := by
      field_simp [hden_pos.ne']
      linarith
    linarith [hlb_dual, hsum_y, hdiv]
  exact le_antisymm hub hlb

/-- Exact local fractional metric dimension of a split-complete-join graph `K ∨ I`, where `K` is
nonempty, `I = V \ K` is nonempty, and `u ~ v ↔ u ≠ v ∧ (u ∈ K ∨ v ∈ K)`:
`G.localFracMetricDim = (|K| + 1) / 2`. -/
theorem splitCompleteJoin_localFracMetricDim {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (K : Finset V) (hI : (Finset.univ \ K).Nonempty) (hK : K.Nonempty)
    (hadj : ∀ u v : V, G.Adj u v ↔ u ≠ v ∧ (u ∈ K ∨ v ∈ K)) :
    G.localFracMetricDim = ((K.card : ℝ) + 1) / 2 := by
  classical
  let : Fintype G.edgeSet := Fintype.ofFinite _
  obtain ⟨u₀, hu₀_mem⟩ := hI
  have hu₀ : u₀ ∉ K := (Finset.mem_sdiff.mp hu₀_mem).2
  obtain ⟨k₀, hk₀⟩ := hK
  have : Nonempty V := ⟨k₀⟩
  have hconn : G.Connected := by
    have hreach_k0 : ∀ x : V, G.Reachable x k₀ := fun x ↦
      if h : x = k₀ then by subst h; exact SimpleGraph.Reachable.refl x
      else ((hadj x k₀).mpr ⟨h, Or.inr hk₀⟩).reachable
    exact SimpleGraph.Connected.mk fun x y ↦ (hreach_k0 x).trans (hreach_k0 y).symm
  have hdist1 : ∀ {x y : V}, x ≠ y → (x ∈ K ∨ y ∈ K) → G.dist x y = 1 := fun hne hmem ↦
    SimpleGraph.dist_eq_one_iff_adj.mpr ((hadj _ _).mpr ⟨hne, hmem⟩)
  have hdist2 : ∀ {x y : V}, x ≠ y → x ∉ K → y ∉ K → G.dist x y = 2 := by
    intro x y hne hx hy
    have hnot : ¬ G.Adj x y := fun h ↦ ((hadj x y).mp h).2.elim hx hy
    have hne1 : G.dist x y ≠ 1 := fun h1 ↦ hnot (SimpleGraph.dist_eq_one_iff_adj.mp h1)
    have hpos : 0 < G.dist x y := hconn.pos_dist_of_ne hne
    let p : G.Walk x y := SimpleGraph.Walk.cons ((hadj x k₀).mpr ⟨fun h ↦ hx (h ▸ hk₀), Or.inr hk₀⟩)
      (SimpleGraph.Walk.cons ((hadj k₀ y).mpr ⟨fun h ↦ hy (h ▸ hk₀), Or.inl hk₀⟩)
        SimpleGraph.Walk.nil)
    have hle2 : G.dist x y ≤ 2 := (SimpleGraph.dist_le p).trans_eq (by simp [p])
    omega
  have hR_KK : ∀ {a b : V}, a ≠ b → a ∈ K → b ∈ K → ∀ v : V,
      v ∈ G.localResolvingNeighborhood a b ↔ v = a ∨ v = b := by
    intro a b hab ha hb v
    rw [hconn.mem_localResolvingNeighborhood_iff_dist]
    by_cases hva : v = a
    · subst hva; simp [hconn.pos_dist_of_ne hab |>.ne]
    · by_cases hvb : v = b
      · subst hvb; simp [hconn.pos_dist_of_ne hab.symm |>.ne']
      · simp [hva, hvb, hdist1 hva (Or.inr ha), hdist1 hvb (Or.inr hb)]
  have hR_IK : ∀ {a b : V}, a ∉ K → b ∈ K → ∀ v : V,
      v ∈ G.localResolvingNeighborhood a b ↔ v ∉ K ∨ v = b := by
    intro a b ha hb v
    have hab : a ≠ b := fun h ↦ ha (h ▸ hb)
    rw [hconn.mem_localResolvingNeighborhood_iff_dist]
    by_cases hvb : v = b
    · subst hvb; simp [hdist1 hab.symm (Or.inl hb), hb]
    · by_cases hva : v = a
      · subst hva; simp [hdist1 hab (Or.inr hb), ha]
      · by_cases hvK : v ∈ K
        · simp [hvK, hvb, hdist1 hva (Or.inl hvK), hdist1 hvb (Or.inl hvK)]
        · simp [hvK, hvb, hdist2 hva hvK ha, hdist1 hvb (Or.inr hb)]
  have hR_KI : ∀ {a b : V}, a ∈ K → b ∉ K → ∀ v : V,
      v ∈ G.localResolvingNeighborhood a b ↔ v ∉ K ∨ v = a := by
    intro a b ha hb v
    rw [SimpleGraph.localResolvingNeighborhood_comm]
    exact hR_IK hb ha v
  let ζ : V → ℝ := fun x ↦ if x ∈ K ∨ x = u₀ then 1 / 2 else 0
  have hζ : G.IsLocalResolvingFun ζ := by
    rw [SimpleGraph.isLocalResolvingFun_iff]
    refine ⟨fun x ↦ by dsimp [ζ]; split_ifs <;> norm_num, fun a b hab ↦ ?_⟩
    obtain ⟨hne, hmem⟩ := (hadj a b).mp hab
    have hsub : ∀ {x y : V}, x ≠ y →
        x ∈ G.localResolvingNeighborhood a b → y ∈ G.localResolvingNeighborhood a b →
        (x ∈ K ∨ x = u₀) → (y ∈ K ∨ y = u₀) →
        (1 : ℝ) ≤ ∑ v ∈ G.localResolvingFinset s(a, b), ζ v := by
      intro x y hxy hxR hyR hxζ hyζ
      have hpair : ({x, y} : Finset V) ⊆ G.localResolvingFinset s(a, b) := by
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rw [SimpleGraph.mem_localResolvingFinset_iff,
          SimpleGraph.edgeLocalResolvingNeighborhood_mk]
        rcases hv with rfl | rfl <;> assumption
      have hsum_pair : (1 : ℝ) ≤ ∑ v ∈ ({x, y} : Finset V), ζ v := by
        rw [Finset.sum_pair hxy]
        dsimp [ζ]
        simp [hxζ, hyζ]
        norm_num
      exact hsum_pair.trans (Finset.sum_le_sum_of_subset_of_nonneg hpair fun v _ _ ↦ by
        dsimp [ζ]; split_ifs <;> norm_num)
    by_cases ha : a ∈ K <;> by_cases hb : b ∈ K
    · exact hsub hne ((hR_KK hne ha hb a).mpr (Or.inl rfl))
        ((hR_KK hne ha hb b).mpr (Or.inr rfl)) (Or.inl ha) (Or.inl hb)
    · have hau₀ : a ≠ u₀ := fun h ↦ hu₀ (h ▸ ha)
      exact hsub hau₀ ((hR_KI ha hb a).mpr (Or.inr rfl)) ((hR_KI ha hb u₀).mpr (Or.inl hu₀))
        (Or.inl ha) (Or.inr rfl)
    · have hbu₀ : b ≠ u₀ := fun h ↦ hu₀ (h ▸ hb)
      exact hsub hbu₀ ((hR_IK ha hb b).mpr (Or.inr rfl)) ((hR_IK ha hb u₀).mpr (Or.inl hu₀))
        (Or.inl hb) (Or.inr rfl)
    · exact absurd hmem (not_or.mpr ⟨ha, hb⟩)
  have hub : G.localFracMetricDim ≤ ((K.card : ℝ) + 1) / 2 := by
    have hle := G.localFracMetricDim_le_of_isLocalResolvingFun hζ
    have hfilt : (Finset.univ.filter fun x : V ↦ x ∈ K ∨ x = u₀) = insert u₀ K := by
      ext x; simp [or_comm]
    have hsum : ∑ x : V, ζ x = ((K.card : ℝ) + 1) / 2 := by
      dsimp [ζ]
      rw [← Finset.sum_filter, hfilt, Finset.sum_const, Finset.card_insert_of_notMem hu₀,
        nsmul_eq_mul]
      push_cast
      ring
    linarith
  let A : Finset V := insert u₀ K
  have hA_card : A.card = K.card + 1 := Finset.card_insert_of_notMem hu₀
  let E_A : Finset G.edgeSet := Finset.univ.filter fun e : G.edgeSet ↦ ∀ x ∈ e.1, x ∈ A
  let inc : V → Finset G.edgeSet := fun v ↦ E_A.filter fun e : G.edgeSet ↦ v ∈ e.1
  have hinc_card : ∀ v ∈ A, (inc v).card = K.card := by
    intro v hvA
    have hbij : (A.erase v).card = (inc v).card := by
      refine Finset.card_bij
        (fun w hw ↦ (⟨s(v, w), (hadj v w).mpr ⟨(Finset.ne_of_mem_erase hw).symm, by
          have hwA : w ∈ A := Finset.mem_of_mem_erase hw
          rcases Finset.mem_insert.mp hvA with rfl | hvK
          · rcases Finset.mem_insert.mp hwA with hwu | hwK
            · exact absurd hwu (Finset.ne_of_mem_erase hw)
            · exact Or.inr hwK
          · exact Or.inl hvK⟩⟩ : G.edgeSet))
        (fun w hw ↦ ?_) (fun w₁ hw₁ w₂ hw₂ heq ↦ ?_) (fun e he ↦ ?_)
      · have hwA : w ∈ A := Finset.mem_of_mem_erase hw
        simp only [inc, E_A, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mem_iff]
        refine ⟨fun x hx ↦ ?_, Or.inl trivial⟩
        rcases hx with rfl | rfl <;> assumption
      · have hsym : s(v, w₁) = s(v, w₂) := congrArg Subtype.val heq
        rcases Sym2.eq_iff.mp hsym with ⟨_, h⟩ | ⟨hvw, _⟩
        · exact h
        · exact absurd hvw.symm (Finset.ne_of_mem_erase hw₂)
      · rcases e with ⟨s, hs⟩
        induction s using Sym2.ind with
        | _ a b =>
          have hab : G.Adj a b := G.mem_edgeSet.mp hs
          simp only [inc, E_A, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mem_iff] at he
          obtain ⟨hmem, hv⟩ := he
          rcases hv with rfl | rfl
          · refine ⟨b, Finset.mem_erase.mpr ⟨hab.ne.symm, hmem b (by simp)⟩, rfl⟩
          · refine ⟨a, Finset.mem_erase.mpr ⟨hab.ne, hmem a (by simp)⟩,
              Subtype.ext Sym2.eq_swap⟩
    rw [← hbij, Finset.card_erase_of_mem hvA, hA_card]
    omega
  have hK_pos : 0 < K.card := Finset.card_pos.mpr ⟨k₀, hk₀⟩
  have hK_rpos : (0 : ℝ) < (K.card : ℝ) := by exact_mod_cast hK_pos
  let y : G.edgeSet → ℝ := fun e ↦ if e ∈ E_A then 1 / (K.card : ℝ) else 0
  have hy : G.IsLocalResolvingDual y := by
    refine ⟨fun e ↦ by dsimp [y]; split_ifs <;> positivity, fun v ↦ ?_⟩
    have hsum_eq : ∑ e ∈ G.resolvingEdgeFinset v, y e =
        (((G.resolvingEdgeFinset v).filter fun e ↦ e ∈ E_A).card : ℝ) / (K.card : ℝ) := by
      dsimp [y]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
    rw [hsum_eq, div_le_one hK_rpos]
    norm_cast
    by_cases hvK : v ∈ K
    · have hsub : (G.resolvingEdgeFinset v).filter (fun e ↦ e ∈ E_A) ⊆ inc v := by
        rintro ⟨s, hs⟩ he
        simp only [Finset.mem_filter, SimpleGraph.mem_resolvingEdgeFinset_iff] at he
        induction s using Sym2.ind with
        | _ a b =>
          have hab : G.Adj a b := G.mem_edgeSet.mp hs
          simp only [SimpleGraph.edgeLocalResolvingNeighborhood_mk] at he
          refine Finset.mem_filter.mpr ⟨he.2, ?_⟩
          by_cases ha : a ∈ K <;> by_cases hb : b ∈ K
          · rcases (hR_KK hab.ne ha hb v).mp he.1 with rfl | rfl <;> simp
          · rcases (hR_KI ha hb v).mp he.1 with hnv | rfl
            · exact absurd hvK hnv
            · simp
          · rcases (hR_IK ha hb v).mp he.1 with hnv | rfl
            · exact absurd hvK hnv
            · simp
          · exact absurd ((hadj a b).mp hab).2 (not_or.mpr ⟨ha, hb⟩)
      exact (Finset.card_le_card hsub).trans_eq (hinc_card v (Finset.mem_insert_of_mem hvK))
    · have hsub : (G.resolvingEdgeFinset v).filter (fun e ↦ e ∈ E_A) ⊆ inc u₀ := by
        rintro ⟨s, hs⟩ he
        simp only [Finset.mem_filter, SimpleGraph.mem_resolvingEdgeFinset_iff] at he
        induction s using Sym2.ind with
        | _ a b =>
          have hab : G.Adj a b := G.mem_edgeSet.mp hs
          simp only [SimpleGraph.edgeLocalResolvingNeighborhood_mk, E_A, Finset.mem_filter,
            Finset.mem_univ, true_and] at he
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.2⟩, ?_⟩
          have haA : a ∈ A := he.2 a (by simp)
          have hbA : b ∈ A := he.2 b (by simp)
          by_cases ha : a ∈ K
          · by_cases hb : b ∈ K
            · rcases (hR_KK hab.ne ha hb v).mp he.1 with rfl | rfl <;>
                exact absurd (by assumption) hvK
            · obtain rfl : b = u₀ := (Finset.mem_insert.mp hbA).resolve_right hb
              simp
          · obtain rfl : a = u₀ := (Finset.mem_insert.mp haA).resolve_right ha
            simp
      exact (Finset.card_le_card hsub).trans_eq (hinc_card u₀ (Finset.mem_insert_self u₀ K))
  have hdouble : (K.card + 1) * K.card = 2 * E_A.card := by
    have h1 : (K.card + 1) * K.card = ∑ v ∈ A, (inc v).card := by
      rw [Finset.sum_congr rfl fun v hv ↦ hinc_card v hv, Finset.sum_const, hA_card, smul_eq_mul]
    have h2 : ∑ v ∈ A, (inc v).card = ∑ v ∈ A, ∑ e ∈ E_A, if v ∈ e.1 then (1 : ℕ) else 0 := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.card_filter]
    have h3 : (∑ v ∈ A, ∑ e ∈ E_A, if v ∈ e.1 then (1 : ℕ) else 0) =
        ∑ e ∈ E_A, (A.filter fun v ↦ v ∈ e.1).card := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [Finset.card_filter]
    have h4 : ∀ e ∈ E_A, (A.filter fun v ↦ v ∈ e.1).card = 2 := by
      rintro ⟨s, hs⟩ he
      induction s using Sym2.ind with
      | _ a b =>
        have hab : G.Adj a b := G.mem_edgeSet.mp hs
        simp only [E_A, Finset.mem_filter, Finset.mem_univ, true_and] at he
        have heq : A.filter (fun v ↦ v ∈ s(a, b)) = ({a, b} : Finset V) := by
          ext v
          simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨by rcases h with rfl | rfl <;> exact he _ (by simp), h⟩⟩
        rw [heq, Finset.card_pair hab.ne]
    rw [h1, h2, h3, Finset.sum_congr rfl h4, Finset.sum_const, smul_eq_mul, mul_comm]
  have hlb_dual := G.le_localFracMetricDim_of_isLocalResolvingDual hy
  have hsum_y : ∑ e : G.edgeSet, y e = (E_A.card : ℝ) / (K.card : ℝ) := by
    dsimp [y]
    rw [← Finset.sum_filter]
    have hfilt : (Finset.univ.filter fun e : G.edgeSet ↦ e ∈ E_A) = E_A := by
      ext e; simp
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  have hdouble_r : ((K.card : ℝ) + 1) * (K.card : ℝ) = 2 * (E_A.card : ℝ) := by
    exact_mod_cast hdouble
  have hlb : ((K.card : ℝ) + 1) / 2 ≤ G.localFracMetricDim := by
    have hdiv : ((K.card : ℝ) + 1) / 2 = (E_A.card : ℝ) / (K.card : ℝ) := by
      field_simp [hK_rpos.ne']
      linarith
    linarith [hlb_dual, hsum_y, hdiv]
  exact le_antisymm hub hlb

end ExactFamilies

/-! ### 2. Section 4 (`\label{mt:02}`, Theorem 7): Zero-divisor graphs `G(ℤ_n)` -/

section TheoremSeven

/-- Canonical `Fintype` instance on `Ring.nonZeroZeroDivisors (ZMod n)` for `n ≠ 0`. -/
abbrev zmodZeroDivisorsFintype (n : ℕ) (hn : n ≠ 0) :
    Fintype (Ring.nonZeroZeroDivisors (ZMod n)) :=
  @Subtype.fintype (ZMod n) _
    (fun x ↦ decidable_of_iff (1 < Nat.gcd x.val n ∧ Nat.gcd x.val n < n)
      (@ZMod.mem_nonZeroZeroDivisors_iff_gcd n ⟨hn⟩).symm)
    (@ZMod.fintype n ⟨hn⟩)

/-- Any complete bipartite graph with both parts nonempty is connected. -/
theorem completeBipartiteGraph_connected {A B : Type*} [Nonempty A] [Nonempty B] :
    (completeBipartiteGraph A B).Connected := by
  let a₀ : A := Classical.arbitrary A
  let b₀ : B := Classical.arbitrary B
  have : Nonempty (A ⊕ B) := ⟨.inl a₀⟩
  refine SimpleGraph.Connected.mk fun x y ↦ ?_
  have hreach : ∀ z : A ⊕ B, (completeBipartiteGraph A B).Reachable (.inl a₀) z := by
    rintro (a | b)
    · exact (SimpleGraph.Adj.reachable (by simp :
        (completeBipartiteGraph A B).Adj (.inl a₀) (.inr b₀))).trans
        (SimpleGraph.Adj.reachable (by simp :
          (completeBipartiteGraph A B).Adj (.inr b₀) (.inl a)))
    · exact SimpleGraph.Adj.reachable (by simp :
        (completeBipartiteGraph A B).Adj (.inl a₀) (.inr b))
  exact (hreach x).symm.trans (hreach y)

/-- **Theorem 7, semiprime case** (`\label{mt:02}`): for distinct primes `p ≠ q`,
`(SimpleGraph.zeroDivisorGraph (ZMod (p * q))).localFracMetricDim = 1`. -/
theorem zeroDivisorGraph_zmod_mul_primes_localFracMetricDim {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    @SimpleGraph.localFracMetricDim _
      (zmodZeroDivisorsFintype (p * q) (mul_ne_zero hp.ne_zero hq.ne_zero))
      (SimpleGraph.zeroDivisorGraph (ZMod (p * q))) = 1 := by
  let : Fintype (Ring.nonZeroZeroDivisors (ZMod (p * q))) :=
    zmodZeroDivisorsFintype (p * q) (mul_ne_zero hp.ne_zero hq.ne_zero)
  let iso := SimpleGraph.zeroDivisorGraphSemiprimeIso hp hq hpq
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have : Nonempty (Fin (q - 1)) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin (p - 1)) := ⟨⟨0, by omega⟩⟩
  have hconn : (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).Connected :=
    iso.connected_iff.mpr completeBipartiteGraph_connected
  have hcard : 2 ≤ Fintype.card (Ring.nonZeroZeroDivisors (ZMod (p * q))) := by
    rw [Fintype.card_congr iso.toEquiv, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega
  exact (lemma1_bipartite_iff hconn hcard).mpr
    (SimpleGraph.zeroDivisorGraph_zmod_mul_primes_isBipartite hp hq hpq)

/-- **Theorem 7, `n = 2p` case** (`\label{mt:02}`, `line 1448`): for any odd prime `p ≥ 3`,
`(SimpleGraph.zeroDivisorGraph (ZMod (2 * p))).localFracMetricDim = 1`. -/
theorem theorem7_zeroDivisor_two_mul_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    @SimpleGraph.localFracMetricDim _
      (zmodZeroDivisorsFintype (2 * p) (mul_ne_zero (by decide) hp.ne_zero))
      (SimpleGraph.zeroDivisorGraph (ZMod (2 * p))) = 1 :=
  zeroDivisorGraph_zmod_mul_primes_localFracMetricDim Nat.prime_two hp (by omega)

/-- **Theorem 7, `n = 4p` case** (`\label{mt:02}`, `line 1449` at `k = 4`): for any odd prime
`p ≥ 3`, `(SimpleGraph.zeroDivisorGraph (ZMod (4 * p))).localFracMetricDim = 1`. -/
theorem theorem7_zeroDivisor_four_mul_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    @SimpleGraph.localFracMetricDim _
      (zmodZeroDivisorsFintype (4 * p) (mul_ne_zero (by decide) hp.ne_zero))
      (SimpleGraph.zeroDivisorGraph (ZMod (4 * p))) = 1 := by
  have : NeZero (4 * p) := ⟨by omega⟩
  let : Fintype (Ring.nonZeroZeroDivisors (ZMod (4 * p))) :=
    zmodZeroDivisorsFintype (4 * p) (mul_ne_zero (by decide) hp.ne_zero)
  let G := SimpleGraph.zeroDivisorGraph (ZMod (4 * p))
  have h2_of_ndvd : ∀ x : Ring.nonZeroZeroDivisors (ZMod (4 * p)),
      ¬ p ∣ x.1.val → 2 ∣ x.1.val := by
    intro x hnp
    obtain ⟨hdvd, hd1, _⟩ := ZMod.mem_proper_divisors_of_zeroDivisor x
    have hcop_p : Nat.Coprime (Nat.gcd x.1.val (4 * p)) p :=
      (hp.coprime_iff_not_dvd.mpr fun h ↦ hnp (h.trans (Nat.gcd_dvd_left _ _))).symm
    have hd4 : Nat.gcd x.1.val (4 * p) ∣ 4 := hcop_p.dvd_of_dvd_mul_right hdvd
    have h2g : 2 ∣ Nat.gcd x.1.val (4 * p) := by
      have hle := Nat.le_of_dvd (by decide) hd4
      rcases (by omega : Nat.gcd x.1.val (4 * p) = 2 ∨ Nat.gcd x.1.val (4 * p) = 3 ∨
          Nat.gcd x.1.val (4 * p) = 4) with h | h | h
      · rw [h]
      · simp [h] at hd4
      · rw [h]; exact ⟨2, rfl⟩
    exact h2g.trans (Nat.gcd_dvd_left _ _)
  have h4lt : 4 < 4 * p := by omega
  have h2plt : 2 * p < 4 * p := by omega
  have hgcd4 : Nat.gcd 4 (4 * p) = 4 := Nat.gcd_eq_left ⟨p, rfl⟩
  have hgcd2p : Nat.gcd (2 * p) (4 * p) = 2 * p := Nat.gcd_eq_left ⟨2, by ring⟩
  let v4 : Ring.nonZeroZeroDivisors (ZMod (4 * p)) :=
    ⟨((4 : ℕ) : ZMod (4 * p)), ZMod.mem_nonZeroZeroDivisors_iff_gcd.mpr
      ⟨by rw [ZMod.val_natCast_of_lt h4lt, hgcd4]; omega,
       by rw [ZMod.val_natCast_of_lt h4lt, hgcd4]; omega⟩⟩
  let v2p : Ring.nonZeroZeroDivisors (ZMod (4 * p)) :=
    ⟨((2 * p : ℕ) : ZMod (4 * p)), ZMod.mem_nonZeroZeroDivisors_iff_gcd.mpr
      ⟨by rw [ZMod.val_natCast_of_lt h2plt, hgcd2p]; omega,
       by rw [ZMod.val_natCast_of_lt h2plt, hgcd2p]; omega⟩⟩
  have hv4_val : v4.1.val = 4 := ZMod.val_natCast_of_lt h4lt
  have hv2p_val : v2p.1.val = 2 * p := ZMod.val_natCast_of_lt h2plt
  have hv4_2p : v4 ≠ v2p := fun h ↦ by
    have := congrArg (fun z : Ring.nonZeroZeroDivisors (ZMod (4 * p)) ↦ z.1.val) h
    rw [hv4_val, hv2p_val] at this; omega
  have hadj4_2p : G.Adj v4 v2p := by
    rw [ZMod.zeroDivisorGraph_adj_iff_dvd_val_mul hv4_2p, hv4_val, hv2p_val]
    exact ⟨2, by ring⟩
  have hreach : ∀ x : Ring.nonZeroZeroDivisors (ZMod (4 * p)), G.Reachable v4 x := by
    intro x
    by_cases hpx : p ∣ x.1.val
    · by_cases hxv4 : x = v4
      · subst hxv4; exact SimpleGraph.Reachable.refl _
      · have hadj : G.Adj v4 x := by
          rw [ZMod.zeroDivisorGraph_adj_iff_dvd_val_mul (Ne.symm hxv4), hv4_val]
          obtain ⟨q, hq⟩ := hpx
          exact ⟨q, by rw [hq]; ring⟩
        exact hadj.reachable
    · have h2x := h2_of_ndvd x hpx
      have hxv2p : x ≠ v2p := fun h ↦ hpx (by rw [h, hv2p_val]; exact dvd_mul_left p 2)
      have hadj : G.Adj v2p x := by
        rw [ZMod.zeroDivisorGraph_adj_iff_dvd_val_mul (Ne.symm hxv2p), hv2p_val]
        obtain ⟨q, hq⟩ := h2x
        exact ⟨q, by rw [hq]; ring⟩
      exact hadj4_2p.reachable.trans hadj.reachable
  have hconn : G.Connected :=
    { nonempty := ⟨v4⟩, preconnected := fun x y ↦ (hreach x).symm.trans (hreach y) }
  have hcard : 2 ≤ Fintype.card (Ring.nonZeroZeroDivisors (ZMod (4 * p))) :=
    Fintype.one_lt_card_iff.mpr ⟨v4, v2p, hv4_2p⟩
  have hbip : G.IsBipartite := by
    refine ⟨SimpleGraph.Coloring.mk
      (fun x : Ring.nonZeroZeroDivisors (ZMod (4 * p)) ↦
        if p ∣ x.1.val then (0 : Fin 2) else 1) ?_⟩
    intro u v huv
    have hdvd := (ZMod.zeroDivisorGraph_adj_iff_dvd_val_mul huv.ne).mp huv
    by_cases hpu : p ∣ u.1.val <;> by_cases hpv : p ∣ v.1.val
    · obtain ⟨a, ha⟩ := hpu
      obtain ⟨b, hb⟩ := hpv
      have hu0 : 0 < u.1.val := Nat.pos_of_ne_zero fun h ↦ u.2.1 ((ZMod.val_eq_zero _).mp h)
      have hv0 : 0 < v.1.val := Nat.pos_of_ne_zero fun h ↦ v.2.1 ((ZMod.val_eq_zero _).mp h)
      have ha0 : 0 < a := Nat.pos_of_ne_zero fun h ↦ by rw [h, mul_zero] at ha; exact hu0.ne' ha
      have hb0 : 0 < b := Nat.pos_of_ne_zero fun h ↦ by rw [h, mul_zero] at hb; exact hv0.ne' hb
      have halt : a < 4 := by nlinarith [ZMod.val_lt u.1]
      have hblt : b < 4 := by nlinarith [ZMod.val_lt v.1]
      have hab : a ≠ b := fun h ↦ huv.ne (Subtype.ext (ZMod.val_injective _ (by rw [ha, hb, h])))
      have h4p : 4 * p ∣ p * (a * b * p) := by
        convert hdvd using 1; rw [ha, hb]; ring
      have h4abp : 4 ∣ a * b * p := (Nat.mul_dvd_mul_iff_right hp.pos).mp (by
        convert h4p using 1; ring)
      have hcop4 : Nat.Coprime 4 p := by
        have h2p : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
        simpa [show (4 : ℕ) = 2 * 2 from rfl] using h2p.mul_left h2p
      have h4ab : 4 ∣ a * b := hcop4.dvd_of_dvd_mul_right h4abp
      rcases (by omega : a = 1 ∨ a = 2 ∨ a = 3) with rfl | rfl | rfl <;>
        rcases (by omega : b = 1 ∨ b = 2 ∨ b = 3) with rfl | rfl | rfl
      · exact absurd h4ab (by decide)
      · exact absurd h4ab (by decide)
      · exact absurd h4ab (by decide)
      · exact absurd h4ab (by decide)
      · exact absurd rfl hab
      · exact absurd h4ab (by decide)
      · exact absurd h4ab (by decide)
      · exact absurd h4ab (by decide)
      · exact absurd h4ab (by decide)
    · simp [hpu, hpv]
    · simp [hpu, hpv]
    · have hp_dvd : p ∣ u.1.val * v.1.val := (dvd_mul_left p 4).trans hdvd
      rcases hp.dvd_mul.mp hp_dvd with h | h <;> contradiction
  exact (lemma1_bipartite_iff hconn hcard).mpr hbip

/-- **Theorem 7, `n = p^2` case** (`\label{mt:02}`, `line 1450` at `k = 2`): for any odd prime
`p ≥ 3`, `(SimpleGraph.zeroDivisorGraph (ZMod (p ^ 2))).localFracMetricDim = (p - 1) / 2`. -/
theorem theorem7_zeroDivisor_prime_sq {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    @SimpleGraph.localFracMetricDim _
      (zmodZeroDivisorsFintype (p ^ 2) (pow_ne_zero 2 hp.ne_zero))
      (SimpleGraph.zeroDivisorGraph (ZMod (p ^ 2))) = ((p - 1 : ℕ) : ℝ) / 2 := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  let : Fintype (Ring.nonZeroZeroDivisors (ZMod (p ^ 2))) :=
    zmodZeroDivisorsFintype (p ^ 2) (pow_ne_zero 2 hp.ne_zero)
  have hp_dvd_of_mem : ∀ x : Ring.nonZeroZeroDivisors (ZMod (p ^ 2)), p ∣ x.1.val := by
    intro x
    obtain ⟨hdvd, hd1, hdlt⟩ := ZMod.mem_proper_divisors_of_zeroDivisor x
    obtain ⟨r, hr_le, hr⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl
    · simp [hr] at hd1
    · rw [pow_one] at hr
      have hdiv := Nat.gcd_dvd_left x.1.val (p ^ 2)
      rwa [hr] at hdiv
    · exact absurd hr hdlt.ne
  let e : Fin (p - 1) ≃ Ring.nonZeroZeroDivisors (ZMod (p ^ 2)) :=
    { toFun := fun i ↦ ⟨((p * (i.val + 1) : ℕ) : ZMod (p ^ 2)), by
        have hlt : p * (i.val + 1) < p ^ 2 := by
          rw [sq]; exact Nat.mul_lt_mul_of_pos_left (by omega) hp.pos
        have hcop : (i.val + 1).Coprime p :=
          (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
        have hgcd : Nat.gcd (p * (i.val + 1)) (p ^ 2) = p := by
          calc Nat.gcd (p * (i.val + 1)) (p ^ 2) = Nat.gcd (p * (i.val + 1)) (p * p) := by rw [sq]
            _ = p * Nat.gcd (i.val + 1) p := Nat.gcd_mul_left p _ _
            _ = p := by rw [hcop.gcd_eq_one, mul_one]
        rw [ZMod.mem_nonZeroZeroDivisors_iff_gcd, ZMod.val_natCast_of_lt hlt, hgcd]
        exact ⟨hp.one_lt, by rw [sq]; exact lt_mul_of_one_lt_right hp.pos hp.one_lt⟩⟩
      invFun := fun x ↦ ⟨x.1.val / p - 1, by
        have hpd : p ∣ x.1.val := hp_dvd_of_mem x
        have hx0 : 0 < x.1.val := Nat.pos_of_ne_zero fun h ↦ x.2.1 ((ZMod.val_eq_zero x.1).mp h)
        have h1 : 1 ≤ x.1.val / p := Nat.div_pos (Nat.le_of_dvd hx0 hpd) hp.pos
        have h2 : x.1.val / p < p :=
          Nat.div_lt_of_lt_mul (by rw [← sq]; exact ZMod.val_lt x.1)
        omega⟩
      left_inv := fun i ↦ by
        ext1
        have hlt : p * (i.val + 1) < p ^ 2 := by
          rw [sq]; exact Nat.mul_lt_mul_of_pos_left (by omega) hp.pos
        change ((p * (i.val + 1) : ℕ) : ZMod (p ^ 2)).val / p - 1 = i.val
        rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_right _ hp.pos]
        omega
      right_inv := fun x ↦ by
        ext1
        have hpd : p ∣ x.1.val := hp_dvd_of_mem x
        have hx0 : 0 < x.1.val := Nat.pos_of_ne_zero fun h ↦ x.2.1 ((ZMod.val_eq_zero x.1).mp h)
        have h1 : 1 ≤ x.1.val / p := Nat.div_pos (Nat.le_of_dvd hx0 hpd) hp.pos
        change ((p * (x.1.val / p - 1 + 1) : ℕ) : ZMod (p ^ 2)) = x.1
        rw [Nat.sub_add_cancel h1, Nat.mul_div_cancel' hpd, ZMod.natCast_zmod_val] }
  have hcard_eq : Fintype.card (Ring.nonZeroZeroDivisors (ZMod (p ^ 2))) = p - 1 := by
    rw [Fintype.card_congr e.symm, Fintype.card_fin]
  have hcard : 2 ≤ Fintype.card (Ring.nonZeroZeroDivisors (ZMod (p ^ 2))) := by omega
  have hcomp : ∀ u v : Ring.nonZeroZeroDivisors (ZMod (p ^ 2)),
      u ≠ v → (SimpleGraph.zeroDivisorGraph (ZMod (p ^ 2))).Adj u v := by
    intro u v huv
    rw [SimpleGraph.zeroDivisorGraph_zmod_prime_pow_adj_iff_le_add hp huv]
    have hu0 : u.1.val ≠ 0 := fun h ↦ u.2.1 ((ZMod.val_eq_zero u.1).mp h)
    have hv0 : v.1.val ≠ 0 := fun h ↦ v.2.1 ((ZMod.val_eq_zero v.1).mp h)
    have hu1 : 1 ≤ u.1.val.factorization p :=
      (hp.dvd_iff_one_le_factorization hu0).mp (hp_dvd_of_mem u)
    have hv1 : 1 ≤ v.1.val.factorization p :=
      (hp.dvd_iff_one_le_factorization hv0).mp (hp_dvd_of_mem v)
    omega
  rw [completeGraph_localFracMetricDim hcard hcomp, hcard_eq]

private lemma localFracMetricDim_zmod_congr {n m : ℕ} (hn : n ≠ 0) (hm : m ≠ 0) (hnm : n = m) :
    @SimpleGraph.localFracMetricDim _ (zmodZeroDivisorsFintype n hn)
      (SimpleGraph.zeroDivisorGraph (ZMod n)) =
    @SimpleGraph.localFracMetricDim _ (zmodZeroDivisorsFintype m hm)
      (SimpleGraph.zeroDivisorGraph (ZMod m)) := by
  subst hnm
  congr 1

/-- **Theorem 7, `n = 9` case** (`\label{mt:02}`, `line 1449` at `k = p = 3`):
`(SimpleGraph.zeroDivisorGraph (ZMod 9)).localFracMetricDim = 1`. -/
theorem theorem7_zeroDivisor_nine :
    @SimpleGraph.localFracMetricDim _ (zmodZeroDivisorsFintype 9 (by decide))
      (SimpleGraph.zeroDivisorGraph (ZMod 9)) = 1 := by
  rw [localFracMetricDim_zmod_congr (by decide) (pow_ne_zero 2 Nat.prime_three.ne_zero)
    (by decide : 9 = 3 ^ 2), theorem7_zeroDivisor_prime_sq Nat.prime_three (by omega)]
  norm_num

/-- **Theorem 7, `n = p^3` case** (`\label{mt:02}`, repaired from `(p^2 - 1) / 2` to `p / 2`):
for every prime `p`, `(SimpleGraph.zeroDivisorGraph (ZMod (p ^ 3))).localFracMetricDim = p / 2`. -/
theorem theorem7_zeroDivisor_prime_cube {p : ℕ} (hp : p.Prime) :
    @SimpleGraph.localFracMetricDim _
      (zmodZeroDivisorsFintype (p ^ 3) (pow_ne_zero 3 hp.ne_zero))
      (SimpleGraph.zeroDivisorGraph (ZMod (p ^ 3))) = (p : ℝ) / 2 := by
  classical
  have : NeZero (p ^ 3) := ⟨pow_ne_zero 3 hp.ne_zero⟩
  let : Fintype (Ring.nonZeroZeroDivisors (ZMod (p ^ 3))) :=
    zmodZeroDivisorsFintype (p ^ 3) (pow_ne_zero 3 hp.ne_zero)
  let K : Finset (Ring.nonZeroZeroDivisors (ZMod (p ^ 3))) :=
    Finset.univ.filter fun x ↦ p ^ 2 ∣ x.1.val
  have hval_ge1 : ∀ x : Ring.nonZeroZeroDivisors (ZMod (p ^ 3)), 1 ≤ x.1.val.factorization p := by
    intro x
    have hx0 : x.1.val ≠ 0 := fun h ↦ x.2.1 ((ZMod.val_eq_zero x.1).mp h)
    obtain ⟨hdvd, hd1, _⟩ := ZMod.mem_proper_divisors_of_zeroDivisor x
    obtain ⟨r, hr_le, hr⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    have hr_pos : 1 ≤ r := by
      by_contra hlt
      have hr0 : r = 0 := by omega
      rw [hr0, pow_zero] at hr
      rw [hr] at hd1
      exact absurd hd1 (by decide)
    have hpd : p ∣ x.1.val := by
      have hp_pr : p ∣ p ^ r := dvd_pow_self p (by omega)
      exact dvd_trans hp_pr (hr ▸ Nat.gcd_dvd_left x.1.val (p ^ 3))
    exact (hp.dvd_iff_one_le_factorization hx0).mp hpd
  have hmem_K_iff : ∀ x : Ring.nonZeroZeroDivisors (ZMod (p ^ 3)),
      x ∈ K ↔ 2 ≤ x.1.val.factorization p := by
    intro x
    have hx0 : x.1.val ≠ 0 := fun h ↦ x.2.1 ((ZMod.val_eq_zero x.1).mp h)
    simp only [K, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hp.pow_dvd_iff_le_factorization hx0
  have hadj : ∀ u v : Ring.nonZeroZeroDivisors (ZMod (p ^ 3)),
      (SimpleGraph.zeroDivisorGraph (ZMod (p ^ 3))).Adj u v ↔ u ≠ v ∧ (u ∈ K ∨ v ∈ K) := by
    intro u v
    constructor
    · intro huv
      have hne : u ≠ v := huv.ne
      refine ⟨hne, ?_⟩
      rw [SimpleGraph.zeroDivisorGraph_zmod_prime_pow_adj_iff_le_add hp hne] at huv
      by_contra hnot
      rcases not_or.mp hnot with ⟨hu, hv⟩
      rw [hmem_K_iff] at hu hv
      omega
    · rintro ⟨hne, hmem⟩
      rw [SimpleGraph.zeroDivisorGraph_zmod_prime_pow_adj_iff_le_add hp hne]
      rcases hmem with hu | hv
      · have := (hmem_K_iff u).mp hu; have := hval_ge1 v; omega
      · have := (hmem_K_iff v).mp hv; have := hval_ge1 u; omega
  have hp2 := hp.two_le
  have hlt_p_p3 : p < p ^ 3 := by
    have : p ^ 3 = p * p ^ 2 := by ring
    nlinarith
  have hlt_p2_p3 : p ^ 2 < p ^ 3 := by
    have : p ^ 3 = p ^ 2 * p := by ring
    nlinarith
  have hlt_1_p2 : 1 < p ^ 2 := by nlinarith
  have hx_p : (p : ZMod (p ^ 3)) ∈ Ring.nonZeroZeroDivisors (ZMod (p ^ 3)) :=
    ZMod.natCast_mem_nonZeroZeroDivisors ⟨p ^ 2, by ring⟩ hp.one_lt hlt_p_p3
  have hx_p2 : ((p ^ 2 : ℕ) : ZMod (p ^ 3)) ∈ Ring.nonZeroZeroDivisors (ZMod (p ^ 3)) :=
    ZMod.natCast_mem_nonZeroZeroDivisors ⟨p, by ring⟩ hlt_1_p2 hlt_p2_p3
  have hI : (Finset.univ \ K).Nonempty := by
    refine ⟨⟨(p : ZMod (p ^ 3)), hx_p⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simp only [K, Finset.mem_filter, Finset.mem_univ, true_and, ZMod.val_natCast_of_lt hlt_p_p3]
    exact Nat.not_dvd_of_pos_of_lt hp.pos (by nlinarith)
  have hK : K.Nonempty := by
    refine ⟨⟨((p ^ 2 : ℕ) : ZMod (p ^ 3)), hx_p2⟩, ?_⟩
    simp only [K, Finset.mem_filter, Finset.mem_univ, true_and, ZMod.val_natCast_of_lt hlt_p2_p3]
    exact dvd_rfl
  let eK : Fin (p - 1) ≃ K :=
    { toFun := fun i ↦ ⟨⟨((p ^ 2 * (i.val + 1) : ℕ) : ZMod (p ^ 3)), by
        have hlt : p ^ 2 * (i.val + 1) < p ^ 3 := by
          have : p ^ 3 = p ^ 2 * p := by ring
          rw [this]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
        have hcop : (i.val + 1).Coprime p :=
          (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
        have hgcd : Nat.gcd (p ^ 2 * (i.val + 1)) (p ^ 3) = p ^ 2 := by
          calc Nat.gcd (p ^ 2 * (i.val + 1)) (p ^ 3)
              = Nat.gcd (p ^ 2 * (i.val + 1)) (p ^ 2 * p) := by rw [show p ^ 3 = p ^ 2 * p by ring]
            _ = p ^ 2 * Nat.gcd (i.val + 1) p := Nat.gcd_mul_left _ _ _
            _ = p ^ 2 := by rw [hcop.gcd_eq_one, mul_one]
        rw [ZMod.mem_nonZeroZeroDivisors_iff_gcd, ZMod.val_natCast_of_lt hlt, hgcd]
        exact ⟨hlt_1_p2, hlt_p2_p3⟩⟩, by
        have hlt : p ^ 2 * (i.val + 1) < p ^ 3 := by
          have : p ^ 3 = p ^ 2 * p := by ring
          rw [this]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
        simp only [K, Finset.mem_filter, Finset.mem_univ, true_and, ZMod.val_natCast_of_lt hlt]
        exact dvd_mul_right _ _⟩
      invFun := fun x ↦ ⟨x.1.1.val / p ^ 2 - 1, by
        have hp2_dvd : p ^ 2 ∣ x.1.1.val := (Finset.mem_filter.mp x.2).2
        have hx0 : 0 < x.1.1.val := Nat.pos_of_ne_zero fun h ↦ x.1.2.1 ((ZMod.val_eq_zero _).mp h)
        have h1 : 1 ≤ x.1.1.val / p ^ 2 := Nat.div_pos (Nat.le_of_dvd hx0 hp2_dvd) (by positivity)
        have h2 : x.1.1.val / p ^ 2 < p := by
          refine Nat.div_lt_of_lt_mul ?_
          rw [← show p ^ 3 = p ^ 2 * p by ring]
          exact ZMod.val_lt x.1.1
        omega⟩
      left_inv := fun i ↦ by
        ext1
        have hlt : p ^ 2 * (i.val + 1) < p ^ 3 := by
          have : p ^ 3 = p ^ 2 * p := by ring
          rw [this]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
        change ((p ^ 2 * (i.val + 1) : ℕ) : ZMod (p ^ 3)).val / p ^ 2 - 1 = i.val
        rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_right _ (by positivity)]
        omega
      right_inv := fun x ↦ by
        ext1; ext1
        have hp2_dvd : p ^ 2 ∣ x.1.1.val := (Finset.mem_filter.mp x.2).2
        have hx0 : 0 < x.1.1.val := Nat.pos_of_ne_zero fun h ↦ x.1.2.1 ((ZMod.val_eq_zero _).mp h)
        have h1 : 1 ≤ x.1.1.val / p ^ 2 := Nat.div_pos (Nat.le_of_dvd hx0 hp2_dvd) (by positivity)
        change ((p ^ 2 * (x.1.1.val / p ^ 2 - 1 + 1) : ℕ) : ZMod (p ^ 3)) = x.1.1
        rw [Nat.sub_add_cancel h1, Nat.mul_div_cancel' hp2_dvd, ZMod.natCast_zmod_val] }
  have hK_card : K.card = p - 1 := by
    simpa using (Fintype.card_congr eK.symm).trans (Fintype.card_fin (p - 1))
  rw [splitCompleteJoin_localFracMetricDim K hI hK hadj, hK_card]
  have hp_cast : ((p - 1 : ℕ) : ℝ) + 1 = (p : ℝ) := by
    exact_mod_cast (by omega : p - 1 + 1 = p)
  rw [hp_cast]

end TheoremSeven

/-! ### 3. Section 5 (`\label{thm:07}`, Theorem 8): Zero-divisor graphs `G(ℤ_n^*)` -/

section TheoremEight

/-- Canonical `Fintype` instance on `{x : ZMod n // x ≠ 0}` for `n ≠ 0`. -/
abbrev zmodNonzeroFintype (n : ℕ) (hn : n ≠ 0) : Fintype {x : ZMod n // x ≠ 0} :=
  @Subtype.fintype (ZMod n) _
    (fun x ↦ @instDecidableNot _ (@ZMod.decidableEq n x 0))
    (@ZMod.fintype n ⟨hn⟩)

private lemma not_prime_of_pow_ge_two {p k : ℕ} (hp : 2 ≤ p) (hk : 2 ≤ k) : ¬ (p ^ k).Prime := by
  intro hpr
  have hdvd : p ∣ p ^ k := dvd_pow_self p (by omega)
  rcases hpr.eq_one_or_self_of_dvd p hdvd with h1 | hself
  · omega
  · have hlt : p < p ^ k := by
      calc p = p ^ 1 := (pow_one p).symm
        _ < p ^ k := Nat.pow_lt_pow_right (by omega) (by omega)
    exact hlt.ne hself

/-- For every composite integer `4 ≤ n`, `unitComplementZeroDivisorGraph n` is a
split-complete-join `K ∨ I` on non-units `K` (`|K| = n - 1 - φ(n)`) and units `I`. -/
theorem unitComplement_isSplitCompleteJoin {n : ℕ} (hn : 4 ≤ n) (hnp : ¬ n.Prime) :
    ∃ K : Finset {x : ZMod n // x ≠ 0},
      (∀ x, x ∈ K ↔ ¬ IsUnit x.1) ∧
      (∃ u : {x : ZMod n // x ≠ 0}, u ∉ K) ∧ K.Nonempty ∧ K.card = n - 1 - n.totient ∧
      ∀ u v : {x : ZMod n // x ≠ 0},
        (unitComplementZeroDivisorGraph n).Adj u v ↔ u ≠ v ∧ (u ∈ K ∨ v ∈ K) := by
  classical
  have : NeZero n := ⟨by omega⟩
  have hnt : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (by omega)
  let K : Finset {x : ZMod n // x ≠ 0} := Finset.univ.filter fun x ↦ ¬ IsUnit x.1
  let U : Finset {x : ZMod n // x ≠ 0} := Finset.univ.filter fun x ↦ IsUnit x.1
  have hmem_K : ∀ x, x ∈ K ↔ ¬ IsUnit x.1 := fun x ↦ by simp [K]
  have hI : ∃ u : {x : ZMod n // x ≠ 0}, u ∉ K := ⟨⟨1, one_ne_zero⟩, by simp [K]⟩
  have hK : K.Nonempty := by
    let d := n.minFac
    have hd_prime : d.Prime := Nat.minFac_prime (by omega)
    have hd_dvd : d ∣ n := Nat.minFac_dvd n
    have hd_lt : d < n := Nat.lt_of_le_of_ne (Nat.minFac_le (by omega)) fun h ↦ hnp (h ▸ hd_prime)
    have hval : ((d : ZMod n)).val = d := ZMod.val_natCast_of_lt hd_lt
    have hd0 : (d : ZMod n) ≠ 0 := fun h ↦ by
      have := congrArg ZMod.val h
      rw [hval, ZMod.val_zero] at this
      exact hd_prime.ne_zero this
    have hd_nu : ¬ IsUnit (d : ZMod n) := by
      rw [ZMod.isUnit_iff_coprime, Nat.coprime_iff_gcd_eq_one, Nat.gcd_eq_left hd_dvd]
      exact hd_prime.ne_one
    exact ⟨⟨(d : ZMod n), hd0⟩, (hmem_K _).mpr hd_nu⟩
  have hdisj : Disjoint K U := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1 h2
  have hunion : K ∪ U = Finset.univ := by
    ext x
    by_cases hx : IsUnit x.1 <;> simp [K, U, hx]
  have hpart : K.card + U.card = Fintype.card {x : ZMod n // x ≠ 0} := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have he_all : {x : ZMod n // x ≠ 0} ≃ (Finset.univ.erase (0 : ZMod n)) :=
    { toFun := fun x ↦ ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩⟩
      invFun := fun x ↦ ⟨x.1, (Finset.mem_erase.mp x.2).1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcard_all : Fintype.card {x : ZMod n // x ≠ 0} = n - 1 := by
    rw [Fintype.card_congr he_all, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ZMod.card n]
  have he_U : (ZMod n)ˣ ≃ U :=
    { toFun := fun u ↦ ⟨⟨u.1, u.ne_zero⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩⟩
      invFun := fun x ↦ (Finset.mem_filter.mp x.2).2.unit
      left_inv := fun _ ↦ Units.ext rfl
      right_inv := fun _ ↦ rfl }
  have hcard_U : U.card = n.totient := by
    simpa using (Fintype.card_congr he_U.symm).trans (ZMod.card_units_eq_totient n)
  have hcard_K : K.card = n - 1 - n.totient := by omega
  have hadj : ∀ u v : {x : ZMod n // x ≠ 0},
      (unitComplementZeroDivisorGraph n).Adj u v ↔ u ≠ v ∧ (u ∈ K ∨ v ∈ K) := by
    intro u v
    rw [unitComplementZeroDivisorGraph_adj_iff_not_isUnit_or, hmem_K u, hmem_K v]
  exact ⟨K, hmem_K, hI, hK, hcard_K, hadj⟩

/-- Exact local fractional metric dimension of `G(ℤ_n^*)` for every composite `4 ≤ n`:
`(unitComplementZeroDivisorGraph n).localFracMetricDim = (n - n.totient) / 2`. -/
theorem unitComplementZeroDivisorGraph_localFracMetricDim {n : ℕ}
    (hn : 4 ≤ n) (hnp : ¬ n.Prime) :
    @SimpleGraph.localFracMetricDim _ (zmodNonzeroFintype n (by omega))
      (unitComplementZeroDivisorGraph n) = ((n - n.totient : ℕ) : ℝ) / 2 := by
  let : Fintype {x : ZMod n // x ≠ 0} := zmodNonzeroFintype n (by omega)
  obtain ⟨K, _, ⟨u₀, hu₀⟩, hK, hcard, hadj⟩ := unitComplement_isSplitCompleteJoin hn hnp
  have hI : (Finset.univ \ K).Nonempty := ⟨u₀, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu₀⟩⟩
  rw [splitCompleteJoin_localFracMetricDim K hI hK hadj, hcard]
  have h1 : 1 ≤ n - 1 - n.totient := hcard ▸ Finset.Nonempty.card_pos hK
  have hcast : ((n - 1 - n.totient : ℕ) : ℝ) + 1 = ((n - n.totient : ℕ) : ℝ) := by
    exact_mod_cast (by omega : n - 1 - n.totient + 1 = n - n.totient)
  rw [hcast]

/-- **Theorem 8, exact value for `n = 2 ^ k`** (`\label{thm:07}`, `line 1606`): for `3 ≤ k`,
`(unitComplementZeroDivisorGraph (2 ^ k)).localFracMetricDim = 2 ^ (k - 2)`. -/
theorem theorem8_pow_two_exact {k : ℕ} (hk : 3 ≤ k) :
    (unitComplementZeroDivisorGraph (2 ^ k)).localFracMetricDim = ((2 ^ (k - 2) : ℕ) : ℝ) := by
  have hn : 4 ≤ 2 ^ k := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hnp : ¬ (2 ^ k).Prime := not_prime_of_pow_ge_two (by norm_num) (by omega)
  have htot : (2 ^ k).totient = 2 ^ (k - 1) := by
    rw [Nat.totient_prime_pow Nat.prime_two (by omega)]
    norm_num
  have hpow1 : 2 ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hpow2 : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
    rw [← pow_succ', show k - 2 + 1 = k - 1 by omega]
  rw [unitComplementZeroDivisorGraph_localFracMetricDim hn hnp, htot]
  have hsub : 2 ^ k - 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by omega
  rw [hsub]
  push_cast
  ring

/-- **Theorem 8, `n = 2 ^ k` bounds** (`\label{thm:07}`, `line 1606`): for `3 ≤ k`,
`(2 ^ k - 1) / (2 ^ (k - 1) + 1) ≤ ldim_f(G(ℤ_{2^k}^*)) ≤ (2 ^ k - 1) / 2`. -/
theorem theorem8_pow_two_bounds {k : ℕ} (hk : 3 ≤ k) :
    ((2 ^ k - 1 : ℕ) : ℝ) / ((2 ^ (k - 1) + 1 : ℕ) : ℝ) ≤
      (unitComplementZeroDivisorGraph (2 ^ k)).localFracMetricDim ∧
    (unitComplementZeroDivisorGraph (2 ^ k)).localFracMetricDim ≤ ((2 ^ k - 1 : ℕ) : ℝ) / 2 := by
  rw [theorem8_pow_two_exact hk]
  set m : ℕ := 2 ^ (k - 2)
  have hm2 : 2 ≤ m := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (k - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpow1 : 2 ^ (k - 1) = 2 * m := by
    dsimp [m]; rw [← pow_succ', show k - 2 + 1 = k - 1 by omega]
  have hpow0 : 2 ^ k = 4 * m := by
    dsimp [m]; rw [show 4 = 2 ^ 2 by norm_num, ← pow_add, show 2 + (k - 2) = k by omega]
  have h1 : 1 ≤ 2 ^ k := by omega
  have hden_pos : (0 : ℝ) < ((2 ^ (k - 1) + 1 : ℕ) : ℝ) := by positivity
  have hcast_num : ((2 ^ k - 1 : ℕ) : ℝ) = 4 * (m : ℝ) - 1 := by
    rw [Nat.cast_sub h1, hpow0]; push_cast; ring
  have hcast_den : ((2 ^ (k - 1) + 1 : ℕ) : ℝ) = 2 * (m : ℝ) + 1 := by
    rw [Nat.cast_add, hpow1]; push_cast; ring
  have hm_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  constructor
  · rw [div_le_iff₀ hden_pos, hcast_num, hcast_den]
    nlinarith
  · rw [hcast_num]
    linarith

/-- **Theorem 8, exact value for `n = 3 ^ k`** (`\label{thm:07}`, `line 1608`): for `2 ≤ k`,
`(unitComplementZeroDivisorGraph (3 ^ k)).localFracMetricDim = 3 ^ (k - 1) / 2`. -/
theorem theorem8_pow_three_exact {k : ℕ} (hk : 2 ≤ k) :
    (unitComplementZeroDivisorGraph (3 ^ k)).localFracMetricDim = ((3 ^ (k - 1) : ℕ) : ℝ) / 2 := by
  have hn : 4 ≤ 3 ^ k := by
    calc 4 ≤ 3 ^ 2 := by norm_num
      _ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hnp : ¬ (3 ^ k).Prime := not_prime_of_pow_ge_two (by norm_num) hk
  have htot : (3 ^ k).totient = 2 * 3 ^ (k - 1) := by
    rw [Nat.totient_prime_pow Nat.prime_three (by omega)]
    norm_num [mul_comm]
  have hpow : 3 ^ k = 3 * 3 ^ (k - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  rw [unitComplementZeroDivisorGraph_localFracMetricDim hn hnp, htot]
  have hsub : 3 ^ k - 2 * 3 ^ (k - 1) = 3 ^ (k - 1) := by omega
  rw [hsub]

/-- **Theorem 8, repaired `n = 3 ^ k` bounds** (`\label{thm:07}`, `line 1608`, denominator repaired
from `3 ^ (k - 1) + 1` to `2 * 3 ^ (k - 1) + 1`): for `2 ≤ k`,
`(3 ^ k - 1) / (2 * 3 ^ (k - 1) + 1) ≤ ldim_f(G(ℤ_{3^k}^*)) ≤ (3 ^ k - 1) / 2`. -/
theorem theorem8_pow_three_repaired_bounds {k : ℕ} (hk : 2 ≤ k) :
    ((3 ^ k - 1 : ℕ) : ℝ) / ((2 * 3 ^ (k - 1) + 1 : ℕ) : ℝ) ≤
      (unitComplementZeroDivisorGraph (3 ^ k)).localFracMetricDim ∧
    (unitComplementZeroDivisorGraph (3 ^ k)).localFracMetricDim ≤ ((3 ^ k - 1 : ℕ) : ℝ) / 2 := by
  rw [theorem8_pow_three_exact hk]
  set m : ℕ := 3 ^ (k - 1)
  have hm3 : 3 ≤ m := by
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpow : 3 ^ k = 3 * m := by
    dsimp [m]; rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have h1 : 1 ≤ 3 ^ k := by omega
  have hden_pos : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by positivity
  have hcast_num : ((3 ^ k - 1 : ℕ) : ℝ) = 3 * (m : ℝ) - 1 := by
    rw [Nat.cast_sub h1, hpow]; push_cast; ring
  have hcast_den : ((2 * m + 1 : ℕ) : ℝ) = 2 * (m : ℝ) + 1 := by push_cast; ring
  have hm_r : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
  constructor
  · rw [div_le_iff₀ hden_pos, hcast_num, hcast_den]
    nlinarith
  · rw [hcast_num]
    linarith

/-- **Theorem 8, exact value for `n = p ^ 2`** (`\label{thm:07}`, `line 1610`): for every prime
`p`, `(unitComplementZeroDivisorGraph (p ^ 2)).localFracMetricDim = p / 2`. -/
theorem theorem8_prime_sq_exact {p : ℕ} (hp : p.Prime) :
    @SimpleGraph.localFracMetricDim _ (zmodNonzeroFintype (p ^ 2) (pow_ne_zero 2 hp.ne_zero))
      (unitComplementZeroDivisorGraph (p ^ 2)) = (p : ℝ) / 2 := by
  have hp2 := hp.two_le
  have hn : 4 ≤ p ^ 2 := by rw [sq]; nlinarith
  have hnp : ¬ (p ^ 2).Prime := not_prime_of_pow_ge_two hp2 (by omega)
  have htot : (p ^ 2).totient = p * (p - 1) := by
    rw [Nat.totient_prime_pow hp (by omega)]
    simp
  have hsub : p ^ 2 - (p ^ 2).totient = p := by
    rw [htot]
    have hmul : p * (p - 1) = p ^ 2 - p := by
      rw [Nat.mul_sub_left_distrib, mul_one, sq]
    have hle : p ≤ p ^ 2 := by rw [sq]; nlinarith
    omega
  rw [unitComplementZeroDivisorGraph_localFracMetricDim hn hnp, hsub]

/-- **Theorem 8, `n = p ^ 2` bounds** (`\label{thm:07}`, `line 1610`): for every prime `p`,
`(p ^ 2 - 1) / (p ^ 2 - p + 1) ≤ ldim_f(G(ℤ_{p^2}^*)) ≤ (p ^ 2 - 1) / 2`. -/
theorem theorem8_prime_sq_bounds {p : ℕ} (hp : p.Prime) :
    ((p ^ 2 - 1 : ℕ) : ℝ) / ((p ^ 2 - p + 1 : ℕ) : ℝ) ≤
      @SimpleGraph.localFracMetricDim _ (zmodNonzeroFintype (p ^ 2) (pow_ne_zero 2 hp.ne_zero))
        (unitComplementZeroDivisorGraph (p ^ 2)) ∧
    @SimpleGraph.localFracMetricDim _ (zmodNonzeroFintype (p ^ 2) (pow_ne_zero 2 hp.ne_zero))
        (unitComplementZeroDivisorGraph (p ^ 2)) ≤ ((p ^ 2 - 1 : ℕ) : ℝ) / 2 := by
  have hp2 := hp.two_le
  rw [theorem8_prime_sq_exact hp]
  have h1 : 1 ≤ p ^ 2 := by rw [sq]; nlinarith
  have hp_sq : p ≤ p ^ 2 := by rw [sq]; nlinarith
  have hden_pos : (0 : ℝ) < ((p ^ 2 - p + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < p ^ 2 - p + 1)
  have hcast_num : ((p ^ 2 - 1 : ℕ) : ℝ) = (p : ℝ) ^ 2 - 1 := by
    rw [Nat.cast_sub h1]; push_cast; ring
  have hcast_den : ((p ^ 2 - p + 1 : ℕ) : ℝ) = (p : ℝ) ^ 2 - (p : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_sub hp_sq]; push_cast; ring
  have hp_r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  constructor
  · rw [div_le_iff₀ hden_pos, hcast_num, hcast_den]
    have hfac : (0 : ℝ) ≤ ((p : ℝ) - 2) * ((p : ℝ) * ((p : ℝ) - 1) - 1) := by
      refine mul_nonneg (by linarith) ?_
      nlinarith
    linarith
  · rw [hcast_num]
    nlinarith

end TheoremEight

end Papers.arxiv_2311_03147
