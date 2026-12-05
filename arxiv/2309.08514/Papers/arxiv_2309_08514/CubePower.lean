module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Deepak Sehrawat, Anil Kumar, and Sweta Ahlawat,
"On the rna number of powers of cycles", arXiv:2309.08514 (v1), https://arxiv.org/abs/2309.08514
(Indian J. Discret. Math. Vol. 10, No. 2, (2024) pp. 93-103). Original paper copyright (c) 2023
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2309_08514.GeneralBounds

/-!
# Exact *rna* Number of Cubes of Cycles $C_n^3$ and Open Conjecture Consequences

This module formalizes Section 3.2 (Theorem 4) and the concluding Conjecture 1 consequences of
Deepak Sehrawat, Anil Kumar, and Sweta Ahlawat, *"On the rna number of powers of cycles"*
(`arXiv:2309.08514v1`; *Indian J. Discret. Math.* 10(2), 93–103, 2024).

For every order $n \ge 8$, the cube $(C_n)^3$ of the $n$-cycle decomposes into the three pairwise
edge-disjoint step-graphs $S(n, 1)$, $S(n, 2)$, and $S(n, 3)$. We establish:

1. **Exact equicut evaluation on the contiguous half-cycle arc**: the $\lfloor n / 2 \rfloor$-vertex
   unit-step arc $\{0, 1, \dots, \lfloor n / 2 \rfloor - 1\}$ has $j$ forward exits in $S(n, j)$ for
   each $j \in \{1, 2, 3\}$, yielding an equicut of size $2 + 4 + 6 = 12$ and proving
   $\sigma^-(C_n^3) \le 12$.
2. **Sharp lower bound across all parity and mod-$3$ divisibility regimes**: for every subset
   $X \subseteq \mathrm{Fin}\,n$ of cardinality $\lfloor n / 2 \rfloor$, we analyze unsplit
   modulo-$2$ cosets (even $n$), unsplit modulo-$3$ cosets ($3 \mid n$, including $n = 9$), and
   $2$-edge cuts in $S(n, 1)$, $S(n, 2)$ (odd $n$), and $S(n, 3)$ ($\gcd(n, 3) = 1$), proving
   $|\partial_{C_n^3}(X)| \ge 12$ and hence $\sigma^-(C_n^3) = 12$ for all $n \ge 8$.
3. **Unified Conjecture 1 consequences and concrete evaluations**: combining the unconditional
   evaluations for $d \in \{1, 2, 3\}$ with `SimpleGraph.CyclePowerRnaConjecture` for $d \ge 4$
   gives $\sigma^-(C_n^d) = d(d + 1)$ for every $1 \le d < \lfloor n / 2 \rfloor$, illustrated by
   concrete intended-domain benchmarks on $C_8^3, C_9^3, C_{10}^3, C_{11}^3, C_{12}^3$ spanning
   every parity and modulo-$3$ residue class of Theorem 4.

## Main declarations

* **Exact *rna* number of $C_n^3$ (Theorem 4)**:
  `SimpleGraph.card_edgeBoundaryFinset_cycleGraph_graphPower_three_stepArc`,
  `SimpleGraph.rnaNumber_cycleGraph_graphPower_three`.
* **Conjecture 1 consequences**:
  `SimpleGraph.CyclePowerRnaConjecture.rnaNumber_eq`,
  `SimpleGraph.rnaNumber_cycleGraph_graphPower_eq_of_conjecture`.
* **Intended-domain concrete benchmarks**:
  `SimpleGraph.rnaNumber_cycleGraph_graphPower_eight_three`,
  `SimpleGraph.rnaNumber_cycleGraph_graphPower_nine_three`,
  `SimpleGraph.rnaNumber_cycleGraph_graphPower_ten_three`,
  `SimpleGraph.rnaNumber_cycleGraph_graphPower_eleven_three`,
  `SimpleGraph.rnaNumber_cycleGraph_graphPower_twelve_three`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2309.08514v1`), Section 3.2 and
Conjecture 1:

* **Section 3.2, Theorem 4** (`\label{Thm: rna no of C_n^3}`, $\sigma^-(C_n^3) = 12$ for
  $n \ge 8$):
  `SimpleGraph.card_edgeBoundaryFinset_cycleGraph_graphPower_three_stepArc`,
  `SimpleGraph.rnaNumber_cycleGraph_graphPower_three`.
* **Section 3.2, Conjecture 1** ($\sigma^-(C_n^d) = d(d + 1)$ for $4 \le d < \lfloor n / 2 \rfloor$,
  defined canonically as `SimpleGraph.CyclePowerRnaConjecture`):
  `SimpleGraph.CyclePowerRnaConjecture.rnaNumber_eq`,
  `SimpleGraph.rnaNumber_cycleGraph_graphPower_eq_of_conjecture`.
* **Concrete intended-domain benchmarks across Cases 1–4 of Theorem 4**:
  `SimpleGraph.rnaNumber_cycleGraph_graphPower_eight_three` ($n = 8$, Case 2),
  `SimpleGraph.rnaNumber_cycleGraph_graphPower_nine_three` ($n = 9$, Case 3),
  `SimpleGraph.rnaNumber_cycleGraph_graphPower_ten_three` ($n = 10$, Case 2),
  `Papers.arxiv_2309_08514.rnaNumber_cycleGraph_graphPower_eleven_three` ($n = 11$, Case 4),
  `Papers.arxiv_2309_08514.rnaNumber_cycleGraph_graphPower_twelve_three` ($n = 12$, Case 1).
-/

@[expose] public section

namespace Papers.arxiv_2309_08514

open SimpleGraph

/-! ### 1. Step-Decomposition and Equicut Upper Bound for $C_n^3$ -/

section CubePowerHelpers

private lemma card_edgeBoundary_cube_eq_add_three {n : ℕ} (hn : 8 ≤ n) (X : Finset (Fin n)) :
    (((cycleGraph n).graphPower 3).edgeBoundaryFinset X).card =
      ((stepGraph n 1).edgeBoundaryFinset X).card +
        ((stepGraph n 2).edgeBoundaryFinset X).card +
        ((stepGraph n 3).edgeBoundaryFinset X).card := by
  rw [card_edgeBoundaryFinset_cycleGraph_graphPower_eq_sum (by omega : 2 * 3 < n)]
  rw [show Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) by decide]
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.sum_pair (by decide : (2 : ℕ) ≠ 3), add_assoc]

private lemma mem_stepArc_one_zero_iff_val_lt {n m : ℕ} [NeZero n] (hm : m ≤ n) (v : Fin n) :
    v ∈ stepArc 1 (0 : Fin n) m ↔ v.val < m := by
  rw [mem_stepArc_iff]
  constructor
  · rintro ⟨t, htm, rfl⟩
    simp only [stepAdvance_def, Fin.val_mk, Fin.val_zero, zero_add, mul_one]
    rwa [Nat.mod_eq_of_lt (by omega)]
  · intro hv
    exact ⟨v.val, hv, Fin.ext (by simp [stepAdvance_def, Nat.mod_eq_of_lt v.isLt])⟩

private lemma card_stepExit_stepArc_one_zero {n j : ℕ} [NeZero n] (hn : 8 ≤ n)
    (hj1 : 1 ≤ j) (hj3 : j ≤ 3) :
    (stepExitFinset n j (by omega) (stepArc 1 (0 : Fin n) (n / 2))).card = j := by
  have hm : n / 2 ≤ n := by omega
  have heq : stepExitFinset n j (by omega) (stepArc 1 (0 : Fin n) (n / 2)) =
      Finset.univ.filter fun v : Fin n ↦ n / 2 - j ≤ v.val ∧ v.val < n / 2 := by
    ext v
    simp only [mem_stepExitFinset_iff, mem_stepArc_one_zero_iff_val_lt hm, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hv_lt, hv_exit⟩
      have hlt_vj : v.val + j < n := by omega
      have hadd : (v + ⟨j, by omega⟩).val = v.val + j := by
        rw [Fin.val_add]; dsimp only; exact Nat.mod_eq_of_lt hlt_vj
      rw [hadd] at hv_exit; omega
    · rintro ⟨hv_ge, hv_lt⟩
      refine ⟨hv_lt, ?_⟩
      have hlt_vj : v.val + j < n := by omega
      have hadd : (v + ⟨j, by omega⟩).val = v.val + j := by
        rw [Fin.val_add]; dsimp only; exact Nat.mod_eq_of_lt hlt_vj
      rw [hadd]; omega
  calc
    (stepExitFinset n j (by omega) (stepArc 1 (0 : Fin n) (n / 2))).card
      = (Finset.univ.filter fun v : Fin n ↦ n / 2 - j ≤ v.val ∧ v.val < n / 2).card := by
        rw [heq]
    _ = (Finset.range j).card := by
        refine Finset.card_bij (fun (v : Fin n) _ ↦ v.val - (n / 2 - j)) ?_ ?_ ?_
        · intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
          exact Finset.mem_range.mpr (by omega)
        · intro v₁ hv₁ v₂ hv₂ h
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
          exact Fin.ext (by omega)
        · intro k hk
          rw [Finset.mem_range] at hk
          refine ⟨⟨n / 2 - j + k, by omega⟩, ?_, by dsimp only; omega⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    _ = j := Finset.card_range j

/-- For `8 ≤ n`, the contiguous half-cycle arc `{0, 1, ..., ⌊n / 2⌋ - 1}` has edge-boundary size
`12` in `(cycleGraph n).graphPower 3`. -/
theorem card_edgeBoundaryFinset_cycleGraph_graphPower_three_stepArc {n : ℕ} [NeZero n]
    (hn : 8 ≤ n) :
    (((cycleGraph n).graphPower 3).edgeBoundaryFinset
      (stepArc 1 (0 : Fin n) (n / 2))).card = 12 := by
  rw [card_edgeBoundary_cube_eq_add_three hn]
  have h1 : ((stepGraph n 1).edgeBoundaryFinset (stepArc 1 (0 : Fin n) (n / 2))).card = 2 := by
    rw [card_edgeBoundaryFinset_stepGraph_eq_two_mul_exits (by omega) (by omega),
      card_stepExit_stepArc_one_zero hn (by omega) (by omega)]
  have h2 : ((stepGraph n 2).edgeBoundaryFinset (stepArc 1 (0 : Fin n) (n / 2))).card = 4 := by
    rw [card_edgeBoundaryFinset_stepGraph_eq_two_mul_exits (by omega) (by omega),
      card_stepExit_stepArc_one_zero hn (by omega) (by omega)]
  have h3 : ((stepGraph n 3).edgeBoundaryFinset (stepArc 1 (0 : Fin n) (n / 2))).card = 6 := by
    rw [card_edgeBoundaryFinset_stepGraph_eq_two_mul_exits (by omega) (by omega),
      card_stepExit_stepArc_one_zero hn (by omega) (by omega)]
  omega

/-! ### 2. Lower-Bound Case Helpers for Equicuts of $C_n^3$ -/

private lemma nat_gcd_two_eq_one_of_odd {n : ℕ} (hodd : n % 2 = 1) : Nat.gcd n 2 = 1 := by
  have hd2 : Nat.gcd n 2 ∣ 2 := Nat.gcd_dvd_right n 2
  have hd1 : Nat.gcd n 2 ∣ n := Nat.gcd_dvd_left n 2
  have hle : Nat.gcd n 2 ≤ 2 := Nat.le_of_dvd (by omega) hd2
  have hpos : 0 < Nat.gcd n 2 := Nat.gcd_pos_of_pos_right n (by omega)
  rcases (show Nat.gcd n 2 = 1 ∨ Nat.gcd n 2 = 2 by omega) with h | h
  · exact h
  · rw [h] at hd1; omega

private lemma nat_gcd_three_eq_one_of_not_dvd {n : ℕ} (hndvd : ¬ 3 ∣ n) : Nat.gcd n 3 = 1 := by
  have hd3 : Nat.gcd n 3 ∣ 3 := Nat.gcd_dvd_right n 3
  have hd1 : Nat.gcd n 3 ∣ n := Nat.gcd_dvd_left n 3
  have hle : Nat.gcd n 3 ≤ 3 := Nat.le_of_dvd (by omega) hd3
  have hpos : 0 < Nat.gcd n 3 := Nat.gcd_pos_of_pos_right n (by omega)
  rcases (show Nat.gcd n 3 = 1 ∨ Nat.gcd n 3 = 2 ∨ Nat.gcd n 3 = 3 by omega) with h | h | h
  · exact h
  · rw [h] at hd3; omega
  · rw [h] at hd1; exact (hndvd hd1).elim

/-- Helper (a): any subset `X` of size `⌊n / 2⌋` with `2` crossing edges in `stepGraph n 1` is a
translate of `stepArc 1 0 (n / 2)` and therefore has `12` crossing edges in `Cₙ³`. -/
private lemma twelve_le_cube_cut_of_step_one_eq_two {n : ℕ} (hn : 8 ≤ n) {X : Finset (Fin n)}
    (hX : X.card = n / 2) (h1 : ((stepGraph n 1).edgeBoundaryFinset X).card = 2) :
    12 ≤ (((cycleGraph n).graphPower 3).edgeBoundaryFinset X).card := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨a, hXa⟩ := exists_eq_stepArc_of_card_edgeBoundaryFinset_stepGraph_eq_two
    (by omega) (by omega) (Nat.gcd_one_right n) h1
  rw [hX, ← stepArc_zero_map_addRight 1 a (n / 2)] at hXa
  rw [hXa, card_edgeBoundaryFinset_cycleGraph_graphPower_map_addRight,
    card_edgeBoundaryFinset_cycleGraph_graphPower_three_stepArc hn]

/-- Helper for `n = 9`: complementing `(cycleGraph 9).graphPower 3` against `stepGraph 9 4` inside
`⊤` shows every `4`-vertex subset of `Fin 9` has at least `12` crossing edges in `C₉³`. -/
private lemma twelve_le_cube_cut_fin_nine {X : Finset (Fin 9)} (hX : X.card = 4) :
    12 ≤ (((cycleGraph 9).graphPower 3).edgeBoundaryFinset X).card := by
  have hpart : (((cycleGraph 9).graphPower 3).edgeBoundaryFinset X) ∪
      ((stepGraph 9 4).edgeBoundaryFinset X) = (⊤ : SimpleGraph (Fin 9)).edgeBoundaryFinset X := by
    ext e
    induction e using Sym2.inductionOn with
    | _ u v =>
      simp only [Finset.mem_union, sym2_mem_edgeBoundaryFinset_iff, cycleGraph_graphPower_adj_iff,
        top_adj, stepGraph_adj_iff_cycleDist_eq (by omega : 1 ≤ 4) (by omega : 2 * 4 < 9)]
      have hle : cycleDist 9 u v ≤ 4 := cycleDist_le_half u v
      refine ⟨fun h ↦ ?_, fun ⟨hne, hcr⟩ ↦ ?_⟩
      · rcases h with ⟨⟨hne, _⟩, hcr⟩ | ⟨h4, hcr⟩
        · exact ⟨hne, hcr⟩
        · exact ⟨fun hrfl ↦ by subst hrfl; simp at h4, hcr⟩
      · by_cases hd : cycleDist 9 u v ≤ 3
        · exact Or.inl ⟨⟨hne, hd⟩, hcr⟩
        · exact Or.inr ⟨by omega, hcr⟩
  have hdisj : Disjoint (((cycleGraph 9).graphPower 3).edgeBoundaryFinset X)
      ((stepGraph 9 4).edgeBoundaryFinset X) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    induction e using Sym2.inductionOn with
    | _ u v =>
      have hd1 := (cycleGraph_graphPower_adj_iff.mp (sym2_mem_edgeBoundaryFinset_iff.mp he1).1).2
      have hd2 := (stepGraph_adj_iff_cycleDist_eq (by omega : 1 ≤ 4) (by omega : 2 * 4 < 9)).mp
        (sym2_mem_edgeBoundaryFinset_iff.mp he2).1
      omega
  have htop : ((⊤ : SimpleGraph (Fin 9)).edgeBoundaryFinset X).card = 20 := by
    rw [card_edgeBoundaryFinset_eq_directedCutCard, directedCutCard_def]
    have hfilt :
        ((X ×ˢ Xᶜ).filter fun p : Fin 9 × Fin 9 ↦ (⊤ : SimpleGraph (Fin 9)).Adj p.1 p.2) =
          X ×ˢ Xᶜ := by
      refine Finset.filter_true_of_mem fun ⟨u, v⟩ hp ↦ ?_
      simp only [Finset.mem_product, Finset.mem_compl] at hp
      exact fun huv : u = v ↦ hp.2 (huv ▸ hp.1)
    rw [hfilt, Finset.card_product, Finset.card_compl, Fintype.card_fin, hX]
  have hstep4 : ((stepGraph 9 4).edgeBoundaryFinset X).card ≤ 8 := by
    rw [card_edgeBoundaryFinset_eq_sum_card_neighborFinset_sdiff]
    have hnb : ∀ v : Fin 9, ((stepGraph 9 4).neighborFinset v \ X).card ≤ 2 := fun v ↦ by
      have hdeg2 : ∀ u : Fin 9, ((stepGraph 9 4).neighborFinset u).card = 2 := by decide
      exact (Finset.card_le_card Finset.sdiff_subset).trans_eq (hdeg2 v)
    calc
      ∑ v ∈ X, ((stepGraph 9 4).neighborFinset v \ X).card
        ≤ ∑ _v ∈ X, 2 := Finset.sum_le_sum fun v _ ↦ hnb v
      _ = 8 := by rw [Finset.sum_const, smul_eq_mul, hX]
  have hsum := Finset.card_union_of_disjoint hdisj
  rw [hpart, htop] at hsum; omega

/-- Helper (b): when `n` is odd (`n ≥ 8`, `n % 2 = 1`) and `X` has size `⌊n / 2⌋` with `2` crossing
edges in `stepGraph n 2`, `X` has at least `12` crossing edges in `Cₙ³`. -/
private lemma twelve_le_cube_cut_of_odd_step_two_eq_two {n : ℕ} (hn : 8 ≤ n) (hodd : n % 2 = 1)
    {X : Finset (Fin n)} (hX : X.card = n / 2)
    (h2 : ((stepGraph n 2).edgeBoundaryFinset X).card = 2) :
    12 ≤ (((cycleGraph n).graphPower 3).edgeBoundaryFinset X).card := by
  by_cases hn9 : n = 9
  · subst hn9
    exact twelve_le_cube_cut_fin_nine (by simpa using hX)
  · have hn11 : 11 ≤ n := by omega
    have : NeZero n := ⟨by omega⟩
    have hcop2 : Nat.gcd n 2 = 1 := nat_gcd_two_eq_one_of_odd hodd
    obtain ⟨a, hXa⟩ := exists_eq_stepArc_of_card_edgeBoundaryFinset_stepGraph_eq_two
      (by omega) (by omega) hcop2 h2
    rw [hX, ← stepArc_zero_map_addRight 2 a (n / 2)] at hXa
    rw [hXa, card_edgeBoundaryFinset_cycleGraph_graphPower_map_addRight]
    set X₀ := stepArc 2 (0 : Fin n) (n / 2)
    rw [card_edgeBoundary_cube_eq_add_three hn]
    have hmem : ∀ v : Fin n, v ∈ X₀ ↔ v.val % 2 = 0 ∧ v.val < 2 * (n / 2) := fun v ↦ by
      rw [mem_stepArc_iff]
      constructor
      · rintro ⟨t, ht, rfl⟩
        simp only [stepAdvance_def, Fin.val_mk, Fin.val_zero, zero_add]
        have hlt_t : t * 2 < n := by omega
        rw [Nat.mod_eq_of_lt hlt_t]; omega
      · rintro ⟨heven, hlt⟩
        refine ⟨v.val / 2, by omega, Fin.ext ?_⟩
        simp only [stepAdvance_def, Fin.val_mk, Fin.val_zero, zero_add]
        have hlt_v : v.val / 2 * 2 < n := by omega
        rw [Nat.mod_eq_of_lt hlt_v]; omega
    have hexit1 : stepExitFinset n 1 (by omega) X₀ = X₀ := by
      ext v
      rw [mem_stepExitFinset_iff, and_iff_left_iff_imp]
      intro hv
      obtain ⟨heven, hlt⟩ := (hmem v).mp hv
      rw [hmem]
      have hlt_v1 : v.val + 1 < n := by omega
      have hadd : (v + ⟨1, by omega⟩).val = v.val + 1 := by
        rw [Fin.val_add]; dsimp only; exact Nat.mod_eq_of_lt hlt_v1
      rw [hadd]; omega
    have hcardX₀ : X₀.card = n / 2 := card_stepArc_of_coprime hcop2 0 (by omega)
    have hS1 : ((stepGraph n 1).edgeBoundaryFinset X₀).card = 2 * (n / 2) := by
      rw [card_edgeBoundaryFinset_stepGraph_eq_two_mul_exits (by omega) (by omega), hexit1, hcardX₀]
    have hS2 : ((stepGraph n 2).edgeBoundaryFinset X₀).card = 2 :=
      card_edgeBoundaryFinset_stepGraph_stepArc (by omega) (by omega) hcop2 (by omega) (by omega) 0
    omega

/-- Branch 1 of Helper (c): `n = 3 * q + 2` (`2 ≤ q`) and `X₀ = stepArc 3 0 (n / 2)`. -/
private lemma twelve_le_cube_cut_stepArc_three_mod_two {q : ℕ} [NeZero (3 * q + 2)] (hq : 2 ≤ q) :
    12 ≤ (((cycleGraph (3 * q + 2)).graphPower 3).edgeBoundaryFinset
      (stepArc 3 (0 : Fin (3 * q + 2)) ((3 * q + 2) / 2))).card := by
  set n := 3 * q + 2 with hn_def
  let X₀ := stepArc 3 (0 : Fin n) (n / 2)
  have hmul3_in : ∀ s (hs : s ≤ q), (⟨3 * s, by omega⟩ : Fin n) ∈ X₀ := fun s hs ↦ by
    rw [mem_stepArc_iff]
    refine ⟨s, by omega, Fin.ext ?_⟩
    simp only [stepAdvance_def, Fin.val_mk, Fin.val_zero, zero_add]
    have hlt_s : s * 3 < n := by omega
    rw [Nat.mod_eq_of_lt hlt_s]; ring
  have hno_mod2 : ∀ v : Fin n, v.val % 3 = 2 → v ∉ X₀ := by
    intro v hv2 hmem
    obtain ⟨t, ht, rfl⟩ := mem_stepArc_iff.mp hmem
    simp only [stepAdvance_def, Fin.val_mk, Fin.val_zero, zero_add] at hv2
    by_cases htq : t ≤ q
    · have hlt_t : t * 3 < n := by omega
      rw [Nat.mod_eq_of_lt hlt_t] at hv2; omega
    · have hsub : (t * 3) % n = t * 3 - n := by
        have hlt_sub : t * 3 - n < n := by omega
        have heq_add : n + (t * 3 - n) = t * 3 := Nat.add_sub_of_le (by omega)
        calc
          (t * 3) % n = (n + (t * 3 - n)) % n := by rw [heq_add]
          _ = (t * 3 - n) % n := Nat.add_mod_left _ _
          _ = t * 3 - n := Nat.mod_eq_of_lt hlt_sub
      rw [hsub] at hv2; omega
  have hlast1_not : (⟨3 * q + 1, by omega⟩ : Fin n) ∉ X₀ := by
    intro hmem
    obtain ⟨t, ht, heq⟩ := mem_stepArc_iff.mp hmem
    have hval := congrArg Fin.val heq
    simp only [stepAdvance_def, Fin.val_mk, Fin.val_zero, zero_add] at hval
    by_cases htq : t ≤ q
    · have hlt_t : t * 3 < n := by omega
      rw [Nat.mod_eq_of_lt hlt_t] at hval; omega
    · have hsub : (t * 3) % n = t * 3 - n := by
        have hlt_sub : t * 3 - n < n := by omega
        have heq_add : n + (t * 3 - n) = t * 3 := Nat.add_sub_of_le (by omega)
        calc
          (t * 3) % n = (n + (t * 3 - n)) % n := by rw [heq_add]
          _ = (t * 3 - n) % n := Nat.add_mod_left _ _
          _ = t * 3 - n := Nat.mod_eq_of_lt hlt_sub
      rw [hsub] at hval; omega
  have hexit2 : q ≤ (stepExitFinset n 2 (by omega) X₀).card := by
    let F₂ := (Finset.range q).attach.image fun s ↦
      (⟨3 * s.1, by have := Finset.mem_range.mp s.2; omega⟩ : Fin n)
    have hsub₂ : F₂ ⊆ stepExitFinset n 2 (by omega) X₀ := by
      intro v hv
      simp only [F₂, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
        Finset.mem_range] at hv
      rcases hv with ⟨s, hs, rfl⟩
      rw [mem_stepExitFinset_iff]
      refine ⟨hmul3_in s (by omega), hno_mod2 _ ?_⟩
      have hlt_s2 : 3 * s + 2 < n := by omega
      rw [Fin.val_add]; dsimp only
      rw [Nat.mod_eq_of_lt hlt_s2]; omega
    have hcard₂ : F₂.card = q := by
      rw [Finset.card_image_of_injective _ fun a b hab ↦
        Subtype.ext (by have := congrArg Fin.val hab; dsimp only at this; omega),
        Finset.card_attach, Finset.card_range]
    calc
      q = F₂.card := hcard₂.symm
      _ ≤ (stepExitFinset n 2 (by omega) X₀).card := Finset.card_le_card hsub₂
  have hexit1 : q + 1 ≤ (stepExitFinset n 1 (by omega) X₀).card := by
    let g : {x // x ∈ Finset.range (q + 1)} → Fin n := fun s ↦
      if hs : s.1 < q then
        if (⟨3 * s.1 + 1, by omega⟩ : Fin n) ∈ X₀ then
          ⟨3 * s.1 + 1, by omega⟩
        else
          ⟨3 * s.1, by omega⟩
      else
        ⟨3 * q, by omega⟩
    have hval_div3 : ∀ s, (g s).val / 3 = s.1 := fun s ↦ by
      have hs_lt := Finset.mem_range.mp s.2
      dsimp only [g]
      split_ifs <;> dsimp only <;> omega
    let F₁ := (Finset.range (q + 1)).attach.image g
    have hsub₁ : F₁ ⊆ stepExitFinset n 1 (by omega) X₀ := by
      intro v hv
      simp only [F₁, g, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
        Finset.mem_range] at hv
      rcases hv with ⟨s, hs, rfl⟩
      rw [mem_stepExitFinset_iff]
      split_ifs with hs1 hin
      · refine ⟨hin, hno_mod2 _ ?_⟩
        have hlt_s2 : (3 * s + 1) + 1 < n := by omega
        rw [Fin.val_add]; dsimp only
        rw [Nat.mod_eq_of_lt hlt_s2]; omega
      · refine ⟨hmul3_in s (by omega), ?_⟩
        have hlt_s1 : 3 * s + 1 < n := by omega
        have heq_add : (⟨3 * s, by omega⟩ : Fin n) + ⟨1, by omega⟩ = ⟨3 * s + 1, by omega⟩ :=
          Fin.ext (by rw [Fin.val_add]; dsimp only; exact Nat.mod_eq_of_lt hlt_s1)
        rwa [heq_add]
      · refine ⟨hmul3_in q le_rfl, ?_⟩
        have hlt_q1 : 3 * q + 1 < n := by omega
        have heq_add : (⟨3 * q, by omega⟩ : Fin n) + ⟨1, by omega⟩ = ⟨3 * q + 1, by omega⟩ :=
          Fin.ext (by rw [Fin.val_add]; dsimp only; exact Nat.mod_eq_of_lt hlt_q1)
        rwa [heq_add]
    have hcard₁ : F₁.card = q + 1 := by
      rw [Finset.card_image_of_injective _ fun a b hab ↦ Subtype.ext (by
        have h := congrArg (fun x : Fin n ↦ x.val / 3) hab
        rwa [hval_div3 a, hval_div3 b] at h),
        Finset.card_attach, Finset.card_range]
    calc
      q + 1 = F₁.card := hcard₁.symm
      _ ≤ (stepExitFinset n 1 (by omega) X₀).card := Finset.card_le_card hsub₁
  have hcop3 : Nat.gcd n 3 = 1 := nat_gcd_three_eq_one_of_not_dvd (by omega)
  change 12 ≤ (((cycleGraph n).graphPower 3).edgeBoundaryFinset X₀).card
  have hS1 : 2 * (q + 1) ≤ ((stepGraph n 1).edgeBoundaryFinset X₀).card := by
    rw [card_edgeBoundaryFinset_stepGraph_eq_two_mul_exits (j := 1) (by omega) (by omega)]
    omega
  have hS2 : 2 * q ≤ ((stepGraph n 2).edgeBoundaryFinset X₀).card := by
    rw [card_edgeBoundaryFinset_stepGraph_eq_two_mul_exits (j := 2) (by omega) (by omega)]
    omega
  have hS3 : ((stepGraph n 3).edgeBoundaryFinset X₀).card = 2 :=
    card_edgeBoundaryFinset_stepGraph_stepArc (j := 3) (by omega) (by omega) hcop3
      (by omega) (by omega) 0
  rw [card_edgeBoundary_cube_eq_add_three (by omega)]
  omega

/-- Branch 2 of Helper (c): `n = 3 * q + 1` (`3 ≤ q`) and `X₀ = stepArc 3 0 (n / 2)`. -/
private lemma twelve_le_cube_cut_stepArc_three_mod_one {q : ℕ} [NeZero (3 * q + 1)] (hq : 3 ≤ q) :
    12 ≤ (((cycleGraph (3 * q + 1)).graphPower 3).edgeBoundaryFinset
      (stepArc 3 (0 : Fin (3 * q + 1)) ((3 * q + 1) / 2))).card := by
  set n := 3 * q + 1 with hn_def
  let X₀ := stepArc 3 (0 : Fin n) (n / 2)
  have hmul3_in : ∀ s (hs : s ≤ q), (⟨3 * s, by omega⟩ : Fin n) ∈ X₀ := fun s hs ↦ by
    rw [mem_stepArc_iff]
    refine ⟨s, by omega, Fin.ext ?_⟩
    simp only [stepAdvance_def, Fin.val_mk, Fin.val_zero, zero_add]
    have hlt_s : s * 3 < n := by omega
    rw [Nat.mod_eq_of_lt hlt_s]; ring
  have hno_mod1 : ∀ v : Fin n, v.val % 3 = 1 → v ∉ X₀ := by
    intro v hv1 hmem
    obtain ⟨t, ht, rfl⟩ := mem_stepArc_iff.mp hmem
    simp only [stepAdvance_def, Fin.val_mk, Fin.val_zero, zero_add] at hv1
    by_cases htq : t ≤ q
    · have hlt_t : t * 3 < n := by omega
      rw [Nat.mod_eq_of_lt hlt_t] at hv1; omega
    · have hsub : (t * 3) % n = t * 3 - n := by
        have hlt_sub : t * 3 - n < n := by omega
        have heq_add : n + (t * 3 - n) = t * 3 := Nat.add_sub_of_le (by omega)
        calc
          (t * 3) % n = (n + (t * 3 - n)) % n := by rw [heq_add]
          _ = (t * 3 - n) % n := Nat.add_mod_left _ _
          _ = t * 3 - n := Nat.mod_eq_of_lt hlt_sub
      rw [hsub] at hv1; omega
  have hexit1 : q ≤ (stepExitFinset n 1 (by omega) X₀).card := by
    let F₁ := (Finset.range q).attach.image fun s ↦
      (⟨3 * s.1, by have := Finset.mem_range.mp s.2; omega⟩ : Fin n)
    have hsub₁ : F₁ ⊆ stepExitFinset n 1 (by omega) X₀ := by
      intro v hv
      simp only [F₁, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
        Finset.mem_range] at hv
      rcases hv with ⟨s, hs, rfl⟩
      rw [mem_stepExitFinset_iff]
      refine ⟨hmul3_in s (by omega), hno_mod1 _ ?_⟩
      have hlt_s1 : 3 * s + 1 < n := by omega
      rw [Fin.val_add]; dsimp only
      rw [Nat.mod_eq_of_lt hlt_s1]; omega
    have hcard₁ : F₁.card = q := by
      rw [Finset.card_image_of_injective _ fun a b hab ↦
        Subtype.ext (by have := congrArg Fin.val hab; dsimp only at this; omega),
        Finset.card_attach, Finset.card_range]
    calc
      q = F₁.card := hcard₁.symm
      _ ≤ (stepExitFinset n 1 (by omega) X₀).card := Finset.card_le_card hsub₁
  have hexit2 : q - 1 ≤ (stepExitFinset n 2 (by omega) X₀).card := by
    let g : {x // x ∈ Finset.range (q - 1)} → Fin n := fun s ↦
      if (⟨3 * s.1 + 2, by have := Finset.mem_range.mp s.2; omega⟩ : Fin n) ∈ X₀ then
        ⟨3 * s.1 + 2, by have := Finset.mem_range.mp s.2; omega⟩
      else
        ⟨3 * s.1, by have := Finset.mem_range.mp s.2; omega⟩
    have hval_div3 : ∀ s, (g s).val / 3 = s.1 := fun s ↦ by
      dsimp only [g]
      split_ifs <;> dsimp only <;> omega
    let F₂ := (Finset.range (q - 1)).attach.image g
    have hsub₂ : F₂ ⊆ stepExitFinset n 2 (by omega) X₀ := by
      intro v hv
      simp only [F₂, g, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
        Finset.mem_range] at hv
      rcases hv with ⟨s, hs, rfl⟩
      rw [mem_stepExitFinset_iff]
      split_ifs with hin
      · refine ⟨hin, hno_mod1 _ ?_⟩
        have hlt_s4 : (3 * s + 2) + 2 < n := by omega
        rw [Fin.val_add]; dsimp only
        rw [Nat.mod_eq_of_lt hlt_s4]; omega
      · refine ⟨hmul3_in s (by omega), ?_⟩
        have hlt_s2 : 3 * s + 2 < n := by omega
        have heq_add : (⟨3 * s, by omega⟩ : Fin n) + ⟨2, by omega⟩ = ⟨3 * s + 2, by omega⟩ :=
          Fin.ext (by rw [Fin.val_add]; dsimp only; exact Nat.mod_eq_of_lt hlt_s2)
        rwa [heq_add]
    have hcard₂ : F₂.card = q - 1 := by
      rw [Finset.card_image_of_injective _ fun a b hab ↦ Subtype.ext (by
        have h := congrArg (fun x : Fin n ↦ x.val / 3) hab
        rwa [hval_div3 a, hval_div3 b] at h),
        Finset.card_attach, Finset.card_range]
    calc
      q - 1 = F₂.card := hcard₂.symm
      _ ≤ (stepExitFinset n 2 (by omega) X₀).card := Finset.card_le_card hsub₂
  have hcop3 : Nat.gcd n 3 = 1 := nat_gcd_three_eq_one_of_not_dvd (by omega)
  change 12 ≤ (((cycleGraph n).graphPower 3).edgeBoundaryFinset X₀).card
  have hS1 : 2 * q ≤ ((stepGraph n 1).edgeBoundaryFinset X₀).card := by
    rw [card_edgeBoundaryFinset_stepGraph_eq_two_mul_exits (j := 1) (by omega) (by omega)]
    omega
  have hS2 : 2 * (q - 1) ≤ ((stepGraph n 2).edgeBoundaryFinset X₀).card := by
    rw [card_edgeBoundaryFinset_stepGraph_eq_two_mul_exits (j := 2) (by omega) (by omega)]
    omega
  have hS3 : ((stepGraph n 3).edgeBoundaryFinset X₀).card = 2 :=
    card_edgeBoundaryFinset_stepGraph_stepArc (j := 3) (by omega) (by omega) hcop3
      (by omega) (by omega) 0
  rw [card_edgeBoundary_cube_eq_add_three (by omega)]
  omega

/-- Helper (c): when `¬ 3 ∣ n`, `n ≥ 8`, `|X| = ⌊n / 2⌋`, and `X` has `2` crossing edges in
`stepGraph n 3`, `X` has at least `12` crossing edges in `Cₙ³`. -/
private lemma twelve_le_cube_cut_of_coprime_three_step_three_eq_two {n : ℕ} (hn : 8 ≤ n)
    (hndvd3 : ¬ 3 ∣ n) {X : Finset (Fin n)} (hX : X.card = n / 2)
    (h3 : ((stepGraph n 3).edgeBoundaryFinset X).card = 2) :
    12 ≤ (((cycleGraph n).graphPower 3).edgeBoundaryFinset X).card := by
  have : NeZero n := ⟨by omega⟩
  have hcop3 : Nat.gcd n 3 = 1 := nat_gcd_three_eq_one_of_not_dvd hndvd3
  obtain ⟨a, hXa⟩ := exists_eq_stepArc_of_card_edgeBoundaryFinset_stepGraph_eq_two
    (by omega) (by omega) hcop3 h3
  rw [hX, ← stepArc_zero_map_addRight 3 a (n / 2)] at hXa
  rw [hXa, card_edgeBoundaryFinset_cycleGraph_graphPower_map_addRight]
  rcases (show n % 3 = 1 ∨ n % 3 = 2 by omega) with hmod | hmod
  · have hq : 3 ≤ n / 3 := by omega
    obtain ⟨q, rfl⟩ : ∃ q, n = 3 * q + 1 := ⟨n / 3, by omega⟩
    exact twelve_le_cube_cut_stepArc_three_mod_one (by omega)
  · have hq : 2 ≤ n / 3 := by omega
    obtain ⟨q, rfl⟩ : ∃ q, n = 3 * q + 2 := ⟨n / 3, by omega⟩
    exact twelve_le_cube_cut_stepArc_three_mod_two (by omega)

/-- Helper (d): when `n` is even (`n ≥ 8`) and `X` of size `n / 2` fails to split one of the two
modulo-`2` cosets, `X` coincides with a single parity coset and has at least `12` crossing edges
in `Cₙ³`. -/
private lemma twelve_le_cube_cut_of_even_unsplit_mod_two {n : ℕ} (hn : 8 ≤ n) (heven : n % 2 = 0)
    {X : Finset (Fin n)} (hX : X.card = n / 2)
    (hunsplit : ¬ ∀ r < 2,
      (X ∩ stepCoset n 2 r).Nonempty ∧ (Xᶜ ∩ stepCoset n 2 r).Nonempty) :
    12 ≤ (((cycleGraph n).graphPower 3).edgeBoundaryFinset X).card := by
  have hg2 : Nat.gcd n 2 = 2 := Nat.gcd_eq_right (Nat.dvd_of_mod_eq_zero heven)
  have hcoset_card : ∀ r < 2, (stepCoset n 2 r).card = n / 2 := fun r hr ↦ by
    rw [← Finset.card_range (n / 2)]
    symm
    refine Finset.card_bij (fun (k : ℕ) hk ↦
      (⟨2 * k + r, by have := Finset.mem_range.mp hk; omega⟩ : Fin n)) ?_ ?_ ?_
    · intro k _
      simp only [mem_stepCoset_iff, hg2]
      omega
    · intro k₁ _ k₂ _ h
      have hval := congrArg Fin.val h
      dsimp only at hval; omega
    · intro v hv
      rw [mem_stepCoset_iff, hg2] at hv
      exact ⟨v.val / 2, Finset.mem_range.mpr (by omega), Fin.ext (by dsimp only; omega)⟩
  push Not at hunsplit
  obtain ⟨r₀, hr₀, hcases⟩ := hunsplit
  have hX_coset : ∃ r < 2, X = stepCoset n 2 r := by
    by_cases hne1 : (X ∩ stepCoset n 2 r₀).Nonempty
    · have hempty2 : Xᶜ ∩ stepCoset n 2 r₀ = ∅ := hcases hne1
      have hsub : stepCoset n 2 r₀ ⊆ X := fun v hv ↦ by
        by_contra hvX
        have hmem : v ∈ Xᶜ ∩ stepCoset n 2 r₀ :=
          Finset.mem_inter.mpr ⟨Finset.mem_compl.mpr hvX, hv⟩
        rw [hempty2] at hmem
        exact Finset.notMem_empty v hmem
      exact ⟨r₀, hr₀, (Finset.eq_of_subset_of_card_le hsub (by rw [hX, hcoset_card r₀ hr₀])).symm⟩
    · have hempty1 : X ∩ stepCoset n 2 r₀ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne1
      let r₁ := 1 - r₀
      have hr₁ : r₁ < 2 := by omega
      have hsub : X ⊆ stepCoset n 2 r₁ := fun v hv ↦ by
        rw [mem_stepCoset_iff, hg2]
        have hvnot : v ∉ stepCoset n 2 r₀ := fun hmem ↦ by
          have : v ∈ X ∩ stepCoset n 2 r₀ := Finset.mem_inter.mpr ⟨hv, hmem⟩
          rw [hempty1] at this
          exact Finset.notMem_empty v this
        rw [mem_stepCoset_iff, hg2] at hvnot; omega
      exact ⟨r₁, hr₁, Finset.eq_of_subset_of_card_le hsub (by rw [hX, hcoset_card r₁ hr₁])⟩
  obtain ⟨r, hr, rfl⟩ := hX_coset
  have hexit_odd : ∀ j (hj : j < n), j % 2 = 1 →
      stepExitFinset n j hj (stepCoset n 2 r) = stepCoset n 2 r := fun j hj hodd ↦ by
    ext v
    rw [mem_stepExitFinset_iff, and_iff_left_iff_imp]
    intro hv
    rw [mem_stepCoset_iff, hg2] at hv ⊢
    rw [Fin.val_add, Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero heven)]
    dsimp only; omega
  rw [card_edgeBoundary_cube_eq_add_three hn]
  have hS1 : ((stepGraph n 1).edgeBoundaryFinset (stepCoset n 2 r)).card = n := by
    rw [card_edgeBoundaryFinset_stepGraph_eq_two_mul_exits (by omega) (by omega),
      hexit_odd 1 (by omega) rfl, hcoset_card r hr]; omega
  have hS3 : ((stepGraph n 3).edgeBoundaryFinset (stepCoset n 2 r)).card = n := by
    rw [card_edgeBoundaryFinset_stepGraph_eq_two_mul_exits (by omega) (by omega),
      hexit_odd 3 (by omega) rfl, hcoset_card r hr]; omega
  omega

/-- Helper (e): when `3 ∣ n`, `12 ≤ n`, and `X` of size `⌊n / 2⌋` fails to split one of the three
modulo-`3` cosets, every vertex on the side disjoint from that coset has at least `2` neighbors in
it inside `Cₙ³`, yielding at least `12` crossing edges. -/
private lemma twelve_le_cube_cut_of_dvd_three_unsplit {n : ℕ} (hn : 12 ≤ n) (hdvd3 : 3 ∣ n)
    {X : Finset (Fin n)} (hX : X.card = n / 2)
    (hunsplit : ¬ ∀ r < 3,
      (X ∩ stepCoset n 3 r).Nonempty ∧ (Xᶜ ∩ stepCoset n 3 r).Nonempty) :
    12 ≤ (((cycleGraph n).graphPower 3).edgeBoundaryFinset X).card := by
  have : NeZero n := ⟨by omega⟩
  have hg3 : Nat.gcd n 3 = 3 := Nat.gcd_eq_right hdvd3
  suffices hdisj_side : ∀ (Y : Finset (Fin n)) (r : ℕ), r < 3 → 6 ≤ Y.card →
      Y ∩ stepCoset n 3 r = ∅ →
      12 ≤ (((cycleGraph n).graphPower 3).edgeBoundaryFinset Y).card by
    push Not at hunsplit
    obtain ⟨r, hr, hcases⟩ := hunsplit
    by_cases hne1 : (X ∩ stepCoset n 3 r).Nonempty
    · rw [← edgeBoundaryFinset_compl]
      refine hdisj_side Xᶜ r hr ?_ (hcases hne1)
      rw [Finset.card_compl, Fintype.card_fin, hX]; omega
    · exact hdisj_side X r hr (by omega) (Finset.not_nonempty_iff_eq_empty.mp hne1)
  intro Y r hr hYcard hYempty
  rw [card_edgeBoundaryFinset_eq_directedCutCard, directedCutCard_def]
  let nb : Fin n → Bool → Fin n := fun v b ↦
    match b with
    | false => if (v.val + 1) % 3 = r then v + ⟨1, by omega⟩ else v - ⟨1, by omega⟩
    | true => if (v.val + 1) % 3 = r then v - ⟨2, by omega⟩ else v + ⟨2, by omega⟩
  have hnb_ne : ∀ v : Fin n, nb v false ≠ nb v true := fun v heq ↦ by
    dsimp only [nb] at heq
    split_ifs at heq with hmod
    · have h1 : v + (⟨1, by omega⟩ + ⟨2, by omega⟩) = v + 0 := by
        rw [← add_assoc, heq, sub_add_cancel, add_zero]
      have hval := congrArg Fin.val (add_left_cancel h1)
      rw [Fin.val_add, Fin.val_zero] at hval
      dsimp only at hval
      rw [Nat.mod_eq_of_lt (by omega)] at hval; omega
    · have h1 : v + (⟨2, by omega⟩ + ⟨1, by omega⟩) = v + 0 := by
        rw [← add_assoc, ← heq, sub_add_cancel, add_zero]
      have hval := congrArg Fin.val (add_left_cancel h1)
      rw [Fin.val_add, Fin.val_zero] at hval
      dsimp only at hval
      rw [Nat.mod_eq_of_lt (by omega)] at hval; omega
  have hnb_mem : ∀ v ∈ Y, ∀ b : Bool,
      ((cycleGraph n).graphPower 3).Adj v (nb v b) ∧ nb v b ∈ stepCoset n 3 r := by
    intro v hvY b
    have hv_not : v.val % 3 ≠ r := fun hmod ↦ by
      have : v ∈ Y ∩ stepCoset n 3 r :=
        Finset.mem_inter.mpr ⟨hvY, by simp [mem_stepCoset_iff, hg3, hmod]⟩
      rw [hYempty] at this
      exact Finset.notMem_empty v this
    rw [cycleGraph_graphPower_adj_iff, mem_stepCoset_iff, hg3]
    cases b
    · dsimp only [nb]
      split_ifs with hmod
      · refine ⟨⟨fun h ↦ ?_, ?_⟩, ?_⟩
        · have hs : (⟨1, by omega⟩ : Fin n) = 0 := by simp at h
          exact absurd (congrArg Fin.val hs) (by simp)
        · rw [cycleDist_def, add_sub_cancel_left]
          exact (min_le_left _ _).trans (by dsimp only; omega)
        · rw [Fin.val_add, Nat.mod_mod_of_dvd _ hdvd3]
          dsimp only; exact hmod
      · refine ⟨⟨fun h ↦ ?_, ?_⟩, ?_⟩
        · have h' := congrArg (· + (⟨1, by omega⟩ : Fin n)) h
          simp only [sub_add_cancel] at h'
          have hs : (⟨1, by omega⟩ : Fin n) = 0 := by simp at h'
          exact absurd (congrArg Fin.val hs) (by simp)
        · rw [cycleDist_def, sub_sub_cancel]
          exact (min_le_right _ _).trans (by dsimp only; omega)
        · by_cases hv0 : v.val = 0
          · have hv_eq : v = 0 := Fin.ext hv0
            subst hv_eq
            rw [zero_sub, Fin.val_neg]
            split_ifs with h10
            · exact absurd (congrArg Fin.val h10) (by simp)
            · dsimp only; omega
          · have hle1 : (⟨1, by omega⟩ : Fin n) ≤ v := Fin.le_iff_val_le_val.mpr (by dsimp; omega)
            rw [Fin.sub_val_of_le hle1]
            dsimp only; omega
    · dsimp only [nb]
      split_ifs with hmod
      · refine ⟨⟨fun h ↦ ?_, ?_⟩, ?_⟩
        · have h' := congrArg (· + (⟨2, by omega⟩ : Fin n)) h
          simp only [sub_add_cancel] at h'
          have hs : (⟨2, by omega⟩ : Fin n) = 0 := by simp at h'
          exact absurd (congrArg Fin.val hs) (by simp)
        · rw [cycleDist_def, sub_sub_cancel]
          exact (min_le_right _ _).trans (by dsimp only; omega)
        · by_cases hv2 : v.val < 2
          · have hlt2 : v < ⟨2, by omega⟩ := Fin.lt_def.mpr hv2
            have hcoe := Fin.coe_sub_iff_lt.mpr hlt2
            dsimp only at hcoe ⊢; omega
          · have hle2 : (⟨2, by omega⟩ : Fin n) ≤ v := Fin.le_iff_val_le_val.mpr (by dsimp; omega)
            rw [Fin.sub_val_of_le hle2]
            dsimp only; omega
      · refine ⟨⟨fun h ↦ ?_, ?_⟩, ?_⟩
        · have hs : (⟨2, by omega⟩ : Fin n) = 0 := by simp at h
          exact absurd (congrArg Fin.val hs) (by simp)
        · rw [cycleDist_def, add_sub_cancel_left]
          exact (min_le_left _ _).trans (by dsimp only; omega)
        · rw [Fin.val_add, Nat.mod_mod_of_dvd _ hdvd3]
          dsimp only; omega
  let P := (Y ×ˢ (Finset.univ : Finset Bool)).image fun q ↦ (q.1, nb q.1 q.2)
  have hP_sub : P ⊆ (Y ×ˢ Yᶜ).filter fun p ↦ ((cycleGraph n).graphPower 3).Adj p.1 p.2 := by
    intro p hp
    simp only [P, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true,
      Prod.exists] at hp
    rcases hp with ⟨v, b, hvY, rfl⟩
    obtain ⟨hadj, hcos⟩ := hnb_mem v hvY b
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hvY, Finset.mem_compl.mpr fun hmem ↦ ?_⟩,
      hadj⟩
    have : nb v b ∈ Y ∩ stepCoset n 3 r := Finset.mem_inter.mpr ⟨hmem, hcos⟩
    rw [hYempty] at this
    exact Finset.notMem_empty _ this
  have hP_card : P.card = 2 * Y.card := by
    rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_univ, Fintype.card_bool,
      mul_comm]
    rintro ⟨v₁, b₁⟩ _ ⟨v₂, b₂⟩ _ h
    injection h with hv hb
    subst hv
    refine Prod.ext rfl ?_
    cases b₁ <;> cases b₂
    · rfl
    · exact (hnb_ne v₁ hb).elim
    · exact (hnb_ne v₁ hb.symm).elim
    · rfl
  calc
    12 ≤ 2 * Y.card := by omega
    _ = P.card := hP_card.symm
    _ ≤ ((Y ×ˢ Yᶜ).filter fun p ↦ ((cycleGraph n).graphPower 3).Adj p.1 p.2).card :=
        Finset.card_le_card hP_sub

end CubePowerHelpers

/-! ### 3. Main Theorem: Exact *rna* Number of $C_n^3$ (Theorem 4) -/

/-- For every `n ≥ 8`, the *rna* number of the cube `(cycleGraph n).graphPower 3` of the `n`-cycle
is `12`. -/
theorem rnaNumber_cycleGraph_graphPower_three {n : ℕ} (hn : 8 ≤ n) :
    ((cycleGraph n).graphPower 3).rnaNumber = 12 := by
  have : NeZero n := ⟨by omega⟩
  refine le_antisymm ?_ ?_
  · have hcard : (stepArc 1 (0 : Fin n) (n / 2)).card = Fintype.card (Fin n) / 2 := by
      rw [Fintype.card_fin]
      exact card_stepArc_of_coprime (Nat.gcd_one_right n) 0 (by omega)
    exact (rnaNumber_le_card_edgeBoundaryFinset ((cycleGraph n).graphPower 3) hcard).trans_eq
      (card_edgeBoundaryFinset_cycleGraph_graphPower_three_stepArc hn)
  · rw [le_rnaNumber_iff]
    intro X hX
    rw [Fintype.card_fin] at hX
    have hX_ne : X.Nonempty := Finset.card_pos.mp (by omega)
    have hXc_ne : Xᶜ.Nonempty :=
      Finset.card_pos.mp (by rw [Finset.card_compl, Fintype.card_fin]; omega)
    by_cases hdvd3 : 3 ∣ n
    · by_cases hn9 : n = 9
      · subst hn9
        exact twelve_le_cube_cut_fin_nine (by simpa using hX)
      · have hn12 : 12 ≤ n := by omega
        have hg3 : Nat.gcd n 3 = 3 := Nat.gcd_eq_right hdvd3
        by_cases hsplit3 : ∀ r < 3,
            (X ∩ stepCoset n 3 r).Nonempty ∧ (Xᶜ ∩ stepCoset n 3 r).Nonempty
        · have hS3 : 6 ≤ ((stepGraph n 3).edgeBoundaryFinset X).card := by
            have h := two_mul_gcd_le_card_edgeBoundaryFinset_stepGraph (n := n) (j := 3)
              (by omega) (by omega) (X := X) (by simpa [hg3] using hsplit3)
            simpa [hg3] using h
          by_cases heven : n % 2 = 0
          · -- Case 1: n even and 3 ∣ n (n ≥ 12)
            by_cases hsplit2 : ∀ r < 2,
                (X ∩ stepCoset n 2 r).Nonempty ∧ (Xᶜ ∩ stepCoset n 2 r).Nonempty
            · have hg2 : Nat.gcd n 2 = 2 := Nat.gcd_eq_right (Nat.dvd_of_mod_eq_zero heven)
              have hS2 : 4 ≤ ((stepGraph n 2).edgeBoundaryFinset X).card := by
                have h := two_mul_gcd_le_card_edgeBoundaryFinset_stepGraph (n := n) (j := 2)
                  (by omega) (by omega) (X := X) (by simpa [hg2] using hsplit2)
                simpa [hg2] using h
              have hS1 : 2 ≤ ((stepGraph n 1).edgeBoundaryFinset X).card :=
                two_le_card_edgeBoundaryFinset_stepGraph_of_coprime (by omega) (by omega)
                  (Nat.gcd_one_right n) hX_ne hXc_ne
              rw [card_edgeBoundary_cube_eq_add_three hn]; omega
            · exact twelve_le_cube_cut_of_even_unsplit_mod_two hn heven hX hsplit2
          · -- Case 3: n odd and 3 ∣ n (n ≥ 15)
            have hodd : n % 2 = 1 := by omega
            have hcop2 : Nat.gcd n 2 = 1 := nat_gcd_two_eq_one_of_odd hodd
            have hS2 : 2 ≤ ((stepGraph n 2).edgeBoundaryFinset X).card :=
              two_le_card_edgeBoundaryFinset_stepGraph_of_coprime (by omega) (by omega)
                hcop2 hX_ne hXc_ne
            by_cases h1 : ((stepGraph n 1).edgeBoundaryFinset X).card = 2
            · exact twelve_le_cube_cut_of_step_one_eq_two hn hX h1
            · have hS1 : 4 ≤ ((stepGraph n 1).edgeBoundaryFinset X).card :=
                four_le_card_edgeBoundaryFinset_stepGraph_of_ne_two (by omega) (by omega)
                  (Nat.gcd_one_right n) hX_ne hXc_ne h1
              rw [card_edgeBoundary_cube_eq_add_three hn]; omega
        · exact twelve_le_cube_cut_of_dvd_three_unsplit hn12 hdvd3 hX hsplit3
    · have hcop3 : Nat.gcd n 3 = 1 := nat_gcd_three_eq_one_of_not_dvd hdvd3
      by_cases heven : n % 2 = 0
      · -- Case 2: n even and ¬ 3 ∣ n (n ≥ 8)
        by_cases hsplit2 : ∀ r < 2,
            (X ∩ stepCoset n 2 r).Nonempty ∧ (Xᶜ ∩ stepCoset n 2 r).Nonempty
        · have hg2 : Nat.gcd n 2 = 2 := Nat.gcd_eq_right (Nat.dvd_of_mod_eq_zero heven)
          have hS2 : 4 ≤ ((stepGraph n 2).edgeBoundaryFinset X).card := by
            have h := two_mul_gcd_le_card_edgeBoundaryFinset_stepGraph (n := n) (j := 2)
              (by omega) (by omega) (X := X) (by simpa [hg2] using hsplit2)
            simpa [hg2] using h
          by_cases h1 : ((stepGraph n 1).edgeBoundaryFinset X).card = 2
          · exact twelve_le_cube_cut_of_step_one_eq_two hn hX h1
          · by_cases h3 : ((stepGraph n 3).edgeBoundaryFinset X).card = 2
            · exact twelve_le_cube_cut_of_coprime_three_step_three_eq_two hn hdvd3 hX h3
            · have hS1 : 4 ≤ ((stepGraph n 1).edgeBoundaryFinset X).card :=
                four_le_card_edgeBoundaryFinset_stepGraph_of_ne_two (by omega) (by omega)
                  (Nat.gcd_one_right n) hX_ne hXc_ne h1
              have hS3 : 4 ≤ ((stepGraph n 3).edgeBoundaryFinset X).card :=
                four_le_card_edgeBoundaryFinset_stepGraph_of_ne_two (by omega) (by omega)
                  hcop3 hX_ne hXc_ne h3
              rw [card_edgeBoundary_cube_eq_add_three hn]; omega
        · exact twelve_le_cube_cut_of_even_unsplit_mod_two hn heven hX hsplit2
      · -- Case 4: n odd and ¬ 3 ∣ n (n ≥ 11)
        have hodd : n % 2 = 1 := by omega
        have hcop2 : Nat.gcd n 2 = 1 := nat_gcd_two_eq_one_of_odd hodd
        by_cases h1 : ((stepGraph n 1).edgeBoundaryFinset X).card = 2
        · exact twelve_le_cube_cut_of_step_one_eq_two hn hX h1
        · by_cases h2 : ((stepGraph n 2).edgeBoundaryFinset X).card = 2
          · exact twelve_le_cube_cut_of_odd_step_two_eq_two hn hodd hX h2
          · by_cases h3 : ((stepGraph n 3).edgeBoundaryFinset X).card = 2
            · exact twelve_le_cube_cut_of_coprime_three_step_three_eq_two hn hdvd3 hX h3
            · have hS1 : 4 ≤ ((stepGraph n 1).edgeBoundaryFinset X).card :=
                four_le_card_edgeBoundaryFinset_stepGraph_of_ne_two (by omega) (by omega)
                  (Nat.gcd_one_right n) hX_ne hXc_ne h1
              have hS2 : 4 ≤ ((stepGraph n 2).edgeBoundaryFinset X).card :=
                four_le_card_edgeBoundaryFinset_stepGraph_of_ne_two (by omega) (by omega)
                  hcop2 hX_ne hXc_ne h2
              have hS3 : 4 ≤ ((stepGraph n 3).edgeBoundaryFinset X).card :=
                four_le_card_edgeBoundaryFinset_stepGraph_of_ne_two (by omega) (by omega)
                  hcop3 hX_ne hXc_ne h3
              rw [card_edgeBoundary_cube_eq_add_three hn]; omega

/-! ### 4. Conjecture 1 Consequences and Intended-Domain Concrete Benchmarks -/

section ConjectureAndBenchmarks

private lemma rnaNumber_eq_of_graph_eq {V : Type*} [Fintype V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (h : G = H) : G.rnaNumber = H.rnaNumber := by
  subst h
  congr 1

/-- Direct projection of `SimpleGraph.CyclePowerRnaConjecture`: under `CyclePowerRnaConjecture`,
`((cycleGraph n).graphPower d).rnaNumber = d * (d + 1)` whenever `4 ≤ d < n / 2`. -/
theorem CyclePowerRnaConjecture.rnaNumber_eq {n d : ℕ} (h : CyclePowerRnaConjecture)
    (hd : 4 ≤ d) (hdn : d < n / 2) :
    ((cycleGraph n).graphPower d).rnaNumber = d * (d + 1) :=
  h hd hdn

/-- Unified conditional evaluation of `((cycleGraph n).graphPower d).rnaNumber` across all
non-complete exponents `1 ≤ d < n / 2`: assuming `SimpleGraph.CyclePowerRnaConjecture` for `d ≥ 4`
and combining with the unconditional evaluations at `d ∈ {1, 2, 3}`, one has
`((cycleGraph n).graphPower d).rnaNumber = d * (d + 1)`. -/
theorem rnaNumber_cycleGraph_graphPower_eq_of_conjecture {n d : ℕ}
    (h : CyclePowerRnaConjecture) (hd1 : 1 ≤ d) (hdn : d < n / 2) :
    ((cycleGraph n).graphPower d).rnaNumber = d * (d + 1) := by
  rcases (show d = 1 ∨ d = 2 ∨ d = 3 ∨ 4 ≤ d by omega) with rfl | rfl | rfl | hd4
  · rw [rnaNumber_eq_of_graph_eq (graphPower_one (cycleGraph n)), rnaNumber_cycleGraph (by omega)]
  · exact rnaNumber_cycleGraph_graphPower_two (by omega)
  · exact rnaNumber_cycleGraph_graphPower_three (by omega)
  · exact CyclePowerRnaConjecture.rnaNumber_eq h hd4 hdn

/-- Benchmark evaluation (`n = 8`, even and `3 ∤ n`): `σ⁻(C₈³) = 12`. -/
theorem rnaNumber_cycleGraph_graphPower_eight_three :
    ((cycleGraph 8).graphPower 3).rnaNumber = 12 :=
  rnaNumber_cycleGraph_graphPower_three (by omega)

/-- Benchmark evaluation (`n = 9`, odd and `3 ∣ n`): `σ⁻(C₉³) = 12`. -/
theorem rnaNumber_cycleGraph_graphPower_nine_three :
    ((cycleGraph 9).graphPower 3).rnaNumber = 12 :=
  rnaNumber_cycleGraph_graphPower_three (by omega)

/-- Benchmark evaluation (`n = 10`, even and `n ≡ 1 [MOD 3]`): `σ⁻(C₁₀³) = 12`. -/
theorem rnaNumber_cycleGraph_graphPower_ten_three :
    ((cycleGraph 10).graphPower 3).rnaNumber = 12 :=
  rnaNumber_cycleGraph_graphPower_three (by omega)

/-- Benchmark evaluation (`n = 11`, odd and `3 ∤ n`): `σ⁻(C₁₁³) = 12`. -/
theorem rnaNumber_cycleGraph_graphPower_eleven_three :
    ((cycleGraph 11).graphPower 3).rnaNumber = 12 :=
  rnaNumber_cycleGraph_graphPower_three (by omega)

/-- Benchmark evaluation (`n = 12`, even and `6 ∣ n`): `σ⁻(C₁₂³) = 12`. -/
theorem rnaNumber_cycleGraph_graphPower_twelve_three :
    ((cycleGraph 12).graphPower 3).rnaNumber = 12 :=
  rnaNumber_cycleGraph_graphPower_three (by omega)

end ConjectureAndBenchmarks

end Papers.arxiv_2309_08514
