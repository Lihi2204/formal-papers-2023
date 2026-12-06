module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ghurumuruhan Ganesan, "Weighted Domination and Colouring in Random Graphs", arXiv:2301.05385 (v1),
https://arxiv.org/abs/2301.05385. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2301_05385.CombinatorialLemmas

/-!
# Verbatim Real-Weight Average Bound on the Weighted Colouring Number

This module establishes the verbatim constant-`2` average-weight bound of Lemma 5(b)
(`main.tex:679–684`, Eq. (4.8)) for **arbitrary real edge weights** `1 ≤ w(e) ≤ K`:
$$\chi_w(G) \le 2 \sqrt{2 K \sum_{e \in E(G)} w(e)} = 2 \sqrt{2 m K \mu},$$
where $m = |E(G)|$ and $\mu = m^{-1} \sum_{e \in E(G)} w(e)$, complementing the discrete-weight and
greedy bounds in `Papers.arxiv_2301_05385.CombinatorialLemmas`.

The proof splits into four regimes over `K`:
- `K ≤ 2`: direct `2 * (χ(G) - 1)` bound combined with $\binom{\chi(G)}{2} \le m$;
- `K > 3`: ceiling rounding `W(e) = ⌈w(e)⌉₊` satisfies `⌈K⌉₊ ≤ (4/3) K` and `2 W(e) - 1 ≤ 3 w(e)`,
  combined with a degeneracy-core weighted coloring bound `χ_W(G) ≤ √(2 K' ∑ (2 W(e) - 1))`;
- `9 / 4 ≤ K ≤ 3`: direct `3 * (χ(G) - 1) ≤ 3 √(2 m) ≤ 2 √(2 K S)`;
- `2 < K < 9 / 4`: either the count $m_3$ of edges with weight $> 2$ is at least $m / 8$ (giving
  `S ≥ (9/8) m`), or averaging over permutations of an optimal `χ(G)`-coloring isolates a
  permutation with at most $2 m_3 / \chi(G)$ adjacently placed heavy edges, which are separated out.

## Main declarations

- `SimpleGraph.weightedColoringNumber_le_two_mul_sqrt_two_mul_sum_of_le_two`
- `SimpleGraph.weightedColoringNumber_le_two_mul_sqrt_two_mul_sum`
- `SimpleGraph.weightedColoringNumber_le_two_mul_sqrt_two_mul_card_mul_avg`
- `SimpleGraph.weightedColoringNumber_le_three_mul_sqrt_two_mul_sum`
- `SimpleGraph.weightedColoringNumber_le_four_mul_sqrt_two_mul_sum`

## Source correspondence

Corresponds to `main.tex`, Section 4, Lemma 5(b), Eq. (4.8) (lines 679–684).
-/

public section

open scoped Finset

namespace Papers.arxiv_2301_05385

namespace SimpleGraph

open _root_.SimpleGraph

section WeightedColoringRealBounds

variable {V : Type*}

private lemma abs_sub_natCast_eq_natAbs (a b : ℕ) :
    |(a : ℝ) - (b : ℝ)| = (Int.natAbs ((a : ℤ) - (b : ℤ)) : ℝ) := by
  have hcast : (a : ℝ) - (b : ℝ) = (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) := by push_cast; rfl
  rw [hcast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

private lemma natAbs_sub_comm (a b : ℤ) : (a - b).natAbs = (b - a).natAbs := by omega

private lemma card_filter_natAbs_sub_lt_le (S : Finset ℕ) (a d : ℕ) :
    #(S.filter fun c : ℕ ↦ Int.natAbs ((c : ℤ) - (a : ℤ)) < d) ≤ 2 * d - 1 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · rw [← Finset.card_range (2 * d - 1)]
    refine Finset.card_le_card_of_injOn
      (fun c : ℕ ↦ ((c : ℤ) - (a : ℤ) + ((d : ℤ) - 1)).toNat) ?_ ?_
    · intro c hc
      have hlt : Int.natAbs ((c : ℤ) - (a : ℤ)) < d :=
        (Finset.mem_filter.mp (Finset.mem_coe.mp hc)).2
      rw [Finset.mem_coe, Finset.mem_range]
      dsimp only
      omega
    · intro c₁ hc₁ c₂ hc₂ heq
      have hlt₁ : Int.natAbs ((c₁ : ℤ) - (a : ℤ)) < d :=
        (Finset.mem_filter.mp (Finset.mem_coe.mp hc₁)).2
      have hlt₂ : Int.natAbs ((c₂ : ℤ) - (a : ℤ)) < d :=
        (Finset.mem_filter.mp (Finset.mem_coe.mp hc₂)).2
      dsimp only at heq
      omega

/-- Verbatim constant-`2` probabilistic-form bound on `SimpleGraph.weightedColoringNumber` for
arbitrary real edge weights `1 ≤ w e ≤ K` whenever `K ≤ 2`:
`χ_w(G) ≤ 2 * √(2 * K * ∑_{e ∈ E(G)} w(e))`. -/
theorem weightedColoringNumber_le_two_mul_sqrt_two_mul_sum_of_le_two [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w : Sym2 V → ℝ} {K : ℝ} (hK2 : K ≤ 2)
    (hw : ∀ e ∈ G.edgeSet, 1 ≤ w e ∧ w e ≤ K) :
    (weightedColoringNumber G w : ℝ) ≤
      2 * Real.sqrt (2 * K * ∑ e ∈ G.edgeFinset, w e) := by
  rcases G.edgeFinset.eq_empty_or_nonempty with hempty | ⟨e₀, he₀⟩
  · rw [weightedColoringNumber_eq_zero_of_edgeFinset_empty hempty, Nat.cast_zero]
    positivity
  · have hK1 : 1 ≤ K := (hw e₀ (G.mem_edgeFinset.mp he₀)).1.trans
      (hw e₀ (G.mem_edgeFinset.mp he₀)).2
    have hmul : weightedColoringNumber G w ≤ 2 * (G.chromaticNumber.toNat - 1) :=
      weightedColoringNumber_le_mul_chromaticNumber_sub_one G 2 fun e he ↦
        (hw e he).2.trans hK2
    have hchoose : (G.chromaticNumber.toNat - 1) ^ 2 ≤ 2 * #G.edgeFinset := by
      have hch := chromaticNumber_choose_two_le_card_edgeFinset G
      rw [Nat.choose_two_right] at hch
      have heven : 2 ∣ G.chromaticNumber.toNat * (G.chromaticNumber.toNat - 1) :=
        (Nat.even_mul_pred_self G.chromaticNumber.toNat).two_dvd
      have hdiv : G.chromaticNumber.toNat * (G.chromaticNumber.toNat - 1) =
          2 * (G.chromaticNumber.toNat * (G.chromaticNumber.toNat - 1) / 2) :=
        (Nat.mul_div_cancel' heven).symm
      have hr : (G.chromaticNumber.toNat - 1) ^ 2 ≤
          G.chromaticNumber.toNat * (G.chromaticNumber.toNat - 1) := by
        nlinarith [Nat.sub_le G.chromaticNumber.toNat 1]
      omega
    have hchi_le : ((G.chromaticNumber.toNat - 1 : ℕ) : ℝ) ≤
        Real.sqrt (2 * (#G.edgeFinset : ℝ)) := by
      refine Real.le_sqrt_of_sq_le ?_
      exact_mod_cast hchoose
    have hm_le_sum : (#G.edgeFinset : ℝ) ≤ ∑ e ∈ G.edgeFinset, w e := by
      calc (#G.edgeFinset : ℝ)
          = ∑ _e ∈ G.edgeFinset, (1 : ℝ) := by simp
        _ ≤ ∑ e ∈ G.edgeFinset, w e :=
            Finset.sum_le_sum fun e he ↦ (hw e (G.mem_edgeFinset.mp he)).1
    have hm_nn : 0 ≤ ∑ e ∈ G.edgeFinset, w e := by
      linarith [show (0 : ℝ) ≤ #G.edgeFinset by positivity]
    have hrad : 2 * (#G.edgeFinset : ℝ) ≤ 2 * K * ∑ e ∈ G.edgeFinset, w e := by
      calc 2 * (#G.edgeFinset : ℝ)
          ≤ 2 * (∑ e ∈ G.edgeFinset, w e) := by linarith
        _ = 2 * 1 * ∑ e ∈ G.edgeFinset, w e := by ring
        _ ≤ 2 * K * ∑ e ∈ G.edgeFinset, w e := by gcongr
    have hcast : (weightedColoringNumber G w : ℝ) ≤
        2 * ((G.chromaticNumber.toNat - 1 : ℕ) : ℝ) := by exact_mod_cast hmul
    exact hcast.trans (mul_le_mul_of_nonneg_left (hchi_le.trans (Real.sqrt_le_sqrt hrad))
      (by norm_num))

private lemma sum_neighborFinset_eq_two_mul_sum_edgeFinset [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (g : Sym2 V → ℕ) :
    ∑ v : V, ∑ u ∈ G.neighborFinset v, g s(u, v) = 2 * ∑ e ∈ G.edgeFinset, g e := by
  classical
  have hcard_fiber : ∀ e ∈ G.edgeFinset,
      #((Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2).filter
        fun p : V × V ↦ s(p.1, p.2) = e) = 2 := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := G.mem_edgeFinset.mp he
      have heq : ((Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2).filter
          fun p : V × V ↦ s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
        constructor
        · rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨huv, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨huv.symm, Or.inr ⟨rfl, rfl⟩⟩
      rw [heq, Finset.card_pair (fun h ↦ huv.ne (congrArg Prod.fst h))]
  calc ∑ v : V, ∑ u ∈ G.neighborFinset v, g s(u, v)
      = ∑ v : V, ∑ u : V, (if G.Adj v u then g s(v, u) else 0) := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr (by ext u; simp [G.mem_neighborFinset]) fun u _ ↦ ?_
        simp [Sym2.eq_swap]
    _ = ∑ p : V × V, (if G.Adj p.1 p.2 then g s(p.1, p.2) else 0) :=
        (Fintype.sum_prod_type (fun p : V × V ↦ if G.Adj p.1 p.2 then g s(p.1, p.2) else 0)).symm
    _ = ∑ p ∈ Finset.univ.filter (fun p : V × V ↦ G.Adj p.1 p.2), g s(p.1, p.2) := by
        rw [Finset.sum_filter]
    _ = ∑ e ∈ G.edgeFinset, ∑ p ∈ (Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2).filter
          (fun p : V × V ↦ s(p.1, p.2) = e), g s(p.1, p.2) := by
        symm
        refine Finset.sum_fiberwise_of_maps_to (fun p hp ↦ ?_) _
        exact G.mem_edgeFinset.mpr (Finset.mem_filter.mp hp).2
    _ = ∑ e ∈ G.edgeFinset, 2 * g e := by
        refine Finset.sum_congr rfl fun e he ↦ ?_
        rw [Finset.sum_congr rfl (fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]),
          Finset.sum_const, hcard_fiber e he, smul_eq_mul]
    _ = 2 * ∑ e ∈ G.edgeFinset, g e := (Finset.mul_sum _ _ _).symm

private lemma exists_degeneracy_coloring_of_core (G : SimpleGraph V)
    [DecidableRel G.Adj] (W : Sym2 V → ℕ) (K L : ℕ)
    (hW : ∀ e ∈ G.edgeSet, W e ≤ K) :
    ∀ (n : ℕ) (U : Finset V), U.card = n →
      ∃ (U' : Finset V), U' ⊆ U ∧
        (∀ v ∈ U', L + 1 ≤ ∑ u ∈ U'.filter (G.Adj v), (2 * W s(u, v) - 1)) ∧
        ∃ f : V → ℕ, (∀ v ∈ U, 1 ≤ f v ∧ f v ≤ max L ((U'.card - 1) * K) + 1) ∧
          ∀ u ∈ U, ∀ v ∈ U, G.Adj u v → W s(u, v) ≤ Int.natAbs ((f u : ℤ) - (f v : ℤ)) := by
  classical
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro U hcard
    by_cases hcore : ∀ v ∈ U, L + 1 ≤ ∑ u ∈ U.filter (G.Adj v), (2 * W s(u, v) - 1)
    · let e := Fintype.equivFinOfCardEq (Fintype.card_coe U)
      let f : V → ℕ := fun v ↦ if hv : v ∈ U then 1 + (e ⟨v, hv⟩).val * K else 1
      refine ⟨U, Finset.Subset.rfl, hcore, f, fun v hv ↦ ?_, fun u hu v hv huv ↦ ?_⟩
      · have hlt : (e ⟨v, hv⟩).val ≤ U.card - 1 := Nat.le_sub_one_of_lt (e ⟨v, hv⟩).isLt
        have hmul : (e ⟨v, hv⟩).val * K ≤ (U.card - 1) * K := Nat.mul_le_mul_right K hlt
        simp only [f, hv, ↓reduceDIte]
        omega
      · have hne : (e ⟨u, hu⟩).val ≠ (e ⟨v, hv⟩).val :=
          fun h ↦ huv.ne (congrArg Subtype.val (e.injective (Fin.ext h)))
        have hdiff : 1 ≤ Int.natAbs (((e ⟨u, hu⟩).val : ℤ) - ((e ⟨v, hv⟩).val : ℤ)) := by omega
        have heq : (f u : ℤ) - (f v : ℤ) =
            (K : ℤ) * (((e ⟨u, hu⟩).val : ℤ) - ((e ⟨v, hv⟩).val : ℤ)) := by
          simp only [f, hu, hv, ↓reduceDIte]
          push_cast
          ring
        rw [heq, Int.natAbs_mul, Int.natAbs_natCast]
        exact (hW s(u, v) huv).trans (Nat.le_mul_of_pos_right K hdiff)
    · push Not at hcore
      obtain ⟨v₀, hv₀, hv₀_deg⟩ := hcore
      have hv₀_le : ∑ u ∈ U.filter (G.Adj v₀), (2 * W s(u, v₀) - 1) ≤ L := by omega
      have hcard_er : (U.erase v₀).card < n := by
        rw [← hcard]
        exact Finset.card_erase_lt_of_mem hv₀
      obtain ⟨U', hU'sub, hU'core, f', hrange', hadj'⟩ :=
        ih (U.erase v₀).card hcard_er (U.erase v₀) rfl
      let M : ℕ := max L ((U'.card - 1) * K)
      let N : Finset V := (U.erase v₀).filter (G.Adj v₀)
      let forb : V → Finset ℕ := fun u ↦
        (Finset.Icc 1 (M + 1)).filter fun c : ℕ ↦
          Int.natAbs ((c : ℤ) - (f' u : ℤ)) < W s(u, v₀)
      have hN_sub : N ⊆ U.filter (G.Adj v₀) :=
        Finset.filter_subset_filter _ (Finset.erase_subset v₀ U)
      have hcard_union : #(N.biUnion forb) < #(Finset.Icc 1 (M + 1)) := by
        have hle_L : #(N.biUnion forb) ≤ L := by
          calc #(N.biUnion forb)
              ≤ ∑ u ∈ N, #(forb u) := Finset.card_biUnion_le
            _ ≤ ∑ u ∈ N, (2 * W s(u, v₀) - 1) :=
                Finset.sum_le_sum fun u _ ↦ card_filter_natAbs_sub_lt_le _ (f' u) (W s(u, v₀))
            _ ≤ ∑ u ∈ U.filter (G.Adj v₀), (2 * W s(u, v₀) - 1) :=
                Finset.sum_le_sum_of_subset hN_sub
            _ ≤ L := hv₀_le
        rw [Nat.card_Icc]
        omega
      obtain ⟨c₀, hc₀_mem, hc₀_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_union
      refine ⟨U', hU'sub.trans (Finset.erase_subset v₀ U), hU'core,
        Function.update f' v₀ c₀, fun v hv ↦ ?_, fun u hu v hv huv ↦ ?_⟩
      · by_cases hvv₀ : v = v₀
        · subst hvv₀
          simpa [M, Finset.mem_Icc] using hc₀_mem
        · have hv_er : v ∈ U.erase v₀ := Finset.mem_erase.mpr ⟨hvv₀, hv⟩
          simpa [Function.update_of_ne hvv₀, M] using hrange' v hv_er
      · by_cases huv₀ : u = v₀ <;> by_cases hvv₀ : v = v₀
        · exact (huv.ne (huv₀.trans hvv₀.symm)).elim
        · have hv_er : v ∈ U.erase v₀ := Finset.mem_erase.mpr ⟨hvv₀, hv⟩
          have hvN : v ∈ N := Finset.mem_filter.mpr ⟨hv_er, huv₀ ▸ huv⟩
          have hnot : c₀ ∉ forb v := fun h ↦ hc₀_not (Finset.mem_biUnion.mpr ⟨v, hvN, h⟩)
          have hge : ¬ Int.natAbs ((c₀ : ℤ) - (f' v : ℤ)) < W s(v, v₀) :=
            fun hlt ↦ hnot (Finset.mem_filter.mpr ⟨hc₀_mem, hlt⟩)
          rw [huv₀, Function.update_self, Function.update_of_ne hvv₀, Sym2.eq_swap]
          exact not_lt.mp hge
        · have hu_er : u ∈ U.erase v₀ := Finset.mem_erase.mpr ⟨huv₀, hu⟩
          have huN : u ∈ N := Finset.mem_filter.mpr ⟨hu_er, hvv₀ ▸ huv.symm⟩
          have hnot : c₀ ∉ forb u := fun h ↦ hc₀_not (Finset.mem_biUnion.mpr ⟨u, huN, h⟩)
          have hge : ¬ Int.natAbs ((c₀ : ℤ) - (f' u : ℤ)) < W s(u, v₀) :=
            fun hlt ↦ hnot (Finset.mem_filter.mpr ⟨hc₀_mem, hlt⟩)
          rw [hvv₀, Function.update_of_ne huv₀, Function.update_self, natAbs_sub_comm]
          exact not_lt.mp hge
        · have hu_er : u ∈ U.erase v₀ := Finset.mem_erase.mpr ⟨huv₀, hu⟩
          have hv_er : v ∈ U.erase v₀ := Finset.mem_erase.mpr ⟨hvv₀, hv⟩
          simpa [Function.update_of_ne huv₀, Function.update_of_ne hvv₀] using
            hadj' u hu_er v hv_er huv

private lemma weightedColoringNumber_le_sqrt_two_mul_sum_two_mul_sub_one_nat [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {W : Sym2 V → ℕ} {K : ℕ}
    (hW : ∀ e ∈ G.edgeSet, 1 ≤ W e ∧ W e ≤ K) :
    (weightedColoringNumber G (fun e ↦ (W e : ℝ)) : ℝ) ≤
      Real.sqrt (2 * (K : ℝ) * ∑ e ∈ G.edgeFinset, ((2 * W e - 1 : ℕ) : ℝ)) := by
  classical
  rcases G.edgeFinset.eq_empty_or_nonempty with hempty | ⟨e₀, he₀⟩
  · rw [weightedColoringNumber_eq_zero_of_edgeFinset_empty hempty, Nat.cast_zero]
    positivity
  · set S' : ℕ := ∑ e ∈ G.edgeFinset, (2 * W e - 1)
    have hS'_cast : (S' : ℝ) = ∑ e ∈ G.edgeFinset, ((2 * W e - 1 : ℕ) : ℝ) := by simp [S']
    rw [← hS'_cast]
    set x : ℝ := Real.sqrt (2 * (K : ℝ) * (S' : ℝ))
    set L : ℕ := Nat.floor x
    obtain ⟨U', _, hU'core, f, hrange, hadj⟩ := exists_degeneracy_coloring_of_core G W K L
      (fun e he ↦ (hW e he).2) (Fintype.card V) Finset.univ rfl
    have hproper : IsProperWeightedColoring G (fun e ↦ (W e : ℝ)) f :=
      ⟨fun v ↦ (hrange v (Finset.mem_univ v)).1, fun u v huv ↦ by
        rw [abs_sub_natCast_eq_natAbs]
        exact Nat.cast_le.mpr (hadj u (Finset.mem_univ u) v (Finset.mem_univ v) huv)⟩
    have hspan : weightedColoringSpan G f ≤ max L ((U'.card - 1) * K) := by
      simpa using weightedColoringSpan_le_of_range G (a := 1)
        (b := max L ((U'.card - 1) * K) + 1) (fun v ↦ hrange v (Finset.mem_univ v))
    have hchi_le : weightedColoringNumber G (fun e ↦ (W e : ℝ)) ≤
        max L ((U'.card - 1) * K) :=
      (weightedColoringNumber_le_of_isProperWeightedColoring hproper).trans hspan
    have hsum_U' : U'.card * (L + 1) ≤ 2 * S' := by
      calc U'.card * (L + 1)
          = ∑ _v ∈ U', (L + 1) := by simp
        _ ≤ ∑ v ∈ U', ∑ u ∈ U'.filter (G.Adj v), (2 * W s(u, v) - 1) :=
            Finset.sum_le_sum fun v hv ↦ hU'core v hv
        _ ≤ ∑ v : V, ∑ u ∈ G.neighborFinset v, (2 * W s(u, v) - 1) := by
            refine Finset.sum_le_sum_of_subset (Finset.subset_univ U') |>.trans' ?_
            refine Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum_of_subset fun u hu ↦ ?_
            exact (G.mem_neighborFinset v u).mpr (Finset.mem_filter.mp hu).2
        _ = 2 * S' := sum_neighborFinset_eq_two_mul_sum_edgeFinset G (fun e ↦ 2 * W e - 1)
    have hL_le : (L : ℝ) ≤ x := Nat.floor_le (Real.sqrt_nonneg _)
    have hx_lt : x < (L : ℝ) + 1 := Nat.lt_floor_add_one x
    have hcore_le : (((U'.card - 1) * K : ℕ) : ℝ) ≤ x := by
      have hx_sq : x ^ 2 = 2 * (K : ℝ) * (S' : ℝ) := Real.sq_sqrt (by positivity)
      have hU'K : (U'.card : ℝ) * (K : ℝ) ≤ x := by
        have hmul : (U'.card : ℝ) * (K : ℝ) * ((L : ℝ) + 1) ≤ x * ((L : ℝ) + 1) := by
          have hcast : (U'.card : ℝ) * ((L : ℝ) + 1) ≤ 2 * (S' : ℝ) := by exact_mod_cast hsum_U'
          calc (U'.card : ℝ) * (K : ℝ) * ((L : ℝ) + 1)
              = (K : ℝ) * ((U'.card : ℝ) * ((L : ℝ) + 1)) := by ring
            _ ≤ (K : ℝ) * (2 * (S' : ℝ)) := mul_le_mul_of_nonneg_left hcast (Nat.cast_nonneg K)
            _ = x * x := by rw [← sq, hx_sq]; ring
            _ ≤ x * ((L : ℝ) + 1) := mul_le_mul_of_nonneg_left hx_lt.le (Real.sqrt_nonneg _)
        have hLp : (0 : ℝ) < (L : ℝ) + 1 := by positivity
        exact le_of_mul_le_mul_right hmul hLp
      have hsub_le : ((U'.card - 1 : ℕ) : ℝ) ≤ (U'.card : ℝ) := by
        exact_mod_cast Nat.sub_le U'.card 1
      calc (((U'.card - 1) * K : ℕ) : ℝ)
          = ((U'.card - 1 : ℕ) : ℝ) * (K : ℝ) := by push_cast; rfl
        _ ≤ (U'.card : ℝ) * (K : ℝ) := mul_le_mul_of_nonneg_right hsub_le (Nat.cast_nonneg K)
        _ ≤ x := hU'K
    have hmax_le : ((max L ((U'.card - 1) * K) : ℕ) : ℝ) ≤ x := by
      rcases le_total L ((U'.card - 1) * K) with hle | hle
      · rw [max_eq_right hle]; exact hcore_le
      · rw [max_eq_left hle]; exact hL_le
    exact (Nat.cast_le.mpr hchi_le).trans hmax_le

private lemma card_perm_pair_fiber_eq {r : ℕ} (a b x y : Fin r) (hab : a ≠ b) (hxy : x ≠ y) :
    #((Finset.univ : Finset (Equiv.Perm (Fin r))).filter fun π ↦ (π a, π b) = (x, y)) =
      #((Finset.univ : Finset (Equiv.Perm (Fin r))).filter fun π ↦ (π a, π b) = (a, b)) := by
  let y' : Fin r := Equiv.swap a x y
  have hy'a : y' ≠ a := by
    intro h
    have : Equiv.swap a x y = Equiv.swap a x x := by simpa [y'] using h
    exact hxy (Equiv.swap a x |>.injective this).symm
  let τ : Equiv.Perm (Fin r) := Equiv.swap b y' * Equiv.swap a x
  have hτx : τ x = a := by
    dsimp [τ]
    rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hab hy'a.symm]
  have hτy : τ y = b := by
    dsimp [τ]
    exact Equiv.swap_apply_right b y'
  refine Finset.card_bij (fun π _ ↦ τ * π) ?_ ?_ ?_
  · intro π hπ
    have hp := (Finset.mem_filter.mp hπ).2
    have hx : π a = x := congrArg Prod.fst hp
    have hy : π b = y := congrArg Prod.snd hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Prod.ext ?_ ?_⟩
    · simp [Equiv.Perm.mul_apply, hx, hτx]
    · simp [Equiv.Perm.mul_apply, hy, hτy]
  · intro π₁ _ π₂ _ h; exact mul_left_cancel h
  · intro σ hσ
    have hp := (Finset.mem_filter.mp hσ).2
    have ha : σ a = a := congrArg Prod.fst hp
    have hb : σ b = b := congrArg Prod.snd hp
    refine ⟨τ⁻¹ * σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Prod.ext ?_ ?_⟩,
      mul_inv_cancel_left τ σ⟩
    · simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, ha, τ.symm_apply_eq.mpr hτx.symm]
    · simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, hb, τ.symm_apply_eq.mpr hτy.symm]

private lemma mul_card_perm_abs_sub_eq_one_le {r : ℕ} (hr : 2 ≤ r) {a b : Fin r} (hab : a ≠ b) :
    r * #((Finset.univ : Finset (Equiv.Perm (Fin r))).filter
      fun π ↦ Int.natAbs (((π a).val : ℤ) - ((π b).val : ℤ)) = 1) ≤
      2 * Fintype.card (Equiv.Perm (Fin r)) := by
  classical
  let pairs : Finset (Fin r × Fin r) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
  let badPairs : Finset (Fin r × Fin r) :=
    pairs.filter fun p ↦ Int.natAbs ((p.1.val : ℤ) - (p.2.val : ℤ)) = 1
  let fiber : Fin r × Fin r → Finset (Equiv.Perm (Fin r)) :=
    fun p ↦ Finset.univ.filter fun π ↦ (π a, π b) = p
  let N₀ : ℕ := #(fiber (a, b))
  have hfib : ∀ p ∈ pairs, #(fiber p) = N₀ := fun p hp ↦
    card_perm_pair_fiber_eq a b p.1 p.2 hab (Finset.mem_filter.mp hp).2
  have hpairs_card : #pairs = r * (r - 1) := by
    have hpart : #pairs + #((Finset.univ : Finset (Fin r × Fin r)).filter fun p ↦ p.1 = p.2) =
        r * r := by
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin r × Fin r)))
        (p := fun p ↦ p.1 ≠ p.2)
      simpa [pairs, Fintype.card_fin] using this
    have hdiag : #((Finset.univ : Finset (Fin r × Fin r)).filter fun p ↦ p.1 = p.2) = r := by
      suffices h : #((Finset.univ : Finset (Fin r × Fin r)).filter fun p ↦ p.1 = p.2) =
          #(Finset.univ : Finset (Fin r)) by simpa using h
      refine Finset.card_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      · intro p₁ hp₁ p₂ hp₂ h
        have h1 := (Finset.mem_filter.mp hp₁).2
        have h2 := (Finset.mem_filter.mp hp₂).2
        exact Prod.ext h (h1.symm.trans (h.trans h2))
      · intro x _; exact ⟨(x, x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    have hr2 : r * r = r * (r - 1) + r := by
      cases r with
      | zero => omega
      | succ k => simp [Nat.mul_succ]
    omega
  have hbadPairs_card : #badPairs ≤ 2 * (r - 1) := by
    rw [← Fintype.card_bool, ← Fintype.card_fin (r - 1), mul_comm, ← Fintype.card_prod]
    refine Finset.card_le_card_of_injOn
      (fun p ↦ if hlt : p.1.val < p.2.val then
        (⟨min p.1.val (r - 2), by omega⟩, true)
      else (⟨min p.2.val (r - 2), by omega⟩, false)) ?_ ?_
    · intro _ _; exact Finset.mem_coe.mpr (Finset.mem_univ _)
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).2
      have hp₁1 := p₁.1.isLt
      have hp₁2 := p₁.2.isLt
      have hp₂1 := p₂.1.isLt
      have hp₂2 := p₂.2.isLt
      dsimp only at heq
      split_ifs at heq with hlt₁ hlt₂ hlt₂
      · have hv := congrArg (fun x ↦ x.1.val) heq; dsimp at hv
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      · simp at heq
      · simp at heq
      · have hv := congrArg (fun x ↦ x.1.val) heq; dsimp at hv
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have htot : Fintype.card (Equiv.Perm (Fin r)) = r * (r - 1) * N₀ := by
    have huniv_eq : (Finset.univ : Finset (Equiv.Perm (Fin r))) =
        (Finset.univ : Finset (Equiv.Perm (Fin r))).filter fun π ↦ (π a, π b) ∈ pairs :=
      (Finset.filter_true_of_mem fun π _ ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ hab (π.injective h)⟩).symm
    rw [← Finset.card_univ, huniv_eq, ← Finset.sum_card_fiberwise_eq_card_filter
      (s := (Finset.univ : Finset (Equiv.Perm (Fin r)))) (t := pairs) (g := fun π ↦ (π a, π b))]
    calc ∑ p ∈ pairs, #(fiber p)
        = ∑ _p ∈ pairs, N₀ := Finset.sum_congr rfl hfib
      _ = #pairs * N₀ := by simp
      _ = r * (r - 1) * N₀ := by rw [hpairs_card]
  have hbad : #((Finset.univ : Finset (Equiv.Perm (Fin r))).filter
      fun π ↦ Int.natAbs (((π a).val : ℤ) - ((π b).val : ℤ)) = 1) ≤ 2 * (r - 1) * N₀ := by
    have hfilt_eq :
        (Finset.univ.filter fun π : Equiv.Perm (Fin r) ↦
          Int.natAbs (((π a).val : ℤ) - ((π b).val : ℤ)) = 1) =
        badPairs.biUnion fiber := by
      ext π
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, badPairs,
        pairs, fiber]
      constructor
      · intro h
        exact ⟨(π a, π b), ⟨fun heq ↦ hab (π.injective heq), h⟩, rfl⟩
      · rintro ⟨p, ⟨_, hp⟩, rfl⟩; exact hp
    rw [hfilt_eq]
    calc #(badPairs.biUnion fiber)
        ≤ ∑ p ∈ badPairs, #(fiber p) := Finset.card_biUnion_le
      _ = ∑ _p ∈ badPairs, N₀ := Finset.sum_congr rfl fun p hp ↦
          hfib p (Finset.mem_filter.mp hp).1
      _ = #badPairs * N₀ := by simp
      _ ≤ 2 * (r - 1) * N₀ := Nat.mul_le_mul_right N₀ hbadPairs_card
  rw [htot]
  calc r * #((Finset.univ : Finset (Equiv.Perm (Fin r))).filter
        fun π ↦ Int.natAbs (((π a).val : ℤ) - ((π b).val : ℤ)) = 1)
      ≤ r * (2 * (r - 1) * N₀) := Nat.mul_le_mul_left r hbad
    _ = 2 * (r * (r - 1) * N₀) := by ring

private def badPermEdgeBool {r : ℕ} (c : V → Fin r) (π : Equiv.Perm (Fin r)) : Sym2 V → Bool :=
  Sym2.lift ⟨fun u v ↦ decide (Int.natAbs (((π (c u)).val : ℤ) - ((π (c v)).val : ℤ)) = 1),
    fun _ _ ↦ by simp [natAbs_sub_comm]⟩

private lemma badPermEdgeBool_mk {r : ℕ} (c : V → Fin r) (π : Equiv.Perm (Fin r)) (u v : V) :
    badPermEdgeBool c π s(u, v) = true ↔
      Int.natAbs (((π (c u)).val : ℤ) - ((π (c v)).val : ℤ)) = 1 := by
  simp [badPermEdgeBool]

private lemma weightedColoringNumber_le_two_mul_add_three_mul_bad_perm [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w : Sym2 V → ℝ} {K : ℝ} (hK3 : K ≤ 3)
    (hw : ∀ e ∈ G.edgeSet, w e ≤ K) {r : ℕ} (c : G.Coloring (Fin r))
    (E₃ : Finset (Sym2 V)) (hE₃ : ∀ e ∈ G.edgeSet, 2 < w e → e ∈ E₃)
    (π : Equiv.Perm (Fin r)) :
    weightedColoringNumber G w ≤
      2 * (r - 1) + #(E₃.filter fun e ↦ badPermEdgeBool c π e = true) * 3 := by
  classical
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hemp : G.edgeFinset = ∅ := by
      ext e
      induction e using Sym2.ind with
      | _ u _ => simp only [Finset.notMem_empty, iff_false, mem_edgeFinset]
                 intro h; exact Fin.elim0 (c u)
    rw [weightedColoringNumber_eq_zero_of_edgeFinset_empty hemp]
    omega
  · let B : Finset (Sym2 V) := E₃.filter fun e ↦ badPermEdgeBool c π e = true
    let M : Finset V := B.image fun e ↦ (Quot.out e).1
    have hM_card : #M ≤ #B := Finset.card_image_le
    let idx : M ≃ Fin #M := Fintype.equivFinOfCardEq (Fintype.card_coe M)
    let θ : ℕ := 2 * r - 1
    let f : V → ℕ := fun v ↦
      if hv : v ∈ M then θ + ((idx ⟨v, hv⟩).val + 1) * 3 else 1 + 2 * (π (c v)).val
    have hproper : IsProperWeightedColoring G w f := by
      refine ⟨fun v ↦ ?_, fun u v hadj ↦ ?_⟩
      · dsimp [f]; split_ifs <;> omega
      · rw [abs_sub_natCast_eq_natAbs]
        have hwK : w s(u, v) ≤ 3 := (hw s(u, v) hadj).trans hK3
        by_cases hu : u ∈ M <;> by_cases hv : v ∈ M
        · have hne_sub : (⟨u, hu⟩ : M) ≠ ⟨v, hv⟩ := fun h ↦ hadj.ne (congrArg Subtype.val h)
          have hne_idx : (idx ⟨u, hu⟩).val ≠ (idx ⟨v, hv⟩).val :=
            fun h ↦ hne_sub (idx.injective (Fin.ext h))
          have hdiff : 1 ≤ Int.natAbs (((idx ⟨u, hu⟩).val : ℤ) - ((idx ⟨v, hv⟩).val : ℤ)) := by
            omega
          have heq : (f u : ℤ) - (f v : ℤ) =
              3 * (((idx ⟨u, hu⟩).val : ℤ) - ((idx ⟨v, hv⟩).val : ℤ)) := by
            simp only [f, hu, hv, ↓reduceDIte]; push_cast; ring
          have h3 : 3 ≤ Int.natAbs ((f u : ℤ) - (f v : ℤ)) := by
            rw [heq, Int.natAbs_mul, show Int.natAbs (3 : ℤ) = 3 from rfl]; omega
          exact hwK.trans (by exact_mod_cast h3)
        · have hfu : θ + 3 ≤ f u := by
            simp only [f, hu, ↓reduceDIte]
            have : 1 * 3 ≤ ((idx ⟨u, hu⟩).val + 1) * 3 := Nat.mul_le_mul_right 3 (Nat.succ_pos _)
            omega
          have hfv : f v ≤ θ := by
            simp only [f, hv, ↓reduceDIte]
            have := (π (c v)).isLt
            omega
          have h3 : 3 ≤ Int.natAbs ((f u : ℤ) - (f v : ℤ)) := by omega
          exact hwK.trans (by exact_mod_cast h3)
        · have hfv : θ + 3 ≤ f v := by
            simp only [f, hv, ↓reduceDIte]
            have : 1 * 3 ≤ ((idx ⟨v, hv⟩).val + 1) * 3 := Nat.mul_le_mul_right 3 (Nat.succ_pos _)
            omega
          have hfu : f u ≤ θ := by
            simp only [f, hu, ↓reduceDIte]
            have := (π (c u)).isLt
            omega
          have h3 : 3 ≤ Int.natAbs ((f u : ℤ) - (f v : ℤ)) := by omega
          exact hwK.trans (by exact_mod_cast h3)
        · have hcne : (π (c u)).val ≠ (π (c v)).val :=
            fun h ↦ c.valid hadj (π.injective (Fin.ext h))
          have hdiff1 : 1 ≤ Int.natAbs (((π (c u)).val : ℤ) - ((π (c v)).val : ℤ)) := by omega
          have heq : (f u : ℤ) - (f v : ℤ) =
              2 * (((π (c u)).val : ℤ) - ((π (c v)).val : ℤ)) := by
            simp only [f, hu, hv, ↓reduceDIte]; push_cast; ring
          by_cases hw2 : w s(u, v) ≤ 2
          · have h2 : 2 ≤ Int.natAbs ((f u : ℤ) - (f v : ℤ)) := by
              rw [heq, Int.natAbs_mul, show Int.natAbs (2 : ℤ) = 2 from rfl]; omega
            exact hw2.trans (by exact_mod_cast h2)
          · push Not at hw2
            have he_E₃ : s(u, v) ∈ E₃ := hE₃ s(u, v) hadj hw2
            have hnotB : s(u, v) ∉ B := by
              intro hmem
              have hout : (Quot.out s(u, v)).1 ∈ s(u, v) := by
                set p := Quot.out s(u, v)
                have hp : s(p.1, p.2) = s(u, v) := Quot.out_eq s(u, v)
                rw [← hp]; exact Sym2.mem_mk_left p.1 p.2
              have hmemM : (Quot.out s(u, v)).1 ∈ M := Finset.mem_image_of_mem _ hmem
              rcases Sym2.mem_iff.mp hout with h | h
              · exact hu (h ▸ hmemM)
              · exact hv (h ▸ hmemM)
            have hnot_bad : ¬ (badPermEdgeBool c π s(u, v) = true) :=
              fun hb ↦ hnotB (Finset.mem_filter.mpr ⟨he_E₃, hb⟩)
            rw [badPermEdgeBool_mk] at hnot_bad
            have hdiff2 : 2 ≤ Int.natAbs (((π (c u)).val : ℤ) - ((π (c v)).val : ℤ)) := by omega
            have h4 : 4 ≤ Int.natAbs ((f u : ℤ) - (f v : ℤ)) := by
              rw [heq, Int.natAbs_mul, show Int.natAbs (2 : ℤ) = 2 from rfl]; omega
            exact hwK.trans
              (by exact_mod_cast (by omega : 3 ≤ Int.natAbs ((f u : ℤ) - (f v : ℤ))))
    have hspan : weightedColoringSpan G f ≤ 2 * (r - 1) + #B * 3 := by
      have hrange : ∀ v : V, 1 ≤ f v ∧ f v ≤ θ + #B * 3 := by
        intro v
        by_cases hv : v ∈ M
        · simp only [f, hv, ↓reduceDIte]
          have hle_B : (idx ⟨v, hv⟩).val + 1 ≤ #B :=
            (Nat.succ_le_of_lt (idx ⟨v, hv⟩).isLt).trans hM_card
          have hmul : ((idx ⟨v, hv⟩).val + 1) * 3 ≤ #B * 3 := Nat.mul_le_mul_right 3 hle_B
          omega
        · simp only [f, hv, ↓reduceDIte]
          have := (π (c v)).isLt
          omega
      have hspan_le := weightedColoringSpan_le_of_range G (a := 1) (b := θ + #B * 3) hrange
      omega
    exact (weightedColoringNumber_le_of_isProperWeightedColoring hproper).trans hspan

/-- Verbatim probabilistic-form bound on `SimpleGraph.weightedColoringNumber` (Lemma 5(b),
Eq. (4.8)) for arbitrary real edge weights `1 ≤ w e ≤ K`:
`χ_w(G) ≤ 2 * √(2 * K * ∑_{e ∈ E(G)} w(e))`. -/
theorem weightedColoringNumber_le_two_mul_sqrt_two_mul_sum [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {w : Sym2 V → ℝ} {K : ℝ}
    (hw : ∀ e ∈ G.edgeSet, 1 ≤ w e ∧ w e ≤ K) :
    (weightedColoringNumber G w : ℝ) ≤
      2 * Real.sqrt (2 * K * ∑ e ∈ G.edgeFinset, w e) := by
  classical
  rcases G.edgeFinset.eq_empty_or_nonempty with hempty | ⟨e₀, he₀⟩
  · rw [weightedColoringNumber_eq_zero_of_edgeFinset_empty hempty, Nat.cast_zero]
    positivity
  · have hK1 : 1 ≤ K := (hw e₀ (G.mem_edgeFinset.mp he₀)).1.trans
      (hw e₀ (G.mem_edgeFinset.mp he₀)).2
    set m : ℕ := #G.edgeFinset
    set S : ℝ := ∑ e ∈ G.edgeFinset, w e
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Finset.Nonempty.card_pos ⟨e₀, he₀⟩)
    have hm_le_S : (m : ℝ) ≤ S := by
      calc (m : ℝ) = ∑ _e ∈ G.edgeFinset, (1 : ℝ) := by simp [m]
        _ ≤ S := Finset.sum_le_sum fun e he ↦ (hw e (G.mem_edgeFinset.mp he)).1
    have hS_nn : 0 ≤ S := le_trans hm_pos.le hm_le_S
    have hchoose_le : ((G.chromaticNumber.toNat - 1 : ℕ) : ℝ) ≤ Real.sqrt (2 * (m : ℝ)) := by
      have hch := chromaticNumber_choose_two_le_card_edgeFinset G
      rw [Nat.choose_two_right] at hch
      have heven : 2 ∣ G.chromaticNumber.toNat * (G.chromaticNumber.toNat - 1) :=
        (Nat.even_mul_pred_self G.chromaticNumber.toNat).two_dvd
      have hdiv : G.chromaticNumber.toNat * (G.chromaticNumber.toNat - 1) =
          2 * (G.chromaticNumber.toNat * (G.chromaticNumber.toNat - 1) / 2) :=
        (Nat.mul_div_cancel' heven).symm
      have hr : (G.chromaticNumber.toNat - 1) ^ 2 ≤
          G.chromaticNumber.toNat * (G.chromaticNumber.toNat - 1) := by
        nlinarith [Nat.sub_le G.chromaticNumber.toNat 1]
      refine Real.le_sqrt_of_sq_le ?_
      exact_mod_cast (show (G.chromaticNumber.toNat - 1) ^ 2 ≤ 2 * m by omega)
    have hsqrt9 : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    by_cases hK2 : K ≤ 2
    · exact weightedColoringNumber_le_two_mul_sqrt_two_mul_sum_of_le_two G hK2 hw
    · push Not at hK2
      by_cases hK3 : 3 < K
      · let W : Sym2 V → ℕ := fun e ↦ Nat.ceil (w e)
        have hW : ∀ e ∈ G.edgeSet, 1 ≤ W e ∧ W e ≤ Nat.ceil K := fun e he ↦
          ⟨Nat.ceil_pos.mpr (lt_of_lt_of_le zero_lt_one (hw e he).1), Nat.ceil_mono (hw e he).2⟩
        have hmono : (weightedColoringNumber G w : ℝ) ≤
            (weightedColoringNumber G (fun e ↦ (W e : ℝ)) : ℝ) :=
          Nat.cast_le.mpr (weightedColoringNumber_mono_weight G fun e _ ↦ Nat.le_ceil (w e))
        have hdeg := weightedColoringNumber_le_sqrt_two_mul_sum_two_mul_sub_one_nat G hW
        have hK_ceil : (Nat.ceil K : ℝ) ≤ (4 / 3 : ℝ) * K := by
          have hlt : (Nat.ceil K : ℝ) < K + 1 := Nat.ceil_lt_add_one (by linarith)
          linarith
        have hsum_le : ∑ e ∈ G.edgeFinset, ((2 * W e - 1 : ℕ) : ℝ) ≤ 3 * S := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun e he ↦ ?_
          have he_edge : e ∈ G.edgeSet := G.mem_edgeFinset.mp he
          have hw1 : 1 ≤ w e := (hw e he_edge).1
          have hW1 : 1 ≤ W e := (hW e he_edge).1
          have hW_lt : (W e : ℝ) < w e + 1 := Nat.ceil_lt_add_one (by linarith)
          rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
          linarith
        have hsum2_nn : 0 ≤ ∑ e ∈ G.edgeFinset, ((2 * W e - 1 : ℕ) : ℝ) :=
          Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
        have hrad : 2 * (Nat.ceil K : ℝ) * ∑ e ∈ G.edgeFinset, ((2 * W e - 1 : ℕ) : ℝ) ≤
            4 * (2 * K * S) := by
          calc 2 * (Nat.ceil K : ℝ) * ∑ e ∈ G.edgeFinset, ((2 * W e - 1 : ℕ) : ℝ)
              ≤ 2 * ((4 / 3 : ℝ) * K) * (3 * S) := by gcongr
            _ = 4 * (2 * K * S) := by ring
        calc (weightedColoringNumber G w : ℝ)
            ≤ (weightedColoringNumber G (fun e ↦ (W e : ℝ)) : ℝ) := hmono
          _ ≤ Real.sqrt (2 * (Nat.ceil K : ℝ) *
                ∑ e ∈ G.edgeFinset, ((2 * W e - 1 : ℕ) : ℝ)) := hdeg
          _ ≤ Real.sqrt (4 * (2 * K * S)) := Real.sqrt_le_sqrt hrad
          _ = 2 * Real.sqrt (2 * K * S) := by
              rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hsqrt4]
      · push Not at hK3
        have hmul3 : (weightedColoringNumber G w : ℝ) ≤
            3 * ((G.chromaticNumber.toNat - 1 : ℕ) : ℝ) := by
          exact_mod_cast weightedColoringNumber_le_mul_chromaticNumber_sub_one G 3
            fun e he ↦ (hw e he).2.trans hK3
        by_cases hK94 : (9 / 4 : ℝ) ≤ K
        · have hrad : 9 * (2 * (m : ℝ)) ≤ 4 * (2 * K * S) := by
            have h1 : 9 * (2 * (m : ℝ)) ≤ 4 * (2 * (9 / 4 : ℝ) * (m : ℝ)) := by linarith
            have h2 : 4 * (2 * (9 / 4 : ℝ) * (m : ℝ)) ≤ 4 * (2 * K * S) := by gcongr
            exact h1.trans h2
          calc (weightedColoringNumber G w : ℝ)
              ≤ 3 * ((G.chromaticNumber.toNat - 1 : ℕ) : ℝ) := hmul3
            _ ≤ 3 * Real.sqrt (2 * (m : ℝ)) := mul_le_mul_of_nonneg_left hchoose_le (by norm_num)
            _ = Real.sqrt (9 * (2 * (m : ℝ))) := by
                rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9), hsqrt9]
            _ ≤ Real.sqrt (4 * (2 * K * S)) := Real.sqrt_le_sqrt hrad
            _ = 2 * Real.sqrt (2 * K * S) := by
                rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hsqrt4]
        · push Not at hK94
          let E₃ : Finset (Sym2 V) := G.edgeFinset.filter fun e ↦ 2 < w e
          set m₃ : ℕ := #E₃
          have hm₃_le : m₃ ≤ m := Finset.card_filter_le _ _
          have hS_ge : (m : ℝ) + (m₃ : ℝ) ≤ S := by
            have hsplit : ∑ e ∈ E₃, w e + ∑ e ∈ G.edgeFinset \ E₃, w e = S := by
              rw [add_comm, Finset.sum_sdiff (Finset.filter_subset _ G.edgeFinset)]
            have hE₃_ge : 2 * (m₃ : ℝ) ≤ ∑ e ∈ E₃, w e := by
              calc 2 * (m₃ : ℝ) = ∑ _e ∈ E₃, (2 : ℝ) := by simp [m₃]; ring
                _ ≤ ∑ e ∈ E₃, w e := Finset.sum_le_sum fun e he ↦
                    (Finset.mem_filter.mp he).2.le
            have hrest_ge : ((m - m₃ : ℕ) : ℝ) ≤ ∑ e ∈ G.edgeFinset \ E₃, w e := by
              have hcard_sdiff : #(G.edgeFinset \ E₃) = m - m₃ := by
                rw [Finset.card_sdiff,
                  Finset.inter_eq_left.mpr (Finset.filter_subset _ G.edgeFinset)]
              calc ((m - m₃ : ℕ) : ℝ) = ∑ _e ∈ G.edgeFinset \ E₃, (1 : ℝ) := by
                    simp [hcard_sdiff]
                _ ≤ ∑ e ∈ G.edgeFinset \ E₃, w e := Finset.sum_le_sum fun e he ↦
                    (hw e (G.mem_edgeFinset.mp (Finset.sdiff_subset he))).1
            have hsub_cast : ((m - m₃ : ℕ) : ℝ) = (m : ℝ) - (m₃ : ℝ) := by
              rw [Nat.cast_sub hm₃_le]
            linarith
          by_cases hm₃_big : m ≤ 8 * m₃
          · have hrad : 9 * (2 * (m : ℝ)) ≤ 4 * (2 * K * S) := by
              have hm8 : (m : ℝ) ≤ 8 * (m₃ : ℝ) := by exact_mod_cast hm₃_big
              have h18 : 18 * (m : ℝ) ≤ 16 * S := by linarith
              have h16 : 16 * S ≤ 8 * K * S := by nlinarith
              linarith
            calc (weightedColoringNumber G w : ℝ)
                ≤ 3 * ((G.chromaticNumber.toNat - 1 : ℕ) : ℝ) := hmul3
              _ ≤ 3 * Real.sqrt (2 * (m : ℝ)) :=
                  mul_le_mul_of_nonneg_left hchoose_le (by norm_num)
              _ = Real.sqrt (9 * (2 * (m : ℝ))) := by
                  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9), hsqrt9]
              _ ≤ Real.sqrt (4 * (2 * K * S)) := Real.sqrt_le_sqrt hrad
              _ = 2 * Real.sqrt (2 * K * S) := by
                  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hsqrt4]
          · push Not at hm₃_big
            set r : ℕ := G.chromaticNumber.toNat
            by_cases hr_small : 3 * ((r - 1 : ℕ) : ℝ) ≤ 4 * Real.sqrt (m : ℝ)
            · have h4_le : 4 * Real.sqrt (m : ℝ) ≤ 2 * Real.sqrt (2 * K * S) := by
                have hrad : 4 * (m : ℝ) ≤ 2 * K * S := by nlinarith
                calc 4 * Real.sqrt (m : ℝ)
                    = 2 * Real.sqrt (4 * (m : ℝ)) := by
                      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hsqrt4]; ring
                  _ ≤ 2 * Real.sqrt (2 * K * S) :=
                      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrad) (by norm_num)
              exact hmul3.trans (hr_small.trans h4_le)
            · push Not at hr_small
              have hr2 : 2 ≤ r := by
                have hsqrt_nn : 0 ≤ Real.sqrt (m : ℝ) := Real.sqrt_nonneg _
                have hgt : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by linarith
                have : 0 < r - 1 := by exact_mod_cast hgt
                omega
              obtain ⟨c⟩ := G.colorable_chromaticNumber_of_fintype
              have hsum_perm :
                  r * ∑ π : Equiv.Perm (Fin r),
                    #(E₃.filter fun e ↦ badPermEdgeBool c π e = true) ≤
                  (2 * m₃) * Fintype.card (Equiv.Perm (Fin r)) := by
                have hswap :
                    (∑ π : Equiv.Perm (Fin r),
                      #(E₃.filter fun e ↦ badPermEdgeBool c π e = true)) =
                    ∑ e ∈ E₃, #((Finset.univ : Finset (Equiv.Perm (Fin r))).filter
                      fun π ↦ badPermEdgeBool c π e = true) := by
                  simp only [Finset.card_filter]
                  rw [Finset.sum_comm]
                rw [hswap, Finset.mul_sum]
                calc ∑ e ∈ E₃, r * #((Finset.univ : Finset (Equiv.Perm (Fin r))).filter
                        fun π ↦ badPermEdgeBool c π e = true)
                    ≤ ∑ _e ∈ E₃, (2 * Fintype.card (Equiv.Perm (Fin r))) := by
                      refine Finset.sum_le_sum fun e he ↦ ?_
                      induction e using Sym2.ind with
                      | _ u v =>
                        have hadj : G.Adj u v := G.mem_edgeFinset.mp (Finset.filter_subset _ _ he)
                        have hcuv : c u ≠ c v := c.valid hadj
                        simp only [badPermEdgeBool_mk]
                        exact mul_card_perm_abs_sub_eq_one_le hr2 hcuv
                  _ = (2 * m₃) * Fintype.card (Equiv.Perm (Fin r)) := by
                      simp [m₃]; ring
              have hne_perm : (Finset.univ : Finset (Equiv.Perm (Fin r))).Nonempty :=
                ⟨Equiv.refl _, Finset.mem_univ _⟩
              have hex_π : ∃ π : Equiv.Perm (Fin r),
                  r * #(E₃.filter fun e ↦ badPermEdgeBool c π e = true) ≤ 2 * m₃ := by
                by_contra! hgt
                have hstrict :
                    ∑ _π ∈ (Finset.univ : Finset (Equiv.Perm (Fin r))), (2 * m₃) <
                      ∑ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin r))),
                        r * #(E₃.filter fun e ↦ badPermEdgeBool c π e = true) :=
                  Finset.sum_lt_sum_of_nonempty hne_perm fun π _ ↦ hgt π
                rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm,
                  ← Finset.mul_sum] at hstrict
                omega
              obtain ⟨π, hπ⟩ := hex_π
              let B : ℕ := #(E₃.filter fun e ↦ badPermEdgeBool c π e = true)
              have hnat_le := weightedColoringNumber_le_two_mul_add_three_mul_bad_perm G
                (by linarith : K ≤ 3) (fun e he ↦ (hw e he).2) c E₃
                (fun e he hw2 ↦ Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr he, hw2⟩) π
              have hcast_le : (weightedColoringNumber G w : ℝ) ≤
                  2 * ((r - 1 : ℕ) : ℝ) + 3 * (B : ℝ) := by
                have : (weightedColoringNumber G w : ℝ) ≤
                    ((2 * (r - 1) + B * 3 : ℕ) : ℝ) := Nat.cast_le.mpr hnat_le
                push_cast at this
                linarith
              have hsqrtm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
              have hr_real : (4 / 3 : ℝ) * Real.sqrt (m : ℝ) < (r : ℝ) := by
                have hr1_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
                  rw [Nat.cast_sub (by omega), Nat.cast_one]
                linarith
              have h3B_le : 3 * (B : ℝ) ≤ (9 / 16 : ℝ) * Real.sqrt (m : ℝ) := by
                have hB_cast : (r : ℝ) * (B : ℝ) ≤ 2 * (m₃ : ℝ) := by exact_mod_cast hπ
                have hm₃_cast : (8 : ℝ) * (m₃ : ℝ) < (m : ℝ) := by exact_mod_cast hm₃_big
                have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) :=
                  Real.mul_self_sqrt hm_pos.le
                have hprod_eq :
                    ((4 / 3 : ℝ) * Real.sqrt (m : ℝ)) * ((9 / 16 : ℝ) * Real.sqrt (m : ℝ)) =
                    (3 / 4 : ℝ) * (m : ℝ) := by
                  calc ((4 / 3 : ℝ) * Real.sqrt (m : ℝ)) * ((9 / 16 : ℝ) * Real.sqrt (m : ℝ))
                      = (3 / 4 : ℝ) * (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) := by ring
                    _ = (3 / 4 : ℝ) * (m : ℝ) := by rw [hsq]
                have hmul :
                    (r : ℝ) * (3 * (B : ℝ)) ≤ (r : ℝ) * ((9 / 16 : ℝ) * Real.sqrt (m : ℝ)) := by
                  calc (r : ℝ) * (3 * (B : ℝ))
                      = 3 * ((r : ℝ) * (B : ℝ)) := by ring
                    _ ≤ 3 * (2 * (m₃ : ℝ)) := by linarith
                    _ ≤ (3 / 4 : ℝ) * (m : ℝ) := by linarith
                    _ = ((4 / 3 : ℝ) * Real.sqrt (m : ℝ)) *
                          ((9 / 16 : ℝ) * Real.sqrt (m : ℝ)) := hprod_eq.symm
                    _ ≤ (r : ℝ) * ((9 / 16 : ℝ) * Real.sqrt (m : ℝ)) :=
                        mul_le_mul_of_nonneg_right hr_real.le (by positivity)
                exact le_of_mul_le_mul_left hmul (by positivity)
              have hsqrt2_lt : Real.sqrt 2 < (17 / 10 : ℝ) := by
                have h1 : (2 : ℝ) < (17 / 10 : ℝ) ^ 2 := by norm_num
                have h2 := Real.sqrt_lt_sqrt (by norm_num) h1
                rwa [Real.sqrt_sq (by norm_num)] at h2
              have h2r_le : 2 * ((r - 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt 2 * Real.sqrt (m : ℝ) := by
                calc 2 * ((r - 1 : ℕ) : ℝ)
                    ≤ 2 * Real.sqrt (2 * (m : ℝ)) := by linarith [hchoose_le]
                  _ = 2 * Real.sqrt 2 * Real.sqrt (m : ℝ) := by
                      rw [Real.sqrt_mul (by norm_num)]; ring
              have h4_le : 4 * Real.sqrt (m : ℝ) ≤ 2 * Real.sqrt (2 * K * S) := by
                have hrad : 4 * (m : ℝ) ≤ 2 * K * S := by nlinarith
                calc 4 * Real.sqrt (m : ℝ)
                    = 2 * Real.sqrt (4 * (m : ℝ)) := by
                      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hsqrt4]; ring
                  _ ≤ 2 * Real.sqrt (2 * K * S) :=
                      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrad) (by norm_num)
              have hcomb : 2 * Real.sqrt 2 * Real.sqrt (m : ℝ) + (9 / 16 : ℝ) * Real.sqrt (m : ℝ) ≤
                  4 * Real.sqrt (m : ℝ) := by
                nlinarith
              linarith

/-- Verbatim `(m, K, μ)` form of Lemma 5(b) (`main.tex:681`, Eq. (4.8)): for any finite simple
graph `G` with `m = |E(G)|` edges and real edge weights `1 ≤ w e ≤ K`,
`χ_w(G) ≤ 2 * √(2 * m * K * μ)` where `μ = (∑ e ∈ G.edgeFinset, w e) / m`. -/
theorem weightedColoringNumber_le_two_mul_sqrt_two_mul_card_mul_avg [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w : Sym2 V → ℝ} {K : ℝ}
    (hw : ∀ e ∈ G.edgeSet, 1 ≤ w e ∧ w e ≤ K) :
    let m : ℝ := (#G.edgeFinset : ℝ)
    let μ : ℝ := (∑ e ∈ G.edgeFinset, w e) / m
    (weightedColoringNumber G w : ℝ) ≤ 2 * Real.sqrt (2 * m * K * μ) := by
  intro m μ
  rcases G.edgeFinset.eq_empty_or_nonempty with hempty | ⟨e₀, he₀⟩
  · rw [weightedColoringNumber_eq_zero_of_edgeFinset_empty hempty, Nat.cast_zero]
    positivity
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Finset.Nonempty.card_pos ⟨e₀, he₀⟩)
    have hmul : 2 * m * K * μ = 2 * K * ∑ e ∈ G.edgeFinset, w e := by
      dsimp [μ]
      calc 2 * m * K * ((∑ e ∈ G.edgeFinset, w e) / m)
          = 2 * K * (m * ((∑ e ∈ G.edgeFinset, w e) / m)) := by ring
        _ = 2 * K * ∑ e ∈ G.edgeFinset, w e := by rw [mul_div_cancel₀ _ hm_pos.ne']
    rw [hmul]
    exact weightedColoringNumber_le_two_mul_sqrt_two_mul_sum G hw

/-- Real-weight bound on `SimpleGraph.weightedColoringNumber`: if every edge satisfies
`1 ≤ w e ≤ K`, then `χ_w(G) ≤ 3 * √(2 * K * ∑_{e ∈ E(G)} w(e))`. -/
theorem weightedColoringNumber_le_three_mul_sqrt_two_mul_sum [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {w : Sym2 V → ℝ} {K : ℝ}
    (hw : ∀ e ∈ G.edgeSet, 1 ≤ w e ∧ w e ≤ K) :
    (weightedColoringNumber G w : ℝ) ≤
      3 * Real.sqrt (2 * K * ∑ e ∈ G.edgeFinset, w e) := by
  have hsqrt_nn : 0 ≤ Real.sqrt (2 * K * ∑ e ∈ G.edgeFinset, w e) := Real.sqrt_nonneg _
  linarith [weightedColoringNumber_le_two_mul_sqrt_two_mul_sum G hw]

/-- Clean real-weight probabilistic bound on `SimpleGraph.weightedColoringNumber`: if every edge
satisfies `1 ≤ w e ≤ K`, then `χ_w(G) ≤ 4 * √(2 * K * ∑_{e ∈ E(G)} w(e))`. -/
theorem weightedColoringNumber_le_four_mul_sqrt_two_mul_sum [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {w : Sym2 V → ℝ} {K : ℝ}
    (hw : ∀ e ∈ G.edgeSet, 1 ≤ w e ∧ w e ≤ K) :
    (weightedColoringNumber G w : ℝ) ≤
      4 * Real.sqrt (2 * K * ∑ e ∈ G.edgeFinset, w e) := by
  have hsqrt_nn : 0 ≤ Real.sqrt (2 * K * ∑ e ∈ G.edgeFinset, w e) := Real.sqrt_nonneg _
  linarith [weightedColoringNumber_le_two_mul_sqrt_two_mul_sum G hw]

end WeightedColoringRealBounds

end SimpleGraph

end Papers.arxiv_2301_05385
