module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nils Fleischhacker, Kasper Green Larsen,
   Maciej Obremski, Mark Simkin, "Invertible Bloom Lookup Tables with Less Memory and
   Randomness", arXiv:2306.07583, https://arxiv.org/abs/2306.07583, DOI:
   https://doi.org/10.4230/LIPIcs.ESA.2024.54. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Papers.arxiv_2306_07583.PathGraph
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Path-List Counting Bounds and Lemma 3 (Section 3)

This module proves the pair-list counting bounds from Section 3 (`sec:hashing`, `main.tex:272-317`)
of Fleischhacker, Larsen, Obremski, and Simkin (`arXiv:2306.07583`).

## Main results

* `Papers.arxiv_2306_07583.card_strictPathListSet_le`: exact path-forest bound for canonical
  strict pair lists `strictPathListSet n r q c`, used in the unmodified proof of Theorem 2
  (`thm:limitind`).
* `Papers.arxiv_2306_07583.lemma_count_counterexample`: refutes the literal inequality stated
  in Lemma 3 (`lem:count`, `main.tex:272-278`) for ordered pairs `(i, j)` (`i ≠ j`) at
  `n = 3, r = 50, q = 3, c = 1`.
* `Papers.arxiv_2306_07583.card_pathListSet_le`: the repaired version of Lemma 3 (`lem:count`)
  restoring the missing factor `2 ^ r` dropped between lines 314 and 315 of `main.tex`.
-/

public section

namespace Papers.arxiv_2306_07583

open Finset SimpleGraph

/-- **Exact counting bound for canonical strict pair lists (`strictPathListSet`)**:
for `1 ≤ c` and `2 * c ≤ q`,
`|(strictPathListSet n r q c)| ≤ n ^ q * C(q - c - 1, c - 1) / (c! * 2 ^ c) * (q - c) ^ r`. -/
theorem card_strictPathListSet_le {n r q c : ℕ} (hc : 1 ≤ c) (h2c : 2 * c ≤ q) :
    ((strictPathListSet n r q c).card : ℝ) ≤
      (n : ℝ) ^ q * ((q - c - 1).choose (c - 1) : ℝ) / ((c.factorial : ℝ) * 2 ^ c) *
        ((q - c : ℕ) : ℝ) ^ r := by
  classical
  have hfiber :
      (strictPathListSet n r q c).card ≤ (pathForests n q c).card * (q - c) ^ r := by
    have hmap : ∀ L ∈ strictPathListSet n r q c, strictPairGraph L ∈ pathForests n q c := by
      intro L hL
      exact (mem_pathForests_iff _).mpr ((mem_strictPathListSet_iff L).mp hL)
    have hsum : (strictPathListSet n r q c).card =
        ∑ G ∈ pathForests n q c,
          ((strictPathListSet n r q c).filter fun L => strictPairGraph L = G).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext L
        simp only [mem_biUnion, mem_filter]
        exact ⟨fun hL => ⟨strictPairGraph L, hmap L hL, hL, rfl⟩, fun ⟨_, _, hL, _⟩ => hL⟩
      · intro G₁ _ G₂ _ hne
        refine Finset.disjoint_left.mpr fun L h1 h2 => ?_
        simp only [mem_filter] at h1 h2
        exact hne (h1.2.symm.trans h2.2)
    rw [hsum]
    calc ∑ G ∈ pathForests n q c,
            ((strictPathListSet n r q c).filter fun L => strictPairGraph L = G).card
        ≤ ∑ _G ∈ pathForests n q c, (q - c) ^ r := by
          refine Finset.sum_le_sum fun G hG => ?_
          have hm : IsPathForest G ∧ (nonIsolated G).card = q ∧
              (nonSingletonComps G).card = c :=
            (mem_pathForests_iff G).mp hG
          have hedge_card : G.edgeFinset.card = q - c := by
            have := card_edgeFinset_add_nonSingletonComps G ((isPathForest_iff G).mp hm.1).1
            omega
          let ψ : (Fin r → StrictPair n) → (Fin r → Sym2 (Fin n)) :=
            fun L t => s((L t).1.1, (L t).1.2)
          have hinj : Set.InjOn ψ
              ((strictPathListSet n r q c).filter fun L => strictPairGraph L = G) := by
            intro L₁ _ L₂ _ hEq
            funext t
            have ht := congrFun hEq t
            dsimp only [ψ] at ht
            rw [Sym2.eq, Sym2.rel_iff'] at ht
            simp only [Prod.swap_prod_mk, Prod.mk.injEq] at ht
            rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Subtype.ext (Prod.ext h1 h2)
            · exfalso
              have hlt₁ := (L₁ t).2
              have hlt₂ := (L₂ t).2
              rw [h1, h2] at hlt₁
              exact lt_asymm hlt₁ hlt₂
          have hmaps : Set.MapsTo ψ
              ((strictPathListSet n r q c).filter fun L => strictPairGraph L = G)
              (Fintype.piFinset fun _ : Fin r => G.edgeFinset) := by
            intro L hL
            simp only [Finset.mem_coe, mem_filter] at hL
            simp only [Finset.mem_coe, Fintype.mem_piFinset, mem_edgeFinset]
            intro t
            rw [← hL.2, mem_edgeSet_strictPairGraph]
            exact ⟨t, rfl⟩
          calc ((strictPathListSet n r q c).filter fun L => strictPairGraph L = G).card
              ≤ (Fintype.piFinset fun _ : Fin r => G.edgeFinset).card :=
                Finset.card_le_card_of_injOn ψ hmaps hinj
            _ = (q - c) ^ r := by
                simp [Fintype.card_piFinset, hedge_card]
      _ = (pathForests n q c).card * (q - c) ^ r := by simp
  have hpf_le := card_pathForests_mul_le (n := n) hc h2c
  have hdenom_pos : (0 : ℝ) < (c.factorial : ℝ) * 2 ^ c := by positivity
  have h1 : ((strictPathListSet n r q c).card : ℝ) ≤
      ((pathForests n q c).card : ℝ) * ((q - c : ℕ) : ℝ) ^ r := by
    exact_mod_cast hfiber
  have h2 : ((pathForests n q c).card : ℝ) ≤
      (n : ℝ) ^ q * ((q - c - 1).choose (c - 1) : ℝ) / ((c.factorial : ℝ) * 2 ^ c) := by
    rw [le_div_iff₀ hdenom_pos]
    exact_mod_cast hpf_le
  calc ((strictPathListSet n r q c).card : ℝ)
      ≤ ((pathForests n q c).card : ℝ) * ((q - c : ℕ) : ℝ) ^ r := h1
    _ ≤ (n : ℝ) ^ q * ((q - c - 1).choose (c - 1) : ℝ) / ((c.factorial : ℝ) * 2 ^ c) *
        ((q - c : ℕ) : ℝ) ^ r :=
      mul_le_mul_of_nonneg_right h2 (by positivity)

/-- Lower bound on `|(pathListSet 3 r 3 1)|` for symbolic `r`: every `r`-tuple of directed edges
of `pathGraph 3` that uses both edges `{0, 1}` and `{1, 2}` lies in `pathListSet 3 r 3 1`. -/
private lemma card_pathListSet_three_one_ge (r : ℕ) :
    4 ^ r - 2 * 2 ^ r ≤ (pathListSet 3 r 3 1).card := by
  classical
  let edge4 : Fin 4 → OrderedPair 3
    | ⟨0, _⟩ => ⟨(0, 1), by decide⟩
    | ⟨1, _⟩ => ⟨(1, 0), by decide⟩
    | ⟨2, _⟩ => ⟨(1, 2), by decide⟩
    | ⟨3, _⟩ => ⟨(2, 1), by decide⟩
  have hedge4_inj : Function.Injective edge4 := by decide
  let goodFuns : Finset (Fin r → Fin 4) :=
    Finset.univ.filter fun f =>
      (∃ t : Fin r, f t = 0 ∨ f t = 1) ∧ (∃ t : Fin r, f t = 2 ∨ f t = 3)
  let G0 : SimpleGraph (Fin 3) := SimpleGraph.pathGraph 3
  have hG0_adj (u v : Fin 3) :
      G0.Adj u v ↔
        (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) := by
    simp only [G0, SimpleGraph.pathGraph_adj]
    fin_cases u <;> fin_cases v <;> decide
  have hG0_eq : ∀ f ∈ goodFuns, pairGraph (edge4 ∘ f) = G0 := by
    intro f hf
    simp only [goodFuns, mem_filter, mem_univ, true_and] at hf
    obtain ⟨⟨t1, ht1⟩, ⟨t2, ht2⟩⟩ := hf
    ext u v
    rw [pairGraph_adj, hG0_adj]
    constructor
    · rintro ⟨t, ht⟩
      dsimp only [Function.comp_apply] at ht
      have hcases : f t = 0 ∨ f t = 1 ∨ f t = 2 ∨ f t = 3 := by
        have := (f t).2; omega
      rcases hcases with h | h | h | h <;> simp only [h, edge4] at ht <;> tauto
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · refine ⟨t1, ?_⟩; rcases ht1 with h | h <;> simp [h, edge4]
      · refine ⟨t1, ?_⟩; rcases ht1 with h | h <;> simp [h, edge4]
      · refine ⟨t2, ?_⟩; rcases ht2 with h | h <;> simp [h, edge4]
      · refine ⟨t2, ?_⟩; rcases ht2 with h | h <;> simp [h, edge4]
  have hG0_pf : IsPathForest G0 := by
    rw [isPathForest_iff]
    refine ⟨SimpleGraph.isAcyclic_pathGraph 3, fun v => ?_⟩
    rw [vertDeg_eq_degree]
    fin_cases v <;> decide
  have hG0_ni : (nonIsolated G0).card = 3 := by
    have : nonIsolated G0 = Finset.univ := by
      ext v
      simp only [mem_nonIsolated_iff, mem_univ, iff_true]
      fin_cases v
      · exact ⟨1, (hG0_adj 0 1).mpr (by simp)⟩
      · exact ⟨0, (hG0_adj 1 0).mpr (by simp)⟩
      · exact ⟨1, (hG0_adj 2 1).mpr (by simp)⟩
    rw [this]; simp
  have hG0_nc : (nonSingletonComps G0).card = 1 := by
    have hconn : G0.Connected := SimpleGraph.connected_pathGraph_add_one 2
    have hsub : Subsingleton G0.ConnectedComponent := ⟨fun K₁ K₂ => by
      obtain ⟨v₁, hv₁⟩ := K₁.nonempty_supp
      obtain ⟨v₂, hv₂⟩ := K₂.nonempty_supp
      rw [ConnectedComponent.mem_supp_iff] at hv₁ hv₂
      rw [← hv₁, ← hv₂]
      exact ConnectedComponent.sound (hconn v₁ v₂)⟩
    have hself : (0 : Fin 3) ∈ (G0.connectedComponentMk 0).supp := by
      rw [ConnectedComponent.mem_supp_iff]
    have heq : nonSingletonComps G0 = {G0.connectedComponentMk 0} := by
      ext K
      simp only [mem_nonSingletonComps_iff, mem_singleton]
      constructor
      · intro _; exact hsub.elim K _
      · rintro rfl; exact ⟨0, hself, 1, (hG0_adj 0 1).mpr (by simp)⟩
    rw [heq, Finset.card_singleton]
  have hcard_ge : goodFuns.card ≤ (pathListSet 3 r 3 1).card := by
    refine Finset.card_le_card_of_injOn (fun f => edge4 ∘ f) ?_ ?_
    · intro f hf
      rw [Finset.mem_coe, mem_pathListSet_iff, hG0_eq f hf]
      exact ⟨hG0_pf, hG0_ni, hG0_nc⟩
    · intro f₁ _ f₂ _ hEq
      funext t
      exact hedge4_inj (congrFun hEq t)
  have hgood_card : 4 ^ r - 2 * 2 ^ r ≤ goodFuns.card := by
    let bad1 : Finset (Fin r → Fin 4) := Finset.univ.filter fun f => ∀ t, f t = 2 ∨ f t = 3
    let bad2 : Finset (Fin r → Fin 4) := Finset.univ.filter fun f => ∀ t, f t = 0 ∨ f t = 1
    have hcov : Finset.univ ⊆ goodFuns ∪ (bad1 ∪ bad2) := by
      intro f _
      by_cases h1 : ∃ t, f t = 0 ∨ f t = 1
      · by_cases h2 : ∃ t, f t = 2 ∨ f t = 3
        · exact Finset.mem_union_left _ (by simp [goodFuns, h1, h2])
        · push Not at h2
          refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
          simp only [bad2, mem_filter, mem_univ, true_and]
          intro t
          have ht := h2 t
          have hlt := (f t).2
          omega
      · push Not at h1
        refine Finset.mem_union_right _ (Finset.mem_union_left _ ?_)
        simp only [bad1, mem_filter, mem_univ, true_and]
        intro t
        have ht := h1 t
        have hlt := (f t).2
        omega
    have hb1 : bad1.card ≤ 2 ^ r := by
      have : bad1 ⊆ Fintype.piFinset (fun _ : Fin r => ({2, 3} : Finset (Fin 4))) := by
        intro f hf
        simp only [bad1, mem_filter, mem_univ, true_and] at hf
        simp only [Fintype.mem_piFinset, mem_insert, mem_singleton]
        exact hf
      exact (Finset.card_le_card this).trans (by simp [Fintype.card_piFinset])
    have hb2 : bad2.card ≤ 2 ^ r := by
      have : bad2 ⊆ Fintype.piFinset (fun _ : Fin r => ({0, 1} : Finset (Fin 4))) := by
        intro f hf
        simp only [bad2, mem_filter, mem_univ, true_and] at hf
        simp only [Fintype.mem_piFinset, mem_insert, mem_singleton]
        exact hf
      exact (Finset.card_le_card this).trans (by simp [Fintype.card_piFinset])
    have huniv : (Finset.univ : Finset (Fin r → Fin 4)).card = 4 ^ r := by simp
    have hle1 := Finset.card_le_card hcov
    have hle2 := Finset.card_union_le goodFuns (bad1 ∪ bad2)
    have hle3 := Finset.card_union_le bad1 bad2
    omega
  exact hgood_card.trans hcard_ge

/-- Symbolic real inequality proving that the literal Lemma 3 bound fails at `r = 50`. -/
private lemma counterexample_real_lt {r : ℕ} (hr : r = 50) :
    (4 * Real.exp 1 * (r : ℝ) / (3 : ℝ)) ^ (3 - 1) *
        (3 : ℝ) ^ r * (3 : ℝ) ^ 3 * ((3 : ℝ) ^ (-(1 : ℤ))) <
      ((4 ^ r - 2 * 2 ^ r : ℕ) : ℝ) := by
  have hr1 : 1 ≤ r := by omega
  have h2le : 2 * 2 ^ r ≤ 4 ^ r := by
    calc 2 * 2 ^ r ≤ 2 ^ r * 2 ^ r := Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) 2)
      _ = (2 * 2) ^ r := (Nat.mul_pow 2 2 r).symm
      _ = 4 ^ r := rfl
  have hsub : ((4 ^ r - 2 * 2 ^ r : ℕ) : ℝ) = (4 : ℝ) ^ r - 2 * (2 : ℝ) ^ r := by
    rw [Nat.cast_sub h2le, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
    norm_num
  rw [hsub]
  have he3 : Real.exp 1 < 3 := Real.exp_one_lt_three
  have hr_val : (r : ℝ) = 50 := by exact_mod_cast hr
  have h1 : (4 * Real.exp 1 * (r : ℝ) / 3) ^ (3 - 1) < (200 : ℝ) ^ 2 := by
    have hpos : (0 : ℝ) ≤ 4 * Real.exp 1 * (r : ℝ) / 3 := by positivity
    have hlt : 4 * Real.exp 1 * (r : ℝ) / 3 < 200 := by rw [hr_val]; linarith
    have hexp : (3 - 1 : ℕ) = 2 := rfl
    rw [hexp]
    nlinarith
  have h2 : (4 * Real.exp 1 * (r : ℝ) / (3 : ℝ)) ^ (3 - 1) *
        (3 : ℝ) ^ r * (3 : ℝ) ^ 3 * ((3 : ℝ) ^ (-(1 : ℤ))) <
      (200 : ℝ) ^ 2 * (3 : ℝ) ^ r * (3 : ℝ) ^ 3 * ((3 : ℝ) ^ (-(1 : ℤ))) := by
    gcongr
  have hcoef : (200 : ℝ) ^ 2 * (3 : ℝ) ^ 3 * ((3 : ℝ) ^ (-(1 : ℤ))) = 360000 := by norm_num
  have hrat5 : (4 : ℝ) < ((4 : ℝ) / 3) ^ 5 := by norm_num
  have hratr : (4 : ℝ) ^ 10 < ((4 : ℝ) / 3) ^ r := by
    have hr50 : r = 5 * 10 := by omega
    rw [hr50, pow_mul]
    exact pow_lt_pow_left₀ hrat5 (by positivity) (by omega)
  have h410 : (360002 : ℝ) < (4 : ℝ) ^ 10 := by norm_num
  have h23 : ((2 : ℝ) / 3) ^ r ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  have hdiv : (360000 : ℝ) < ((4 : ℝ) / 3) ^ r - 2 * ((2 : ℝ) / 3) ^ r := by linarith
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ r := by positivity
  have hmul := mul_lt_mul_of_pos_right hdiv h3pos
  have hrhs : (((4 : ℝ) / 3) ^ r - 2 * ((2 : ℝ) / 3) ^ r) * (3 : ℝ) ^ r =
      (4 : ℝ) ^ r - 2 * (2 : ℝ) ^ r := by
    rw [sub_mul, mul_assoc, div_pow, div_pow]
    field_simp [h3pos.ne']
  have hlhs_eq :
      (200 : ℝ) ^ 2 * (3 : ℝ) ^ r * (3 : ℝ) ^ 3 * ((3 : ℝ) ^ (-(1 : ℤ))) =
        360000 * (3 : ℝ) ^ r := by
    calc (200 : ℝ) ^ 2 * (3 : ℝ) ^ r * (3 : ℝ) ^ 3 * ((3 : ℝ) ^ (-(1 : ℤ)))
        = ((200 : ℝ) ^ 2 * (3 : ℝ) ^ 3 * ((3 : ℝ) ^ (-(1 : ℤ)))) * (3 : ℝ) ^ r := by ring
      _ = 360000 * (3 : ℝ) ^ r := by rw [hcoef]
  linarith

/-- **Counterexample to the literal inequality of Lemma 3 (`lem:count`, `main.tex:272-278`)**:
for ordered lists of `r = 50` ordered pairs `(i, j)` (`i ≠ j`) on `n = 3` vertices with `q = 3`
non-isolated vertices and `c = 1` connected component, the hypotheses `q ≤ 2 * r` and `c ≤ q / 2`
hold, yet the literal claimed upper bound `(4 * e * r / q) ^ (q - c) * q ^ r * n ^ q * q ^ (-c)`
is strictly smaller than `|(pathListSet n r q c)|`.

The gap arises between lines 314 and 315 of `main.tex`, where the factor
`2 ^ (q - c) * 2 ^ (r - (q - c)) = 2 ^ r` was omitted. -/
theorem lemma_count_counterexample :
    ∃ (n r q c : ℕ), q ≤ 2 * r ∧ c ≤ q / 2 ∧
      (4 * Real.exp 1 * (r : ℝ) / (q : ℝ)) ^ (q - c) *
          (q : ℝ) ^ r * (n : ℝ) ^ q * ((q : ℝ) ^ (-(c : ℤ))) <
        ((pathListSet n r q c).card : ℝ) := by
  refine ⟨3, 50, 3, 1, by omega, by omega, ?_⟩
  have hcard : ((4 ^ 50 - 2 * 2 ^ 50 : ℕ) : ℝ) ≤ ((pathListSet 3 50 3 1).card : ℝ) := by
    exact_mod_cast card_pathListSet_three_one_ge 50
  exact lt_of_lt_of_le (counterexample_real_lt rfl) hcard

/-- **Repaired Lemma 3 (`lem:count`, `main.tex:272-278, 300-316`)**:
for all `1 ≤ c`, `2 * c ≤ q`, `q - c ≤ r`, restoring the missing factor `2 ^ r` from `main.tex:314`,
`|(pathListSet n r q c)| ≤ 2 ^ r * (4 * e * r / q) ^ (q - c) * q ^ r * n ^ q * q ^ (-c)`. -/
theorem card_pathListSet_le {n r q c : ℕ} (hc : 1 ≤ c) (h2c : 2 * c ≤ q) (hqr : q - c ≤ r) :
    ((pathListSet n r q c).card : ℝ) ≤
      (2 : ℝ) ^ r * (4 * Real.exp 1 * (r : ℝ) / (q : ℝ)) ^ (q - c) *
        (q : ℝ) ^ r * (n : ℝ) ^ q * ((q : ℝ) ^ (-(c : ℤ))) := by
  classical
  let canon : (Fin r → OrderedPair n) → (Fin r → StrictPair n) × (Fin r → Bool) :=
    fun L =>
      (fun t => if h : (L t).1.1 < (L t).1.2 then ⟨(L t).1, h⟩
                else ⟨((L t).1.2, (L t).1.1), lt_of_le_of_ne (not_lt.mp h) (L t).2.symm⟩,
       fun t => decide ((L t).1.1 < (L t).1.2))
  have hgraph_eq (L : Fin r → OrderedPair n) :
      strictPairGraph (canon L).1 = pairGraph L := by
    ext u v
    rw [strictPairGraph_adj, pairGraph_adj]
    refine exists_congr fun t => ?_
    dsimp only [canon]
    split_ifs <;> tauto
  have hcard_ord : (pathListSet n r q c).card ≤ 2 ^ r * (strictPathListSet n r q c).card := by
    have hmul : 2 ^ r * (strictPathListSet n r q c).card =
        ((strictPathListSet n r q c) ×ˢ (Finset.univ : Finset (Fin r → Bool))).card := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, mul_comm]
    rw [hmul]
    refine Finset.card_le_card_of_injOn canon ?_ ?_
    · intro L hL
      rw [Finset.mem_coe, mem_pathListSet_iff] at hL
      rw [Finset.mem_coe, Finset.mem_product]
      refine ⟨(mem_strictPathListSet_iff _).mpr ?_, Finset.mem_univ _⟩
      rw [hgraph_eq L]
      exact hL
    · intro L₁ _ L₂ _ hEq
      funext t
      have h1 := congrFun (congrArg Prod.fst hEq) t
      have h2 := congrFun (congrArg Prod.snd hEq) t
      dsimp only [canon] at h1 h2
      by_cases ht₁ : (L₁ t).1.1 < (L₁ t).1.2
      · have ht₂ : (L₂ t).1.1 < (L₂ t).1.2 := by simpa [ht₁] using h2.symm
        simp only [ht₁, ht₂, ↓reduceDIte] at h1
        exact Subtype.ext (Subtype.mk.inj h1)
      · have ht₂ : ¬ (L₂ t).1.1 < (L₂ t).1.2 := by simpa [ht₁] using h2.symm
        simp only [ht₁, ht₂, ↓reduceDIte] at h1
        have hp := Subtype.mk.inj h1
        simp only [Prod.mk.injEq] at hp
        exact Subtype.ext (Prod.ext hp.2 hp.1)
  have hstrict := card_strictPathListSet_le (n := n) (r := r) hc h2c
  have hord_real : ((pathListSet n r q c).card : ℝ) ≤
      (2 : ℝ) ^ r * ((strictPathListSet n r q c).card : ℝ) := by
    exact_mod_cast hcard_ord
  have hqpos : (0 : ℝ) < (q : ℝ) := by
    have : 0 < q := by omega
    exact_mod_cast this
  have hchoose_le : ((q - c - 1).choose (c - 1) : ℝ) ≤ (2 : ℝ) ^ (q - c) := by
    have h1 : (q - c - 1).choose (c - 1) ≤ 2 ^ (q - c - 1) := by
      have := Nat.sum_range_choose (q - c - 1)
      by_cases hle : c - 1 ≤ q - c - 1
      · calc (q - c - 1).choose (c - 1)
            ≤ ∑ i ∈ Finset.range ((q - c - 1) + 1), (q - c - 1).choose i :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
          _ = 2 ^ (q - c - 1) := this
      · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _
    have h2 : 2 ^ (q - c - 1) ≤ 2 ^ (q - c) := Nat.pow_le_pow_right (by omega) (by omega)
    exact_mod_cast h1.trans h2
  have hqcq : ((q - c : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.sub_le q c
  have hrq : (q : ℝ) ≤ 2 * (r : ℝ) := by
    have : q ≤ 2 * r := by omega
    exact_mod_cast this
  have hq_inv : ((q : ℝ) ^ (-(c : ℤ))) = ((q : ℝ) ^ c)⁻¹ := by
    rw [zpow_neg, zpow_natCast]
  have hqc_le_q : ((q - c : ℕ) : ℝ) ^ r ≤ (q : ℝ) ^ r := by gcongr
  have hcomp :
      (n : ℝ) ^ q * ((q - c - 1).choose (c - 1) : ℝ) / ((c.factorial : ℝ) * 2 ^ c) *
          ((q - c : ℕ) : ℝ) ^ r ≤
        (4 * Real.exp 1 * (r : ℝ) / (q : ℝ)) ^ (q - c) *
          (q : ℝ) ^ r * (n : ℝ) ^ q * ((q : ℝ) ^ (-(c : ℤ))) := by
    rw [hq_inv]
    have hkey : ((q - c - 1).choose (c - 1) : ℝ) / ((c.factorial : ℝ) * 2 ^ c) ≤
        (4 * Real.exp 1 * (r : ℝ) / (q : ℝ)) ^ (q - c) * ((q : ℝ) ^ c)⁻¹ := by
      have hdenom : (0 : ℝ) < (c.factorial : ℝ) * 2 ^ c := by positivity
      have hqcp : (0 : ℝ) < (q : ℝ) ^ c := by positivity
      rw [div_le_iff₀ hdenom]
      have hc_fact : (c : ℝ) ^ c / (c.factorial : ℝ) ≤ Real.exp (c : ℝ) :=
        Real.pow_div_factorial_le_exp (x := (c : ℝ)) (Nat.cast_nonneg c) c
      have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
      have hcfact_pos : (0 : ℝ) < (c.factorial : ℝ) := by positivity
      have hx2 : (2 : ℝ) ≤ (q : ℝ) / (c : ℝ) := by
        rw [le_div_iff₀ hc_pos]
        exact_mod_cast h2c
      have hexp_ge : (q : ℝ) / (c : ℝ) ≤ 2 * Real.exp ((q : ℝ) / (c : ℝ) - 2) := by
        have hlin := Real.add_one_le_exp ((q : ℝ) / (c : ℝ) - 2)
        nlinarith
      have hpow_ge : ((q : ℝ) / (c : ℝ)) ^ c ≤ (2 * Real.exp ((q : ℝ) / (c : ℝ) - 2)) ^ c :=
        pow_le_pow_left₀ (by positivity) hexp_ge c
      have hexp_mul :
          (Real.exp ((q : ℝ) / (c : ℝ) - 2)) ^ c = Real.exp ((q : ℝ) - 2 * (c : ℝ)) := by
        rw [← Real.exp_nat_mul]
        congr 1
        field_simp
      have h4er : (2 * Real.exp 1 : ℝ) ≤ 4 * Real.exp 1 * (r : ℝ) / (q : ℝ) := by
        rw [le_div_iff₀ hqpos]
        have hepos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
        nlinarith
      have hpow_base : (2 * Real.exp 1 : ℝ) ^ (q - c) ≤
          (4 * Real.exp 1 * (r : ℝ) / (q : ℝ)) ^ (q - c) :=
        pow_le_pow_left₀ (by positivity) h4er (q - c)
      have hq_sub : ((q - c : ℕ) : ℝ) = (q : ℝ) - (c : ℝ) := by
        rw [Nat.cast_sub (by omega)]
      have hmain_ineq : (2 : ℝ) ^ (q - c) * (q : ℝ) ^ c ≤
          (2 * Real.exp 1 : ℝ) ^ (q - c) * ((c.factorial : ℝ) * (2 : ℝ) ^ c) := by
        have h1 : (q : ℝ) ^ c ≤
            (2 : ℝ) ^ c * Real.exp ((q : ℝ) - 2 * (c : ℝ)) * (c : ℝ) ^ c := by
          rw [mul_pow, hexp_mul, div_pow, div_le_iff₀ (pow_pos hc_pos c)] at hpow_ge
          linarith
        have h2 : (c : ℝ) ^ c ≤ (c.factorial : ℝ) * Real.exp (c : ℝ) := by
          rw [div_le_iff₀ hcfact_pos] at hc_fact
          linarith
        have h3 : (q : ℝ) ^ c ≤
            (2 : ℝ) ^ c * Real.exp ((q : ℝ) - (c : ℝ)) * (c.factorial : ℝ) := by
          calc (q : ℝ) ^ c
              ≤ (2 : ℝ) ^ c * Real.exp ((q : ℝ) - 2 * (c : ℝ)) * (c : ℝ) ^ c := h1
            _ ≤ (2 : ℝ) ^ c * Real.exp ((q : ℝ) - 2 * (c : ℝ)) *
                  ((c.factorial : ℝ) * Real.exp (c : ℝ)) := by gcongr
            _ = (2 : ℝ) ^ c * (Real.exp ((q : ℝ) - 2 * (c : ℝ)) * Real.exp (c : ℝ)) *
                  (c.factorial : ℝ) := by ring
            _ = (2 : ℝ) ^ c * Real.exp ((q : ℝ) - (c : ℝ)) * (c.factorial : ℝ) := by
                have hexp_eq : (q : ℝ) - 2 * (c : ℝ) + (c : ℝ) = (q : ℝ) - (c : ℝ) := by ring
                rw [← Real.exp_add, hexp_eq]
        have h4 : (Real.exp 1) ^ (q - c) = Real.exp ((q : ℝ) - (c : ℝ)) := by
          rw [← Real.exp_nat_mul, mul_one, hq_sub]
        calc (2 : ℝ) ^ (q - c) * (q : ℝ) ^ c
            ≤ (2 : ℝ) ^ (q - c) * ((2 : ℝ) ^ c * Real.exp ((q : ℝ) - (c : ℝ)) *
                (c.factorial : ℝ)) := by gcongr
          _ = (2 : ℝ) ^ (q - c) * (Real.exp 1) ^ (q - c) * ((c.factorial : ℝ) * (2 : ℝ) ^ c) := by
              rw [h4]; ring
          _ = (2 * Real.exp 1 : ℝ) ^ (q - c) * ((c.factorial : ℝ) * (2 : ℝ) ^ c) := by
              rw [mul_pow]
      have hfinal : ((q - c - 1).choose (c - 1) : ℝ) * (q : ℝ) ^ c ≤
          (4 * Real.exp 1 * (r : ℝ) / (q : ℝ)) ^ (q - c) * ((c.factorial : ℝ) * (2 : ℝ) ^ c) := by
        calc ((q - c - 1).choose (c - 1) : ℝ) * (q : ℝ) ^ c
            ≤ (2 : ℝ) ^ (q - c) * (q : ℝ) ^ c := by gcongr
          _ ≤ (2 * Real.exp 1 : ℝ) ^ (q - c) * ((c.factorial : ℝ) * (2 : ℝ) ^ c) := hmain_ineq
          _ ≤ (4 * Real.exp 1 * (r : ℝ) / (q : ℝ)) ^ (q - c) *
                ((c.factorial : ℝ) * (2 : ℝ) ^ c) := by gcongr
      calc ((q - c - 1).choose (c - 1) : ℝ)
          = ((q - c - 1).choose (c - 1) : ℝ) * (q : ℝ) ^ c * ((q : ℝ) ^ c)⁻¹ := by
              rw [mul_inv_cancel_right₀ hqcp.ne']
        _ ≤ (4 * Real.exp 1 * (r : ℝ) / (q : ℝ)) ^ (q - c) *
              ((c.factorial : ℝ) * (2 : ℝ) ^ c) * ((q : ℝ) ^ c)⁻¹ := by gcongr
        _ = (4 * Real.exp 1 * (r : ℝ) / (q : ℝ)) ^ (q - c) * ((q : ℝ) ^ c)⁻¹ *
              ((c.factorial : ℝ) * (2 : ℝ) ^ c) := by ring
    calc (n : ℝ) ^ q * ((q - c - 1).choose (c - 1) : ℝ) / ((c.factorial : ℝ) * 2 ^ c) *
            ((q - c : ℕ) : ℝ) ^ r
        = (n : ℝ) ^ q * (((q - c - 1).choose (c - 1) : ℝ) / ((c.factorial : ℝ) * 2 ^ c)) *
            ((q - c : ℕ) : ℝ) ^ r := by ring
      _ ≤ (n : ℝ) ^ q * ((4 * Real.exp 1 * (r : ℝ) / (q : ℝ)) ^ (q - c) * ((q : ℝ) ^ c)⁻¹) *
            (q : ℝ) ^ r := by gcongr
      _ = (4 * Real.exp 1 * (r : ℝ) / (q : ℝ)) ^ (q - c) *
            (q : ℝ) ^ r * (n : ℝ) ^ q * ((q : ℝ) ^ c)⁻¹ := by ring
  calc ((pathListSet n r q c).card : ℝ)
      ≤ (2 : ℝ) ^ r * ((strictPathListSet n r q c).card : ℝ) := hord_real
    _ ≤ (2 : ℝ) ^ r *
          ((n : ℝ) ^ q * ((q - c - 1).choose (c - 1) : ℝ) / ((c.factorial : ℝ) * 2 ^ c) *
            ((q - c : ℕ) : ℝ) ^ r) := by gcongr
    _ ≤ (2 : ℝ) ^ r *
          ((4 * Real.exp 1 * (r : ℝ) / (q : ℝ)) ^ (q - c) *
            (q : ℝ) ^ r * (n : ℝ) ^ q * ((q : ℝ) ^ (-(c : ℤ)))) := by gcongr
    _ = (2 : ℝ) ^ r * (4 * Real.exp 1 * (r : ℝ) / (q : ℝ)) ^ (q - c) *
          (q : ℝ) ^ r * (n : ℝ) ^ q * ((q : ℝ) ^ (-(c : ℤ))) := by ring

end Papers.arxiv_2306_07583
