module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mason DiCicco, Henry Poskanzer, Daniel
   Reichman, "Inoculation strategies for bounded degree graphs", arXiv:2304.12303,
   https://arxiv.org/abs/2304.12303. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
public import Papers.arxiv_2304_12303.Defs

import CslibFrontier.Foundations.MeasureTheory.Constructions.SimpleGraph
import CslibFrontier.Foundations.Probability.Combinatorics.BinomialRandomGraph.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2304_12303.Expanders
import Papers.arxiv_2304_12303.RandomGraphDFS
import Papers.arxiv_2304_12303.RandomGraphLaw

/-!
# Price of Anarchy for Supercritical Binomial Random Graphs

Formalizes **Theorem `th:randomPOA`** (`main.tex:551-554, 681-684`) of Mason DiCicco, Henry
Poskanzer, and Daniel Reichman, *Inoculation strategies for bounded degree graphs*
(`arXiv:2304.12303`), unconditionally under standard Lean axioms on Mathlib's canonical binomial
random graph `SimpleGraph.binomialRandom (Fin n) (p n)`.

## Main results

* `tendsto_binomialRandom_inoculationPoA_le`: **Theorem `th:randomPOA`** (`main.tex:551-554,
  681-684`), proving that for every `ε > 0`, there is `M > 0` such that `PoA(G(n, p)) ≤ M` with
  probability tending to `1` whenever `p(n) ≥ (1 + ε) / n` eventually.
-/

public section

public section

namespace Papers.arxiv_2304_12303

open Finset Filter MeasureTheory SimpleGraph
open scoped unitInterval Topology

section RoundTwoSprinkling

/-- A fixed list `l` of `L` distinct vertices forming a simple path in `G₁`, partitioned into
`K = L / b` contiguous blocks of size `b`, is well-connected by `G₂` if every pair of disjoint
sets of `r = K / 4` blocks has a `G₂`-edge between them. -/
private def BlocksWellConnected {n : ℕ} (l : List (Fin n)) (b K r : ℕ)
    (G₂ : SimpleGraph (Fin n)) : Prop :=
  ∀ (A B : Finset (Fin K)), Disjoint A B → A.card = r → B.card = r →
    ∃ i ∈ A, ∃ j ∈ B, ∃ a : Fin b, ∃ c : Fin b,
      ∃ (ha : i.1 * b + a.1 < l.length) (hc : j.1 * b + c.1 < l.length),
        G₂.Adj (l[i.1 * b + a.1]'ha) (l[j.1 * b + c.1]'hc)

private lemma blocksWellConnected_implies_dismantlingResistant {n : ℕ}
    {G₁ G₂ : SimpleGraph (Fin n)} {l : List (Fin n)} (hnd : l.Nodup) (hch : l.IsChain G₁.Adj)
    {b K : ℕ} (hb : 1 ≤ b) (hK8 : 8 ≤ K) (hKb : K * b ≤ l.length)
    {δ η : ℝ} (hδ : δ * (n : ℝ) ≤ (K / 8 : ℕ)) (hη : η * (n : ℝ) ≤ ((b * (K / 4) : ℕ) : ℝ))
    (hgood : BlocksWellConnected l b K (K / 4) G₂) :
    IsDismantlingResistant (G₁ ⊔ G₂) δ η := by
  classical
  set r := K / 4
  have hidx_lt : ∀ (i : Fin K) (a : Fin b), i.1 * b + a.1 < l.length := fun i a ↦ by
    have h1 : i.1 * b + b ≤ K * b := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right b i.2
    omega
  let vert : Fin K → Fin b → Fin n := fun i a ↦ l[i.1 * b + a.1]'(hidx_lt i a)
  have hvert_inj : ∀ {i₁ i₂ : Fin K} {a₁ a₂ : Fin b},
      vert i₁ a₁ = vert i₂ a₂ → i₁ = i₂ ∧ a₁ = a₂ := by
    intro i₁ i₂ a₁ a₂ hEq
    have hidx := (List.nodup_iff_injective_getElem.mp hnd)
      (a₁ := ⟨i₁.1 * b + a₁.1, hidx_lt i₁ a₁⟩)
      (a₂ := ⟨i₂.1 * b + a₂.1, hidx_lt i₂ a₂⟩) hEq
    have hval : i₁.1 * b + a₁.1 = i₂.1 * b + a₂.1 := congrArg Fin.val hidx
    have ha1 := a₁.2; have ha2 := a₂.2
    have hi : i₁.1 = i₂.1 := by
      have hd1 : (i₁.1 * b + a₁.1) / b = i₁.1 := by
        rw [mul_comm i₁.1 b, Nat.mul_add_div (by omega), Nat.div_eq_of_lt ha1, add_zero]
      have hd2 : (i₂.1 * b + a₂.1) / b = i₂.1 := by
        rw [mul_comm i₂.1 b, Nat.mul_add_div (by omega), Nat.div_eq_of_lt ha2, add_zero]
      rw [← hd1, ← hd2, hval]
    have ha : a₁.1 = a₂.1 := by rw [hi] at hval; omega
    exact ⟨Fin.ext hi, Fin.ext ha⟩
  intro s hs
  rw [Fintype.card_fin] at hs
  let Alive : Finset (Fin K) := Finset.univ.filter fun i ↦ ∀ a : Fin b, s (vert i a) = false
  have hdead_le : (Finset.univ \ Alive).card ≤ (inoculatedSet s).card := by
    refine Finset.card_le_card_of_injOn
      (fun i ↦ if h : ∃ a : Fin b, s (vert i a) = true then vert i h.choose else vert i ⟨0, hb⟩)
      ?_ ?_
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ, true_and, Alive,
        Finset.mem_filter, not_forall] at hi
      obtain ⟨a, ha⟩ := hi
      have hex : ∃ a : Fin b, s (vert i a) = true := ⟨a, Bool.eq_true_of_not_eq_false ha⟩
      simp only [hex, ↓reduceDIte, Finset.mem_coe, mem_inoculatedSet]
      exact hex.choose_spec
    · intro i₁ hi₁ i₂ hi₂ hEq
      simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ, true_and, Alive,
        Finset.mem_filter, not_forall] at hi₁ hi₂
      have hex1 : ∃ a : Fin b, s (vert i₁ a) = true := by
        obtain ⟨a, ha⟩ := hi₁; exact ⟨a, Bool.eq_true_of_not_eq_false ha⟩
      have hex2 : ∃ a : Fin b, s (vert i₂ a) = true := by
        obtain ⟨a, ha⟩ := hi₂; exact ⟨a, Bool.eq_true_of_not_eq_false ha⟩
      simp only [hex1, hex2, ↓reduceDIte] at hEq
      exact (hvert_inj hEq).1
  have hI_le : (inoculatedSet s).card ≤ K / 8 := by
    have : ((inoculatedSet s).card : ℝ) ≤ ((K / 8 : ℕ) : ℝ) := hs.trans hδ
    exact_mod_cast this
  have hAlive_card : K - K / 8 ≤ Alive.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Alive)
    rw [Finset.card_univ, Fintype.card_fin] at h1
    omega
  -- Every alive block lies inside a single connected component of `attackGraph (G₁ ⊔ G₂) s`.
  have hblock_reach : ∀ (i : Fin K) (hi : i ∈ Alive) (a : Fin b),
      (attackGraph (G₁ ⊔ G₂) s).Reachable
        ⟨vert i ⟨0, hb⟩, (Finset.mem_filter.mp hi).2 ⟨0, hb⟩⟩
        ⟨vert i a, (Finset.mem_filter.mp hi).2 a⟩ := by
    intro i hi a
    have hall := (Finset.mem_filter.mp hi).2
    have hrec : ∀ k (hk : k < b),
        (attackGraph (G₁ ⊔ G₂) s).Reachable
          ⟨vert i ⟨0, hb⟩, hall ⟨0, hb⟩⟩ ⟨vert i ⟨k, hk⟩, hall ⟨k, hk⟩⟩ := by
      intro k
      induction k with
      | zero => intro _; exact .rfl
      | succ k ih =>
        intro hk
        have hk' : k < b := by omega
        have hadj1 : G₁.Adj (vert i ⟨k, hk'⟩) (vert i ⟨k + 1, hk⟩) := by
          have hstep := List.isChain_iff_getElem.mp hch (i.1 * b + k) (by
            have := hidx_lt i ⟨k + 1, hk⟩; omega)
          simpa only [vert, Nat.add_assoc] using hstep
        have hadj : (attackGraph (G₁ ⊔ G₂) s).Adj
            ⟨vert i ⟨k, hk'⟩, hall ⟨k, hk'⟩⟩ ⟨vert i ⟨k + 1, hk⟩, hall ⟨k + 1, hk⟩⟩ :=
          (attackGraph_adj _ _ _ _).mpr (Or.inl hadj1)
        exact (ih hk').trans (SimpleGraph.Adj.reachable hadj)
    exact hrec a.1 a.2
  have hAlive_ne : Alive.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i₀, hi₀⟩ := hAlive_ne
  let v₀ : {x : Fin n // s x = false} := ⟨vert i₀ ⟨0, hb⟩, (Finset.mem_filter.mp hi₀).2 ⟨0, hb⟩⟩
  let compOf : ∀ i : Fin K, i ∈ Alive → (attackGraph (G₁ ⊔ G₂) s).ConnectedComponent :=
    fun i hi ↦ (attackGraph (G₁ ⊔ G₂) s).connectedComponentMk
      ⟨vert i ⟨0, hb⟩, (Finset.mem_filter.mp hi).2 ⟨0, hb⟩⟩
  by_contra hno
  push Not at hno
  simp only [Fintype.card_fin] at hno
  have hfiber_lt : ∀ C ∈ attackComponents (G₁ ⊔ G₂) s,
      (Alive.filter fun i ↦ ∃ hi : i ∈ Alive, compOf i hi = C).card < r := by
    intro C hC
    have hC_lt : C.supp.ncard < b * r := by
      have : (C.supp.ncard : ℝ) < ((b * r : ℕ) : ℝ) := lt_of_lt_of_le (hno C hC) hη
      exact_mod_cast this
    let F := Alive.filter fun i ↦ ∃ hi : i ∈ Alive, compOf i hi = C
    have hcard_ge : F.card * b ≤ C.supp.ncard := by
      have h1 : C.supp.ncard =
          (Finset.univ.filter fun v : {x : Fin n // s x = false} ↦ v ∈ C.supp).card := by
        rw [← Set.ncard_coe_finset]; congr 1; ext v; simp
      rw [h1]
      have hprod : F.card * b = (F ×ˢ (Finset.univ : Finset (Fin b))).card := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
      rw [hprod]
      refine Finset.card_le_card_of_injOn
        (fun p ↦ if h : p.1 ∈ Alive then ⟨vert p.1 p.2, (Finset.mem_filter.mp h).2 p.2⟩ else v₀)
        ?_ ?_
      · intro p hp
        simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, and_true] at hp
        have hiA : p.1 ∈ Alive := (Finset.mem_filter.mp hp).1
        obtain ⟨_, hCeq⟩ := (Finset.mem_filter.mp hp).2
        simp only [hiA, ↓reduceDIte, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
          SimpleGraph.ConnectedComponent.mem_supp_iff, ← hCeq, compOf,
          SimpleGraph.ConnectedComponent.eq]
        exact (hblock_reach p.1 hiA p.2).symm
      · intro p₁ hp₁ p₂ hp₂ hEq
        simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, and_true] at hp₁ hp₂
        have h1A : p₁.1 ∈ Alive := (Finset.mem_filter.mp hp₁).1
        have h2A : p₂.1 ∈ Alive := (Finset.mem_filter.mp hp₂).1
        simp only [h1A, h2A, ↓reduceDIte, Subtype.mk.injEq] at hEq
        obtain ⟨h1, h2⟩ := hvert_inj hEq
        exact Prod.ext h1 h2
    nlinarith
  -- Group fibers using `exists_subset_sum_between` to get `U ⊆ Alive` of size in `[r, 2 * r)`.
  let w : (attackGraph (G₁ ⊔ G₂) s).ConnectedComponent → ℝ := fun C ↦
    ((Alive.filter fun i ↦ ∃ hi : i ∈ Alive, compOf i hi = C).card : ℝ)
  have hsum_w : ∑ C ∈ attackComponents (G₁ ⊔ G₂) s, w C = (Alive.card : ℝ) := by
    have hnat : ∑ C ∈ attackComponents (G₁ ⊔ G₂) s,
        (Alive.filter fun i ↦ ∃ hi : i ∈ Alive, compOf i hi = C).card = Alive.card := by
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := Alive) (t := attackComponents (G₁ ⊔ G₂) s)
        (g := fun i ↦ if hi : i ∈ Alive then compOf i hi else compOf i₀ hi₀)
        (f := fun _ ↦ (1 : ℕ)) (fun _ _ ↦ mem_attackComponents _ _ _)
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at hfib
      rw [← hfib]
      refine Finset.sum_congr rfl fun C _ ↦ ?_
      congr 1
      ext i
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hi, _, hC⟩; exact ⟨hi, by simp [hi, hC]⟩
      · rintro ⟨hi, hC⟩; exact ⟨hi, hi, by simpa [hi] using hC⟩
    rw [← Nat.cast_sum]; exact_mod_cast hnat
  have hr_pos : (0 : ℝ) < (r : ℝ) := by
    have : 1 ≤ r := by omega
    exact_mod_cast this
  obtain ⟨T, hTsub, hTlo, hThi⟩ := exists_subset_sum_between (attackComponents (G₁ ⊔ G₂) s) w
    (T := (r : ℝ)) (B := (r : ℝ)) hr_pos.le hr_pos
    (fun C hC ↦ ⟨Nat.cast_nonneg _, by dsimp only [w]; exact_mod_cast hfiber_lt C hC⟩)
    (by
      rw [hsum_w]
      have : r ≤ Alive.card := by omega
      exact_mod_cast this)
  let fib : (attackGraph (G₁ ⊔ G₂) s).ConnectedComponent → Finset (Fin K) :=
    fun C ↦ Alive.filter fun i ↦ ∃ hi : i ∈ Alive, compOf i hi = C
  have hfib_disj : Set.PairwiseDisjoint (T : Set _) fib := by
    intro C₁ _ C₂ _ hne
    change Disjoint (fib C₁) (fib C₂)
    rw [Finset.disjoint_left]
    intro i h1 h2
    obtain ⟨_, hEq1⟩ := (Finset.mem_filter.mp h1).2
    obtain ⟨_, hEq2⟩ := (Finset.mem_filter.mp h2).2
    exact hne (hEq1.symm.trans hEq2)
  let U : Finset (Fin K) := T.biUnion fib
  have hU_sub : U ⊆ Alive := by
    intro i hi
    obtain ⟨C, _, hiC⟩ := Finset.mem_biUnion.mp hi
    exact (Finset.mem_filter.mp hiC).1
  have hU_card : (U.card : ℝ) = ∑ C ∈ T, w C := by
    rw [Finset.card_biUnion hfib_disj, Nat.cast_sum]
  have hr_le_U : r ≤ U.card := by exact_mod_cast (hU_card ▸ hTlo)
  have hU_lt_2r : U.card < 2 * r := by
    have : (U.card : ℝ) < ((2 * r : ℕ) : ℝ) := by rw [hU_card]; push_cast; linarith
    exact_mod_cast this
  have hr_le_rest : r ≤ (Alive \ U).card := by
    rw [Finset.card_sdiff_of_subset hU_sub]
    omega
  obtain ⟨A, hAU, hAcard⟩ := Finset.exists_subset_card_eq hr_le_U
  obtain ⟨B, hBrest, hBcard⟩ := Finset.exists_subset_card_eq hr_le_rest
  have hAB_disj : Disjoint A B :=
    Disjoint.mono hAU hBrest Finset.disjoint_sdiff
  obtain ⟨i, hiA', j, hjB, a, c, ha, hc, hadj2⟩ := hgood A B hAB_disj hAcard hBcard
  have hiU : i ∈ U := hAU hiA'
  have hiA : i ∈ Alive := hU_sub hiU
  have hjA : j ∈ Alive := (Finset.mem_sdiff.mp (hBrest hjB)).1
  have hjnotU : j ∉ U := (Finset.mem_sdiff.mp (hBrest hjB)).2
  have hadj_att : (attackGraph (G₁ ⊔ G₂) s).Adj
      ⟨vert i a, (Finset.mem_filter.mp hiA).2 a⟩
      ⟨vert j c, (Finset.mem_filter.mp hjA).2 c⟩ :=
    (attackGraph_adj _ _ _ _).mpr (Or.inr hadj2)
  have hreach_ij : (attackGraph (G₁ ⊔ G₂) s).Reachable
      ⟨vert i ⟨0, hb⟩, (Finset.mem_filter.mp hiA).2 ⟨0, hb⟩⟩
      ⟨vert j ⟨0, hb⟩, (Finset.mem_filter.mp hjA).2 ⟨0, hb⟩⟩ :=
    (hblock_reach i hiA a).trans
      ((SimpleGraph.Adj.reachable hadj_att).trans (hblock_reach j hjA c).symm)
  have hcomp_eq : compOf i hiA = compOf j hjA :=
    SimpleGraph.ConnectedComponent.eq.mpr hreach_ij
  obtain ⟨C, hCT, hiC⟩ := Finset.mem_biUnion.mp hiU
  obtain ⟨_, hCi⟩ := (Finset.mem_filter.mp hiC).2
  have hjU : j ∈ U := Finset.mem_biUnion.mpr ⟨C, hCT,
    Finset.mem_filter.mpr ⟨hjA, hjA, hcomp_eq.symm.trans hCi⟩⟩
  exact hjnotU hjU

/-- **Round 2 sprinkling failure bound**: for any fixed simple path `l` of length `L` and
`K = L / b`, `r = K / 4`, the probability that `G₂ ~ G(Fin n, p₂)` fails `BlocksWellConnected` is at
most `4 ^ K * exp(-p₂ * (b * r)^2)`. -/
private lemma prob_not_blocksWellConnected_le {n : ℕ} (p₂ : I)
    {l : List (Fin n)} (hnd : l.Nodup) {b K : ℕ} (hKb : K * b ≤ l.length) :
    (SimpleGraph.binomialRandom (Fin n) p₂).real {G₂ | ¬ BlocksWellConnected l b K (K / 4) G₂} ≤
      (4 : ℝ) ^ K * Real.exp (-(p₂ : ℝ) * ((b * (K / 4) : ℕ) : ℝ) ^ 2) := by
  classical
  set r := K / 4
  have hidx_lt : ∀ (i : Fin K) (a : Fin b), i.1 * b + a.1 < l.length := fun i a ↦ by
    have h1 : i.1 * b + b ≤ K * b := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right b i.2
    omega
  let vert : Fin K → Fin b → Fin n := fun i a ↦ l[i.1 * b + a.1]'(hidx_lt i a)
  have hvert_inj : ∀ {i₁ i₂ : Fin K} {a₁ a₂ : Fin b},
      vert i₁ a₁ = vert i₂ a₂ → i₁ = i₂ ∧ a₁ = a₂ := by
    intro i₁ i₂ a₁ a₂ hEq
    have hidx := (List.nodup_iff_injective_getElem.mp hnd)
      (a₁ := ⟨i₁.1 * b + a₁.1, hidx_lt i₁ a₁⟩)
      (a₂ := ⟨i₂.1 * b + a₂.1, hidx_lt i₂ a₂⟩) hEq
    have hval : i₁.1 * b + a₁.1 = i₂.1 * b + a₂.1 := congrArg Fin.val hidx
    have hb_pos : 0 < b := Nat.pos_of_ne_zero (fun h ↦ by subst h; exact Fin.elim0 a₁)
    have hi : i₁.1 = i₂.1 := by
      have hd1 : (i₁.1 * b + a₁.1) / b = i₁.1 := by
        rw [mul_comm i₁.1 b, Nat.mul_add_div hb_pos, Nat.div_eq_of_lt a₁.2, add_zero]
      have hd2 : (i₂.1 * b + a₂.1) / b = i₂.1 := by
        rw [mul_comm i₂.1 b, Nat.mul_add_div hb_pos, Nat.div_eq_of_lt a₂.2, add_zero]
      rw [← hd1, ← hd2, hval]
    have ha : a₁.1 = a₂.1 := by rw [hi] at hval; omega
    exact ⟨Fin.ext hi, Fin.ext ha⟩
  let Pairs : Finset (Finset (Fin K) × Finset (Fin K)) :=
    Finset.univ.filter fun P ↦ Disjoint P.1 P.2 ∧ P.1.card = r ∧ P.2.card = r
  let edgesOf : Finset (Fin K) × Finset (Fin K) → Finset (Sym2 (Fin n)) := fun P ↦
    ((P.1 ×ˢ (Finset.univ : Finset (Fin b))) ×ˢ (P.2 ×ˢ (Finset.univ : Finset (Fin b)))).image
      fun q ↦ s(vert q.1.1 q.1.2, vert q.2.1 q.2.2)
  have hcov : {G₂ : SimpleGraph (Fin n) | ¬ BlocksWellConnected l b K r G₂} ⊆
      ⋃ P ∈ Pairs,
        {G₂ : SimpleGraph (Fin n) | Disjoint (edgesOf P : Set (Sym2 (Fin n))) G₂.edgeSet} := by
    intro G₂ hG₂
    simp only [BlocksWellConnected, not_forall, not_exists] at hG₂
    obtain ⟨A, B, hdisj, hA, hB, hno⟩ := hG₂
    refine Set.mem_iUnion₂.mpr
      ⟨(A, B), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdisj, hA, hB⟩, ?_⟩
    change Disjoint (edgesOf (A, B) : Set (Sym2 (Fin n))) G₂.edgeSet
    rw [Set.disjoint_left]
    intro e he_mem he_G₂
    obtain ⟨⟨⟨i, a⟩, ⟨j, c⟩⟩, hq, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he_mem)
    simp only [Finset.mem_product, Finset.mem_univ, and_true] at hq
    exact hno i ⟨hq.1, j, hq.2, a, c, hidx_lt i a, hidx_lt j c, G₂.mem_edgeSet.mp he_G₂⟩
  have hsingle : ∀ P ∈ Pairs,
      (SimpleGraph.binomialRandom (Fin n) p₂).real
          {G₂ | Disjoint (edgesOf P : Set (Sym2 (Fin n))) G₂.edgeSet} ≤
        Real.exp (-(p₂ : ℝ) * ((b * r : ℕ) : ℝ) ^ 2) := by
    intro P hP
    obtain ⟨hdisj, hI, hJ⟩ := (Finset.mem_filter.mp hP).2
    have hnd_e : ∀ e ∈ edgesOf P, ¬ e.IsDiag := by
      intro e he
      obtain ⟨⟨⟨i, a⟩, ⟨j, c⟩⟩, hq, rfl⟩ := Finset.mem_image.mp he
      simp only [Finset.mem_product, Finset.mem_univ, and_true] at hq
      rw [Sym2.mk_isDiag_iff]
      intro hEq
      have hiEq : i = j := (hvert_inj hEq).1
      exact Finset.disjoint_left.mp hdisj hq.1 (hiEq ▸ hq.2)
    have hcard_e : (edgesOf P).card = (b * r) ^ 2 := by
      have hinj : Set.InjOn (fun q : (Fin K × Fin b) × (Fin K × Fin b) ↦
          s(vert q.1.1 q.1.2, vert q.2.1 q.2.2))
          (↑((P.1 ×ˢ (Finset.univ : Finset (Fin b))) ×ˢ
            (P.2 ×ˢ (Finset.univ : Finset (Fin b)))) : Set _) := by
        intro q₁ hq₁ q₂ hq₂ hEq
        simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, and_true] at hq₁ hq₂
        rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨h1, h2⟩ | ⟨h1, _⟩
        · obtain ⟨hi1, ha1⟩ := hvert_inj h1
          obtain ⟨hj1, hc1⟩ := hvert_inj h2
          exact Prod.ext (Prod.ext hi1 ha1) (Prod.ext hj1 hc1)
        · exact False.elim (Finset.disjoint_left.mp hdisj hq₁.1 ((hvert_inj h1).1 ▸ hq₂.2))
      rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_product,
        Finset.card_product, Finset.card_univ, Fintype.card_fin, hI, hJ]
      ring
    rw [SimpleGraph.binomialRandom_real_disjoint_edgeSet p₂ (edgesOf P) hnd_e, hcard_e]
    have h1 : (1 - (p₂ : ℝ)) ^ ((b * r) ^ 2) ≤ (Real.exp (-(p₂ : ℝ))) ^ ((b * r) ^ 2) := by
      refine pow_le_pow_left₀ (sub_nonneg.mpr p₂.2.2) ?_ _
      linarith [Real.add_one_le_exp (-(p₂ : ℝ))]
    calc (1 - (p₂ : ℝ)) ^ ((b * r) ^ 2)
        ≤ (Real.exp (-(p₂ : ℝ))) ^ ((b * r) ^ 2) := h1
      _ = Real.exp (((b * r) ^ 2 : ℕ) * (-(p₂ : ℝ))) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp (-(p₂ : ℝ) * ((b * r : ℕ) : ℝ) ^ 2) := by congr 1; push_cast; ring
  have hPairs_card : (Pairs.card : ℝ) ≤ (4 : ℝ) ^ K := by
    have hnat : Pairs.card ≤ 4 ^ K := by
      calc Pairs.card
          ≤ (Finset.univ : Finset (Finset (Fin K) × Finset (Fin K))).card := Finset.card_le_univ _
        _ = 2 ^ K * 2 ^ K := by
            rw [Finset.card_univ, Fintype.card_prod, Fintype.card_finset, Fintype.card_fin]
        _ = 4 ^ K := by rw [← mul_pow]; norm_num
    exact_mod_cast hnat
  calc (SimpleGraph.binomialRandom (Fin n) p₂).real {G₂ | ¬ BlocksWellConnected l b K r G₂}
      ≤ (SimpleGraph.binomialRandom (Fin n) p₂).real
          (⋃ P ∈ Pairs, {G₂ | Disjoint (edgesOf P : Set (Sym2 (Fin n))) G₂.edgeSet}) :=
        MeasureTheory.measureReal_mono hcov (MeasureTheory.measure_ne_top _ _)
    _ ≤ ∑ P ∈ Pairs, (SimpleGraph.binomialRandom (Fin n) p₂).real
          {G₂ | Disjoint (edgesOf P : Set (Sym2 (Fin n))) G₂.edgeSet} :=
        MeasureTheory.measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _P ∈ Pairs, Real.exp (-(p₂ : ℝ) * ((b * r : ℕ) : ℝ) ^ 2) := Finset.sum_le_sum hsingle
    _ = (Pairs.card : ℝ) * Real.exp (-(p₂ : ℝ) * ((b * r : ℕ) : ℝ) ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (4 : ℝ) ^ K * Real.exp (-(p₂ : ℝ) * ((b * r : ℕ) : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hPairs_card (Real.exp_pos _).le

end RoundTwoSprinkling

section MainTheorem

/-- **Theorem `th:randomPOA`** (`main.tex:551-554, 681-684`): for every `ε > 0`, there is a
constant `M > 0` such that whenever `p(n) ≥ (1 + ε) / n` eventually and `C, L > 0`, the binomial
random graph `G(Fin n, p(n))` satisfies `PoA(G, C, L) ≤ M` with high probability (`→ 1` as
`n → ∞`). -/
theorem tendsto_binomialRandom_inoculationPoA_le {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧
      ∀ (p : ℕ → I),
        (∀ᶠ n : ℕ in atTop, (1 + ε) / (n : ℝ) ≤ (p n : ℝ)) →
        ∀ {C L : ℝ}, 0 < C → 0 < L →
          Tendsto
            (fun n : ℕ ↦ (SimpleGraph.binomialRandom (Fin n) (p n)).real
              {G | inoculationPoA G C L ≤ M})
            atTop (𝓝 1) := by
  classical
  set ε₀ : ℝ := min ε 1
  have hε0 : 0 < ε₀ := lt_min hε zero_lt_one
  have hε1 : ε₀ ≤ 1 := min_le_right ε 1
  have hε0_le : ε₀ ≤ ε := min_le_left ε 1
  set c : ℝ := ε₀ ^ 2 / 48
  have hc : 0 < c := by positivity
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  set b : ℕ := ⌈256 * Real.log 4 / (ε₀ * c)⌉₊ + 1
  have hb1 : 1 ≤ b := Nat.le_add_left 1 _
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb1
  have hb_ge : 256 * Real.log 4 / (ε₀ * c) ≤ (b : ℝ) := by
    have h1 : 256 * Real.log 4 / (ε₀ * c) ≤ (⌈256 * Real.log 4 / (ε₀ * c)⌉₊ : ℝ) :=
      Nat.le_ceil _
    have h2 : (⌈256 * Real.log 4 / (ε₀ * c)⌉₊ : ℝ) ≤ (b : ℝ) := by exact_mod_cast Nat.le_succ _
    linarith
  set δ : ℝ := c / (32 * (b : ℝ))
  set η : ℝ := c / 16
  have hδ : 0 < δ := by positivity
  have hη : 0 < η := by positivity
  set M : ℝ := max (1 / δ) (1 / η ^ 2)
  refine ⟨M, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun p hp C L hC hL ↦ ?_⟩
  -- Decay rates for Round 1 and Round 2 failure bounds.
  set α₁ : ℝ := ε₀ ^ 3 / 12288
  set α₂ : ℝ := c * Real.log 4 / (2 * (b : ℝ))
  have hα₁ : 0 < α₁ := by positivity
  have hα₂ : 0 < α₂ := by positivity
  -- Threshold `N₀` above which all quantitative inequalities hold.
  set N₀ : ℕ := max ⌈1000 / ε₀ ^ 3⌉₊ (max ⌈200 * (b : ℝ) / c⌉₊ 1000)
  have hfail_ev : ∀ᶠ n : ℕ in atTop,
      1 - (Real.exp (-α₁ * (n : ℝ)) + Real.exp (-α₂ * (n : ℝ))) ≤
        (SimpleGraph.binomialRandom (Fin n) (p n)).real {G | inoculationPoA G C L ≤ M} := by
    filter_upwards [hp, eventually_ge_atTop N₀] with n hpn hn_ge
    have hn_r1 : 1000 / ε₀ ^ 3 ≤ (n : ℝ) := by
      have h1 : ⌈1000 / ε₀ ^ 3⌉₊ ≤ n := (le_max_left _ _).trans hn_ge
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hn_r2 : 200 * (b : ℝ) / c ≤ (n : ℝ) := by
      have h1 : ⌈200 * (b : ℝ) / c⌉₊ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn_ge
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hn1000 : 1000 ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn_ge
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    -- Define Round 1 and Round 2 edge probabilities.
    let p₁ : I := ⟨(1 + ε₀ / 2) / (n : ℝ), by
      have hn_r : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1000
      constructor
      · positivity
      · rw [div_le_one (by linarith)]; linarith⟩
    let p₂ : I := ⟨(ε₀ / 2) / (n : ℝ), by
      have hn_r : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1000
      constructor
      · positivity
      · rw [div_le_one (by linarith)]; linarith⟩
    have hsprinkle_le : 1 - (1 - (p₁ : ℝ)) * (1 - (p₂ : ℝ)) ≤ (p n : ℝ) := by
      have h1 : 1 - (1 - (p₁ : ℝ)) * (1 - (p₂ : ℝ)) ≤ (p₁ : ℝ) + (p₂ : ℝ) := by
        nlinarith [p₁.2.1, p₂.2.1]
      have h2 : (p₁ : ℝ) + (p₂ : ℝ) = (1 + ε₀) / (n : ℝ) := by
        change (1 + ε₀ / 2) / (n : ℝ) + (ε₀ / 2) / (n : ℝ) = (1 + ε₀) / (n : ℝ)
        ring
      have h3 : (1 + ε₀) / (n : ℝ) ≤ (1 + ε) / (n : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hn_pos.le
      linarith
    -- Failure probability of `IsDismantlingResistant G δ η` under `G(Fin n, p n)`.
    have hfail_dr : (SimpleGraph.binomialRandom (Fin n) (p n)).real
        {G | ¬ IsDismantlingResistant G δ η} ≤
        Real.exp (-α₁ * (n : ℝ)) + Real.exp (-α₂ * (n : ℝ)) := by
      set Lpath := ⌊c * (n : ℝ)⌋₊
      set K := Lpath / b
      have hcn_ge : 200 * (b : ℝ) ≤ c * (n : ℝ) := by
        have := (div_le_iff₀ hc).mp hn_r2; linarith
      have hL_ge : (3 / 4 : ℝ) * c * (n : ℝ) ≤ (Lpath : ℝ) := by
        have h1 : c * (n : ℝ) - 1 ≤ (Lpath : ℝ) := (Nat.sub_one_lt_floor _).le
        have h2 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1
        linarith
      have hK_ge_r : (c / (2 * (b : ℝ))) * (n : ℝ) ≤ (K : ℝ) := by
        have hdiv : (Lpath : ℝ) / (b : ℝ) - 1 ≤ (K : ℝ) := by
          have hnat : Lpath < (K + 1) * b := by
            have hdm := Nat.div_add_mod Lpath b
            have hmod := Nat.mod_lt Lpath (by omega : 0 < b)
            dsimp only [K]
            rw [add_mul, one_mul, mul_comm (Lpath / b) b]
            omega
          have hr : (Lpath : ℝ) < ((K : ℝ) + 1) * (b : ℝ) := by exact_mod_cast hnat
          rw [sub_le_iff_le_add, div_le_iff₀ hb_pos]; linarith
        have h1 : (3 / 4 : ℝ) * c * (n : ℝ) / (b : ℝ) ≤ (Lpath : ℝ) / (b : ℝ) :=
          div_le_div_of_nonneg_right hL_ge hb_pos.le
        have h2 : (1 : ℝ) ≤ (1 / 4 : ℝ) * c * (n : ℝ) / (b : ℝ) := by
          rw [le_div_iff₀ hb_pos]; linarith
        have h3 : (c / (2 * (b : ℝ))) * (n : ℝ) =
            (3 / 4 : ℝ) * c * (n : ℝ) / (b : ℝ) - (1 / 4 : ℝ) * c * (n : ℝ) / (b : ℝ) := by ring
        linarith
      have hK100 : 100 ≤ K := by
        have : (100 : ℝ) ≤ (K : ℝ) := by
          have h1 : (100 : ℝ) ≤ (c / (2 * (b : ℝ))) * (n : ℝ) := by
            have : (100 : ℝ) * (2 * (b : ℝ)) = 200 * (b : ℝ) := by ring
            rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
          linarith
        exact_mod_cast this
      have hδ_le : δ * (n : ℝ) ≤ ((K / 8 : ℕ) : ℝ) := by
        have hK8 : (K : ℝ) / 8 - 1 ≤ ((K / 8 : ℕ) : ℝ) := by
          have hnat : K < (K / 8 + 1) * 8 := by omega
          have hr : (K : ℝ) < (((K / 8 : ℕ) : ℝ) + 1) * 8 := by exact_mod_cast hnat
          linarith
        have hK8_lo : (K : ℝ) / 16 ≤ ((K / 8 : ℕ) : ℝ) := by
          have hKr : (100 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK100
          linarith
        have h1 : δ * (n : ℝ) = ((c / (2 * (b : ℝ))) * (n : ℝ)) / 16 := by ring
        linarith
      have hη_le : η * (n : ℝ) ≤ ((b * (K / 4) : ℕ) : ℝ) := by
        have hr_lo : (K : ℝ) / 5 ≤ ((K / 4 : ℕ) : ℝ) := by
          have hnat : K ≤ 5 * (K / 4) := by omega
          have hr : (K : ℝ) ≤ 5 * ((K / 4 : ℕ) : ℝ) := by exact_mod_cast hnat
          linarith
        have hmul : (b : ℝ) * ((K : ℝ) / 5) ≤ ((b * (K / 4) : ℕ) : ℝ) := by
          push_cast; exact mul_le_mul_of_nonneg_left hr_lo hb_pos.le
        have h1 : (b : ℝ) * ((c / (2 * (b : ℝ))) * (n : ℝ) / 5) = (c / 10) * (n : ℝ) := by
          field_simp; ring
        have h2 : (b : ℝ) * ((c / (2 * (b : ℝ))) * (n : ℝ) / 5) ≤ (b : ℝ) * ((K : ℝ) / 5) := by
          gcongr
        have h3 : η * (n : ℝ) ≤ (c / 10) * (n : ℝ) := by
          dsimp only [η]; nlinarith
        linarith
      -- Apply sprinkling coupling.
      have hsp := binomialRandom_real_sprinkle_fail
        (P := fun G : SimpleGraph (Fin n) ↦ IsDismantlingResistant G δ η)
        (fun _ _ hGH hG ↦ IsDismantlingResistant.mono_graph hGH hG) hsprinkle_le
      have hsum_split :
          ∑ G₁ : SimpleGraph (Fin n),
            (SimpleGraph.binomialRandom (Fin n) p₁).real {G₁} *
              (SimpleGraph.binomialRandom (Fin n) p₂).real
                {G₂ | ¬ IsDismantlingResistant (G₁ ⊔ G₂) δ η} ≤
          (SimpleGraph.binomialRandom (Fin n) p₁).real {G₁ | ¬ HasSimplePath G₁ Lpath} +
            (4 : ℝ) ^ K * Real.exp (-(p₂ : ℝ) * ((b * (K / 4) : ℕ) : ℝ) ^ 2) := by
        have hterm : ∀ G₁ : SimpleGraph (Fin n),
            (SimpleGraph.binomialRandom (Fin n) p₁).real {G₁} *
                (SimpleGraph.binomialRandom (Fin n) p₂).real
                  {G₂ | ¬ IsDismantlingResistant (G₁ ⊔ G₂) δ η} ≤
              (if ¬ HasSimplePath G₁ Lpath then
                  (SimpleGraph.binomialRandom (Fin n) p₁).real {G₁} else 0) +
                (SimpleGraph.binomialRandom (Fin n) p₁).real {G₁} *
                  ((4 : ℝ) ^ K * Real.exp (-(p₂ : ℝ) * ((b * (K / 4) : ℕ) : ℝ) ^ 2)) := by
          intro G₁
          have hnn1 : 0 ≤ (SimpleGraph.binomialRandom (Fin n) p₁).real {G₁} :=
            ENNReal.toReal_nonneg
          by_cases hP : HasSimplePath G₁ Lpath
          · simp only [hP, not_true_eq_false, ↓reduceIte, zero_add]
            obtain ⟨l, hnd, hch, hlen⟩ := hP
            have hKb : K * b ≤ l.length := by rw [hlen]; exact Nat.div_mul_le_self Lpath b
            have hsub : {G₂ : SimpleGraph (Fin n) | ¬ IsDismantlingResistant (G₁ ⊔ G₂) δ η} ⊆
                {G₂ | ¬ BlocksWellConnected l b K (K / 4) G₂} := fun G₂ hnot hgood ↦
              hnot (blocksWellConnected_implies_dismantlingResistant hnd hch hb1 (by omega) hKb
                hδ_le hη_le hgood)
            have hle2 := (MeasureTheory.measureReal_mono hsub).trans
              (prob_not_blocksWellConnected_le p₂ hnd hKb)
            exact mul_le_mul_of_nonneg_left hle2 hnn1
          · simp only [hP, not_false_eq_true, ↓reduceIte]
            have hle1 : (SimpleGraph.binomialRandom (Fin n) p₂).real
                {G₂ | ¬ IsDismantlingResistant (G₁ ⊔ G₂) δ η} ≤ 1 := by
              rw [Measure.real]
              exact ENNReal.toReal_le_of_le_ofReal zero_le_one
                (by simpa using MeasureTheory.prob_le_one)
            have hnn2 : 0 ≤ (SimpleGraph.binomialRandom (Fin n) p₁).real {G₁} *
                ((4 : ℝ) ^ K * Real.exp (-(p₂ : ℝ) * ((b * (K / 4) : ℕ) : ℝ) ^ 2)) := by
              positivity
            nlinarith
        calc ∑ G₁ : SimpleGraph (Fin n),
              (SimpleGraph.binomialRandom (Fin n) p₁).real {G₁} *
                (SimpleGraph.binomialRandom (Fin n) p₂).real
                  {G₂ | ¬ IsDismantlingResistant (G₁ ⊔ G₂) δ η}
            ≤ ∑ G₁ : SimpleGraph (Fin n),
                ((if ¬ HasSimplePath G₁ Lpath then
                    (SimpleGraph.binomialRandom (Fin n) p₁).real {G₁} else 0) +
                  (SimpleGraph.binomialRandom (Fin n) p₁).real {G₁} *
                    ((4 : ℝ) ^ K * Real.exp (-(p₂ : ℝ) * ((b * (K / 4) : ℕ) : ℝ) ^ 2))) :=
              Finset.sum_le_sum fun G₁ _ ↦ hterm G₁
          _ = (∑ G₁ : SimpleGraph (Fin n), if ¬ HasSimplePath G₁ Lpath then
                  (SimpleGraph.binomialRandom (Fin n) p₁).real {G₁} else 0) +
                (∑ G₁ : SimpleGraph (Fin n),
                  (SimpleGraph.binomialRandom (Fin n) p₁).real {G₁}) *
                  ((4 : ℝ) ^ K * Real.exp (-(p₂ : ℝ) * ((b * (K / 4) : ℕ) : ℝ) ^ 2)) := by
              rw [Finset.sum_add_distrib, Finset.sum_mul]
          _ = (SimpleGraph.binomialRandom (Fin n) p₁).real {G₁ | ¬ HasSimplePath G₁ Lpath} +
                (4 : ℝ) ^ K * Real.exp (-(p₂ : ℝ) * ((b * (K / 4) : ℕ) : ℝ) ^ 2) := by
              congr 1
              · rw [binomialRandom_real_eq_sum p₁]
                refine Finset.sum_congr rfl fun G₁ _ ↦ ?_
                by_cases hG : ¬ HasSimplePath G₁ Lpath
                · have hG' : G₁ ∈ {G₁ | ¬ HasSimplePath G₁ Lpath} := hG
                  simp only [hG, hG', not_false_eq_true, ↓reduceIte,
                    vecWeight_eq_binomialRandom_singleton]
                · have hG' : G₁ ∉ {G₁ | ¬ HasSimplePath G₁ Lpath} := hG
                  simp [hG, hG']
              · have htot : ∑ G₁ : SimpleGraph (Fin n),
                    (SimpleGraph.binomialRandom (Fin n) p₁).real {G₁} = 1 := by
                  have h1 := binomialRandom_real_eq_sum p₁ (Set.univ : Set (SimpleGraph (Fin n)))
                  have huniv : (SimpleGraph.binomialRandom (Fin n) p₁).real Set.univ = 1 := by
                    rw [Measure.real, MeasureTheory.measure_univ]; simp
                  rw [huniv] at h1
                  simp only [Set.mem_univ, ↓reduceIte] at h1
                  rw [h1]
                  refine Finset.sum_congr rfl fun G₁ _ ↦
                    (vecWeight_eq_binomialRandom_singleton p₁ G₁).symm
                rw [htot, one_mul]
      have hr1 := prob_not_hasSimplePath_le hε0 hε1 hn_r1
      have hr2 : (4 : ℝ) ^ K * Real.exp (-(p₂ : ℝ) * ((b * (K / 4) : ℕ) : ℝ) ^ 2) ≤
          Real.exp (-α₂ * (n : ℝ)) := by
        have h4K : (4 : ℝ) ^ K = Real.exp ((K : ℝ) * Real.log 4) := by
          rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
        rw [h4K, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hr_lo : (K : ℝ) / 5 ≤ ((K / 4 : ℕ) : ℝ) := by
          have hnat : K ≤ 5 * (K / 4) := by omega
          have hr : (K : ℝ) ≤ 5 * ((K / 4 : ℕ) : ℝ) := by exact_mod_cast hnat
          linarith
        have hbr_sq : ((b : ℝ) * ((K : ℝ) / 5)) ^ 2 ≤ ((b * (K / 4) : ℕ) : ℝ) ^ 2 := by
          have h1 : (b : ℝ) * ((K : ℝ) / 5) ≤ ((b * (K / 4) : ℕ) : ℝ) := by
            push_cast; exact mul_le_mul_of_nonneg_left hr_lo hb_pos.le
          have hnn : 0 ≤ (b : ℝ) * ((K : ℝ) / 5) := by positivity
          exact pow_le_pow_left₀ hnn h1 2
        have hp2_term : (2 : ℝ) * (K : ℝ) * Real.log 4 ≤
            (p₂ : ℝ) * ((b * (K / 4) : ℕ) : ℝ) ^ 2 := by
          have hbK : c * (n : ℝ) / 2 ≤ (b : ℝ) * (K : ℝ) := by
            have := mul_le_mul_of_nonneg_left hK_ge_r hb_pos.le
            have heq : (b : ℝ) * (c / (2 * (b : ℝ)) * (n : ℝ)) = c * (n : ℝ) / 2 := by field_simp
            linarith
          have hbc : 256 * Real.log 4 ≤ ε₀ * (b : ℝ) * c := by
            have := (div_le_iff₀ (mul_pos hε0 hc)).mp hb_ge
            linarith
          have hstep1 : (p₂ : ℝ) * ((b : ℝ) * ((K : ℝ) / 5)) ^ 2 =
              (K : ℝ) * (ε₀ * (b : ℝ) * ((b : ℝ) * (K : ℝ)) / (50 * (n : ℝ))) := by
            change ((ε₀ / 2) / (n : ℝ)) * ((b : ℝ) * ((K : ℝ) / 5)) ^ 2 = _
            field_simp; ring
          have hstep2 : 2 * Real.log 4 ≤
              ε₀ * (b : ℝ) * ((b : ℝ) * (K : ℝ)) / (50 * (n : ℝ)) := by
            rw [le_div_iff₀ (by positivity)]
            have h1 : ε₀ * (b : ℝ) * (c * (n : ℝ) / 2) ≤ ε₀ * (b : ℝ) * ((b : ℝ) * (K : ℝ)) :=
              mul_le_mul_of_nonneg_left hbK (by positivity)
            have h2 : 2 * Real.log 4 * (50 * (n : ℝ)) ≤ ε₀ * (b : ℝ) * (c * (n : ℝ) / 2) := by
              have hmul := mul_le_mul_of_nonneg_right hbc (show (0 : ℝ) ≤ (n : ℝ) / 2 by linarith)
              have hl : 2 * Real.log 4 * (50 * (n : ℝ)) = 200 * Real.log 4 * ((n : ℝ) / 2) := by
                ring
              have hr : ε₀ * (b : ℝ) * (c * (n : ℝ) / 2) =
                  (ε₀ * (b : ℝ) * c) * ((n : ℝ) / 2) := by ring
              have h200 : 200 * Real.log 4 * ((n : ℝ) / 2) ≤ 256 * Real.log 4 * ((n : ℝ) / 2) :=
                mul_le_mul_of_nonneg_right (by linarith) (by linarith)
              linarith
            linarith
          have hstep3 : 2 * (K : ℝ) * Real.log 4 ≤
              (p₂ : ℝ) * ((b : ℝ) * ((K : ℝ) / 5)) ^ 2 := by
            rw [hstep1]
            have := mul_le_mul_of_nonneg_left hstep2 (Nat.cast_nonneg (α := ℝ) K)
            linarith
          have hstep4 : (p₂ : ℝ) * ((b : ℝ) * ((K : ℝ) / 5)) ^ 2 ≤
              (p₂ : ℝ) * ((b * (K / 4) : ℕ) : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hbr_sq p₂.2.1
          linarith
        have hKlog : α₂ * (n : ℝ) ≤ (K : ℝ) * Real.log 4 := by
          have := mul_le_mul_of_nonneg_right hK_ge_r hlog4_pos.le
          have heq : c / (2 * (b : ℝ)) * (n : ℝ) * Real.log 4 = α₂ * (n : ℝ) := by
            dsimp only [α₂]; ring
          linarith
        linarith
      exact (hsp.trans hsum_split).trans (add_le_add hr1 hr2)
    -- Convert `IsDismantlingResistant G δ η` to `inoculationPoA G C L ≤ M` via Lemma `lemma:PoA`.
    have hsub_poa : {G : SimpleGraph (Fin n) | IsDismantlingResistant G δ η} ⊆
        {G | inoculationPoA G C L ≤ M} := fun G hG ↦
      inoculationPoA_le_of_isDismantlingResistant hδ hη hG hC hL
    have hcompl : (SimpleGraph.binomialRandom (Fin n) (p n)).real
          {G | IsDismantlingResistant G δ η} +
        (SimpleGraph.binomialRandom (Fin n) (p n)).real
          {G | ¬ IsDismantlingResistant G δ η} = 1 := by
      have h1 := MeasureTheory.prob_compl_eq_one_sub
        (μ := SimpleGraph.binomialRandom (Fin n) (p n))
        (s := {G | IsDismantlingResistant G δ η}) (MeasurableSet.of_discrete)
      have h2 : (SimpleGraph.binomialRandom (Fin n) (p n))
          ({G | IsDismantlingResistant G δ η}ᶜ) +
          (SimpleGraph.binomialRandom (Fin n) (p n))
            {G | IsDismantlingResistant G δ η} = 1 := by
        rw [h1, tsub_add_cancel_of_le MeasureTheory.prob_le_one]
      have h3 := congrArg ENNReal.toReal h2
      rw [ENNReal.toReal_add (MeasureTheory.measure_ne_top _ _) (MeasureTheory.measure_ne_top _ _),
        ENNReal.toReal_one] at h3
      change (SimpleGraph.binomialRandom (Fin n) (p n)).real {G | IsDismantlingResistant G δ η} +
        (SimpleGraph.binomialRandom (Fin n) (p n)).real
          ({G | IsDismantlingResistant G δ η}ᶜ) = 1
      rw [Measure.real, Measure.real]; linarith
    have hmono_poa := MeasureTheory.measureReal_mono
      (μ := SimpleGraph.binomialRandom (Fin n) (p n)) hsub_poa (MeasureTheory.measure_ne_top _ _)
    linarith
  -- Squeeze between `1 - (exp(-α₁ n) + exp(-α₂ n)) → 1` and `1`.
  have hexp1 : Tendsto (fun n : ℕ ↦ Real.exp (-α₁ * (n : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      ((Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hα₁) tendsto_natCast_atTop_atTop))
  have hexp2 : Tendsto (fun n : ℕ ↦ Real.exp (-α₂ * (n : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      ((Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hα₂) tendsto_natCast_atTop_atTop))
  have hlo : Tendsto (fun n : ℕ ↦ 1 - (Real.exp (-α₁ * (n : ℝ)) + Real.exp (-α₂ * (n : ℝ))))
      atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (hexp1.add hexp2)
    simpa using h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds hfail_ev
    (Eventually.of_forall fun _ ↦ by
      rw [Measure.real]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using MeasureTheory.prob_le_one))

end MainTheorem

end Papers.arxiv_2304_12303
