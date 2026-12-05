module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aida Abiad, Robin Simoens, Sjanne
   Zeijlemaker, "On the diameter and zero forcing number of some graph classes in the Johnson,
   Grassmann and Hamming association scheme", arXiv:2302.07757,
   https://arxiv.org/abs/2302.07757. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GrundyDomination.ZeroForcing
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Papers.arxiv_2302_07757.Preliminaries

/-!
# Upper Bound on the Zero Forcing Number of Hamming Graphs

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
binomial identity and the upper-bound half of the Hamming-graph zero forcing theorem in Subsection
4.3 of `arXiv:2302.07757` (*On the diameter and zero forcing number
of some graph classes in the Johnson, Grassmann and Hamming association scheme*), establishing
$Z(H(n, q)) \le \frac{1}{2}(q^n + (q - 2)^n)$ for $n \ge 1, q \ge 2$ on
`SimpleGraph.uniformHammingGraph n q`.

## Main declarations

- `Papers.arxiv_2302_07757.sum_even_choose_mul_pow_eq`,
  `Papers.arxiv_2302_07757.sum_even_choose_mul_pow_div_two`,
  `Papers.arxiv_2302_07757.sum_even_choose_two_mul_errata`: binomial identity and errata check.
- `Papers.arxiv_2302_07757.coreSet`, `Papers.arxiv_2302_07757.coreSet_def`,
  `Papers.arxiv_2302_07757.mem_coreSet_iff`: the core set $C_{n,q} = \{1, \dots, q-2\}^n$.
- `Papers.arxiv_2302_07757.zeroForcingNumber_hammingGraph_le`: inductive zero forcing upper
  bound on `SimpleGraph.uniformHammingGraph n q`.

## Source correspondence

- `main.tex`, Subsection 4.3 (,
  lines 626–842): Lemma 16 and the upper-bound proof of Theorem 17.

## Formalization Notes

- In Lemma 16, the summation index is restricted to even
  $k \in \{0, 1, \dots, n\}$ while the summand writes $\binom{n}{2k}(q-1)^{n-2k}$ instead of
  $\binom{n}{k}(q-1)^{n-k}$; `sum_even_choose_two_mul_errata` exhibits the discrepancy at
  $(n, q) = (2, 3)$.
-/

public section

namespace Papers.arxiv_2302_07757

open SimpleGraph Finset

/-! ### 1. Binomial Identity -/

section BinomialIdentity

/-- Binomial identity for even-indexed terms in the expansion of $q^n + (q - 2)^n$. -/
theorem sum_even_choose_mul_pow_eq {n q : ℕ} (hq : 2 ≤ q) :
    2 * (∑ k ∈ (Finset.range (n + 1)).filter Even, n.choose k * (q - 1) ^ (n - k)) =
      q ^ n + (q - 2) ^ n := by
  have h1 : 1 ≤ q := by omega
  refine Int.ofNat_inj.mp ?_
  push_cast [Nat.cast_sub h1, Nat.cast_sub hq]
  set a : ℤ := (q : ℤ) - 1
  have hpow : ((1 : ℤ) + a) ^ n + ((-1 : ℤ) + a) ^ n =
      ∑ k ∈ Finset.range (n + 1),
        (1 + (-1 : ℤ) ^ k) * ((n.choose k : ℤ) * a ^ (n - k)) := by
    rw [add_pow, add_pow, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hterm : ∀ k ∈ Finset.range (n + 1),
      (1 + (-1 : ℤ) ^ k) * ((n.choose k : ℤ) * a ^ (n - k)) =
        if Even k then 2 * ((n.choose k : ℤ) * a ^ (n - k)) else 0 := fun k _ ↦ by
    split_ifs with hk
    · rw [hk.neg_one_pow]; ring
    · rw [(Nat.not_even_iff_odd.mp hk).neg_one_pow]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    ← Finset.mul_sum, show (1 : ℤ) + a = q by dsimp [a]; ring,
    show (-1 : ℤ) + a = q - 2 by dsimp [a]; ring] at hpow
  exact hpow.symm

/-- Halved form of `sum_even_choose_mul_pow_eq`. -/
theorem sum_even_choose_mul_pow_div_two {n q : ℕ} (hq : 2 ≤ q) :
    ∑ k ∈ (Finset.range (n + 1)).filter Even, n.choose k * (q - 1) ^ (n - k) =
      (q ^ n + (q - 2) ^ n) / 2 := by
  have h := sum_even_choose_mul_pow_eq (n := n) hq
  omega

/-- Counterexample showing that at `n = 2, q = 3`, the literal expression with `2 * k` in the
summand evaluates to `4`, whereas `(3 ^ 2 + (3 - 2) ^ 2) / 2 = 5`. -/
theorem sum_even_choose_two_mul_errata :
    (∑ k ∈ (Finset.range (2 + 1)).filter Even,
      (2 : ℕ).choose (2 * k) * (3 - 1) ^ (2 - 2 * k)) = 4 ∧
    (3 ^ 2 + (3 - 2) ^ 2) / 2 = 5 := by decide

end BinomialIdentity

/-! ### 2. Upper Bound on `Z(H(n, q))` -/

section UpperBound

/-- The **core** $C_{n,q} = \{1, \dots, q-2\}^n$ of the Hamming graph $H(n, q)$. -/
def coreSet (n q : ℕ) : Set (Fin n → Fin q) :=
  {x : Fin n → Fin q | ∀ i : Fin n, 1 ≤ (x i).1 ∧ (x i).1 ≤ q - 2}

/-- Definitional unfolding of `coreSet`. -/
lemma coreSet_def (n q : ℕ) :
    coreSet n q = {x : Fin n → Fin q | ∀ i : Fin n, 1 ≤ (x i).1 ∧ (x i).1 ≤ q - 2} := by rfl

/-- Membership characterization for `coreSet`. -/
@[simp, grind =]
lemma mem_coreSet_iff {n q : ℕ} {x : Fin n → Fin q} :
    x ∈ coreSet n q ↔ ∀ i : Fin n, 1 ≤ (x i).1 ∧ (x i).1 ≤ q - 2 := by rfl

private abbrev consTuple {n q : ℕ} (c : Fin q) (x : Fin n → Fin q) : Fin (n + 1) → Fin q :=
  Fin.cons (α := fun _ ↦ Fin q) c x

private abbrev tailTuple {n q : ℕ} (y : Fin (n + 1) → Fin q) : Fin n → Fin q :=
  fun i ↦ y i.succ

@[simp] private lemma consTuple_zero {n q : ℕ} (c : Fin q) (x : Fin n → Fin q) :
    consTuple c x 0 = c := rfl

@[simp] private lemma tailTuple_consTuple {n q : ℕ} (c : Fin q) (x : Fin n → Fin q) :
    tailTuple (consTuple c x) = x := rfl

private lemma consTuple_self_tail {n q : ℕ} (y : Fin (n + 1) → Fin q) :
    consTuple (y 0) (tailTuple y) = y := by
  ext i
  exact Fin.cases rfl (fun _ ↦ rfl) i

private lemma consTuple_inj {n q : ℕ} {c₁ c₂ : Fin q} {x₁ x₂ : Fin n → Fin q}
    (h1 : c₁ = c₂) (h2 : x₁ = x₂) : consTuple c₁ x₁ = consTuple c₂ x₂ := by
  subst h1 h2
  rfl

private lemma ncard_coreSet {n q : ℕ} (hq : 2 ≤ q) : (coreSet n q).ncard = (q - 2) ^ n := by
  let e : {x : Fin n → Fin q // x ∈ coreSet n q} ≃ (Fin n → Fin (q - 2)) :=
    { toFun := fun x i ↦ ⟨(x.1 i).1 - 1, by have := mem_coreSet_iff.mp x.2 i; omega⟩
      invFun := fun f ↦
        ⟨fun i ↦ ⟨(f i).1 + 1, by omega⟩, mem_coreSet_iff.mpr fun i ↦ by dsimp; omega⟩
      left_inv := fun x ↦ by ext i; have := mem_coreSet_iff.mp x.2 i; dsimp; omega
      right_inv := fun f ↦ by ext i; simp }
  rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin]

private lemma uniformHammingGraph_adj_cons_cons {n q : ℕ} (c c' : Fin q)
    (x y : Fin n → Fin q) :
    (uniformHammingGraph (n + 1) q).Adj (consTuple c x) (consTuple c' y) ↔
      (c = c' ∧ (uniformHammingGraph n q).Adj x y) ∨ (c ≠ c' ∧ x = y) := by
  rw [uniformHammingGraph_adj_iff_hammingDist_eq_one,
    uniformHammingGraph_adj_iff_hammingDist_eq_one,
    show hammingDist (consTuple c x) (consTuple c' y) =
        (if c = c' then 0 else 1) + hammingDist x y by
      simp only [hammingDist, Finset.card_filter]
      rw [Fin.sum_univ_succ]
      simp [consTuple]]
  split_ifs with hcc
  · simp [hcc]
  · simp only [hcc, false_and, false_or, ne_eq, not_false_eq_true, true_and]
    exact ⟨fun h ↦ hammingDist_eq_zero.mp (by omega), fun h ↦ by subst h; simp⟩

private lemma isForcingSeq_lift_map {n q : ℕ} {B : Set (Fin n → Fin q)}
    {L : List ((Fin n → Fin q) × (Fin n → Fin q))}
    (hL : (uniformHammingGraph n q).IsForcingSeq B L)
    (c : Fin q) (B₀ : Set (Fin (n + 1) → Fin q))
    (hB₀ : ∀ y : Fin (n + 1) → Fin q, y ∈ B₀ ↔ (y 0 = c ∧ tailTuple y ∈ B) ∨ y 0 ≠ c) :
    (uniformHammingGraph (n + 1) q).IsForcingSeq B₀
      (L.map fun p ↦ (consTuple c p.1, consTuple c p.2)) := by
  let L' := L.map fun p ↦ (consTuple c p.1, consTuple c p.2)
  have hpfx_iff : ∀ k y, y ∈ forcingPrefix B₀ L' k ↔
      y 0 ≠ c ∨ (y 0 = c ∧ tailTuple y ∈ forcingPrefix B L k) := by
    intro k y
    rw [mem_forcingPrefix, mem_forcingPrefix, hB₀,
      show (L'.take k).map Prod.snd = ((L.take k).map Prod.snd).map (consTuple c) by
        simp [L', List.map_take, List.map_map, Function.comp_def], List.mem_map]
    exact ⟨by
        rintro ((⟨h0, hB⟩ | hne) | ⟨_, hv, rfl⟩)
        exacts [Or.inr ⟨h0, Or.inl hB⟩, Or.inl hne, Or.inr ⟨rfl, Or.inr hv⟩],
      by
        rintro (hne | ⟨h0, hB | hv⟩)
        exacts [Or.inl (Or.inr hne), Or.inl (Or.inl ⟨h0, hB⟩),
          Or.inr ⟨tailTuple y, hv, by rw [← h0, consTuple_self_tail]⟩]⟩
  rw [SimpleGraph.isForcingSeq_iff]
  intro idx
  have hlen : L'.length = L.length := List.length_map _
  obtain ⟨hp1, hp2, hadj, huniq⟩ := (SimpleGraph.zeroForces_iff _ _ _ _).mp
    ((SimpleGraph.isForcingSeq_iff _ _ _).mp hL ⟨idx.1, hlen ▸ idx.2⟩)
  change (uniformHammingGraph (n + 1) q).ZeroForces (forcingPrefix B₀ L' idx.1)
    (L'[idx.1]'idx.2).1 (L'[idx.1]'idx.2).2
  rw [show L'[idx.1]'idx.2 = (consTuple c (L[idx.1]'(hlen ▸ idx.2)).1,
    consTuple c (L[idx.1]'(hlen ▸ idx.2)).2) by simp [L'], SimpleGraph.zeroForces_iff]
  refine ⟨(hpfx_iff _ _).mpr (Or.inr ⟨rfl, hp1⟩),
    fun hm ↦ ((hpfx_iff _ _).mp hm).elim (fun h ↦ h rfl) fun ⟨_, h⟩ ↦ hp2 (by simpa using h),
    (uniformHammingGraph_adj_cons_cons _ _ _ _).mpr (Or.inl ⟨rfl, hadj⟩),
    fun w hadjw hw_not ↦ ?_⟩
  rw [← consTuple_self_tail w, uniformHammingGraph_adj_cons_cons] at hadjw
  rcases hadjw with ⟨hcw, hadj_tail⟩ | ⟨hcw, _⟩
  · rw [← consTuple_self_tail w]
    exact consTuple_inj hcw.symm (huniq _ hadj_tail fun h ↦
      hw_not ((hpfx_iff _ _).mpr (Or.inr ⟨hcw.symm, h⟩)))
  · exact absurd ((hpfx_iff _ _).mpr (Or.inl hcw.symm)) hw_not

private lemma stage1_lift_valid {n q : ℕ} (hq : 2 ≤ q) {B₀ : Set (Fin n → Fin q)} :
    ∀ (L : List ((Fin n → Fin q) × (Fin n → Fin q))) {B_cur : Set (Fin n → Fin q)},
      (uniformHammingGraph n q).IsForcingSeq B_cur L → (∀ p ∈ L, p.1 ∈ B₀) →
      (∀ p ∈ L, p.1 ∉ coreSet n q) →
      let S_cur : Set (Fin (n + 1) → Fin q) :=
        {y | ((y 0).1 < q - 1 ∧ tailTuple y ∈ B_cur) ∨
          ((y 0).1 = q - 1 ∧ tailTuple y ∈ B₀ \ coreSet n q)}
      let L₁ := L.flatMap fun p ↦ (List.finRange (q - 1)).map fun c ↦
        (consTuple ⟨c.1, by omega⟩ p.1, consTuple ⟨c.1, by omega⟩ p.2)
      (uniformHammingGraph (n + 1) q).IsForcingSeq S_cur L₁ ∧
        S_cur ∪ {w | w ∈ L₁.map Prod.snd} =
          {y | ((y 0).1 < q - 1 ∧ tailTuple y ∈ B_cur ∪ {w | w ∈ L.map Prod.snd}) ∨
            ((y 0).1 = q - 1 ∧ tailTuple y ∈ B₀ \ coreSet n q)}
  | [], _, _, _, _ => ⟨SimpleGraph.isForcingSeq_nil _ _, by ext y; simp⟩
  | p :: L, B_cur, hL, hp_mem, hp_core => by
    let step := (List.finRange (q - 1)).map fun c ↦
      (consTuple ⟨c.1, by omega⟩ p.1, consTuple ⟨c.1, by omega⟩ p.2)
    have hL0 : (uniformHammingGraph n q).ZeroForces B_cur p.1 p.2 := by
      simpa using (SimpleGraph.isForcingSeq_iff _ _ _).mp hL ⟨0, by simp⟩
    obtain ⟨huB, hvB, hadj, huniq⟩ := (SimpleGraph.zeroForces_iff _ _ _ _).mp hL0
    have hlen : step.length = q - 1 := by simp [step]
    let S_cur : Set (Fin (n + 1) → Fin q) :=
      {y | ((y 0).1 < q - 1 ∧ tailTuple y ∈ B_cur) ∨
        ((y 0).1 = q - 1 ∧ tailTuple y ∈ B₀ \ coreSet n q)}
    have hpfx_iff : ∀ k y, y ∈ forcingPrefix S_cur step k ↔
        ((y 0).1 = q - 1 ∧ tailTuple y ∈ B₀ \ coreSet n q) ∨
        ((y 0).1 < q - 1 ∧
          (tailTuple y ∈ B_cur ∨ ((y 0).1 < k ∧ tailTuple y = p.2))) := by
      intro k y
      rw [mem_forcingPrefix, show (step.take k).map Prod.snd =
          ((List.finRange (q - 1)).take k).map
            fun c ↦ consTuple ⟨c.1, by omega⟩ p.2 by
        simp [step, List.map_take, List.map_map, Function.comp_def], List.mem_map]
      constructor
      · rintro ((⟨hlt, hB⟩ | ⟨heq, hB⟩) | ⟨c, hc, rfl⟩)
        · exact Or.inr ⟨hlt, Or.inl hB⟩
        · exact Or.inl ⟨heq, hB⟩
        · obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hc
          rw [List.length_take, List.length_finRange] at hj
          rw [List.getElem_take, List.getElem_finRange] at hj_eq
          exact Or.inr ⟨c.2, Or.inr ⟨by rw [← hj_eq]; simp; omega, rfl⟩⟩
      · rintro (⟨heq, hB⟩ | ⟨hlt, hB | ⟨hk, htail⟩⟩)
        · exact Or.inl (Or.inr ⟨heq, hB⟩)
        · exact Or.inl (Or.inl ⟨hlt, hB⟩)
        · refine Or.inr ⟨⟨(y 0).1, hlt⟩, List.mem_iff_getElem.mpr
            ⟨(y 0).1, by rw [List.length_take, List.length_finRange]; omega, by simp⟩, ?_⟩
          have hcons : consTuple ⟨(y 0).1, by omega⟩ (tailTuple y) = y := by
            rw [← consTuple_self_tail y]
            rfl
          rw [← htail, hcons]
    have hstep : (uniformHammingGraph (n + 1) q).IsForcingSeq S_cur step := by
      rw [SimpleGraph.isForcingSeq_iff]
      intro idx
      have hidx_lt : idx.1 < q - 1 := hlen ▸ idx.2
      change (uniformHammingGraph (n + 1) q).ZeroForces (forcingPrefix S_cur step idx.1)
        (step[idx.1]'idx.2).1 (step[idx.1]'idx.2).2
      rw [show step[idx.1]'idx.2 = (consTuple ⟨idx.1, by omega⟩ p.1,
        consTuple ⟨idx.1, by omega⟩ p.2) by simp [step], SimpleGraph.zeroForces_iff]
      refine ⟨(hpfx_iff _ _).mpr (Or.inr ⟨by simpa using hidx_lt, Or.inl huB⟩), ?_,
        (uniformHammingGraph_adj_cons_cons _ _ _ _).mpr (Or.inl ⟨rfl, hadj⟩),
        fun w hadjw hw_not ↦ ?_⟩
      · rw [hpfx_iff]
        rintro (⟨heq, _⟩ | ⟨_, hvB' | ⟨hlt, _⟩⟩)
        · simp at heq; omega
        · exact hvB hvB'
        · simp at hlt
      · rw [← consTuple_self_tail w, uniformHammingGraph_adj_cons_cons] at hadjw
        rcases hadjw with ⟨hcw, hadj_tail⟩ | ⟨_, htail_eq⟩
        · rw [← consTuple_self_tail w]
          exact consTuple_inj hcw.symm (huniq (tailTuple w) hadj_tail fun hmem ↦
            hw_not ((hpfx_iff _ _).mpr (Or.inr ⟨by simp [← hcw, hidx_lt], Or.inl hmem⟩)))
        · exfalso
          apply hw_not
          rw [hpfx_iff, ← htail_eq]
          by_cases hlast : (w 0).1 = q - 1
          · exact Or.inl ⟨hlast, hp_mem p List.mem_cons_self, hp_core p List.mem_cons_self⟩
          · exact Or.inr ⟨by omega, Or.inl huB⟩
    have hstep_eq : S_cur ∪ {w | w ∈ step.map Prod.snd} =
        {y | ((y 0).1 < q - 1 ∧ tailTuple y ∈ insert p.2 B_cur) ∨
          ((y 0).1 = q - 1 ∧ tailTuple y ∈ B₀ \ coreSet n q)} := by
      rw [← forcingPrefix_of_length_le _ _ (hlen ▸ le_rfl : step.length ≤ q - 1)]
      ext y
      rw [hpfx_iff]
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
      tauto
    have hL_tail : (uniformHammingGraph n q).IsForcingSeq (insert p.2 B_cur) L := by
      rw [SimpleGraph.isForcingSeq_iff]
      intro i
      have hi := (SimpleGraph.isForcingSeq_iff _ _ _).mp hL ⟨i.1 + 1, by simp⟩
      have hpfx :
          forcingPrefix B_cur (p :: L) (i.1 + 1) = forcingPrefix (insert p.2 B_cur) L i.1 := by
        rw [forcingPrefix_def, forcingPrefix_def, List.take_succ_cons, List.map_cons]
        ext v
        simp
        tauto
      exact hpfx ▸ hi
    obtain ⟨hrest, hrest_eq⟩ := stage1_lift_valid hq L hL_tail
      (fun q' hq' ↦ hp_mem q' (List.mem_cons_of_mem _ hq'))
      (fun q' hq' ↦ hp_core q' (List.mem_cons_of_mem _ hq'))
    refine ⟨isForcingSeq_append hstep (hstep_eq ▸ hrest), ?_⟩
    rw [List.flatMap_cons, List.map_append]
    let restL := L.flatMap fun p ↦ (List.finRange (q - 1)).map fun c ↦
      (consTuple ⟨c.1, by omega⟩ p.1, consTuple ⟨c.1, by omega⟩ p.2)
    have hstep_r : S_cur ∪ {w | w ∈ step.map Prod.snd ++ restL.map Prod.snd} =
        (S_cur ∪ {w | w ∈ step.map Prod.snd}) ∪ {w | w ∈ restL.map Prod.snd} := by
      ext w; simp [or_assoc]
    rw [hstep_r, hstep_eq, hrest_eq]
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_union, List.map_cons,
      List.mem_cons]
    tauto

private lemma stage2_valid {n q : ℕ} (hq : 2 ≤ q)
    {B : Set (Fin n → Fin q)} (hcore : coreSet n q ⊆ B) :
    let B₁ : Set (Fin (n + 1) → Fin q) :=
      {y | (y 0).1 < q - 1 ∨ ((y 0).1 = q - 1 ∧ tailTuple y ∈ B \ coreSet n q)}
    let coreList : List (Fin n → Fin q) :=
      by classical exact (Finset.univ.filter fun x ↦ x ∈ coreSet n q).toList
    let L₂ := coreList.map fun x ↦
      (consTuple ⟨0, by omega⟩ x, consTuple ⟨q - 1, by omega⟩ x)
    (uniformHammingGraph (n + 1) q).IsForcingSeq B₁ L₂ ∧
      B₁ ∪ {w | w ∈ L₂.map Prod.snd} =
        {y | (y 0).1 < q - 1 ∨ ((y 0).1 = q - 1 ∧ tailTuple y ∈ B)} := by
  classical
  intro B₁ coreList L₂
  have hnodup : coreList.Nodup := Finset.nodup_toList _
  have hmem_coreList : ∀ x, x ∈ coreList ↔ x ∈ coreSet n q := fun x ↦ by simp [coreList]
  have hpfx_iff : ∀ k y, y ∈ forcingPrefix B₁ L₂ k ↔
      y ∈ B₁ ∨ ∃ x ∈ coreList.take k, consTuple ⟨q - 1, by omega⟩ x = y := by
    intro k y
    rw [mem_forcingPrefix,
      show (L₂.take k).map Prod.snd = (coreList.take k).map (consTuple ⟨q - 1, by omega⟩) by
        simp [L₂, List.map_take, List.map_map, Function.comp_def], List.mem_map]
  have hlen : L₂.length = coreList.length := List.length_map _
  refine ⟨?_, ?_⟩
  · rw [SimpleGraph.isForcingSeq_iff]
    intro idx
    let x := coreList[idx.1]'(hlen ▸ idx.2)
    have hx_core : x ∈ coreSet n q := (hmem_coreList x).mp (List.getElem_mem _)
    change (uniformHammingGraph (n + 1) q).ZeroForces (forcingPrefix B₁ L₂ idx.1)
      (L₂[idx.1]'idx.2).1 (L₂[idx.1]'idx.2).2
    rw [show L₂[idx.1]'idx.2 = (consTuple ⟨0, by omega⟩ x, consTuple ⟨q - 1, by omega⟩ x) by
      simp [L₂, x], SimpleGraph.zeroForces_iff]
    refine ⟨(hpfx_iff _ _).mpr (Or.inl (Or.inl (by simp; omega))), ?_,
      (uniformHammingGraph_adj_cons_cons _ _ _ _).mpr (Or.inr ⟨fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega, rfl⟩),
      fun w hadjw hw_not ↦ ?_⟩
    · rw [hpfx_iff]
      rintro ((hlt | ⟨_, hdiff⟩) | ⟨x', hx', heq⟩)
      · simp at hlt
      · exact hdiff.2 hx_core
      · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx'
        rw [List.length_take] at hj
        rw [List.getElem_take] at heq
        have hj_eq := hnodup.getElem_inj_iff.mp (by simpa using congrArg tailTuple heq)
        omega
    · rw [← consTuple_self_tail w, uniformHammingGraph_adj_cons_cons] at hadjw
      rcases hadjw with ⟨hcw, _⟩ | ⟨_, htail_eq⟩
      · exfalso
        apply hw_not
        rw [hpfx_iff]
        left; left
        have := congrArg Fin.val hcw.symm
        simp at this
        omega
      · by_cases hlt : (w 0).1 < q - 1
        · exact absurd ((hpfx_iff _ _).mpr (Or.inl (Or.inl hlt))) hw_not
        · have hw0 : w 0 = ⟨q - 1, by omega⟩ := by ext; simp; omega
          rw [← consTuple_self_tail w, hw0, htail_eq]
  · ext y
    rw [← forcingPrefix_of_length_le B₁ L₂ (hlen ▸ le_rfl : L₂.length ≤ coreList.length),
      hpfx_iff, List.take_of_length_le le_rfl]
    simp only [B₁, Set.mem_ofPred_eq, Set.mem_sdiff, hmem_coreList]
    constructor
    · rintro ((hlt | ⟨heq, hB, _⟩) | ⟨x, hx, rfl⟩)
      · exact Or.inl hlt
      · exact Or.inr ⟨heq, hB⟩
      · exact Or.inr ⟨rfl, hcore hx⟩
    · rintro (hlt | ⟨heq, hB⟩)
      · exact Or.inl (Or.inl hlt)
      · by_cases hc : tailTuple y ∈ coreSet n q
        · exact Or.inr ⟨tailTuple y, hc, by
            rw [← consTuple_self_tail y]
            exact consTuple_inj (by ext; exact heq.symm) rfl⟩
        · exact Or.inl (Or.inr ⟨heq, hB, hc⟩)

private lemma exists_hamming_zeroForcing_witness {n q : ℕ} (hn : 1 ≤ n) (hq : 2 ≤ q) :
    ∃ (B : Set (Fin n → Fin q)) (L : List ((Fin n → Fin q) × (Fin n → Fin q))),
      (uniformHammingGraph n q).IsForcingSeq B L ∧ B ∪ {v | v ∈ L.map Prod.snd} = Set.univ ∧
      B.ncard = (q ^ n + (q - 2) ^ n) / 2 ∧
      coreSet n q ⊆ B ∧ (∀ p ∈ L, p.1 ∈ B) ∧ (∀ p ∈ L, p.1 ∉ coreSet n q) := by
  classical
  induction n, hn using Nat.le_induction with
  | base =>
    let B : Set (Fin 1 → Fin q) := {x | (x 0).1 ≤ q - 2}
    let u0 : Fin 1 → Fin q := fun _ ↦ ⟨0, by omega⟩
    let uq : Fin 1 → Fin q := fun _ ↦ ⟨q - 1, by omega⟩
    refine ⟨B, [(u0, uq)], ?_, ?_, ?_, fun x hx ↦ (mem_coreSet_iff.mp hx 0).2,
      fun p hp ↦ by simp only [List.mem_singleton] at hp; rw [hp]; simp [B, u0],
      fun p hp hmem ↦ by
        simp only [List.mem_singleton] at hp
        rw [hp] at hmem
        have := (mem_coreSet_iff.mp hmem 0).1
        simp [u0] at this⟩
    · rw [SimpleGraph.isForcingSeq_iff]
      intro i
      fin_cases i
      change (uniformHammingGraph 1 q).ZeroForces (forcingPrefix B [(u0, uq)] 0) u0 uq
      rw [forcingPrefix_zero, SimpleGraph.zeroForces_iff]
      refine ⟨by simp [B, u0], by simp [B, uq]; omega, ?_, fun w _ hw_not ↦ ?_⟩
      · rw [uniformHammingGraph_adj_iff_hammingDist_eq_one, hammingDist, Finset.card_filter,
          Fin.sum_univ_one]
        simp [u0, uq, show (⟨0, by omega⟩ : Fin q) ≠ ⟨q - 1, by omega⟩ from
          fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega]
      · ext j
        fin_cases j
        have : ¬(w 0).1 ≤ q - 2 := hw_not
        change (w 0).1 = q - 1
        omega
    · ext x
      simp only [List.map_cons, List.map_nil, List.mem_singleton, Set.mem_union,
        Set.mem_ofPred_eq, Set.mem_univ, iff_true, B]
      by_cases hle : (x 0).1 ≤ q - 2
      · exact Or.inl hle
      · right
        ext j
        fin_cases j
        change (x 0).1 = q - 1
        omega
    · let e : {x : Fin 1 → Fin q // x ∈ B} ≃ Fin (q - 1) :=
        { toFun := fun x ↦ ⟨(x.1 0).1, by have := x.2; dsimp [B] at this; omega⟩
          invFun := fun k ↦ ⟨fun _ ↦ ⟨k.1, by omega⟩, by change k.1 ≤ q - 2; omega⟩
          left_inv := fun x ↦ by ext j; fin_cases j; rfl
          right_inv := fun k ↦ by ext; rfl }
      rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]
      have : q ^ 1 + (q - 2) ^ 1 = 2 * (q - 1) := by simp; omega
      omega
  | succ n _ ih =>
    obtain ⟨B, L, hL, huniv, hcard, hcore, hp_mem, hp_core⟩ := ih
    let cLast : Fin q := ⟨q - 1, by omega⟩
    let B' : Set (Fin (n + 1) → Fin q) :=
      {y | ((y 0).1 < q - 1 ∧ tailTuple y ∈ B) ∨
        ((y 0).1 = q - 1 ∧ tailTuple y ∈ B \ coreSet n q)}
    let L₁ := L.flatMap fun p ↦ (List.finRange (q - 1)).map fun c ↦
      (consTuple ⟨c.1, by omega⟩ p.1, consTuple ⟨c.1, by omega⟩ p.2)
    let coreList := (Finset.univ.filter fun x : Fin n → Fin q ↦ x ∈ coreSet n q).toList
    let L₂ := coreList.map fun x ↦ (consTuple ⟨0, by omega⟩ x, consTuple cLast x)
    let L₃ := L.map fun p ↦ (consTuple cLast p.1, consTuple cLast p.2)
    obtain ⟨h1, h1_eq⟩ := stage1_lift_valid hq L hL hp_mem hp_core
    rw [huniv] at h1_eq
    have h1_eq' : B' ∪ {w | w ∈ L₁.map Prod.snd} =
        {y | (y 0).1 < q - 1 ∨ ((y 0).1 = q - 1 ∧ tailTuple y ∈ B \ coreSet n q)} := by
      rw [h1_eq]
      ext y
      simp
    obtain ⟨h2, h2_eq⟩ := stage2_valid hq hcore
    let B₂ : Set (Fin (n + 1) → Fin q) :=
      {y | (y 0).1 < q - 1 ∨ ((y 0).1 = q - 1 ∧ tailTuple y ∈ B)}
    have h3 : (uniformHammingGraph (n + 1) q).IsForcingSeq B₂ L₃ :=
      isForcingSeq_lift_map hL cLast B₂ fun y ↦ by
        simp only [B₂, Set.mem_ofPred_eq, cLast]
        exact ⟨fun h ↦ h.elim (fun hlt ↦ Or.inr fun heq ↦ by rw [heq] at hlt; simp at hlt)
            (fun ⟨heq, hb⟩ ↦ Or.inl ⟨by ext; exact heq, hb⟩),
          fun h ↦ h.elim (fun ⟨heq, hb⟩ ↦ Or.inr ⟨by simp [heq], hb⟩)
            (fun hne ↦ Or.inl (by have := Fin.val_ne_of_ne hne; dsimp at this; omega))⟩
    have h3_eq : B₂ ∪ {w | w ∈ L₃.map Prod.snd} = Set.univ := by
      ext y
      simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_map, Prod.exists,
        Set.mem_univ, iff_true, B₂]
      by_cases hlt : (y 0).1 < q - 1
      · exact Or.inl (Or.inl hlt)
      · have hy0 : y 0 = cLast := by ext; dsimp [cLast]; omega
        rcases (huniv ▸ Set.mem_univ (tailTuple y) :
            tailTuple y ∈ B ∪ {v | v ∈ L.map Prod.snd}) with hb | hLmem
        · exact Or.inl (Or.inr ⟨by simp [hy0, cLast], hb⟩)
        · obtain ⟨p, hpL, hpeq⟩ := List.mem_map.mp hLmem
          exact Or.inr ⟨consTuple cLast p.1, consTuple cLast p.2,
            List.mem_map.mpr ⟨p, hpL, rfl⟩, by rw [← consTuple_self_tail y, hy0, hpeq]⟩
    refine ⟨B', L₁ ++ L₂ ++ L₃, ?_, ?_, ?_,
      fun y hy ↦ Or.inl ⟨by have := (mem_coreSet_iff.mp hy 0); omega,
        hcore (mem_coreSet_iff.mpr fun i ↦ mem_coreSet_iff.mp hy i.succ)⟩, ?_, ?_⟩
    · refine isForcingSeq_append (isForcingSeq_append h1 (h1_eq' ▸ h2)) ?_
      rw [List.map_append]
      have hu : B' ∪ {v | v ∈ L₁.map Prod.snd ++ L₂.map Prod.snd} =
          (B' ∪ {v | v ∈ L₁.map Prod.snd}) ∪ {v | v ∈ L₂.map Prod.snd} := by
        ext w; simp [or_assoc]
      rw [hu, h1_eq', h2_eq]
      exact h3
    · rw [List.map_append, List.map_append]
      ext w
      have hm : w ∈ B' ∪ {v | v ∈ L₁.map Prod.snd ++ L₂.map Prod.snd ++ L₃.map Prod.snd} ↔
          w ∈ ((B' ∪ {v | v ∈ L₁.map Prod.snd}) ∪ {v | v ∈ L₂.map Prod.snd}) ∪
            {v | v ∈ L₃.map Prod.snd} := by simp [or_assoc]
      rw [hm, h1_eq', h2_eq, h3_eq]
    · let S₁ : Set (Fin (n + 1) → Fin q) := {y | (y 0).1 < q - 1 ∧ tailTuple y ∈ B}
      let S₂ : Set (Fin (n + 1) → Fin q) :=
        {y | (y 0).1 = q - 1 ∧ tailTuple y ∈ B \ coreSet n q}
      let e₁ : {y // y ∈ S₁} ≃ Fin (q - 1) × {x // x ∈ B} :=
        { toFun := fun y ↦ (⟨(y.1 0).1, y.2.1⟩, ⟨tailTuple y.1, y.2.2⟩)
          invFun := fun p ↦ ⟨consTuple ⟨p.1.1, by have := p.1.2; omega⟩ p.2.1, ⟨by simp, p.2.2⟩⟩
          left_inv := fun y ↦ by ext; rw [← consTuple_self_tail y.1]
          right_inv := fun p ↦ by ext <;> simp }
      let e₂ : {y // y ∈ S₂} ≃ {x // x ∈ B \ coreSet n q} :=
        { toFun := fun y ↦ ⟨tailTuple y.1, y.2.2⟩
          invFun := fun x ↦ ⟨consTuple cLast x.1, ⟨by simp [cLast], x.2⟩⟩
          left_inv := fun y ↦ by ext i; refine Fin.cases ?_ (fun _ ↦ rfl) i; exact y.2.1.symm
          right_inv := fun x ↦ by ext; simp }
      have hdisj : Disjoint S₁ S₂ :=
        Set.disjoint_left.mpr fun _ ⟨hlt, _⟩ ⟨heq, _⟩ ↦ by omega
      rw [show B' = S₁ ∪ S₂ from rfl,
        Set.ncard_union_eq hdisj (Set.toFinite S₁) (Set.toFinite S₂),
        show S₁.ncard = (q - 1) * B.ncard by
          rw [← Nat.card_coe_set_eq S₁, Nat.card_congr e₁, Nat.card_prod,
            Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_coe_set_eq],
        show S₂.ncard = B.ncard - (coreSet n q).ncard by
          rw [← Nat.card_coe_set_eq S₂, Nat.card_congr e₂, Nat.card_coe_set_eq,
            Set.ncard_sdiff hcore],
        ncard_coreSet hq]
      have hdiv0 : 2 * B.ncard = q ^ n + (q - 2) ^ n := by
        rw [hcard, ← sum_even_choose_mul_pow_eq hq, Nat.mul_div_cancel_left _ (by omega)]
      have hdiv1 :
          2 * ((q ^ (n + 1) + (q - 2) ^ (n + 1)) / 2) = q ^ (n + 1) + (q - 2) ^ (n + 1) := by
        rw [← sum_even_choose_mul_pow_eq hq, Nat.mul_div_cancel_left _ (by omega)]
      have hle : (q - 2) ^ n ≤ B.ncard := (ncard_coreSet hq) ▸ Set.ncard_le_ncard hcore
      have hmul : 2 * ((q - 1) * B.ncard + (B.ncard - (q - 2) ^ n)) =
          q ^ (n + 1) + (q - 2) ^ (n + 1) := by
        refine Int.ofNat_inj.mp ?_
        push_cast [Nat.cast_sub hle, Nat.cast_sub (show 1 ≤ q by omega), Nat.cast_sub hq]
        have h2B : (2 : ℤ) * B.ncard = (q : ℤ) ^ n + ((q : ℤ) - 2) ^ n := by exact_mod_cast hdiv0
        rw [show (2 : ℤ) * (((q : ℤ) - 1) * B.ncard + (B.ncard - ((q : ℤ) - 2) ^ n)) =
          (q : ℤ) * (2 * B.ncard) - 2 * ((q : ℤ) - 2) ^ n by ring, h2B]
        ring
      omega
    · intro p hp
      simp only [List.mem_append, L₁, L₂, L₃, List.mem_flatMap, List.mem_map,
        List.mem_finRange] at hp
      rcases hp with (⟨p', hp', c, _, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨p', hp', rfl⟩
      · exact Or.inl ⟨c.2, by simpa using hp_mem p' hp'⟩
      · exact Or.inl ⟨by simp; omega, by simpa using hcore (by simpa [coreList] using hx)⟩
      · exact Or.inr ⟨by simp [cLast], hp_mem p' hp', hp_core p' hp'⟩
    · intro p hp hmem
      simp only [List.mem_append, L₁, L₂, L₃, List.mem_flatMap, List.mem_map,
        List.mem_finRange] at hp
      rcases hp with (⟨p', hp', c, _, rfl⟩ | ⟨x, _, rfl⟩) | ⟨p', hp', rfl⟩
      · exact hp_core p' hp' (mem_coreSet_iff.mpr fun i ↦ by
          simpa using mem_coreSet_iff.mp hmem i.succ)
      · have := (mem_coreSet_iff.mp hmem 0).1
        simp at this
      · have := (mem_coreSet_iff.mp hmem 0).2
        dsimp [cLast] at this
        omega

/-- Upper bound on the zero forcing number of the $q$-ary Hamming graph $H(n, q)$:
$Z(H(n, q)) \le (q^n + (q - 2)^n) / 2$ for $n \ge 1$ and $q \ge 2$. -/
theorem zeroForcingNumber_hammingGraph_le {n q : ℕ} (hn : 1 ≤ n) (hq : 2 ≤ q) :
    (uniformHammingGraph n q).zeroForcingNumber ≤ (q ^ n + (q - 2) ^ n) / 2 := by
  obtain ⟨B, L, hL, huniv, hcard, _, _, _⟩ := exists_hamming_zeroForcing_witness hn hq
  rw [← hcard]
  exact (uniformHammingGraph n q).zeroForcingNumber_le_of_isZeroForcingSet
    (SimpleGraph.isZeroForcingSet_of_isForcingSeq hL huniv)

end UpperBound

end Papers.arxiv_2302_07757
