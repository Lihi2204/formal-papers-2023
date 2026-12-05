module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Xu, Haibin Kan, Guangyue Han, "A
   Gr\"{o}bner Basis Approach to Combinatorial Nullstellensatz", arXiv:2304.07701,
   https://arxiv.org/abs/2304.07701. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Interval.Set.Nat
public import Papers.arxiv_2304_07701.ExponentSets

import Mathlib.Data.Finsupp.Fintype
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Sym.Card

/-!
# Exponent-Set Counting Combinatorics (`arXiv:2304.07701`, Section 2 & Appendix C)

This module formalizes weak-composition counting identities and the exact cardinality formulas for
complements of upper closures of scaled simplex antichains (`Lemma 2.5`) and punctured/shifted
antichains (`Lemma 2.6`) from Section 2 and Appendix C of Yang Xu, Haibin Kan, and Guangyue Han,
*A Gröbner Basis Approach to Combinatorial Nullstellensatz*.

## Main declarations

* `Papers.arxiv_2304_07701.ncard_setOf_sum_eq_choose`,
  `Papers.arxiv_2304_07701.ncard_setOf_sum_le_choose`: weak composition counts.
* `Papers.arxiv_2304_07701.linearAntichain`,
  `Papers.arxiv_2304_07701.compl_upperClosure_linearAntichain_eq`,
  `Papers.arxiv_2304_07701.compl_upperClosure_linearAntichain_eq_int`,
  `Papers.arxiv_2304_07701.finite_compl_upperClosure_linearAntichain`,
  `Papers.arxiv_2304_07701.ncard_compl_upperClosure_linearAntichain`: scaled simplex
  antichains and cardinality (`Lemma 2.5`, equations `(2.12)–(2.13)`).
* `Papers.arxiv_2304_07701.linearShiftAntichain`,
  `Papers.arxiv_2304_07701.finite_compl_upperClosure_linearAntichain_union_shift`,
  `Papers.arxiv_2304_07701.ncard_compl_upperClosure_linearAntichain_union_shift`: shifted
  linear antichains and punctured cardinality (`Lemma 2.6`).

## Source correspondence

Corresponds to Lemma 2.5 (lines 267–274, Appendix C lines 1121–1134) and Lemma 2.6 (lines
278–284, Appendix C lines 1137–1157) of `main.tex`
(`arXiv:2304.07701`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_07701

open Set

/-! ### Weak-composition counting helpers and Lemma 2.5 -/

section Lemma25

/-- Number of nonnegative exponent vectors `θ : Fin n →₀ ℕ` with coordinate sum `k` (`n ≠ 0`).
-/
theorem ncard_setOf_sum_eq_choose (n k : ℕ) [NeZero n] :
    ({θ : Fin n →₀ ℕ | (∑ i, θ i) = k}).ncard = (n + k - 1).choose (n - 1) := by
  classical
  have hsum_count : ∀ t : Multiset (Fin n), ∑ x : Fin n, t.count x = t.card := fun t ↦ by
    induction t using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.count_cons, Multiset.card_cons, Finset.sum_add_distrib, ih,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  let e : Sym (Fin n) k ≃ {θ : Fin n →₀ ℕ | (∑ i, θ i) = k} :=
    { toFun := fun s ↦ ⟨Finsupp.equivFunOnFinite.symm fun x ↦ s.val.count x, by
        simp only [Set.mem_ofPred_eq, Finsupp.coe_equivFunOnFinite_symm]
        rw [hsum_count, s.prop]⟩
      invFun := fun θ ↦ ⟨∑ x : Fin n, Multiset.replicate (θ.1 x) x, by
        have hcard : (∑ x : Fin n, Multiset.replicate (θ.1 x) x).card = ∑ x : Fin n, θ.1 x := by
          simp
        rw [hcard]
        exact θ.2⟩
      left_inv := fun s ↦ Subtype.ext <| Multiset.ext.mpr fun a ↦ by
        simp [Multiset.count_sum', Multiset.count_replicate]
      right_inv := fun θ ↦ Subtype.ext <| Finsupp.ext fun a ↦ by
        simp [Multiset.count_sum', Multiset.count_replicate] }
  let _ : Fintype {θ : Fin n →₀ ℕ | (∑ i, θ i) = k} :=
    Fintype.ofEquiv (Sym (Fin n) k) e
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ← Fintype.card_congr e,
    Sym.card_sym_eq_choose, Fintype.card_fin]
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  exact Nat.choose_symm_of_eq_add (by omega)

/-- Number of nonnegative exponent vectors `θ : Fin n →₀ ℕ` with coordinate sum at most `k`. -/
theorem ncard_setOf_sum_le_choose (n k : ℕ) :
    ({θ : Fin n →₀ ℕ | (∑ i, θ i) ≤ k}).ncard = (n + k).choose n := by
  classical
  by_cases hn0 : n = 0
  · subst hn0
    have huniv : ({θ : Fin 0 →₀ ℕ | (∑ i, θ i) ≤ k} : Set (Fin 0 →₀ ℕ)) = Set.univ := by
      ext θ; simp
    rw [huniv, Set.ncard_univ, Nat.card_eq_fintype_card]
    have hcard0 : Fintype.card (Fin 0 →₀ ℕ) = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨0, fun f ↦ Finsupp.ext fun i ↦ Fin.elim0 i⟩
    rw [hcard0]
    simp
  have : NeZero n := ⟨hn0⟩
  let S : Set (Fin n →₀ ℕ) := {θ : Fin n →₀ ℕ | (∑ i, θ i) ≤ k}
  have hSfin : S.Finite := by
    refine ((Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ ↦ k)).finite_toSet).subset ?_
    intro θ hθ
    rw [Finset.mem_coe, Finset.mem_Iic]
    intro i
    change θ i ≤ k
    exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hθ
  let T : Finset ℕ := Finset.range (k + 1)
  let f : ℕ → Set (Fin n →₀ ℕ) := fun m ↦ {θ : Fin n →₀ ℕ | (∑ i, θ i) = m}
  have hpart : S = ⋃ m ∈ T, f m := by
    ext θ
    simp only [S, f, T, mem_iUnion, Finset.mem_range, Set.mem_ofPred_eq, Nat.lt_succ_iff]
    exact ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨_, hm, hsum⟩ ↦ hsum ▸ hm⟩
  have hfin : ∀ m ∈ T, (f m).Finite := fun m hm ↦
    hSfin.subset fun θ (hθ : (∑ i, θ i) = m) ↦
      hθ.le.trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
  have hcard_eq : S.ncard = ∑ m ∈ T, (f m).ncard := by
    rw [hpart]
    let g : ℕ → Finset (Fin n →₀ ℕ) := fun m ↦
      if hm : m ∈ T then (hfin m hm).toFinset else ∅
    have hg_mem : ∀ m ∈ T, ∀ θ, θ ∈ g m ↔ θ ∈ f m := fun m hm θ ↦ by
      simp [g, hm]
    have hcoe : (⋃ m ∈ T, f m) = ((T.biUnion g : Finset (Fin n →₀ ℕ)) : Set (Fin n →₀ ℕ)) := by
      ext θ
      simp only [mem_iUnion, Finset.mem_coe, Finset.mem_biUnion]
      exact ⟨fun ⟨m, hm, hθ⟩ ↦ ⟨m, hm, (hg_mem m hm θ).mpr hθ⟩,
        fun ⟨m, hm, hθ⟩ ↦ ⟨m, hm, (hg_mem m hm θ).mp hθ⟩⟩
    rw [hcoe, Set.ncard_coe_finset, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hg_coe : (g m : Set (Fin n →₀ ℕ)) = f m := Set.ext (hg_mem m hm)
      rw [← Set.ncard_coe_finset, hg_coe]
    · intro m hm m' hm' hmm'
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro θ h1 h2
      have h1' : (∑ i, θ i) = m := (hg_mem m hm θ).mp h1
      have h2' : (∑ i, θ i) = m' := (hg_mem m' hm' θ).mp h2
      exact hmm' (h1'.symm.trans h2')
  rw [hcard_eq]
  have hsum_ncard :
      ∑ m ∈ T, (f m).ncard = ∑ m ∈ T, (n + m - 1).choose (n - 1) :=
    Finset.sum_congr rfl fun m _ ↦ ncard_setOf_sum_eq_choose n m
  rw [hsum_ncard]
  clear hsum_ncard hcard_eq hfin hpart hSfin S
  dsimp only [T]
  induction k with
  | zero => simp [Nat.choose_self]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
    rw [show m + 1 + (k + 1) - 1 = m + k + 1 by omega,
        show m + 1 + (k + 1) = (m + k + 1) + 1 by omega,
        show m + 1 + k = m + k + 1 by omega,
        Nat.add_comm ((m + k + 1).choose (m + 1)), ← Nat.choose_succ_succ']

/-- The scaled simplex antichain
`{(α 0 * θ 0, ..., α (n-1) * θ (n-1)) | θ : Fin n →₀ ℕ, ∑ i, θ i = t}`. -/
def linearAntichain {n : ℕ} (α : Fin n →₀ ℕ) (t : ℕ) : Set (Fin n →₀ ℕ) :=
  {β | ∃ θ : Fin n →₀ ℕ, (∑ i, θ i) = t ∧ β = ∑ i, Finsupp.single i (α i * θ i)}

/-- Definitional unfolding of `linearAntichain`. -/
theorem linearAntichain_def {n : ℕ} (α : Fin n →₀ ℕ) (t : ℕ) :
    linearAntichain α t =
      {β | ∃ θ : Fin n →₀ ℕ, (∑ i, θ i) = t ∧ β = ∑ i, Finsupp.single i (α i * θ i)} := by
  rw [linearAntichain]

/-- Membership characterization for `linearAntichain`. -/
@[simp, grind =]
theorem mem_linearAntichain_iff {n : ℕ} {α : Fin n →₀ ℕ} {t : ℕ} {β : Fin n →₀ ℕ} :
    β ∈ linearAntichain α t ↔
      ∃ θ : Fin n →₀ ℕ, (∑ i, θ i) = t ∧ β = ∑ i, Finsupp.single i (α i * θ i) :=
  Iff.rfl

private lemma apply_sum_single_mul {n : ℕ} (α θ : Fin n →₀ ℕ) (j : Fin n) :
    (∑ i : Fin n, Finsupp.single i (α i * θ i)) j = α j * θ j := by
  classical
  rw [Finset.sum_apply']
  simp [Finsupp.single_apply]

private lemma mem_compl_upperClosure_iff' {σ : Type*} {C : Set (σ →₀ ℕ)} {α : σ →₀ ℕ} :
    α ∈ (upperClosure C : Set (σ →₀ ℕ))ᶜ ↔ ∀ β ∈ C, ¬ β ≤ α := by
  simp [SetLike.mem_coe, mem_upperClosure]

/-- When every `α i > 0`, the complement of the upper closure of `linearAntichain α t` is
`{β | ∑ i, β i / α i < t}`. -/
theorem compl_upperClosure_linearAntichain_eq {n : ℕ} {α : Fin n →₀ ℕ} (hα : ∀ i, 0 < α i)
    (t : ℕ) :
    (upperClosure (linearAntichain α t) : Set (Fin n →₀ ℕ))ᶜ =
      {β | ∑ i, β i / α i < t} := by
  ext β
  rw [mem_compl_upperClosure_iff', Set.mem_ofPred_eq]
  constructor
  · intro hnot
    by_contra! hge
    let q : Fin n → ℕ := fun i ↦ β i / α i
    have hsum_ge : t ≤ ∑ i, q i := hge
    have hexists : ∀ (s : Finset (Fin n)) (f : Fin n → ℕ) (m : ℕ),
        m ≤ ∑ i ∈ s, f i → ∃ g : Fin n → ℕ, (∀ i, g i ≤ f i) ∧
          (∀ i ∉ s, g i = 0) ∧ ∑ i ∈ s, g i = m := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro f m hm
        simp only [Finset.sum_empty, Nat.le_zero] at hm
        subst hm
        exact ⟨fun _ ↦ 0, fun _ ↦ Nat.zero_le _, fun _ _ ↦ rfl, rfl⟩
      | @insert a s ha ih =>
        intro f m hm
        rw [Finset.sum_insert ha] at hm
        by_cases hma : m ≤ f a
        · refine ⟨fun i ↦ if i = a then m else 0, fun i ↦ ?_, fun i hi ↦ ?_, ?_⟩
          · dsimp only
            split_ifs with hia
            · subst hia; exact hma
            · exact Nat.zero_le _
          · dsimp only
            rw [ite_eq_right_iff]
            intro hia
            exfalso
            exact hi (hia ▸ Finset.mem_insert_self a s)
          · rw [Finset.sum_insert ha, ite_eq_left rfl, Finset.sum_eq_zero, add_zero]
            intro i his
            exact ite_eq_right fun (hia : i = a) ↦ ha (hia ▸ his)
        · have hm' : m - f a ≤ ∑ i ∈ s, f i := by omega
          obtain ⟨g, hgf, hgs, hgsum⟩ := ih f (m - f a) hm'
          refine ⟨fun i ↦ if i = a then f a else g i, fun i ↦ ?_, fun i hi ↦ ?_, ?_⟩
          · dsimp only
            split_ifs with hia
            · subst hia; exact le_rfl
            · exact hgf i
          · dsimp only
            rw [Finset.mem_insert, not_or] at hi
            simp [hi.1, hgs i hi.2]
          · rw [Finset.sum_insert ha]
            have hsum_s : ∑ i ∈ s, (if i = a then f a else g i) = ∑ i ∈ s, g i :=
              Finset.sum_congr rfl fun i his ↦ by simp [show i ≠ a from fun hia ↦ ha (hia ▸ his)]
            simp [hsum_s, hgsum]
            omega
    obtain ⟨g, hgq, -, hgsum⟩ := hexists Finset.univ q t hsum_ge
    let θ : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm g
    have hθsum : (∑ i, θ i) = t := hgsum
    have hmem : (∑ i, Finsupp.single i (α i * θ i)) ∈ linearAntichain α t :=
      ⟨θ, hθsum, rfl⟩
    refine hnot _ hmem fun i ↦ ?_
    rw [apply_sum_single_mul]
    have hgi : θ i ≤ β i / α i := hgq i
    calc
      α i * θ i ≤ α i * (β i / α i) := Nat.mul_le_mul_left (α i) hgi
      _ ≤ β i := Nat.mul_div_le (β i) (α i)
  · intro hlt γ hγ hle
    rw [mem_linearAntichain_iff] at hγ
    obtain ⟨θ, hθsum, rfl⟩ := hγ
    have hdiv_le : ∀ i, θ i ≤ β i / α i := fun i ↦ by
      rw [Nat.le_div_iff_mul_le (hα i), mul_comm]
      simpa only [apply_sum_single_mul] using hle i
    have hsum_le : ∑ i, θ i ≤ ∑ i, β i / α i := Finset.sum_le_sum fun i _ ↦ hdiv_le i
    omega

/-- Integer-inequality form: when every `α i > 0`, the complement of the upper closure of
`linearAntichain α t` is `{β | (∑ i, β i / α i : ℤ) ≤ (t : ℤ) - 1}`. -/
theorem compl_upperClosure_linearAntichain_eq_int {n : ℕ} {α : Fin n →₀ ℕ} (hα : ∀ i, 0 < α i)
    (t : ℕ) :
    (upperClosure (linearAntichain α t) : Set (Fin n →₀ ℕ))ᶜ =
      {β | ((∑ i, β i / α i : ℕ) : ℤ) ≤ (t : ℤ) - 1} := by
  rw [compl_upperClosure_linearAntichain_eq hα t]
  ext β
  simp only [Set.mem_ofPred_eq]
  omega

/-- Finiteness of `(upperClosure (linearAntichain α t) : Set (Fin n →₀ ℕ))ᶜ`. -/
theorem finite_compl_upperClosure_linearAntichain {n : ℕ} (α : Fin n →₀ ℕ) (t : ℕ) :
    ((upperClosure (linearAntichain α t) : Set (Fin n →₀ ℕ))ᶜ).Finite := by
  rw [finite_compl_upperClosure_iff]
  intro k
  refine ⟨∑ i, Finsupp.single i (α i * (Finsupp.single k t) i), ?_, ?_⟩
  · rw [mem_linearAntichain_iff]
    exact ⟨Finsupp.single k t, by simp [Finsupp.single_apply], rfl⟩
  · intro l hlk
    rw [apply_sum_single_mul, Finsupp.single_eq_of_ne hlk, mul_zero]

/-- For `n ≥ 1`, `|(upperClosure (linearAntichain α t) : Set (Fin n →₀ ℕ))ᶜ| =
(∏ i, α i) * (n + t - 1).choose n`. -/
theorem ncard_compl_upperClosure_linearAntichain {n : ℕ} [NeZero n] (α : Fin n →₀ ℕ) (t : ℕ) :
    ((upperClosure (linearAntichain α t) : Set (Fin n →₀ ℕ))ᶜ).ncard =
      (∏ i, α i) * (n + t - 1).choose n := by
  classical
  by_cases hα : ∀ i, 0 < α i
  · rw [compl_upperClosure_linearAntichain_eq hα t]
    by_cases ht0 : t = 0
    · subst ht0
      have hempty : ({β : Fin n →₀ ℕ | ∑ i, β i / α i < 0} : Set (Fin n →₀ ℕ)) = ∅ := by
        ext β; simp
      have hchoose : (n + 0 - 1).choose n = 0 := Nat.choose_eq_zero_of_lt (by
        have hn : 0 < n := NeZero.pos n; omega)
      rw [hempty, Set.ncard_empty, hchoose, mul_zero]
    · obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht0
      let Q : Set (Fin n →₀ ℕ) := {γ : Fin n →₀ ℕ | (∑ i, γ i) ≤ t'}
      let Rbox : Set (Fin n →₀ ℕ) := {r : Fin n →₀ ℕ | ∀ i, r i < α i}
      have hRcard : Rbox.ncard = ∏ i, α i := by
        let s : Fin n → Finset ℕ := fun i ↦ Finset.range (α i)
        have hRcoe : Rbox =
            ((Fintype.piFinset s).map
              ⟨Finsupp.equivFunOnFinite.symm, Finsupp.equivFunOnFinite.symm.injective⟩ :
              Set (Fin n →₀ ℕ)) := by
          ext r
          simp only [Rbox, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_map,
            Fintype.mem_piFinset, Finset.mem_range, Function.Embedding.coeFn_mk, s]
          constructor
          · intro hr
            exact ⟨r, hr, Finsupp.equivFunOnFinite_symm_coe r⟩
          · rintro ⟨f, hf, rfl⟩ i
            exact hf i
        rw [hRcoe, Set.ncard_coe_finset, Finset.card_map, Fintype.card_piFinset]
        exact Finset.prod_congr rfl fun i _ ↦ Finset.card_range (α i)
      let Sset : Set (Fin n →₀ ℕ) := {β : Fin n →₀ ℕ | ∑ i, β i / α i < t' + 1}
      let φ : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) → (Fin n →₀ ℕ) :=
        fun p ↦ Finsupp.equivFunOnFinite.symm fun i ↦ α i * p.1 i + p.2 i
      have hbij : Set.BijOn φ (Q ×ˢ Rbox) Sset := by
        refine ⟨?_, ?_, ?_⟩
        · rintro ⟨γ, r⟩ ⟨hγ, hr⟩
          simp only [Sset, Set.mem_ofPred_eq, φ]
          have hdiv : ∀ i, (α i * γ i + r i) / α i = γ i := fun i ↦ by
            rw [Nat.mul_add_div (hα i), Nat.div_eq_of_lt (hr i), add_zero]
          change ∑ i, (α i * γ i + r i) / α i < t' + 1
          rw [Finset.sum_congr rfl fun i _ ↦ hdiv i]
          exact Nat.lt_succ_of_le hγ
        · rintro ⟨γ₁, r₁⟩ ⟨_, hr₁⟩ ⟨γ₂, r₂⟩ ⟨_, hr₂⟩ hpeq
          have hcoord : ∀ i, α i * γ₁ i + r₁ i = α i * γ₂ i + r₂ i := fun i ↦
            DFunLike.congr_fun hpeq i
          have hγeq : γ₁ = γ₂ := Finsupp.ext fun i ↦ by
            have hd1 : (α i * γ₁ i + r₁ i) / α i = γ₁ i := by
              rw [Nat.mul_add_div (hα i), Nat.div_eq_of_lt (hr₁ i), add_zero]
            have hd2 : (α i * γ₂ i + r₂ i) / α i = γ₂ i := by
              rw [Nat.mul_add_div (hα i), Nat.div_eq_of_lt (hr₂ i), add_zero]
            rw [← hd1, ← hd2, hcoord i]
          subst hγeq
          have hreq : r₁ = r₂ := Finsupp.ext fun i ↦ by
            have := hcoord i
            omega
          rw [hreq]
        · intro β hβ
          let γ : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i ↦ β i / α i
          let r : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i ↦ β i % α i
          refine ⟨(γ, r), ⟨?_, ?_⟩, ?_⟩
          · simp only [Q, Set.mem_ofPred_eq]
            have hsum : ∑ i, γ i = ∑ i, β i / α i := rfl
            rw [hsum]
            exact Nat.lt_succ_iff.mp hβ
          · intro i
            exact Nat.mod_lt (β i) (hα i)
          · ext i
            change α i * (β i / α i) + β i % α i = β i
            exact Nat.div_add_mod (β i) (α i)
      rw [← hbij.ncard_eq, Set.ncard_prod, hRcard]
      have hQcard : Q.ncard = (n + t').choose n := ncard_setOf_sum_le_choose n t'
      rw [hQcard, Nat.mul_comm, show n + (t' + 1) - 1 = n + t' by omega]
  · push Not at hα
    obtain ⟨k, hk0⟩ := hα
    have hk : α k = 0 := Nat.eq_zero_of_le_zero hk0
    have hzero_mem : (0 : Fin n →₀ ℕ) ∈ linearAntichain α t := by
      rw [mem_linearAntichain_iff]
      refine ⟨Finsupp.single k t, ?_, ?_⟩
      · simp
      · ext j
        rw [apply_sum_single_mul]
        by_cases hjk : j = k
        · subst hjk; simp [hk]
        · simp [Finsupp.single_eq_of_ne hjk]
    have huniv : (upperClosure (linearAntichain α t) : Set (Fin n →₀ ℕ)) = Set.univ := by
      ext β
      simp only [SetLike.mem_coe, mem_upperClosure, Set.mem_univ, iff_true]
      exact ⟨0, hzero_mem, fun _ ↦ Nat.zero_le _⟩
    have hcompl : (upperClosure (linearAntichain α t) : Set (Fin n →₀ ℕ))ᶜ = ∅ := by
      rw [huniv, Set.compl_univ]
    have hprod : (∏ i : Fin n, α i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k) hk
    rw [hcompl, Set.ncard_empty, hprod, zero_mul]

end Lemma25

/-! ### Lemma 2.6: Punctured/shifted linear antichains -/

section Lemma26

/-- The shifted linear antichain
`{(α 0 * θ 0, ..., α (n-1) * θ (n-1)) + (α - γ) | θ : Fin n →₀ ℕ, ∑ i, θ i = t - 1}`. -/
def linearShiftAntichain {n : ℕ} (α γ : Fin n →₀ ℕ) (t : ℕ) : Set (Fin n →₀ ℕ) :=
  {β | ∃ θ : Fin n →₀ ℕ,
    (∑ i, θ i) = t - 1 ∧ β = (∑ i, Finsupp.single i (α i * θ i)) + (α - γ)}

/-- Definitional unfolding of `linearShiftAntichain`. -/
theorem linearShiftAntichain_def {n : ℕ} (α γ : Fin n →₀ ℕ) (t : ℕ) :
    linearShiftAntichain α γ t =
      {β | ∃ θ : Fin n →₀ ℕ,
        (∑ i, θ i) = t - 1 ∧ β = (∑ i, Finsupp.single i (α i * θ i)) + (α - γ)} := by
  rw [linearShiftAntichain]

/-- Membership characterization for `linearShiftAntichain`. -/
@[simp, grind =]
theorem mem_linearShiftAntichain_iff {n : ℕ} {α γ : Fin n →₀ ℕ} {t : ℕ} {β : Fin n →₀ ℕ} :
    β ∈ linearShiftAntichain α γ t ↔
      ∃ θ : Fin n →₀ ℕ,
        (∑ i, θ i) = t - 1 ∧ β = (∑ i, Finsupp.single i (α i * θ i)) + (α - γ) :=
  Iff.rfl

/-- Finiteness of `(upperClosure (B ∪ C) : Set (Fin n →₀ ℕ))ᶜ` for `B = linearAntichain α t`
and `C = linearShiftAntichain α γ t`. -/
theorem finite_compl_upperClosure_linearAntichain_union_shift {n : ℕ}
    (α γ : Fin n →₀ ℕ) (t : ℕ) :
    ((upperClosure (linearAntichain α t ∪ linearShiftAntichain α γ t) :
      Set (Fin n →₀ ℕ))ᶜ).Finite := by
  refine (finite_compl_upperClosure_linearAntichain α t).subset fun β hβ ↦ ?_
  rw [mem_compl_upperClosure_iff'] at hβ ⊢
  intro δ hδ
  exact hβ δ (Or.inl hδ)

/-- For `[NeZero n]`, `γ ≤ α`, and `0 < t`,
`|(upperClosure (B ∪ C) : Set (Fin n →₀ ℕ))ᶜ| =
(∏ i, α i) * (n + t - 1).choose n - (∏ i, γ i) * (n + t - 2).choose (n - 1)`,
where `B = linearAntichain α t` and `C = linearShiftAntichain α γ t`. -/
theorem ncard_compl_upperClosure_linearAntichain_union_shift {n : ℕ} [NeZero n]
    {α γ : Fin n →₀ ℕ} (hγα : γ ≤ α) {t : ℕ} (ht : 0 < t) :
    ((upperClosure (linearAntichain α t ∪ linearShiftAntichain α γ t) :
      Set (Fin n →₀ ℕ))ᶜ).ncard =
      (∏ i, α i) * (n + t - 1).choose n - (∏ i, γ i) * (n + t - 2).choose (n - 1) := by
  classical
  let B := linearAntichain α t
  let C := linearShiftAntichain α γ t
  have hBfin : ((upperClosure B : Set (Fin n →₀ ℕ))ᶜ).Finite :=
    finite_compl_upperClosure_linearAntichain α t
  have hU_union :
      (upperClosure (B ∪ C) : Set (Fin n →₀ ℕ)) =
        (upperClosure B : Set (Fin n →₀ ℕ)) ∪ (upperClosure C : Set (Fin n →₀ ℕ)) := by
    ext x
    simp only [SetLike.mem_coe, mem_upperClosure, Set.mem_union]
    exact ⟨fun ⟨a, ha, hax⟩ ↦ ha.imp (fun h ↦ ⟨a, h, hax⟩) (fun h ↦ ⟨a, h, hax⟩),
      fun h ↦ h.elim (fun ⟨a, ha, hax⟩ ↦ ⟨a, Or.inl ha, hax⟩)
        (fun ⟨a, ha, hax⟩ ↦ ⟨a, Or.inr ha, hax⟩)⟩
  have hcompl_eq :
      (upperClosure (B ∪ C) : Set (Fin n →₀ ℕ))ᶜ =
        (upperClosure B : Set (Fin n →₀ ℕ))ᶜ \
          ((upperClosure C : Set (Fin n →₀ ℕ)) \ (upperClosure B : Set (Fin n →₀ ℕ))) := by
    rw [hU_union]
    ext x
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_sdiff]
    tauto
  have hsub :
      (upperClosure C : Set (Fin n →₀ ℕ)) \ (upperClosure B : Set (Fin n →₀ ℕ)) ⊆
        (upperClosure B : Set (Fin n →₀ ℕ))ᶜ := fun _ hx ↦ hx.2
  have hdiff_fin :
      ((upperClosure C : Set (Fin n →₀ ℕ)) \ (upperClosure B : Set (Fin n →₀ ℕ))).Finite :=
    hBfin.subset hsub
  rw [hcompl_eq, Set.ncard_sdiff hsub hdiff_fin, ncard_compl_upperClosure_linearAntichain α t]
  by_cases hγ : ∀ i, 0 < γ i
  · have hα : ∀ i, 0 < α i := fun i ↦ lt_of_lt_of_le (hγ i) (hγα i)
    let Θ : Set (Fin n →₀ ℕ) := {θ : Fin n →₀ ℕ | (∑ i, θ i) = t - 1}
    let Tset : Set (Fin n →₀ ℕ) := {τ : Fin n →₀ ℕ | ∀ i, α i - γ i ≤ τ i ∧ τ i ≤ α i - 1}
    let Ddiff : Set (Fin n →₀ ℕ) :=
      (upperClosure C : Set (Fin n →₀ ℕ)) \ (upperClosure B : Set (Fin n →₀ ℕ))
    let φ : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) → (Fin n →₀ ℕ) :=
      fun p ↦ (∑ i, Finsupp.single i (α i * p.1 i)) + p.2
    have hbij : Set.BijOn φ (Θ ×ˢ Tset) Ddiff := by
      refine ⟨?_, ?_, ?_⟩
      · rintro ⟨θ, τ⟩ ⟨hθ, hτ⟩
        refine ⟨?_, ?_⟩
        · simp only [SetLike.mem_coe, mem_upperClosure]
          refine ⟨(∑ i, Finsupp.single i (α i * θ i)) + (α - γ), ?_, fun i ↦ ?_⟩
          · rw [mem_linearShiftAntichain_iff]
            exact ⟨θ, hθ, rfl⟩
          · rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.tsub_apply]
            exact Nat.add_le_add_left (hτ i).1 _
        · rw [← Set.mem_compl_iff, compl_upperClosure_linearAntichain_eq hα t]
          simp only [Set.mem_ofPred_eq, φ]
          have hdiv : ∀ i, (φ (θ, τ)) i / α i = θ i := fun i ↦ by
            change ((∑ j, Finsupp.single j (α j * θ j)) i + τ i) / α i = θ i
            rw [apply_sum_single_mul, Nat.mul_add_div (hα i),
              Nat.div_eq_of_lt (lt_of_le_of_lt (hτ i).2 (Nat.sub_lt (hα i) Nat.zero_lt_one)),
              add_zero]
          change ∑ i, (φ (θ, τ)) i / α i < t
          rw [Finset.sum_congr rfl fun i _ ↦ hdiv i, hθ]
          omega
      · rintro ⟨θ₁, τ₁⟩ ⟨_, hτ₁⟩ ⟨θ₂, τ₂⟩ ⟨_, hτ₂⟩ hpeq
        have hcoord : ∀ i, α i * θ₁ i + τ₁ i = α i * θ₂ i + τ₂ i := fun i ↦ by
          have := DFunLike.congr_fun hpeq i
          simpa only [φ, Finsupp.add_apply, apply_sum_single_mul] using this
        have hθeq : θ₁ = θ₂ := Finsupp.ext fun i ↦ by
          have hd1 : (α i * θ₁ i + τ₁ i) / α i = θ₁ i := by
            rw [Nat.mul_add_div (hα i),
              Nat.div_eq_of_lt (lt_of_le_of_lt (hτ₁ i).2 (Nat.sub_lt (hα i) Nat.zero_lt_one)),
              add_zero]
          have hd2 : (α i * θ₂ i + τ₂ i) / α i = θ₂ i := by
            rw [Nat.mul_add_div (hα i),
              Nat.div_eq_of_lt (lt_of_le_of_lt (hτ₂ i).2 (Nat.sub_lt (hα i) Nat.zero_lt_one)),
              add_zero]
          rw [← hd1, ← hd2, hcoord i]
        subst hθeq
        have hτeq : τ₁ = τ₂ := Finsupp.ext fun i ↦ by
          have := hcoord i
          omega
        rw [hτeq]
      · intro β ⟨hβC, hβnotB⟩
        simp only [SetLike.mem_coe, mem_upperClosure] at hβC
        obtain ⟨δ, hδC, hleβ⟩ := hβC
        rw [mem_linearShiftAntichain_iff] at hδC
        obtain ⟨θ, hθsum, rfl⟩ := hδC
        have hnotB_sum : ∑ i, β i / α i < t := by
          have hmem : β ∈ (upperClosure B : Set (Fin n →₀ ℕ))ᶜ := hβnotB
          rw [compl_upperClosure_linearAntichain_eq hα t] at hmem
          exact hmem
        have hθ_le_div : ∀ i, θ i ≤ β i / α i := fun i ↦ by
          rw [Nat.le_div_iff_mul_le (hα i), mul_comm]
          have hi := hleβ i
          rw [Finsupp.add_apply, apply_sum_single_mul, Finsupp.tsub_apply] at hi
          exact le_trans (Nat.le_add_right _ _) hi
        have hdiv_le_sum : ∑ i, β i / α i ≤ t - 1 := Nat.le_sub_one_of_lt hnotB_sum
        have hsum_eq : ∑ i, θ i = ∑ i, β i / α i := by
          have hle_sum : ∑ i, θ i ≤ ∑ i, β i / α i :=
            Finset.sum_le_sum fun i _ ↦ hθ_le_div i
          omega
        have hθ_eq_div : ∀ i, θ i = β i / α i := fun i ↦ by
          by_contra hne
          have hlt_i : θ i < β i / α i := lt_of_le_of_ne (hθ_le_div i) hne
          have hsum_lt : ∑ j, θ j < ∑ j, β j / α j :=
            Finset.sum_lt_sum (fun j _ ↦ hθ_le_div j) ⟨i, Finset.mem_univ i, hlt_i⟩
          omega
        let τ : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i ↦ β i - α i * θ i
        refine ⟨(θ, τ), ⟨hθsum, fun i ↦ ?_⟩, ?_⟩
        · have hi := hleβ i
          rw [Finsupp.add_apply, apply_sum_single_mul, Finsupp.tsub_apply] at hi
          have hrem_lt : β i - α i * θ i < α i := by
            have hdivi := hθ_eq_div i
            have hmod : β i % α i < α i := Nat.mod_lt (β i) (hα i)
            have hda : α i * (β i / α i) + β i % α i = β i := Nat.div_add_mod (β i) (α i)
            rw [hdivi]
            omega
          change α i - γ i ≤ β i - α i * θ i ∧ β i - α i * θ i ≤ α i - 1
          exact ⟨by omega, by omega⟩
        · ext i
          have hle_i : α i * θ i ≤ β i := by
            have := hleβ i
            rw [Finsupp.add_apply, apply_sum_single_mul] at this
            exact le_trans (Nat.le_add_right _ _) this
          rw [Finsupp.add_apply, apply_sum_single_mul]
          change α i * θ i + (β i - α i * θ i) = β i
          exact Nat.add_sub_cancel' hle_i
    have hTcard : Tset.ncard = ∏ i, γ i := by
      let s : Fin n → Finset ℕ := fun i ↦ Finset.Icc (α i - γ i) (α i - 1)
      have hTcoe : Tset =
          ((Fintype.piFinset s).map
            ⟨Finsupp.equivFunOnFinite.symm, Finsupp.equivFunOnFinite.symm.injective⟩ :
            Set (Fin n →₀ ℕ)) := by
        ext τ
        simp only [Tset, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_map,
          Fintype.mem_piFinset, Finset.mem_Icc, Function.Embedding.coeFn_mk, s]
        constructor
        · intro hτ
          exact ⟨τ, hτ, Finsupp.equivFunOnFinite_symm_coe τ⟩
        · rintro ⟨f, hf, rfl⟩ i
          exact hf i
      rw [hTcoe, Set.ncard_coe_finset, Finset.card_map, Fintype.card_piFinset]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Nat.card_Icc]
      have h1 : 1 ≤ α i := hα i
      have h2 : γ i ≤ α i := hγα i
      omega
    have hΘcard : Θ.ncard = (n + t - 2).choose (n - 1) := by
      simpa [Θ, show n + (t - 1) - 1 = n + t - 2 by omega] using
        ncard_setOf_sum_eq_choose n (t - 1)
    rw [← hbij.ncard_eq, Set.ncard_prod, hΘcard, hTcard, mul_comm, Nat.mul_comm (∏ i, γ i)]
  · push Not at hγ
    obtain ⟨k, hk0⟩ := hγ
    have hk : γ k = 0 := Nat.eq_zero_of_le_zero hk0
    have hprod : (∏ i : Fin n, γ i) = 0 := Finset.prod_eq_zero (Finset.mem_univ k) hk
    have hsub_empty :
        (upperClosure C : Set (Fin n →₀ ℕ)) \ (upperClosure B : Set (Fin n →₀ ℕ)) = ∅ := by
      rw [Set.sdiff_eq_empty]
      intro β ⟨δ, hδC, hδβ⟩
      rw [mem_linearShiftAntichain_iff] at hδC
      obtain ⟨θ, hθsum, rfl⟩ := hδC
      simp only [SetLike.mem_coe, mem_upperClosure]
      refine ⟨∑ i, Finsupp.single i (α i * (θ i + if i = k then 1 else 0)), ?_, fun i ↦ ?_⟩
      · rw [mem_linearAntichain_iff]
        refine ⟨Finsupp.equivFunOnFinite.symm fun i ↦ θ i + if i = k then 1 else 0, ?_, ?_⟩
        · have hsum_k :
              ∑ i : Fin n, (θ i + if i = k then 1 else 0) = (∑ i : Fin n, θ i) + 1 := by
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
            simp
          change ∑ i : Fin n, (θ i + if i = k then 1 else 0) = t
          rw [hsum_k, hθsum]
          omega
        · ext i
          rfl
      · have hi := hδβ i
        rw [Finsupp.add_apply, apply_sum_single_mul, Finsupp.tsub_apply] at hi
        let θ' : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j ↦ θ j + if j = k then 1 else 0
        have hsum_eq :
            (∑ j : Fin n, Finsupp.single j (α j * (θ j + if j = k then 1 else 0))) i =
              (∑ j : Fin n, Finsupp.single j (α j * θ' j)) i := rfl
        rw [hsum_eq, apply_sum_single_mul]
        change α i * (θ i + if i = k then 1 else 0) ≤ β i
        by_cases hik : i = k
        · subst hik
          simp only [↓reduceIte, mul_add, mul_one]
          rw [hk, Nat.sub_zero] at hi
          exact hi
        · simp only [hik, ↓reduceIte, add_zero]
          exact le_trans (Nat.le_add_right _ _) hi
    rw [hsub_empty, Set.ncard_empty, hprod, zero_mul, Nat.sub_zero]

end Lemma26

end Papers.arxiv_2304_07701
