module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel McGinnis, "Ehrhart positivity for a
   certain class of panhandle matroids", arXiv:2303.04113, https://arxiv.org/abs/2303.04113.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Daniel McGinnis,
"Ehrhart positivity for a certain class of panhandle matroids",
arXiv:2303.04113 (2023-03-07 preprint), https://arxiv.org/abs/2303.04113.
Original paper copyright (c) 2023 Daniel McGinnis, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied.
See Papers/arxiv_2303_04113/README.md.
-/

public import PaperLib.Combinatorics.Derangements.EulerianSeries
public import Papers.arxiv_2303_04113.CycleOrderedPerm

import Mathlib.Data.Sym.Card

/-!
# Weighted Permutations, Weighted Lah Numbers, and Worpitzky's Identity

This module formalizes unordered weighted permutations (`Combinatorics.WeightedPerm`), weighted
Lah numbers $W(n, r, \ell)$, the combinatorial proof of Worpitzky's identity via descent-weighted
pairs (Remark 2.3), and the Eulerian convolution identity for `(1, …, 1)`-compatible cycle-ordered
weighted permutations from Section 2 of Daniel McGinnis, *Ehrhart positivity for a certain class of
panhandle matroids* (`arXiv:2303.04113`).

## Main declarations

- `Papers.arxiv_2303_04113.Combinatorics.WeightedPerm`,
  `Papers.arxiv_2303_04113.Combinatorics.weightedPermFinset`,
  `Papers.arxiv_2303_04113.Combinatorics.weightedLahNumber`:
  unordered weighted permutations `(σ, w)` and weighted Lah numbers $W(n, r, \ell)$.
- `Papers.arxiv_2303_04113.Combinatorics.permLastZeroEquiv`,
  `Papers.arxiv_2303_04113.Combinatorics.descentCount_permLastZeroEquiv`,
  `Papers.arxiv_2303_04113.Combinatorics.card_lastZeroWeightedPairs_eq_sum_eulerianNumber`,
  and Worpitzky's identity (`pow_eq_sum_eulerianNumber_mul_choose_of_lastZeroWeightedPairs`).
- `Papers.arxiv_2303_04113.Combinatorics.card_compatible_cowp_eq_sum_weightedLahNumber`:
  weighted Lah – Eulerian convolution formula for `(1, …, 1)`-compatible cycle-ordered weighted
  permutations.

## Source correspondence

In `main.tex` (`\label{Hypersimplex}`, lines 254–267):

- Weighted Lah numbers and Eulerian convolution (lines 254–258): `Combinatorics.WeightedPerm`,
  `Combinatorics.weightedLahNumber`,
  `Combinatorics.card_compatible_cowp_eq_sum_weightedLahNumber`.
- Worpitzky's identity remark (lines 260–266):
  `Combinatorics.card_lastZeroWeightedPairs_eq_sum_eulerianNumber`,
  `Combinatorics.pow_eq_sum_eulerianNumber_mul_choose_of_lastZeroWeightedPairs`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_04113

open scoped Finset

namespace Combinatorics

/-- A weighted permutation `(σ, w)` of `Fin n` (without an ordering on cycles), consisting of
`perm : Equiv.Perm (Fin n)` and a cycle weight function `weight : Finset (Fin n) → ℕ` supported on
`permCycles perm`. -/
@[ext]
structure WeightedPerm (n : ℕ) where
  /-- Underlying permutation `σ` of `Fin n`. -/
  perm : Equiv.Perm (Fin n)
  /-- Nonnegative integer weight assigned to each cycle (zero outside `permCycles perm`). -/
  weight : Finset (Fin n) → ℕ
  /-- Canonical zero-extension outside `permCycles perm`. -/
  weight_eq_zero_of_notMem : ∀ c ∉ permCycles perm, weight c = 0

namespace WeightedPerm

/-- Computable `DecidableEq` instance on `WeightedPerm n`. -/
instance instDecidableEq {n : ℕ} : DecidableEq (WeightedPerm n) := fun x y ↦
  if hp : x.perm = y.perm then
    if hw : ∀ c ∈ permCycles x.perm, x.weight c = y.weight c then
      isTrue <| by
        ext1
        · exact hp
        · funext c
          by_cases hc : c ∈ permCycles x.perm
          · exact hw c hc
          · rw [x.weight_eq_zero_of_notMem c hc, y.weight_eq_zero_of_notMem c (hp ▸ hc)]
    else isFalse fun h ↦ hw fun c _ ↦ by rw [h]
  else isFalse fun h ↦ hp (congr_arg perm h)

/-- Total weight $w(\sigma) = \sum_{\mathfrak{c} \in C(\sigma)} w(\mathfrak{c})$ of a weighted
permutation. -/
def totalWeight {n : ℕ} (x : WeightedPerm n) : ℕ :=
  ∑ c ∈ permCycles x.perm, x.weight c

/-- Unfolded definition of `WeightedPerm.totalWeight`. -/
theorem totalWeight_def {n : ℕ} (x : WeightedPerm n) :
    x.totalWeight = ∑ c ∈ permCycles x.perm, x.weight c := rfl

/-- `c`-compatibility of a weighted permutation `x : WeightedPerm n`: every cycle
`C ∈ permCycles x.perm` satisfies `x.weight C < ∑ i ∈ C, c i`. -/
def IsCompatible {n : ℕ} (c : Fin n → ℕ) (x : WeightedPerm n) : Prop :=
  ∀ C ∈ permCycles x.perm, x.weight C < ∑ i ∈ C, c i

/-- Unfolded definition of `WeightedPerm.IsCompatible`. -/
theorem isCompatible_def {n : ℕ} (c : Fin n → ℕ) (x : WeightedPerm n) :
    x.IsCompatible c = (∀ C ∈ permCycles x.perm, x.weight C < ∑ i ∈ C, c i) := rfl

@[simp, grind =]
theorem isCompatible_iff {n : ℕ} {c : Fin n → ℕ} {x : WeightedPerm n} :
    x.IsCompatible c ↔ ∀ C ∈ permCycles x.perm, x.weight C < ∑ i ∈ C, c i := Iff.rfl

/-- Decidability of `WeightedPerm.IsCompatible`. -/
instance instDecidablePredIsCompatible {n : ℕ} (c : Fin n → ℕ) :
    DecidablePred (IsCompatible c) :=
  fun x ↦ inferInstanceAs (Decidable (∀ C ∈ permCycles x.perm, x.weight C < ∑ i ∈ C, c i))

end WeightedPerm

/-- Forgetting the cycle ordering sends a `CycleOrderedWeightedPerm n` to its underlying
`WeightedPerm n`. -/
def CycleOrderedWeightedPerm.toWeightedPerm {n : ℕ} (x : CycleOrderedWeightedPerm n) :
    WeightedPerm n :=
  ⟨x.perm, x.weight, x.weight_eq_zero_of_notMem⟩

@[simp]
theorem CycleOrderedWeightedPerm.toWeightedPerm_perm {n : ℕ} (x : CycleOrderedWeightedPerm n) :
    x.toWeightedPerm.perm = x.perm := rfl

@[simp]
theorem CycleOrderedWeightedPerm.toWeightedPerm_weight {n : ℕ} (x : CycleOrderedWeightedPerm n) :
    x.toWeightedPerm.weight = x.weight := rfl

@[simp]
theorem CycleOrderedWeightedPerm.toWeightedPerm_totalWeight {n : ℕ}
    (x : CycleOrderedWeightedPerm n) :
    x.toWeightedPerm.totalWeight = x.totalWeight := rfl

/-- Compatibility of `x.toWeightedPerm` agrees with compatibility of `x`. -/
theorem CycleOrderedWeightedPerm.toWeightedPerm_isCompatible_iff {n : ℕ} (c : Fin n → ℕ)
    (x : CycleOrderedWeightedPerm n) :
    x.toWeightedPerm.IsCompatible c ↔ x.IsCompatible c := Iff.rfl

/-- Finset of all weighted permutations `(σ, w)` of `Fin n` with `r` cycles and total weight `ℓ`. -/
def weightedPermFinset (n r ℓ : ℕ) : Finset (WeightedPerm n) :=
  (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ #(permCycles σ) = r).biUnion fun σ ↦
    (Finset.univ : Finset (permCycles σ → Fin (ℓ + 1))).biUnion fun w₀ ↦
      let w : Finset (Fin n) → ℕ :=
        fun c ↦ if hc : c ∈ permCycles σ then (w₀ ⟨c, hc⟩ : ℕ) else 0
      if ∑ c ∈ permCycles σ, w c = ℓ then {⟨σ, w, fun _ hc ↦ dite_eq_right hc⟩} else ∅

/-- Unfolded definition of `Combinatorics.weightedPermFinset`. -/
theorem weightedPermFinset_def (n r ℓ : ℕ) :
    weightedPermFinset n r ℓ =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ #(permCycles σ) = r).biUnion fun σ ↦
        (Finset.univ : Finset (permCycles σ → Fin (ℓ + 1))).biUnion fun w₀ ↦
          let w : Finset (Fin n) → ℕ :=
            fun c ↦ if hc : c ∈ permCycles σ then (w₀ ⟨c, hc⟩ : ℕ) else 0
          if ∑ c ∈ permCycles σ, w c = ℓ then {⟨σ, w, fun _ hc ↦ dite_eq_right hc⟩} else ∅ := rfl

@[simp, grind =]
theorem mem_weightedPermFinset_iff {n r ℓ : ℕ} {x : WeightedPerm n} :
    x ∈ weightedPermFinset n r ℓ ↔ #(permCycles x.perm) = r ∧ x.totalWeight = ℓ := by
  rw [weightedPermFinset_def, Finset.mem_biUnion]
  refine ⟨?_, ?_⟩
  · rintro ⟨σ, hσ, hx⟩
    obtain ⟨w₀, -, hx⟩ := Finset.mem_biUnion.mp hx
    dsimp only at hx; split_ifs at hx with hsum
    · rw [Finset.mem_singleton] at hx; subst hx
      exact ⟨(Finset.mem_filter.mp hσ).2, hsum⟩
    · exact absurd hx (Finset.notMem_empty _)
  · rintro ⟨hr, hℓ⟩
    refine ⟨x.perm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩, Finset.mem_biUnion.mpr ?_⟩
    have hlt : ∀ c : permCycles x.perm, x.weight c.1 < ℓ + 1 := fun c ↦ by
      have hle : x.weight c.1 ≤ ∑ d ∈ permCycles x.perm, x.weight d :=
        Finset.single_le_sum (f := x.weight) (fun _ _ ↦ Nat.zero_le _) c.2
      rw [← WeightedPerm.totalWeight_def] at hle; omega
    let w₀ : permCycles x.perm → Fin (ℓ + 1) := fun c ↦ ⟨x.weight c.1, hlt c⟩
    have hw_eq : (fun c ↦ if hc : c ∈ permCycles x.perm then (w₀ ⟨c, hc⟩ : ℕ) else 0) =
        x.weight := by
      funext c; by_cases hc : c ∈ permCycles x.perm <;>
        simp [w₀, hc, x.weight_eq_zero_of_notMem c]
    refine ⟨w₀, Finset.mem_univ _, ?_⟩
    have hsum : (∑ c ∈ permCycles x.perm,
        if hc : c ∈ permCycles x.perm then (w₀ ⟨c, hc⟩ : ℕ) else 0) = ℓ := by rw [hw_eq]; exact hℓ
    dsimp only; rw [ite_eq_left hsum, Finset.mem_singleton]
    ext1 <;> [rfl; exact hw_eq.symm]

/-- The weighted Lah number $W(n, r, \ell)$, counting `(1, …, 1)`-compatible weighted permutations
of `Fin n` with `r` cycles and total weight `ℓ`. -/
def weightedLahNumber (n r ℓ : ℕ) : ℕ :=
  #{x ∈ weightedPermFinset n r ℓ | x.IsCompatible (fun _ ↦ 1)}

/-- Unfolded definition of `Combinatorics.weightedLahNumber`. -/
theorem weightedLahNumber_def (n r ℓ : ℕ) :
    weightedLahNumber n r ℓ = #{x ∈ weightedPermFinset n r ℓ | x.IsCompatible (fun _ ↦ 1)} := rfl

/-- Canonical bijection `{p : Equiv.Perm (Fin (m + 1)) // p (Fin.last m) = 0} ≃ Equiv.Perm (Fin m)`
removing the final `0` entry and shifting `{1, …, m}` down to `Fin m`. -/
def permLastZeroEquiv (m : ℕ) :
    {p : Equiv.Perm (Fin (m + 1)) // p (Fin.last m) = 0} ≃ Equiv.Perm (Fin m) where
  toFun p :=
    { toFun := fun j ↦
        (p.1 j.castSucc).pred fun h0 ↦
          (Fin.castSucc_lt_last j).ne (p.1.injective (h0.trans p.2.symm))
      invFun := fun a ↦
        (p.1.symm a.succ).castPred fun hlast ↦
          (Fin.succ_ne_zero a) (by simpa [hlast, p.2] using (p.1.apply_symm_apply a.succ).symm)
      left_inv := fun j ↦ by
        simp only [Fin.succ_pred, Equiv.symm_apply_apply, Fin.castPred_castSucc]
      right_inv := fun a ↦ by
        simp only [Fin.castSucc_castPred, Equiv.apply_symm_apply, Fin.pred_succ] }
  invFun q :=
    ⟨{ toFun := Fin.lastCases (0 : Fin (m + 1)) (fun j ↦ (q j).succ)
       invFun := Fin.cases (Fin.last m) (fun a ↦ (q.symm a).castSucc)
       left_inv := fun j ↦ Fin.lastCases (by simp) (fun i ↦ by simp) j
       right_inv := fun a ↦ Fin.cases (by simp) (fun i ↦ by simp) a },
     by simp⟩
  left_inv p := by
    apply Subtype.ext; apply Equiv.ext; intro j
    refine Fin.lastCases (by simp [p.2]) (fun i ↦ ?_) j
    simp
  right_inv q := by
    apply Equiv.ext; intro j
    simp

/-- For `1 ≤ m`, `p : Equiv.Perm (Fin (m + 1))` with `p (Fin.last m) = 0` has one more descent than
`permLastZeroEquiv m ⟨p, hp⟩ : Equiv.Perm (Fin m)`. -/
theorem descentCount_permLastZeroEquiv {m : ℕ} (hm : 1 ≤ m)
    (p : {p : Equiv.Perm (Fin (m + 1)) // p (Fin.last m) = 0}) :
    p.1.descentCount = (permLastZeroEquiv m p).descentCount + 1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm
  set q := permLastZeroEquiv (d + 1) p
  have hp_eq : p = (permLastZeroEquiv (d + 1)).symm q :=
    ((permLastZeroEquiv (d + 1)).symm_apply_apply p).symm
  rw [hp_eq, Equiv.Perm.descentCount_succ_eq_card_filter,
    Equiv.Perm.descentCount_succ_eq_card_filter]
  have hset : (Finset.univ.filter fun j : Fin (d + 1) ↦
      ((permLastZeroEquiv (d + 1)).symm q).1 j.succ <
        ((permLastZeroEquiv (d + 1)).symm q).1 j.castSucc) =
      insert (Fin.last d)
        ((Finset.univ.filter fun u : Fin d ↦ q u.succ < q u.castSucc).map Fin.castSuccEmb) := by
    ext j
    refine Fin.lastCases ?_ (fun u ↦ ?_) j
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, eq_self,
        true_or, iff_true, Fin.succ_last]
      have h1 : ((permLastZeroEquiv (d + 1)).symm q).1 (Fin.last (d + 1)) = 0 :=
        ((permLastZeroEquiv (d + 1)).symm q).2
      have h2 : ((permLastZeroEquiv (d + 1)).symm q).1 (Fin.last d).castSucc =
          (q (Fin.last d)).succ := by
        simp [permLastZeroEquiv]
      rw [h1, h2]; exact Fin.succ_pos _
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        (Fin.castSucc_lt_last u).ne, false_or, Finset.mem_map, Fin.coe_castSuccEmb,
        Fin.castSucc_inj, exists_eq_right]
      have h1 : ((permLastZeroEquiv (d + 1)).symm q).1 u.castSucc.succ = (q u.succ).succ := by
        have hu : u.castSucc.succ = u.succ.castSucc := Fin.ext rfl
        simp only [permLastZeroEquiv, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
        rw [hu]; exact Fin.lastCases_castSucc _
      have h2 : ((permLastZeroEquiv (d + 1)).symm q).1 u.castSucc.castSucc =
          (q u.castSucc).succ := by
        simp [permLastZeroEquiv]
      rw [h1, h2, Fin.succ_lt_succ_iff]
  rw [hset, Finset.card_insert_of_notMem (by simp [(Fin.castSucc_lt_last _).ne]), Finset.card_map,
    add_comm]

private lemma card_weakCompositions (m s : ℕ) :
    #{w : Fin (m + 1) → Fin (s + 1) | ∑ j : Fin (m + 1), (w j : ℕ) = s} =
      (s + m).choose m := by
  have hsym : Fintype.card (Sym (Fin (m + 1)) s) = (s + m).choose m := by
    rw [Sym.card_sym_eq_choose, Fintype.card_fin, show m + 1 + s - 1 = s + m by omega,
      Nat.choose_symm_add]
  rw [← hsym, ← Finset.card_univ]; symm
  refine Finset.card_bij
    (fun (M : Sym (Fin (m + 1)) s) _ j ↦
      ⟨M.1.count j, Nat.lt_succ_of_le ((Multiset.count_le_card j M.1).trans_eq M.2)⟩)
    (fun M _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have hsum : ∑ j : Fin (m + 1), M.1.count j = Multiset.card M.1 := by
        rw [← Multiset.toFinset_sum_count_eq M.1]
        exact (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦
          Multiset.count_eq_zero.mpr (by simpa using hj)).symm
      exact hsum.trans M.2⟩)
    (fun M₁ _ M₂ _ heq ↦ Subtype.ext <| Multiset.ext.mpr fun j ↦
      congr_arg Fin.val (congr_fun heq j))
    (fun w hw ↦ ?_)
  have hw_sum : ∑ j : Fin (m + 1), (w j : ℕ) = s := (Finset.mem_filter.mp hw).2
  let M : Multiset (Fin (m + 1)) := ∑ j : Fin (m + 1), Multiset.replicate (w j : ℕ) j
  have hM_card : Multiset.card M = s := by simp [M, hw_sum]
  have hM_cnt : ∀ j : Fin (m + 1), M.count j = (w j : ℕ) := fun j ↦ by
    simp [M, Multiset.count_sum', Multiset.count_replicate]
  exact ⟨⟨M, hM_card⟩, Finset.mem_univ _, funext fun j ↦ Fin.ext (hM_cnt j)⟩

/-- Fiberwise Eulerian decomposition of `lastZeroWeightedPairs`: for `1 ≤ m` and `k : ℕ`,
$\#\mathrm{lastZeroWeightedPairs}(m, k) = \sum_{i = 0}^{m - 1} E(m, i) \binom{k + i}{m}$. -/
theorem card_lastZeroWeightedPairs_eq_sum_eulerianNumber {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    #(lastZeroWeightedPairs m k) =
      ∑ i ∈ Finset.range m, m.eulerianNumber i * (k + i).choose m := by
  let proj : {pw // pw ∈ lastZeroWeightedPairs m k} → ℕ :=
    fun x ↦ (permLastZeroEquiv m ⟨x.1.1, (mem_lastZeroWeightedPairs_iff.mp x.2).1⟩).descentCount
  have hmaps : ∀ x ∈ (lastZeroWeightedPairs m k).attach, proj x ∈ Finset.range m := fun x _ ↦ by
    have hle :=
      (permLastZeroEquiv m ⟨x.1.1, (mem_lastZeroWeightedPairs_iff.mp x.2).1⟩).descentCount_le_pred
    change (permLastZeroEquiv m _).descentCount ∈ Finset.range m
    exact Finset.mem_range.mpr (by omega)
  rw [← Finset.card_attach, Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ d ∈ Finset.range m,
      #{x ∈ (lastZeroWeightedPairs m k).attach | proj x = d} =
        m.eulerianNumber d * (k + m - 1 - d).choose m := fun d hd ↦ by
    have hdm : d < m := Finset.mem_range.mp hd
    by_cases hdk : d + 1 ≤ k
    · set s : ℕ := k - (d + 1)
      rw [show k + m - 1 - d = s + m by omega,
        ← Equiv.Perm.card_filter_descentCount_eq_eulerianNumber m d,
        ← card_weakCompositions m s, ← Finset.card_product]
      refine Finset.card_bij
        (fun x hx ↦
          let hpw := x.2
          let q := permLastZeroEquiv m ⟨x.1.1, (mem_lastZeroWeightedPairs_iff.mp hpw).1⟩
          have hqd : q.descentCount = d := (Finset.mem_filter.mp hx).2
          have hp_des : x.1.1.descentCount = d + 1 := by
            rw [descentCount_permLastZeroEquiv hm ⟨x.1.1, (mem_lastZeroWeightedPairs_iff.mp hpw).1⟩]
            exact congr_arg (· + 1) hqd
          have hw_sum : ∑ j : Fin (m + 1), x.1.2 j = s := by
            have hs := (mem_lastZeroWeightedPairs_iff.mp hpw).2; omega
          (q, fun j ↦ ⟨x.1.2 j, Nat.lt_succ_of_le <|
            (Finset.single_le_sum (f := x.1.2) (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_univ j)).trans_eq hw_sum⟩))
        (fun x hx ↦ by
          have hpw := x.2
          have hqd : proj x = d := (Finset.mem_filter.mp hx).2
          have hp_des : x.1.1.descentCount = d + 1 := by
            rw [descentCount_permLastZeroEquiv hm ⟨x.1.1, (mem_lastZeroWeightedPairs_iff.mp hpw).1⟩]
            exact congr_arg (· + 1) hqd
          have hw_sum : ∑ j : Fin (m + 1), x.1.2 j = s := by
            have hs := (mem_lastZeroWeightedPairs_iff.mp hpw).2; omega
          exact Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqd⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_sum⟩⟩)
        (fun x₁ _ x₂ _ heq ↦ by
          apply Subtype.ext; refine Prod.ext ?_ (funext fun j ↦ ?_)
          · exact congr_arg Subtype.val ((permLastZeroEquiv m).injective (Prod.mk.inj heq).1)
          · exact congr_arg Fin.val (congr_fun (Prod.mk.inj heq).2 j))
        (fun qw hqw ↦ by
          obtain ⟨hq, hw⟩ := Finset.mem_product.mp hqw
          let p := (permLastZeroEquiv m).symm qw.1
          have hp_des : p.1.descentCount = d + 1 := by
            rw [descentCount_permLastZeroEquiv hm p, (permLastZeroEquiv m).apply_symm_apply,
              (Finset.mem_filter.mp hq).2]
          have hw_sum : ∑ j : Fin (m + 1), (qw.2 j : ℕ) = s := (Finset.mem_filter.mp hw).2
          have hmem : (p.1, fun j ↦ (qw.2 j : ℕ)) ∈ lastZeroWeightedPairs m k := by
            rw [mem_lastZeroWeightedPairs_iff]
            refine ⟨p.2, ?_⟩
            dsimp only; rw [hp_des, hw_sum]; omega
          refine ⟨⟨(p.1, fun j ↦ (qw.2 j : ℕ)), hmem⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩, ?_⟩
          · change (permLastZeroEquiv m ⟨p.1, p.2⟩).descentCount = d
            rw [Subtype.coe_eta, (permLastZeroEquiv m).apply_symm_apply]
            exact (Finset.mem_filter.mp hq).2
          · refine Prod.ext ?_ (funext fun j ↦ Fin.ext rfl)
            change permLastZeroEquiv m ⟨p.1, p.2⟩ = qw.1
            rw [Subtype.coe_eta, (permLastZeroEquiv m).apply_symm_apply])
    · have hemp : (lastZeroWeightedPairs m k).attach.filter (fun x ↦ proj x = d) = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
          have hqd : proj x = d := (Finset.mem_filter.mp hx).2
          have hp_des := descentCount_permLastZeroEquiv hm
            ⟨x.1.1, (mem_lastZeroWeightedPairs_iff.mp x.2).1⟩
          have htot := (mem_lastZeroWeightedPairs_iff.mp x.2).2
          change x.1.1.descentCount = proj x + 1 at hp_des
          omega
      rw [hemp, Finset.card_empty, Nat.choose_eq_zero_of_lt (by omega : k + m - 1 - d < m),
        mul_zero]
  rw [Finset.sum_congr rfl hfib, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have him : i < m := Finset.mem_range.mp hi
  rw [Nat.eulerianNumber_sub hm him, show k + m - 1 - (m - 1 - i) = k + i by omega]

/-- Combinatorial proof of Worpitzky's identity via `lastZeroWeightedPairs`: for `1 ≤ m` and
`k : ℕ`, $k^m = \sum_{i = 0}^{m - 1} E(m, i) \binom{k + i}{m}$. -/
theorem pow_eq_sum_eulerianNumber_mul_choose_of_lastZeroWeightedPairs {m : ℕ} (hm : 1 ≤ m)
    (k : ℕ) :
    k ^ m = ∑ i ∈ Finset.range m, m.eulerianNumber i * (k + i).choose m :=
  (card_lastZeroWeightedPairs m k).symm.trans
    (card_lastZeroWeightedPairs_eq_sum_eulerianNumber hm k)

private def orderPermToFin {n m : ℕ} (x : CycleOrderedWeightedPerm n)
    (hcyc : #(permCycles x.perm) = m + 1) :
    {p : Equiv.Perm (Fin (m + 1)) // p (Fin.last m) = 0} :=
  ⟨(finCongr hcyc).permCongr x.orderPerm, by
    have hpos : 0 < #(permCycles x.perm) := by rw [hcyc]; omega
    have harg : (finCongr hcyc).symm (Fin.last m) =
        ⟨#(permCycles x.perm) - 1, Nat.sub_lt hpos Nat.one_pos⟩ :=
      Fin.ext (by simp only [finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_last]; omega)
    rw [Equiv.permCongr_apply, harg, x.last_eq_zero hpos]; rfl⟩

private lemma descentCount_finCongr {a b : ℕ} (h : a = b) (p : Equiv.Perm (Fin a)) :
    ((finCongr h).permCongr p).descentCount = p.descentCount := by subst h; rfl

/-- **Weighted Lah – Eulerian convolution**: for `1 ≤ m` and any `n, k : ℕ`, the number of
`(1, …, 1)`-compatible cycle-ordered weighted permutations of type `(n, m + 1, k)` equals
$\sum_{\ell = 0}^{k - 1} W(n, m + 1, \ell) E(m, k - 1 - \ell)$. -/
theorem card_compatible_cowp_eq_sum_weightedLahNumber {n m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    #{x ∈ cowpOfTypeFinset n (m + 1) k | x.IsCompatible (fun _ ↦ 1)} =
      ∑ ℓ ∈ Finset.range k, weightedLahNumber n (m + 1) ℓ * m.eulerianNumber (k - 1 - ℓ) := by
  let S := (cowpOfTypeFinset n (m + 1) k).filter (CycleOrderedWeightedPerm.IsCompatible (fun _ ↦ 1))
  have hmaps : ∀ x ∈ S, x.totalWeight ∈ Finset.range k := fun x hx ↦ by
    obtain ⟨hcyc, htot⟩ := mem_cowpOfTypeFinset_iff.mp (Finset.mem_filter.mp hx).1
    have hdes := descentCount_permLastZeroEquiv hm (orderPermToFin x hcyc)
    change ((finCongr hcyc).permCongr x.orderPerm).descentCount = _ at hdes
    rw [descentCount_finCongr, ← CycleOrderedWeightedPerm.descentCount_def] at hdes
    exact Finset.mem_range.mpr (by omega)
  change #S = _; rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  have hℓk : ℓ < k := Finset.mem_range.mp hℓ
  rw [weightedLahNumber_def, ← Equiv.Perm.card_filter_descentCount_eq_eulerianNumber,
    ← Finset.card_product]
  refine Finset.card_bij
    (fun x hx ↦
      (x.toWeightedPerm, permLastZeroEquiv m (orderPermToFin x
        (mem_cowpOfTypeFinset_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1)))
    (fun x hx ↦ by
      obtain ⟨hxS, hx_wt⟩ := Finset.mem_filter.mp hx
      obtain ⟨hx_mem, hx_comp⟩ := Finset.mem_filter.mp hxS
      obtain ⟨hcyc, htot⟩ := mem_cowpOfTypeFinset_iff.mp hx_mem
      have hdes := descentCount_permLastZeroEquiv hm (orderPermToFin x hcyc)
      change ((finCongr hcyc).permCongr x.orderPerm).descentCount = _ at hdes
      rw [descentCount_finCongr, ← CycleOrderedWeightedPerm.descentCount_def] at hdes
      refine Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨mem_weightedPermFinset_iff.mpr ⟨hcyc, hx_wt⟩, hx_comp⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      dsimp only; omega)
    (fun x₁ hx₁ x₂ hx₂ heq ↦ by
      have hw_eq := (Prod.mk.inj heq).1
      have hp_eq : x₁.perm = x₂.perm := congr_arg WeightedPerm.perm hw_eq
      have hwt_eq : x₁.weight = x₂.weight := congr_arg WeightedPerm.weight hw_eq
      have hq_eq := (permLastZeroEquiv m).injective (Prod.mk.inj heq).2
      cases x₁; cases x₂; dsimp only at hp_eq hwt_eq hq_eq; subst hp_eq hwt_eq
      have hop := (Equiv.permCongr (finCongr (mem_cowpOfTypeFinset_iff.mp
        (Finset.mem_filter.mp (Finset.mem_filter.mp hx₁).1).1).1)).injective
        (congr_arg Subtype.val hq_eq)
      subst hop; rfl)
    (fun yq hyq ↦ by
      obtain ⟨hy, hq⟩ := Finset.mem_product.mp hyq
      obtain ⟨hy_mem, hy_comp⟩ := Finset.mem_filter.mp hy
      obtain ⟨hcyc, hy_wt⟩ := mem_weightedPermFinset_iff.mp hy_mem
      have hq_des : yq.2.descentCount = k - 1 - ℓ := (Finset.mem_filter.mp hq).2
      let p₀ := (permLastZeroEquiv m).symm yq.2
      let op : Equiv.Perm (Fin #(permCycles yq.1.perm)) := (finCongr hcyc.symm).permCongr p₀.1
      have hop_last : ∀ h : 0 < #(permCycles yq.1.perm),
          op ⟨#(permCycles yq.1.perm) - 1, Nat.sub_lt h Nat.one_pos⟩ = ⟨0, h⟩ := fun h ↦ by
        have harg : (finCongr hcyc.symm).symm
            ⟨#(permCycles yq.1.perm) - 1, Nat.sub_lt h Nat.one_pos⟩ =
            Fin.last m := Fin.ext (by
          simp only [finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_last]; omega)
        change finCongr hcyc.symm (p₀.1 ((finCongr hcyc.symm).symm _)) = ⟨0, h⟩
        rw [harg, p₀.2]; rfl
      let x : CycleOrderedWeightedPerm n :=
        ⟨yq.1.perm, op, hop_last, yq.1.weight, yq.1.weight_eq_zero_of_notMem⟩
      have hx_wt : x.totalWeight = ℓ := hy_wt
      have hx_des : x.descentCount = k - ℓ := by
        change ((finCongr hcyc.symm).permCongr p₀.1).descentCount = k - ℓ
        rw [descentCount_finCongr hcyc.symm p₀.1, descentCount_permLastZeroEquiv hm p₀,
          (permLastZeroEquiv m).apply_symm_apply, hq_des]; omega
      refine ⟨x, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨mem_cowpOfTypeFinset_iff.mpr ⟨hcyc, by omega⟩, hy_comp⟩, hy_wt⟩, ?_⟩
      refine Prod.ext (WeightedPerm.ext rfl rfl) ?_
      have hp' : orderPermToFin x hcyc = p₀ := Subtype.ext <| Equiv.ext fun j ↦ by
        simp [orderPermToFin, x, op, Equiv.permCongr_apply]
      rw [hp', (permLastZeroEquiv m).apply_symm_apply])

end Combinatorics

end Papers.arxiv_2303_04113
