module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nima Anari, Moses Charikar, Prasanna
   Ramakrishnan, "Distortion in metric matching with ordinal preferences", arXiv:2305.12119,
   https://arxiv.org/abs/2305.12119, DOI: https://doi.org/10.1145/3580507.3597740. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.StableMatching.DeferredAcceptance
public import CslibFrontier.Algorithms.Lean.StableMatching.Incentives
public import CslibFrontier.GameTheory.RandomAssignment.RandomSerialDictatorship
public import Papers.arxiv_2305_12119.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Truthfulness, Serializable Mechanisms, and Deferred Acceptance Lower Bounds

Formalizes Section 5 (`sec:truth`, `main.tex:399-446`) of Nima Anari, Moses Charikar, and
Prasanna Ramakrishnan, *Distortion in metric matching with ordinal preferences*
(`arXiv:2305.12119`).

## Main definitions

- `IsSerializable`: serializable deterministic mechanisms (`def:serial`, `main.tex:403-405`).
- `daMechanism`: one-sided Deferred Acceptance with fixed item preferences, built directly on
  `Cslib.Algorithms.Lean.StableMatching.Instance.deferredAcceptance`.

## Main results

- `serialDictatorship_isSerializable`: deterministic Serial Dictatorship
  (`Cslib.GameTheory.RandomAssignment.serialDictatorship`) is serializable.
- `serializable_distortion_lower_bound`: every serializable mechanism has worst-case distortion
  at least `2^n - 1` (Claim in Section 5, `main.tex:409-419`).
- `deferredAcceptance_isSerializable`, `deferredAcceptance_strategyProof`, and
  `deferredAcceptance_distortion_lower_bound`: Theorem in Section 5 (`main.tex:429-446`).

## References

- N. Anari, M. Charikar, P. Ramakrishnan, *Distortion in metric matching with ordinal preferences*,
  EC 2023 / `arXiv:2305.12119`, Section 5 (`sec:truth`).
-/
public section

namespace Papers.arxiv_2305_12119

open Finset
open Cslib.GameTheory.RandomAssignment (Profile serialDictatorship)
open Cslib.Algorithms.Lean.StableMatching (Matching Instance MatchingMechanism)

/-! ### Section 5: Serializable mechanisms and Deferred Acceptance -/

/-- Definition `def:serial` (`main.tex:403-405`): a deterministic mechanism is *serializable* if
there exist permutations `π` and `σ` of `Fin n` such that on every profile where agent `π i`
prefers item `σ i` over `σ j` for all `i < j`, the mechanism matches `π i` to `σ i`. -/
def IsSerializable {n : ℕ} (mech : DetMechanism n) : Prop :=
  ∃ (π σ : Equiv.Perm (Fin n)),
    ∀ P : Profile n,
      (∀ i j : Fin n, i < j → StrictlyPrefers P (π i) (σ i) (σ j)) →
      ∀ i : Fin n, mech P (π i) = σ i

/-- Every deterministic Serial Dictatorship (`Cslib.GameTheory.RandomAssignment.serialDictatorship`)
is serializable (`main.tex:407`). -/
theorem serialDictatorship_isSerializable {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsSerializable (fun P : Profile n ↦ serialDictatorship P π) := by
  refine ⟨π, Equiv.refl _, fun P hP ↦ ?_⟩
  have hind : ∀ (m : ℕ) (hm : m < n), serialDictatorship P π (π ⟨m, hm⟩) = ⟨m, hm⟩ := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      let i : Fin n := ⟨m, hm⟩
      let j : Fin n := serialDictatorship P π (π i)
      rcases lt_trichotomy j i with hlt | heq | hgt
      · have hprev := ih j.val hlt j.isLt
        have hinj : π j = π i := (serialDictatorship P π).injective (by simpa [j] using hprev)
        have hji : j = i := π.injective hinj
        exact absurd hji (ne_of_lt hlt)
      · exact heq
      · have hpref : (P (π i)).symm i < (P (π i)).symm j := by
          have := hP i j hgt
          simpa [strictlyPrefers_iff, prefRank_eq] using this
        obtain ⟨k, hlt_k, hk_eq⟩ :=
          Cslib.GameTheory.RandomAssignment.serialDictatorship_taken_before P π hpref
        let r : Fin n := π.symm k
        have hr_lt : r.val < m := by
          have : (π.symm (π i)).val = m := by simp [i]
          omega
        have hk_eq' : serialDictatorship P π (π r) = i := by simpa [r] using hk_eq
        have hprev := ih r.val hr_lt r.isLt
        have hir : r = i := by
          have : (⟨r.val, r.isLt⟩ : Fin n) = i := by
            rw [← hprev, ← hk_eq']
          exact this
        have hv := congrArg Fin.val hir
        dsimp [i] at hv
        omega
  intro i
  exact hind i.val i.isLt

private theorem sum_pow_two_fin (n : ℕ) :
    ∑ i : Fin n, (2 : ℝ) ^ i.val = (2 : ℝ) ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, pow_succ]
    rw [ih]
    ring

/-- Claim in Section 5 (`main.tex:409-419`): for every `n ≥ 1`, every serializable mechanism,
and every `ε ≥ 0`, there is a consistent line metric with `optCost = 1 + ε` and mechanism cost
`2^n - 1 + ε`. -/
theorem serializable_distortion_eps {n : ℕ} (hn : 1 ≤ n) {mech : DetMechanism n}
    (hser : IsSerializable mech) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ (P : Profile n) (d : PseudoMetricSpace (Fin n ⊕ Fin n)),
      ConsistentMetric P d ∧ optCost d = 1 + ε ∧
      matchingCost d (mech P) = (2 : ℝ) ^ n - 1 + ε := by
  rcases hser with ⟨π, σ, hmech⟩
  let pos : Fin n ⊕ Fin n → ℝ
    | .inl a => (2 : ℝ) ^ (π.symm a).val
    | .inr b =>
      if (σ.symm b).val + 1 < n then (2 : ℝ) ^ ((σ.symm b).val + 1) else -ε
  let d := lineMetric pos
  let key : Fin n → Fin n → ℝ ×ₗ ℕ := fun a b ↦
    toLex (abDist d a b, (σ.symm b).val)
  let P : Profile n := fun a ↦ Tuple.sort (key a)
  have hcon : ConsistentMetric P d := by
    rw [consistentMetric_iff_rank_le]
    intro a b₁ b₂ hrank
    have hmono := Tuple.monotone_sort (key a) hrank
    have hlex : key a b₁ ≤ key a b₂ := by
      simpa [P, prefRank_eq] using hmono
    rcases (Prod.Lex.le_iff (x := key a b₁) (y := key a b₂)).1 hlex with hlt | ⟨heq, _⟩
    · exact le_of_lt hlt
    · exact le_of_eq heq
  have hdist_pi_sigma : ∀ i j : Fin n,
      abDist d (π i) (σ j) =
        if j.val + 1 < n then |(2 : ℝ) ^ i.val - (2 : ℝ) ^ (j.val + 1)|
        else (2 : ℝ) ^ i.val + ε := by
    intro i j
    rw [lineMetric_abDist]
    simp only [pos, Equiv.symm_apply_apply]
    split_ifs with hj
    · rfl
    · have hpos : 0 ≤ (2 : ℝ) ^ i.val + ε := by positivity
      rw [sub_neg_eq_add, abs_of_nonneg hpos]
  have hpref_cond : ∀ i j : Fin n, i < j → StrictlyPrefers P (π i) (σ i) (σ j) := by
    intro i j hij
    rw [strictlyPrefers_iff]
    by_contra hle
    push Not at hle
    have hmono := Tuple.monotone_sort (key (π i)) hle
    have hlex : key (π i) (σ j) ≤ key (π i) (σ i) := by
      simpa [P, prefRank_eq] using hmono
    have hi_lt : i.val + 1 < n := by omega
    have hdi : abDist d (π i) (σ i) = (2 : ℝ) ^ i.val := by
      rw [hdist_pi_sigma i i]
      simp only [hi_lt, ↓reduceIte]
      have hsub : (2 : ℝ) ^ i.val - (2 : ℝ) ^ (i.val + 1) = -((2 : ℝ) ^ i.val) := by
        rw [pow_succ]; ring
      rw [hsub, abs_neg, abs_of_nonneg (by positivity)]
    have hkey_lt : key (π i) (σ i) < key (π i) (σ j) := by
      rw [Prod.Lex.lt_iff]
      by_cases hj : j.val + 1 < n
      · left
        change abDist d (π i) (σ i) < abDist d (π i) (σ j)
        rw [hdi, hdist_pi_sigma i j]
        simp only [hj, ↓reduceIte]
        have hpow : (2 : ℝ) ^ (i.val + 2) ≤ (2 : ℝ) ^ (j.val + 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have hdiff_neg : (2 : ℝ) ^ i.val - (2 : ℝ) ^ (j.val + 1) ≤ 0 := by
          have : (2 : ℝ) ^ i.val ≤ (2 : ℝ) ^ (j.val + 1) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          linarith
        rw [abs_of_nonpos hdiff_neg]
        have h2 : (2 : ℝ) ^ (i.val + 2) = 4 * (2 : ℝ) ^ i.val := by
          rw [pow_succ, pow_succ]; ring
        have hp : (0 : ℝ) < (2 : ℝ) ^ i.val := by positivity
        linarith
      · by_cases hε0 : ε = 0
        · right
          refine ⟨?_, ?_⟩
          · change abDist d (π i) (σ i) = abDist d (π i) (σ j)
            rw [hdi, hdist_pi_sigma i j]
            simp only [hj, ↓reduceIte, hε0, add_zero]
          · change (σ.symm (σ i)).val < (σ.symm (σ j)).val
            simpa using hij
        · left
          change abDist d (π i) (σ i) < abDist d (π i) (σ j)
          rw [hdi, hdist_pi_sigma i j]
          simp only [hj, ↓reduceIte]
          have hεpos : 0 < ε := lt_of_le_of_ne hε (Ne.symm hε0)
          linarith
    exact not_le_of_gt hkey_lt hlex
  have hmech_eq : ∀ i : Fin n, mech P (π i) = σ i := hmech P hpref_cond
  refine ⟨P, d, hcon, ?_, ?_⟩
  · -- Prove `optCost d = 1 + ε`.
    apply le_antisymm
    · let shift : Equiv.Perm (Fin n) :=
        { toFun := fun i ↦ if h : i.val = 0 then ⟨n - 1, by omega⟩ else ⟨i.val - 1, by omega⟩
          invFun := fun j ↦ if h : j.val + 1 < n then ⟨j.val + 1, h⟩ else ⟨0, by omega⟩
          left_inv := fun i ↦ by
            by_cases h : i.val = 0
            · have h1 : ¬ ((n - 1) + 1 < n) := by omega
              simp only [h, ↓reduceDIte, h1]
              exact Fin.ext h.symm
            · have h1 : (i.val - 1) + 1 < n := by omega
              simp only [h, ↓reduceDIte, h1]
              exact Fin.ext (by dsimp only; omega)
          right_inv := fun j ↦ by
            by_cases h : j.val + 1 < n
            · have h1 : ¬ (j.val + 1 = 0) := by omega
              simp only [h, ↓reduceDIte, h1]
              exact Fin.ext (by dsimp only; omega)
            · simp only [h, ↓reduceDIte]
              exact Fin.ext (by dsimp only; omega) }
      let Mopt : Matching n := π.symm.trans (shift.trans σ)
      refine le_trans (optCost_le d Mopt) ?_
      rw [matchingCost_eq, ← Equiv.sum_comp π]
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin n)]
      · have hM0 : Mopt (π ⟨0, by omega⟩) = σ ⟨n - 1, by omega⟩ := by
          simp [Mopt, shift]
        rw [hM0, hdist_pi_sigma]
        have hnot : ¬ ((n - 1) + 1 < n) := by omega
        simp [hnot]
      · intro i _ hi0
        have hi_ne : i.val ≠ 0 := fun h ↦ hi0 (Fin.ext h)
        have hMi : Mopt (π i) = σ ⟨i.val - 1, by omega⟩ := by
          simp [Mopt, shift, hi_ne]
        rw [hMi, hdist_pi_sigma]
        have hlt : (i.val - 1) + 1 < n := by omega
        simp only [hlt, ↓reduceIte]
        have heq : (i.val - 1) + 1 = i.val := by omega
        rw [heq, sub_self, abs_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · refine le_optCost d fun M ↦ ?_
      let last : Fin n := ⟨n - 1, by omega⟩
      let a₀ : Fin n := M.symm (σ last)
      let i₀ : Fin n := π.symm a₀
      have hcost_a0 : abDist d a₀ (M a₀) = (2 : ℝ) ^ i₀.val + ε := by
        have hMa0 : M a₀ = σ last := by simp [a₀]
        have ha0 : a₀ = π i₀ := by simp [i₀]
        rw [hMa0, ha0, hdist_pi_sigma]
        have hnot : ¬ (last.val + 1 < n) := by dsimp [last]; omega
        simp only [hnot, ↓reduceIte]
      have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ i₀.val := one_le_pow₀ (by norm_num)
      rw [matchingCost_eq]
      calc
        1 + ε ≤ (2 : ℝ) ^ i₀.val + ε := by linarith
        _ = abDist d a₀ (M a₀) := hcost_a0.symm
        _ ≤ ∑ a : Fin n, abDist d a (M a) :=
              Finset.single_le_sum (f := fun a ↦ abDist d a (M a))
                (fun a _ ↦ abDist_nonneg _ a (M a)) (Finset.mem_univ a₀)
  · -- Compute `matchingCost d (mech P) = 2^n - 1 + ε`.
    rw [matchingCost_eq, ← Equiv.sum_comp π]
    have hterm : ∀ i : Fin n,
        abDist d (π i) (mech P (π i)) =
          (2 : ℝ) ^ i.val + if i.val + 1 < n then 0 else ε := by
      intro i
      rw [hmech_eq i, hdist_pi_sigma i i]
      split_ifs with hi
      · have hsub : (2 : ℝ) ^ i.val - (2 : ℝ) ^ (i.val + 1) = -((2 : ℝ) ^ i.val) := by
          rw [pow_succ]; ring
        rw [hsub, abs_neg, abs_of_nonneg (by positivity), add_zero]
      · rfl
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, sum_pow_two_fin n]
    have hsum_eps : ∑ i : Fin n, (if i.val + 1 < n then (0 : ℝ) else ε) = ε := by
      rw [Finset.sum_eq_single (⟨n - 1, by omega⟩ : Fin n)]
      · have hnot : ¬ ((n - 1) + 1 < n) := by omega
        simp [hnot]
      · intro i _ hne
        have hlt : i.val + 1 < n := by
          have : i.val ≠ n - 1 := fun h ↦ hne (Fin.ext h)
          omega
        simp [hlt]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum_eps]

/-- Claim in Section 5 (`main.tex:409-411`): every serializable mechanism has worst-case
distortion at least `2^n - 1` (attained exactly at `ε = 0`, and approached arbitrarily closely
for `ε > 0`). -/
theorem serializable_distortion_lower_bound {n : ℕ} (hn : 1 ≤ n) {mech : DetMechanism n}
    (hser : IsSerializable mech) :
    ∃ (P : Profile n) (d : PseudoMetricSpace (Fin n ⊕ Fin n)),
      ConsistentMetric P d ∧ optCost d = 1 ∧
      ((2 : ℝ) ^ n - 1) * optCost d ≤ matchingCost d (mech P) := by
  obtain ⟨P, d, hcon, hopt, hcost⟩ := serializable_distortion_eps hn hser (le_refl (0 : ℝ))
  refine ⟨P, d, hcon, by linarith, ?_⟩
  rw [hopt, hcost]
  ring_nf
  exact le_rfl

/-- One-sided mechanism implemented by Gale–Shapley Deferred Acceptance with fixed item
preferences `itemPrefs` (`Cslib.Algorithms.Lean.StableMatching.Instance.deferredAcceptance`). -/
def daMechanism {n : ℕ} (itemPrefs : Profile n) : DetMechanism n :=
  fun P ↦ ({ propPref := P, recvPref := itemPrefs } : Instance n).deferredAcceptance

/-- Deferred Acceptance with fixed item preferences is truthful (proposer-strategyproof),
directly recalled from `Cslib.Algorithms.Lean.StableMatching.MatchingMechanism`. -/
theorem deferredAcceptance_strategyProof {n : ℕ} (itemPrefs : Profile n)
    (P : Profile n) (a : Fin n) (π' : Equiv.Perm (Fin n)) :
    prefRank P a (daMechanism itemPrefs P a) ≤
      prefRank P a (daMechanism itemPrefs (Function.update P a π') a) := by
  have hsp := MatchingMechanism.isProposerStrategyProof_deferredAcceptance (n := n)
    { propPref := P, recvPref := itemPrefs } a π'
  simpa [daMechanism, prefRank_eq, Instance.propRank, Instance.updatePropPref,
    MatchingMechanism.deferredAcceptance] using hsp

/-- Theorem in Section 5 (`main.tex:429-446`): any mechanism implemented by Deferred Acceptance
with fixed preferences for the items is serializable. -/
theorem deferredAcceptance_isSerializable {n : ℕ} (itemPrefs : Profile n) :
    IsSerializable (daMechanism itemPrefs) := by
  let π : Equiv.Perm (Fin n) := serialDictatorship itemPrefs (Equiv.refl (Fin n))
  refine ⟨π, Equiv.refl (Fin n), fun P hP ↦ ?_⟩
  let I : Instance n := { propPref := P, recvPref := itemPrefs }
  let ν : Matching n := I.deferredAcceptance
  have hstab : I.IsStable ν := I.isStable_deferredAcceptance
  have hind : ∀ (m : ℕ) (hm : m < n), ν (π ⟨m, hm⟩) = ⟨m, hm⟩ := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      let i : Fin n := ⟨m, hm⟩
      let j : Fin n := ν (π i)
      rcases lt_trichotomy j i with hlt | heq | hgt
      · have hprev := ih j.val hlt j.isLt
        have hinj : π j = π i := ν.injective (by simpa [j] using hprev)
        exact absurd (π.injective hinj) (ne_of_lt hlt)
      · exact heq
      · have hprop : I.propRank (π i) i < I.propRank (π i) (ν (π i)) := by
          have := hP i j hgt
          simpa [strictlyPrefers_iff, prefRank_eq, Instance.propRank, I, j] using this
        have hrecv : I.recvRank i (ν.symm i) < I.recvRank i (π i) :=
          hstab.recvRank_lt hprop
        let k : Fin n := π.symm (ν.symm i)
        have hνk : ν (π k) = i := by simp [k]
        have hk_not_lt : ¬ k.val < m := by
          intro hlt_k
          have hprev := ih k.val hlt_k k.isLt
          have hki : k = i := by
            have : (⟨k.val, k.isLt⟩ : Fin n) = i := by rw [← hprev, ← hνk]
            exact this
          have hv := congrArg Fin.val hki
          dsimp [i] at hv
          omega
        have hk_ne : k ≠ i := by
          intro hki
          rw [hki] at hνk
          have : j = i := hνk
          exact absurd this (ne_of_gt hgt)
        have hik : i.val < k.val := by
          have : k.val ≠ m := fun h ↦ hk_ne (Fin.ext h)
          dsimp [i]
          omega
        have hsd : (itemPrefs i).symm (π i) ≤ (itemPrefs i).symm (π k) :=
          Cslib.GameTheory.RandomAssignment.serialDictatorship_rank_le_of_lt
            itemPrefs (Equiv.refl (Fin n)) (by simpa using hik)
        have hrecv' : (itemPrefs i).symm (π k) < (itemPrefs i).symm (π i) := by
          simpa [Instance.recvRank, I, k] using hrecv
        exact absurd hsd (not_le_of_gt hrecv')
  intro i
  exact hind i.val i.isLt

/-- Corollary combining Section 5 Claim and Theorem: every Deferred Acceptance mechanism with
fixed item preferences has worst-case distortion at least `2^n - 1`. -/
theorem deferredAcceptance_distortion_lower_bound {n : ℕ} (hn : 1 ≤ n)
    (itemPrefs : Profile n) :
    ∃ (P : Profile n) (d : PseudoMetricSpace (Fin n ⊕ Fin n)),
      ConsistentMetric P d ∧ optCost d = 1 ∧
      ((2 : ℝ) ^ n - 1) * optCost d ≤ matchingCost d (daMechanism itemPrefs P) :=
  serializable_distortion_lower_bound hn (deferredAcceptance_isSerializable itemPrefs)


end Papers.arxiv_2305_12119

end
