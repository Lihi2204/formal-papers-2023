module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lina Gerlach, Oyendrila Dobe, Erika
   Ábrahám, Ezio Bartocci, Borzoo Bonakdarpour, "Introducing Asynchronicity to Probabilistic
   Hyperproperties", arXiv:2307.05282, https://arxiv.org/abs/2307.05282. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_05282.HyperPCTLEmbed
public import Papers.arxiv_2307_05282.TwoChainMDP
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Strict Expressiveness Separation and Lemma 1 (`main.tex:995-1006`)

This module completes the proof of Lemma 1 (`main.tex:995-1006`): **AHyperPCTL is strictly more
expressive than HyperPCTL**.

Using the backwards finite-state automaton evaluator (`DeterministicAutomaton`) and the two-chain
MDP family (`TwoChainMDP`), we play an `l`-round Ehrenfeucht–Fraïssé game between
`twoChainMDP m p m` and `twoChainMDP m p (m + E)` (where `E = (card (NQState body) + 1)!`,
`m = 3^l * (N + 2) * E`, `p = 2 * m + 5`) and prove that no `HyperPCTLFormula (Fin 5)` can
distinguish them, whereas `stutterEquivFormula` accepts the first and rejects the second.

## Main results

* `not_exists_equiv_hyperPCTL_stutterEquiv`: no HyperPCTL formula over `Fin 5` agrees with
  `stutterEquivFormula` on all finite MDPs over `AP = Fin 5`, `Act = Unit`.
* `lemma_aHyperPCTL_strictly_more_expressive`: full Lemma 1 (`main.tex:995-1006`), combining
  the HyperPCTL-to-AHyperPCTL embedding (`hyperPCTL_iff_translate_aHyperPCTL`) with strict
  inexpressibility (`not_exists_equiv_hyperPCTL_stutterEquiv`).
-/

public section

namespace Papers.arxiv_2307_05282

/-! ### Chain-2 Classification and Exact Label Law -/

section Chain2Labels

/-- Indicator for Chain-2 states (`start2` and `c2 j k`). -/
private def isChain2 {m p n : ℕ} : TwoChainState m p n → Bool
  | .start2 => true
  | .c2 _ _ => true
  | _ => false

/-- Quotient block index `remSteps s / (p + 1)` for Chain-2 states (`0` otherwise). -/
private def qVal {m p n : ℕ} (s : TwoChainState m p n) : ℕ :=
  if isChain2 s then remSteps s / (p + 1) else 0

/-- Remainder `remSteps s % (p + 1)`. -/
private def rVal {m p n : ℕ} (s : TwoChainState m p n) : ℕ :=
  remSteps s % (p + 1)

private theorem remSteps_le_of_not_chain2 {m p n : ℕ} (s : TwoChainState m p n)
    (h : isChain2 s = false) : remSteps s ≤ 2 * m + 1 := by
  cases s with
  | start1 => simp
  | c1 i b => cases b <;> simp <;> omega
  | start2 => simp [isChain2] at h
  | c2 j k => simp [isChain2] at h
  | sink => simp

private theorem twoChainLabel_of_c2 {m p n : ℕ} (hp : 0 < p) (j : Fin n) (k : Fin (p + 1)) :
    twoChainLabel (m := m) (.c2 j k) =
      if remSteps (m := m) (.c2 j k) % (p + 1) = 1 then {1} else {0} := by
  have hmod : remSteps (m := m) (.c2 j k) % (p + 1) = (p + 1 - k.1) % (p + 1) := by
    simp only [remSteps_c2, Nat.mul_add_mod_self_right]
  rw [hmod]
  simp only [twoChainLabel_c2]
  by_cases hk0 : k.1 = 0
  · have hlt : k.1 < p := by omega
    have hm0 : (p + 1 - k.1) % (p + 1) = 0 := by simp [hk0]
    simp [hlt, hm0]
  · have hlt_mod : p + 1 - k.1 < p + 1 := by omega
    rw [Nat.mod_eq_of_lt hlt_mod]
    by_cases hkp : k.1 < p
    · have hne : p + 1 - k.1 ≠ 1 := by omega
      simp [hkp, hne]
    · have heq : p + 1 - k.1 = 1 := by omega
      simp [hkp, heq]

private theorem iterate_is_c2_of_lt_remSteps {m p n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (s : TwoChainState m p n) (hc : isChain2 s = true) (t : ℕ) (ht1 : 1 ≤ t)
    (ht : t < remSteps s) :
    ∃ j k, (twoChainNext hm hn)^[t] s = .c2 j k := by
  induction t generalizing s with
  | zero => omega
  | succ t ih =>
    cases t with
    | zero =>
      cases s with
      | start2 => exact ⟨⟨0, hn⟩, ⟨0, Nat.succ_pos p⟩, rfl⟩
      | c2 j k =>
        simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, twoChainNext_c2]
        split_ifs with h1 h2
        · exact ⟨j, ⟨k.1 + 1, h1⟩, rfl⟩
        · exact ⟨⟨j.1 + 1, h2⟩, ⟨0, Nat.succ_pos p⟩, rfl⟩
        · exfalso
          have hrem := twoChainNext_remSteps hm hn (.c2 j k)
          have hz : remSteps (twoChainNext hm hn (.c2 j k)) = 0 := by
            simp [h1, h2]
          omega
      | start1 | c1 _ _ | sink => simp [isChain2] at hc
    | succ t =>
      have h1 : 1 ≤ t + 1 := Nat.succ_pos t
      have hlt : t + 1 < remSteps s := by omega
      rcases ih s hc h1 hlt with ⟨j, k, hjk⟩
      rw [Function.iterate_succ_apply', hjk]
      have hrem_next : remSteps ((twoChainNext hm hn) (.c2 j k)) = remSteps s - (t + 2) := by
        rw [twoChainNext_remSteps, ← hjk, iterate_twoChainNext_remSteps, Nat.sub_sub]
      simp only [twoChainNext_c2]
      split_ifs with h1' h2'
      · exact ⟨j, ⟨k.1 + 1, h1'⟩, rfl⟩
      · exact ⟨⟨j.1 + 1, h2'⟩, ⟨0, Nat.succ_pos p⟩, rfl⟩
      · exfalso
        have hz : remSteps ((twoChainNext hm hn) (.c2 j k)) = 0 := by
          simp [h1', h2']
        omega

/-- Exact label formula for any Chain-2 state at any time `t ≥ 1`. -/
private theorem twoChainLabel_iterate_chain2 {m p n : ℕ} (hm : 0 < m) (hp : 0 < p) (hn : 0 < n)
    (s : TwoChainState m p n) (hc : isChain2 s = true) (t : ℕ) (ht1 : 1 ≤ t) :
    twoChainLabel ((twoChainNext hm hn)^[t] s) =
      if remSteps s ≤ t then {2}
      else if (remSteps s - t) % (p + 1) = 1 then {1} else {0} := by
  by_cases hle : remSteps s ≤ t
  · have hz : remSteps ((twoChainNext hm hn)^[t] s) = 0 := by
      rw [iterate_twoChainNext_remSteps]; omega
    rw [(remSteps_eq_zero_iff _).1 hz]
    simp [hle]
  · have hlt : t < remSteps s := Nat.lt_of_not_ge hle
    rcases iterate_is_c2_of_lt_remSteps hm hn s hc t ht1 hlt with ⟨j, k, hjk⟩
    rw [hjk, twoChainLabel_of_c2 hp j k]
    have hrem : remSteps (.c2 j k : TwoChainState m p n) = remSteps s - t := by
      rw [← hjk, iterate_twoChainNext_remSteps]
    simp [hle, hrem]

/-- Exact reconstruction of a `.c2 j k` state from its quotient `q` and remainder `r`. -/
private theorem exists_c2_of_qVal_k {m p n : ℕ} (q : ℕ) (k : Fin (p + 1))
    (hq : if k.1 = 0 then 1 ≤ q ∧ q ≤ n else q < n) :
    ∃ j : Fin n, qVal (m := m) (.c2 j k) = q := by
  by_cases hk0 : k.1 = 0
  · simp only [hk0, ↓reduceIte] at hq
    refine ⟨⟨n - q, by omega⟩, ?_⟩
    simp only [qVal, isChain2, ↓reduceIte, remSteps_c2, hk0, Nat.sub_zero]
    have h1 : (n - 1 - (n - q)) * (p + 1) + (p + 1) = q * (p + 1) := by
      have hsub : n - 1 - (n - q) + 1 = q := by omega
      calc (n - 1 - (n - q)) * (p + 1) + (p + 1) = (n - 1 - (n - q) + 1) * (p + 1) := by ring
        _ = q * (p + 1) := by rw [hsub]
    rw [h1, Nat.mul_div_cancel _ (Nat.succ_pos p)]
  · simp only [hk0, ↓reduceIte] at hq
    refine ⟨⟨n - 1 - q, by omega⟩, ?_⟩
    simp only [qVal, isChain2, ↓reduceIte, remSteps_c2]
    have hsub : n - 1 - (n - 1 - q) = q := by omega
    rw [hsub, mul_comm q (p + 1), Nat.mul_add_div (Nat.succ_pos p),
      Nat.div_eq_of_lt (by omega), add_zero]

private theorem qVal_c2_bounds {m p n : ℕ} (j : Fin n) (k : Fin (p + 1)) :
    if k.1 = 0 then 1 ≤ qVal (m := m) (.c2 j k) ∧ qVal (m := m) (.c2 j k) ≤ n
    else qVal (m := m) (.c2 j k) < n := by
  simp only [qVal, isChain2, ↓reduceIte, remSteps_c2]
  by_cases hk0 : k.1 = 0
  · simp only [hk0, ↓reduceIte, Nat.sub_zero]
    have h1 : (n - 1 - j.1) * (p + 1) + (p + 1) = (n - j.1) * (p + 1) := by
      have hsub : n - 1 - j.1 + 1 = n - j.1 := by omega
      calc (n - 1 - j.1) * (p + 1) + (p + 1) = (n - 1 - j.1 + 1) * (p + 1) := by ring
        _ = (n - j.1) * (p + 1) := by rw [hsub]
    rw [h1, Nat.mul_div_cancel _ (Nat.succ_pos p)]
    omega
  · simp only [hk0, ↓reduceIte]
    rw [mul_comm (n - 1 - j.1) (p + 1), Nat.mul_add_div (Nat.succ_pos p),
      Nat.div_eq_of_lt (by omega), add_zero]
    omega

private theorem qVal_le_n {m p n : ℕ} (hp : 0 < p) (s : TwoChainState m p n) : qVal s ≤ n := by
  cases s with
  | start1 | c1 _ _ | sink => simp [qVal, isChain2]
  | start2 =>
    simp only [qVal, isChain2, ↓reduceIte, remSteps_start2]
    rw [mul_comm n (p + 1), Nat.mul_add_div (Nat.succ_pos p),
      Nat.div_eq_of_lt (by omega), add_zero]
  | c2 j k =>
    have hb := qVal_c2_bounds (m := m) j k
    split_ifs at hb <;> omega

private theorem qVal_start2 {m p n : ℕ} (hp : 0 < p) :
    qVal (m := m) (p := p) (n := n) .start2 = n := by
  simp only [qVal, isChain2, ↓reduceIte, remSteps_start2]
  rw [mul_comm n (p + 1), Nat.mul_add_div (Nat.succ_pos p), Nat.div_eq_of_lt (by omega), add_zero]

private theorem rVal_c2_eq {m p n₁ n₂ : ℕ} (j₁ : Fin n₁) (j₂ : Fin n₂) (k : Fin (p + 1)) :
    rVal (m := m) (.c2 j₁ k) = rVal (m := m) (.c2 j₂ k) := by
  simp [rVal, Nat.mul_add_mod_self_right]

private theorem rVal_start2 {m p n : ℕ} (hp : 0 < p) :
    rVal (m := m) (p := p) (n := n) .start2 = 1 := by
  simp only [rVal, remSteps_start2, Nat.mul_add_mod_self_right]
  exact Nat.mod_eq_of_lt (by omega)

end Chain2Labels

/-! ### Ehrenfeucht–Fraïssé Game on Two-Chain MDPs -/

section EFGame

/-- Threshold-plus-congruence equivalence on nonnegative integer gaps. -/
private def GapEq (E B d₁ d₂ : ℕ) : Prop :=
  (d₁ < B ∨ d₂ < B → d₁ = d₂) ∧ d₁ % E = d₂ % E

private theorem gapEq_refl (E B d : ℕ) : GapEq E B d d := ⟨fun _ => rfl, rfl⟩

private theorem gapEq_symm {E B d₁ d₂ : ℕ} (h : GapEq E B d₁ d₂) : GapEq E B d₂ d₁ :=
  ⟨fun hlt => (h.1 hlt.symm).symm, h.2.symm⟩

private theorem gapEq_mono {E B B' d₁ d₂ : ℕ} (hBB : B' ≤ B) (h : GapEq E B d₁ d₂) :
    GapEq E B' d₁ d₂ :=
  ⟨fun hlt => h.1 (hlt.imp (fun h1 => lt_of_lt_of_le h1 hBB) (fun h2 => lt_of_lt_of_le h2 hBB)),
    h.2⟩

private theorem gapEq_add {E B d₁ d₂ e₁ e₂ : ℕ} (hd : GapEq E B d₁ d₂) (he : GapEq E B e₁ e₂) :
    GapEq E B (d₁ + e₁) (d₂ + e₂) := by
  refine ⟨fun hlt => ?_, by rw [Nat.add_mod, hd.2, he.2, ← Nat.add_mod]⟩
  rcases hlt with h1 | h2
  · rw [hd.1 (Or.inl (by omega)), he.1 (Or.inl (by omega))]
  · rw [hd.1 (Or.inr (by omega)), he.1 (Or.inr (by omega))]

/-- Pointwise kind/offset match between states of `twoChainMDP m p n₁` and `twoChainMDP m p n₂`. -/
private def StateKindEq {m p n₁ n₂ : ℕ} (s₁ : TwoChainState m p n₁)
    (s₂ : TwoChainState m p n₂) : Prop :=
  (s₁ = .start1 ∧ s₂ = .start1) ∨
  (∃ i b, s₁ = .c1 i b ∧ s₂ = .c1 i b) ∨
  (s₁ = .sink ∧ s₂ = .sink) ∨
  (s₁ = .start2 ∧ s₂ = .start2) ∨
  (∃ j₁ j₂ k, s₁ = .c2 j₁ k ∧ s₂ = .c2 j₂ k)

private theorem stateKindEq_symm {m p n₁ n₂ : ℕ} {s₁ : TwoChainState m p n₁}
    {s₂ : TwoChainState m p n₂} (h : StateKindEq s₁ s₂) : StateKindEq s₂ s₁ := by
  rcases h with ⟨rfl, rfl⟩ | ⟨i, b, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨j₁, j₂, k, rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨i, b, rfl, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j₂, j₁, k, rfl, rfl⟩)))

private theorem stateKindEq_isChain2 {m p n₁ n₂ : ℕ} {s₁ : TwoChainState m p n₁}
    {s₂ : TwoChainState m p n₂} (h : StateKindEq s₁ s₂) :
    isChain2 s₁ = isChain2 s₂ := by
  rcases h with ⟨rfl, rfl⟩ | ⟨i, b, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨j₁, j₂, k, rfl, rfl⟩ <;>
    rfl

private theorem stateKindEq_rVal {m p n₁ n₂ : ℕ} (hp : 0 < p) {s₁ : TwoChainState m p n₁}
    {s₂ : TwoChainState m p n₂} (h : StateKindEq s₁ s₂) (hc : isChain2 s₁ = true) :
    rVal s₁ = rVal s₂ := by
  rcases h with ⟨rfl, rfl⟩ | ⟨i, b, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨j₁, j₂, k, rfl, rfl⟩
  · simp [isChain2] at hc
  · simp [isChain2] at hc
  · simp [isChain2] at hc
  · rw [rVal_start2 hp, rVal_start2 hp]
  · exact rVal_c2_eq j₁ j₂ k

private theorem stateKindEq_label_zero {m p n₁ n₂ : ℕ} {s₁ : TwoChainState m p n₁}
    {s₂ : TwoChainState m p n₂} (h : StateKindEq s₁ s₂) :
    twoChainLabel s₁ = twoChainLabel s₂ := by
  rcases h with ⟨rfl, rfl⟩ | ⟨i, b, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨j₁, j₂, k, rfl, rfl⟩
  · rfl
  · cases b <;> rfl
  · rfl
  · rfl
  · rfl

/-- Extended landmark vector for a tuple `x : Fin k → TwoChainState m p n`:
index `0` is `0` (sink), index `1` is `n` (top), and index `i + 2` is `qVal (x i)`. -/
private def landmark {m p n k : ℕ} (x : Fin k → TwoChainState m p n) : Fin (k + 2) → ℕ :=
  Fin.cases 0 (Fin.cases n fun i => qVal (x i))

private theorem landmark_zero {m p n k : ℕ} (x : Fin k → TwoChainState m p n) :
    landmark x 0 = 0 := rfl

private theorem landmark_one {m p n k : ℕ} (x : Fin k → TwoChainState m p n) :
    landmark x 1 = n := rfl

private theorem landmark_succ_succ {m p n k : ℕ} (x : Fin k → TwoChainState m p n) (i : Fin k) :
    landmark x i.succ.succ = qVal (x i) := rfl

private theorem landmark_le_n {m p n k : ℕ} (hp : 0 < p) (x : Fin k → TwoChainState m p n)
    (u : Fin (k + 2)) : landmark x u ≤ n := by
  refine Fin.cases (Nat.zero_le n) (Fin.cases le_rfl (fun i => ?_)) u
  exact qVal_le_n hp (x i)

/-- `B`-scale Ehrenfeucht–Fraïssé relation between `k`-tuples in `twoChainMDP m p n₁` and
`twoChainMDP m p n₂`. -/
private def EFRel {m p n₁ n₂ k : ℕ} (E B : ℕ)
    (x₁ : Fin k → TwoChainState m p n₁) (x₂ : Fin k → TwoChainState m p n₂) : Prop :=
  (∀ i : Fin k, StateKindEq (x₁ i) (x₂ i)) ∧
  (∀ u v : Fin (k + 2),
    (landmark x₁ u ≤ landmark x₁ v ↔ landmark x₂ u ≤ landmark x₂ v) ∧
    (landmark x₁ u ≤ landmark x₁ v →
      GapEq E B (landmark x₁ v - landmark x₁ u) (landmark x₂ v - landmark x₂ u)))

private theorem efRel_symm {m p n₁ n₂ k E B : ℕ}
    {x₁ : Fin k → TwoChainState m p n₁} {x₂ : Fin k → TwoChainState m p n₂}
    (h : EFRel E B x₁ x₂) : EFRel E B x₂ x₁ := by
  refine ⟨fun i => stateKindEq_symm (h.1 i), fun u v => ?_⟩
  refine ⟨(h.2 u v).1.symm, fun hle => gapEq_symm ((h.2 u v).2 ((h.2 u v).1.2 hle))⟩

/-- One-sided scalar extension lemma: given `EFRel E (3 * B) x₁ x₂` (with `0 < E`, `E ∣ B`, `E ≤ B`)
and any `q₁ ∈ [0, n₁]`, there exists `q₂ ∈ [0, n₂]` preserving order and `GapEq E B` with all
landmarks of `x₁, x₂`. -/
private theorem ef_scalar_extend {m p n₁ n₂ k E B : ℕ} (hp : 0 < p) (hE : 0 < E)
    (hEB : E ∣ B) (hEleB : E ≤ B)
    {x₁ : Fin k → TwoChainState m p n₁} {x₂ : Fin k → TwoChainState m p n₂}
    (hef : EFRel E (3 * B) x₁ x₂) (q₁ : ℕ) (hq₁ : q₁ ≤ n₁) :
    ∃ q₂ : ℕ, q₂ ≤ n₂ ∧
      (∀ u : Fin (k + 2),
        (landmark x₁ u ≤ q₁ ↔ landmark x₂ u ≤ q₂) ∧
        (q₁ ≤ landmark x₁ u ↔ q₂ ≤ landmark x₂ u) ∧
        (landmark x₁ u ≤ q₁ → GapEq E B (q₁ - landmark x₁ u) (q₂ - landmark x₂ u)) ∧
        (q₁ ≤ landmark x₁ u → GapEq E B (landmark x₁ u - q₁) (landmark x₂ u - q₂))) := by
  -- Find immediate predecessor `u₀` (maximizing `landmark x₁ u ≤ q₁`) and immediate successor `v₀`
  -- (minimizing `q₁ ≤ landmark x₁ v`).
  have hlo_ne : (Finset.univ.filter fun u : Fin (k + 2) => landmark x₁ u ≤ q₁).Nonempty :=
    ⟨0, by simp [landmark_zero]⟩
  have hhi_ne : (Finset.univ.filter fun v : Fin (k + 2) => q₁ ≤ landmark x₁ v).Nonempty :=
    ⟨1, by simp [landmark_one, hq₁]⟩
  obtain ⟨u₀, hu₀_mem, hu₀_max⟩ := Finset.exists_max_image _ (landmark x₁) hlo_ne
  obtain ⟨v₀, hv₀_mem, hv₀_min⟩ := Finset.exists_min_image _ (landmark x₁) hhi_ne
  have hu₀_le : landmark x₁ u₀ ≤ q₁ := (Finset.mem_filter.1 hu₀_mem).2
  have hv₀_ge : q₁ ≤ landmark x₁ v₀ := (Finset.mem_filter.1 hv₀_mem).2
  have huv₁ : landmark x₁ u₀ ≤ landmark x₁ v₀ := le_trans hu₀_le hv₀_ge
  have huv₂ : landmark x₂ u₀ ≤ landmark x₂ v₀ := (hef.2 u₀ v₀).1.1 huv₁
  have hgap_uv : GapEq E (3 * B) (landmark x₁ v₀ - landmark x₁ u₀)
      (landmark x₂ v₀ - landmark x₂ u₀) := (hef.2 u₀ v₀).2 huv₁
  -- Choose `q₂` between `landmark x₂ u₀` and `landmark x₂ v₀`.
  have hex_q₂ : ∃ q₂ : ℕ,
      landmark x₂ u₀ ≤ q₂ ∧ q₂ ≤ landmark x₂ v₀ ∧
      GapEq E B (q₁ - landmark x₁ u₀) (q₂ - landmark x₂ u₀) ∧
      GapEq E B (landmark x₁ v₀ - q₁) (landmark x₂ v₀ - q₂) := by
    by_cases h1 : q₁ - landmark x₁ u₀ < B
    · refine ⟨landmark x₂ u₀ + (q₁ - landmark x₁ u₀), Nat.le_add_right _ _, ?_, ?_, ?_⟩
      · by_cases huv_lt : landmark x₁ v₀ - landmark x₁ u₀ < 3 * B
        · have heq := hgap_uv.1 (Or.inl huv_lt); omega
        · have huv2_ge : 3 * B ≤ landmark x₂ v₀ - landmark x₂ u₀ := by
            by_contra hlt; push Not at hlt
            have heq := hgap_uv.1 (Or.inr hlt); omega
          omega
      · rw [Nat.add_sub_cancel_left]; exact gapEq_refl E B _
      · have hle_v : landmark x₂ u₀ + (q₁ - landmark x₁ u₀) ≤ landmark x₂ v₀ := by
          by_cases huv_lt : landmark x₁ v₀ - landmark x₁ u₀ < 3 * B
          · have heq := hgap_uv.1 (Or.inl huv_lt); omega
          · have huv2_ge : 3 * B ≤ landmark x₂ v₀ - landmark x₂ u₀ := by
              by_contra hlt; push Not at hlt
              have heq := hgap_uv.1 (Or.inr hlt); omega
            omega
        by_cases huv_lt : landmark x₁ v₀ - landmark x₁ u₀ < 3 * B
        · have heq := hgap_uv.1 (Or.inl huv_lt)
          have hsub : landmark x₂ v₀ - (landmark x₂ u₀ + (q₁ - landmark x₁ u₀)) =
              landmark x₁ v₀ - q₁ := by omega
          rw [hsub]; exact gapEq_refl E B _
        · have huv2_ge : 3 * B ≤ landmark x₂ v₀ - landmark x₂ u₀ := by
            by_contra hlt; push Not at hlt
            have heq := hgap_uv.1 (Or.inr hlt); omega
          refine ⟨fun hlt => by omega, ?_⟩
          have hmod_eq : (landmark x₁ v₀ - landmark x₁ u₀) % E =
              (landmark x₂ v₀ - landmark x₂ u₀) % E := hgap_uv.2
          have hsum1 : (landmark x₁ v₀ - q₁) + (q₁ - landmark x₁ u₀) =
              landmark x₁ v₀ - landmark x₁ u₀ := by omega
          have hsum2 : (landmark x₂ v₀ - (landmark x₂ u₀ + (q₁ - landmark x₁ u₀))) +
              (q₁ - landmark x₁ u₀) = landmark x₂ v₀ - landmark x₂ u₀ := by omega
          have hc : ((landmark x₁ v₀ - q₁) + (q₁ - landmark x₁ u₀)) % E =
              ((landmark x₂ v₀ - (landmark x₂ u₀ + (q₁ - landmark x₁ u₀))) +
                (q₁ - landmark x₁ u₀)) % E := by
            rw [hsum1, hsum2]; exact hmod_eq
          exact Nat.ModEq.add_right_cancel' (q₁ - landmark x₁ u₀) hc
    · by_cases h2 : landmark x₁ v₀ - q₁ < B
      · have hle_u : landmark x₁ v₀ - q₁ ≤ landmark x₂ v₀ - landmark x₂ u₀ := by
          by_cases huv_lt : landmark x₁ v₀ - landmark x₁ u₀ < 3 * B
          · have heq := hgap_uv.1 (Or.inl huv_lt); omega
          · have huv2_ge : 3 * B ≤ landmark x₂ v₀ - landmark x₂ u₀ := by
              by_contra hlt; push Not at hlt
              have heq := hgap_uv.1 (Or.inr hlt); omega
            omega
        refine ⟨landmark x₂ v₀ - (landmark x₁ v₀ - q₁), by omega, Nat.sub_le _ _, ?_, ?_⟩
        · by_cases huv_lt : landmark x₁ v₀ - landmark x₁ u₀ < 3 * B
          · have heq := hgap_uv.1 (Or.inl huv_lt)
            have hsub : landmark x₂ v₀ - (landmark x₁ v₀ - q₁) - landmark x₂ u₀ =
                q₁ - landmark x₁ u₀ := by omega
            rw [hsub]; exact gapEq_refl E B _
          · have huv2_ge : 3 * B ≤ landmark x₂ v₀ - landmark x₂ u₀ := by
              by_contra hlt; push Not at hlt
              have heq := hgap_uv.1 (Or.inr hlt); omega
            refine ⟨fun hlt => by omega, ?_⟩
            have hmod_eq : (landmark x₁ v₀ - landmark x₁ u₀) % E =
                (landmark x₂ v₀ - landmark x₂ u₀) % E := hgap_uv.2
            have hsum1 : (q₁ - landmark x₁ u₀) + (landmark x₁ v₀ - q₁) =
                landmark x₁ v₀ - landmark x₁ u₀ := by omega
            have hsum2 : (landmark x₂ v₀ - (landmark x₁ v₀ - q₁) - landmark x₂ u₀) +
                (landmark x₁ v₀ - q₁) = landmark x₂ v₀ - landmark x₂ u₀ := by omega
            have hc : ((q₁ - landmark x₁ u₀) + (landmark x₁ v₀ - q₁)) % E =
                ((landmark x₂ v₀ - (landmark x₁ v₀ - q₁) - landmark x₂ u₀) +
                  (landmark x₁ v₀ - q₁)) % E := by
              rw [hsum1, hsum2]; exact hmod_eq
            exact Nat.ModEq.add_right_cancel' (landmark x₁ v₀ - q₁) hc
        · have hsub : landmark x₂ v₀ - (landmark x₂ v₀ - (landmark x₁ v₀ - q₁)) =
              landmark x₁ v₀ - q₁ := by omega
          rw [hsub]; exact gapEq_refl E B _
      · -- Both `q₁ - u₀ ≥ B` and `v₀ - q₁ ≥ B`.
        by_cases huv_lt : landmark x₁ v₀ - landmark x₁ u₀ < 3 * B
        · -- Exact gap `< 3 * B`, so `v₀ - u₀` matches identically!
          have heq := hgap_uv.1 (Or.inl huv_lt)
          refine ⟨landmark x₂ u₀ + (q₁ - landmark x₁ u₀), Nat.le_add_right _ _, by omega, ?_, ?_⟩
          · rw [Nat.add_sub_cancel_left]; exact gapEq_refl E B _
          · have hsub : landmark x₂ v₀ - (landmark x₂ u₀ + (q₁ - landmark x₁ u₀)) =
                landmark x₁ v₀ - q₁ := by omega
            rw [hsub]; exact gapEq_refl E B _
        · -- Large gap `≥ 3 * B` in both models! Place `q₂ = u₂ + B + ((q₁ - u₁) % E)`.
          have huv2_ge : 3 * B ≤ landmark x₂ v₀ - landmark x₂ u₀ := by
            by_contra hlt; push Not at hlt
            have heq := hgap_uv.1 (Or.inr hlt); omega
          have hrem_lt : (q₁ - landmark x₁ u₀) % E < E := Nat.mod_lt _ hE
          let d := B + (q₁ - landmark x₁ u₀) % E
          have hd_mod : d % E = (q₁ - landmark x₁ u₀) % E := by
            rcases hEB with ⟨c, hc⟩
            dsimp only [d]
            rw [hc, Nat.mul_add_mod, Nat.mod_mod]
          refine ⟨landmark x₂ u₀ + d, Nat.le_add_right _ _, by omega, ?_, ?_⟩
          · rw [Nat.add_sub_cancel_left]
            exact ⟨fun hlt => by omega, hd_mod.symm⟩
          · refine ⟨fun hlt => by omega, ?_⟩
            have hmod_eq : (landmark x₁ v₀ - landmark x₁ u₀) % E =
                (landmark x₂ v₀ - landmark x₂ u₀) % E := hgap_uv.2
            have hsum1 : (landmark x₁ v₀ - q₁) + (q₁ - landmark x₁ u₀) =
                landmark x₁ v₀ - landmark x₁ u₀ := by omega
            have hsum2 : (landmark x₂ v₀ - (landmark x₂ u₀ + d)) + d =
                landmark x₂ v₀ - landmark x₂ u₀ := by omega
            have hc : ((landmark x₁ v₀ - q₁) + (q₁ - landmark x₁ u₀)) % E =
                ((landmark x₂ v₀ - (landmark x₂ u₀ + d)) + d) % E := by
              rw [hsum1, hsum2]; exact hmod_eq
            have hc2 : ((landmark x₁ v₀ - q₁) + d) % E =
                ((landmark x₂ v₀ - (landmark x₂ u₀ + d)) + d) % E := by
              rw [Nat.add_mod, hd_mod, ← Nat.add_mod]; exact hc
            exact Nat.ModEq.add_right_cancel' d hc2
  rcases hex_q₂ with ⟨q₂, hu₂_le, hv₂_ge, hgap_lo, hgap_hi⟩
  have hq₂_le_n₂ : q₂ ≤ n₂ := hv₂_ge.trans (landmark_le_n hp x₂ v₀)
  refine ⟨q₂, hq₂_le_n₂, fun u => ?_⟩
  -- For any landmark `u`, either `landmark x₁ u ≤ landmark x₁ u₀` or
  -- `landmark x₁ v₀ ≤ landmark x₁ u`.
  have htrich : landmark x₁ u ≤ landmark x₁ u₀ ∨ landmark x₁ v₀ ≤ landmark x₁ u := by
    by_cases hle : landmark x₁ u ≤ q₁
    · exact Or.inl (hu₀_max u (by simp [hle]))
    · exact Or.inr (hv₀_min u (by simp; omega))
  have hord_lo : landmark x₁ u ≤ q₁ ↔ landmark x₂ u ≤ q₂ := by
    rcases htrich with hlu | hlv
    · have hlu2 : landmark x₂ u ≤ landmark x₂ u₀ := (hef.2 u u₀).1.1 hlu
      exact ⟨fun _ => hlu2.trans hu₂_le, fun _ => hlu.trans hu₀_le⟩
    · have hlv2 : landmark x₂ v₀ ≤ landmark x₂ u := (hef.2 v₀ u).1.1 hlv
      constructor
      · intro h1
        have hq1_eq : landmark x₁ v₀ = q₁ := by omega
        have hgap0 : landmark x₁ v₀ - q₁ = 0 := by omega
        have hq2_eq : landmark x₂ v₀ - q₂ = 0 := (hgap_hi.1 (Or.inl (by omega))).symm.trans hgap0
        have hu1_eq : landmark x₁ u = landmark x₁ v₀ := by omega
        have hu2_eq : landmark x₂ u = landmark x₂ v₀ :=
          le_antisymm ((hef.2 u v₀).1.1 (le_of_eq hu1_eq)) hlv2
        omega
      · intro h2
        have hq2_eq : landmark x₂ v₀ - q₂ = 0 := by omega
        have hq1_eq : landmark x₁ v₀ - q₁ = 0 := (hgap_hi.1 (Or.inr (by omega))).trans hq2_eq
        have hu2_eq : landmark x₂ u = landmark x₂ v₀ := by omega
        have hu1_eq : landmark x₁ u = landmark x₁ v₀ :=
          le_antisymm ((hef.2 u v₀).1.2 (le_of_eq hu2_eq)) hlv
        omega
  have hord_hi : q₁ ≤ landmark x₁ u ↔ q₂ ≤ landmark x₂ u := by
    rcases htrich with hlu | hlv
    · have hlu2 : landmark x₂ u ≤ landmark x₂ u₀ := (hef.2 u u₀).1.1 hlu
      constructor
      · intro h1
        have hq1_eq : q₁ - landmark x₁ u₀ = 0 := by omega
        have hq2_eq : q₂ - landmark x₂ u₀ = 0 := (hgap_lo.1 (Or.inl (by omega))).symm.trans hq1_eq
        have hu1_eq : landmark x₁ u = landmark x₁ u₀ := by omega
        have hu2_eq : landmark x₂ u = landmark x₂ u₀ :=
          le_antisymm hlu2 ((hef.2 u₀ u).1.1 (le_of_eq hu1_eq.symm))
        omega
      · intro h2
        have hq2_eq : q₂ - landmark x₂ u₀ = 0 := by omega
        have hq1_eq : q₁ - landmark x₁ u₀ = 0 := (hgap_lo.1 (Or.inr (by omega))).trans hq2_eq
        have hu2_eq : landmark x₂ u = landmark x₂ u₀ := by omega
        have hu1_eq : landmark x₁ u = landmark x₁ u₀ :=
          le_antisymm hlu ((hef.2 u₀ u).1.2 (le_of_eq hu2_eq.symm))
        omega
    · have hlv2 : landmark x₂ v₀ ≤ landmark x₂ u := (hef.2 v₀ u).1.1 hlv
      exact ⟨fun _ => hv₂_ge.trans hlv2, fun _ => hv₀_ge.trans hlv⟩
  refine ⟨hord_lo, hord_hi, fun h1 => ?_, fun h1 => ?_⟩
  · -- `landmark x₁ u ≤ q₁`: combine `u ≤ u₀` + `u₀ ≤ q₁` (or `u = v₀ = q₁`).
    rcases htrich with hlu | hlv
    · have hlu2 : landmark x₂ u ≤ landmark x₂ u₀ := (hef.2 u u₀).1.1 hlu
      have hgu : GapEq E B (landmark x₁ u₀ - landmark x₁ u) (landmark x₂ u₀ - landmark x₂ u) :=
        gapEq_mono (by omega) ((hef.2 u u₀).2 hlu)
      have hadd := gapEq_add hgu hgap_lo
      have hs1 : (landmark x₁ u₀ - landmark x₁ u) + (q₁ - landmark x₁ u₀) = q₁ - landmark x₁ u := by
        omega
      have hs2 : (landmark x₂ u₀ - landmark x₂ u) + (q₂ - landmark x₂ u₀) = q₂ - landmark x₂ u := by
        omega
      rwa [hs1, hs2] at hadd
    · have h1_eq : q₁ - landmark x₁ u = 0 := by omega
      have h2_eq : q₂ - landmark x₂ u = 0 := by
        have := hord_hi.1 (by omega)
        have := hord_lo.1 h1
        omega
      rw [h1_eq, h2_eq]; exact gapEq_refl E B 0
  · -- `q₁ ≤ landmark x₁ u`: combine `q₁ ≤ v₀` + `v₀ ≤ u` (or `u = u₀ = q₁`).
    rcases htrich with hlu | hlv
    · have h1_eq : landmark x₁ u - q₁ = 0 := by omega
      have h2_eq : landmark x₂ u - q₂ = 0 := by
        have := hord_hi.1 h1
        have := hord_lo.1 (by omega)
        omega
      rw [h1_eq, h2_eq]; exact gapEq_refl E B 0
    · have hlv2 : landmark x₂ v₀ ≤ landmark x₂ u := (hef.2 v₀ u).1.1 hlv
      have hgv : GapEq E B (landmark x₁ u - landmark x₁ v₀) (landmark x₂ u - landmark x₂ v₀) :=
        gapEq_mono (by omega) ((hef.2 v₀ u).2 hlv)
      have hadd := gapEq_add hgap_hi hgv
      have hs1 : (landmark x₁ v₀ - q₁) + (landmark x₁ u - landmark x₁ v₀) = landmark x₁ u - q₁ := by
        omega
      have hs2 : (landmark x₂ v₀ - q₂) + (landmark x₂ u - landmark x₂ v₀) = landmark x₂ u - q₂ := by
        omega
      rwa [hs1, hs2] at hadd

/-- Full one-round Ehrenfeucht–Fraïssé extension from scale `3 * B` to scale `B`. -/
private theorem ef_extend {m p n₁ n₂ k E B : ℕ} (hp : 0 < p) (hE : 0 < E)
    (hEB : E ∣ B) (hEleB : E ≤ B) (hB2 : 2 ≤ B)
    {x₁ : Fin k → TwoChainState m p n₁} {x₂ : Fin k → TwoChainState m p n₂}
    (hef : EFRel E (3 * B) x₁ x₂) (s₁ : TwoChainState m p n₁) :
    ∃ s₂ : TwoChainState m p n₂,
      EFRel E B (@Fin.snoc _ (fun _ => TwoChainState m p n₁) x₁ s₁)
        (@Fin.snoc _ (fun _ => TwoChainState m p n₂) x₂ s₂) := by
  -- Helper: once we pick `s₂` with `StateKindEq s₁ s₂` and scalar matching of `qVal s₁, qVal s₂`,
  -- `EFRel E B` holds on the `snoc` tuples.
  have mk_ef : ∀ s₂ : TwoChainState m p n₂, StateKindEq s₁ s₂ →
      (∀ u : Fin (k + 2),
        (landmark x₁ u ≤ qVal s₁ ↔ landmark x₂ u ≤ qVal s₂) ∧
        (qVal s₁ ≤ landmark x₁ u ↔ qVal s₂ ≤ landmark x₂ u) ∧
        (landmark x₁ u ≤ qVal s₁ → GapEq E B (qVal s₁ - landmark x₁ u) (qVal s₂ - landmark x₂ u)) ∧
        (qVal s₁ ≤ landmark x₁ u → GapEq E B (landmark x₁ u - qVal s₁) (landmark x₂ u - qVal s₂))) →
      EFRel E B (@Fin.snoc _ (fun _ => TwoChainState m p n₁) x₁ s₁)
        (@Fin.snoc _ (fun _ => TwoChainState m p n₂) x₂ s₂) := by
    intro s₂ hkind hq
    -- Rewrite `landmark (Fin.snoc x s)` as `Fin.snoc (landmark x) (qVal s)`.
    have hlm : ∀ {n : ℕ} (x : Fin k → TwoChainState m p n) (s : TwoChainState m p n)
        (u : Fin (k + 3)),
        landmark (@Fin.snoc _ (fun _ => TwoChainState m p n) x s) u =
          @Fin.snoc _ (fun _ => ℕ) (landmark x) (qVal s) u := by
      intro n x s u
      refine Fin.cases (by rfl) (Fin.cases (by rfl) (fun i => ?_)) u
      refine Fin.lastCases ?_ ?_ i
      · change qVal (@Fin.snoc _ (fun _ => TwoChainState m p n) x s (Fin.last k)) =
          @Fin.snoc _ (fun _ => ℕ) (landmark x) (qVal s) (Fin.last (k + 2))
        rw [Fin.snoc_last, Fin.snoc_last]
      · intro j
        change qVal (@Fin.snoc _ (fun _ => TwoChainState m p n) x s j.castSucc) =
          @Fin.snoc _ (fun _ => ℕ) (landmark x) (qVal s) j.succ.succ.castSucc
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        rfl
    refine ⟨fun i => Fin.lastCases (by simp [hkind]) (fun j => by simp [hef.1 j]) i, fun u v => ?_⟩
    rw [hlm, hlm, hlm, hlm]
    refine Fin.lastCases ?_ (fun u' => ?_) u
    · refine Fin.lastCases ?_ (fun v' => ?_) v
      · simp [gapEq_refl]
      · simp only [Fin.snoc_last, Fin.snoc_castSucc]
        exact ⟨(hq v').2.1, (hq v').2.2.2⟩
    · refine Fin.lastCases ?_ (fun v' => ?_) v
      · simp only [Fin.snoc_last, Fin.snoc_castSucc]
        exact ⟨(hq u').1, (hq u').2.2.1⟩
      · simp only [Fin.snoc_castSucc]
        exact ⟨(hef.2 u' v').1, fun hle => gapEq_mono (by omega) ((hef.2 u' v').2 hle)⟩
  -- Helper: matching `qVal = 0` or `qVal = n` directly from landmarks `0` and `1`!
  have hq_zero : ∀ u : Fin (k + 2),
      (landmark x₁ u ≤ 0 ↔ landmark x₂ u ≤ 0) ∧
      (0 ≤ landmark x₁ u ↔ 0 ≤ landmark x₂ u) ∧
      (landmark x₁ u ≤ 0 → GapEq E B (0 - landmark x₁ u) (0 - landmark x₂ u)) ∧
      (0 ≤ landmark x₁ u → GapEq E B (landmark x₁ u - 0) (landmark x₂ u - 0)) := fun u =>
    ⟨(hef.2 u 0).1, (hef.2 0 u).1,
      fun h => gapEq_mono (by omega) ((hef.2 u 0).2 h),
      fun h => gapEq_mono (by omega) ((hef.2 0 u).2 h)⟩
  cases s₁ with
  | start1 => exact ⟨.start1, mk_ef .start1 (Or.inl ⟨rfl, rfl⟩) hq_zero⟩
  | c1 i b => exact ⟨.c1 i b, mk_ef (.c1 i b) (Or.inr (Or.inl ⟨i, b, rfl, rfl⟩)) hq_zero⟩
  | sink => exact ⟨.sink, mk_ef .sink (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) hq_zero⟩
  | start2 =>
    refine ⟨.start2, mk_ef .start2 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) fun u => ?_⟩
    rw [qVal_start2 hp, qVal_start2 hp]
    exact ⟨(hef.2 u 1).1, (hef.2 1 u).1,
      fun h => gapEq_mono (by omega) ((hef.2 u 1).2 h),
      fun h => gapEq_mono (by omega) ((hef.2 1 u).2 h)⟩
  | c2 j₁ k =>
    obtain ⟨q₂, hq₂_le, hq₂_rel⟩ :=
      ef_scalar_extend hp hE hEB hEleB hef (qVal (.c2 j₁ k)) (qVal_le_n hp _)
    have hbounds : if k.1 = 0 then 1 ≤ q₂ ∧ q₂ ≤ n₂ else q₂ < n₂ := by
      have hb₁ := qVal_c2_bounds (m := m) j₁ k
      by_cases hk0 : k.1 = 0
      · simp only [hk0, ↓reduceIte] at hb₁ ⊢
        refine ⟨?_, hq₂_le⟩
        have hgap0 := (hq₂_rel 0).2.2.1 (Nat.zero_le _)
        simp only [landmark_zero, Nat.sub_zero] at hgap0
        by_contra hlt; push Not at hlt
        have hq2_zero : q₂ = 0 := by omega
        have heq := hgap0.1 (Or.inr (by omega))
        omega
      · simp only [hk0, ↓reduceIte] at hb₁ ⊢
        have hgap1 := (hq₂_rel 1).2.2.2 (le_of_lt hb₁)
        simp only [landmark_one] at hgap1
        by_contra hge; push Not at hge
        have hdiff0 : n₂ - q₂ = 0 := by omega
        have heq := hgap1.1 (Or.inr (by omega))
        omega
    obtain ⟨j₂, hj₂⟩ := exists_c2_of_qVal_k (m := m) q₂ k hbounds
    refine ⟨.c2 j₂ k, mk_ef (.c2 j₂ k) (Or.inr (Or.inr (Or.inr (Or.inr ⟨j₁, j₂, k, rfl, rfl⟩)))) ?_⟩
    rw [hj₂]
    exact hq₂_rel

/-- Base case of the EF game: if `EFRel E (R * E) x₁ x₂` where `N = card (NQState φ) + 1`,
`E = N!`, `R = N + 2`, and `2 * m + 2 ≤ p + 1`, then the backwards evaluator yields the exact
same state `evalNQ w₁ φ = evalNQ w₂ φ` (hence identical `streamSatNQ`). -/
private theorem ef_evalNQ_eq {m p n₁ n₂ l : ℕ} (hm : 0 < m) (hp : 0 < p) (hn₁ : 0 < n₁)
    (hn₂ : 0 < n₂) (hpm : 2 * m + 2 ≤ p + 1)
    (φ : NQFormula (Fin 5) l)
    (x₁ : Fin l → TwoChainState m p n₁) (x₂ : Fin l → TwoChainState m p n₂)
    {N E R : ℕ}
    (hN : @Fintype.card (NQState φ) (fintypeNQState φ) + 1 ≤ N)
    (hE : E = N.factorial) (hR : N + 2 ≤ R)
    (hef : EFRel E (R * E) x₁ x₂) :
    evalNQ (fun t i => twoChainLabel ((twoChainNext hm hn₁)^[t] (x₁ i))) φ =
      evalNQ (fun t i => twoChainLabel ((twoChainNext hm hn₂)^[t] (x₂ i))) φ := by
  let _ : Fintype (NQState φ) := fintypeNQState φ
  set w₁ : ℕ → Fin l → Set (Fin 5) :=
    fun t i => twoChainLabel ((twoChainNext hm hn₁)^[t] (x₁ i))
  set w₂ : ℕ → Fin l → Set (Fin 5) :=
    fun t i => twoChainLabel ((twoChainNext hm hn₂)^[t] (x₂ i))
  have hEpos : 0 < E := by rw [hE]; exact Nat.factorial_pos N
  -- Helper: label at time `t = b * (p + 1) + d` (`b ≥ 1`, `d < p + 1`) depends only on the
  -- comparison of `qVal (x i)` with `b` and on `rVal (x i)`.
  have hblock_label : ∀ {n : ℕ} (hn : 0 < n) (s : TwoChainState m p n) (b d : ℕ),
      1 ≤ b → d < p + 1 →
      twoChainLabel ((twoChainNext hm hn)^[b * (p + 1) + d] s) =
        if isChain2 s = false then {2}
        else if qVal s < b then {2}
        else if qVal s = b then
          if rVal s ≤ d then {2} else if (rVal s - d) % (p + 1) = 1 then {1} else {0}
        else
          if (p + 1 + rVal s - d) % (p + 1) = 1 then {1} else {0} := by
    intro n hn s b d hb hd
    cases hc : isChain2 s with
    | false =>
      have hle := remSteps_le_of_not_chain2 s hc
      have hge : remSteps s ≤ b * (p + 1) + d := by nlinarith
      have hz : remSteps ((twoChainNext hm hn)^[b * (p + 1) + d] s) = 0 := by
        rw [iterate_twoChainNext_remSteps]; omega
      rw [(remSteps_eq_zero_iff _).1 hz]
      simp
    | true =>
      have ht1 : 1 ≤ b * (p + 1) + d := by nlinarith
      rw [twoChainLabel_iterate_chain2 hm hp hn s hc _ ht1]
      have hdiv : remSteps s = qVal s * (p + 1) + rVal s := by
        simp only [qVal, hc, ↓reduceIte, rVal]
        have := (Nat.div_add_mod (remSteps s) (p + 1)).symm
        rwa [mul_comm] at this
      have hr_lt : rVal s < p + 1 := Nat.mod_lt _ (Nat.succ_pos p)
      by_cases hlt : qVal s < b
      · have hle : remSteps s ≤ b * (p + 1) + d := by
          have : (qVal s + 1) * (p + 1) ≤ b * (p + 1) := Nat.mul_le_mul_right _ hlt
          nlinarith
        simp [hlt, hle]
      · by_cases heq : qVal s = b
        · simp only [heq, ↓reduceIte]
          rw [heq] at hdiv
          have hsub_le : remSteps s ≤ b * (p + 1) + d ↔ rVal s ≤ d := by omega
          by_cases hrd : rVal s ≤ d
          · simp [hrd, hsub_le.2 hrd]
          · have hsub_eq : remSteps s - (b * (p + 1) + d) = rVal s - d := by omega
            simp [hrd, mt hsub_le.1 hrd, hsub_eq]
        · have hgt : b < qVal s := by omega
          have hnotle : ¬ (remSteps s ≤ b * (p + 1) + d) := by
            have : (b + 1) * (p + 1) ≤ qVal s * (p + 1) := Nat.mul_le_mul_right _ hgt
            nlinarith
          have hmod_eq : (remSteps s - (b * (p + 1) + d)) % (p + 1) =
              (p + 1 + rVal s - d) % (p + 1) := by
            have hstep : remSteps s - (b * (p + 1) + d) =
                (qVal s - b - 1) * (p + 1) + (p + 1 + rVal s - d) := by
              have h1 : qVal s = (qVal s - b - 1) + b + 1 := by omega
              have hmul : qVal s * (p + 1) =
                  (qVal s - b - 1) * (p + 1) + b * (p + 1) + (p + 1) := by
                calc qVal s * (p + 1) = ((qVal s - b - 1) + b + 1) * (p + 1) := by rw [← h1]
                  _ = (qVal s - b - 1) * (p + 1) + b * (p + 1) + (p + 1) := by ring
              omega
            rw [hstep, Nat.mul_add_mod_self_right]
          simp [hlt, heq, hnotle, hmod_eq]
  -- Strong induction on the number of landmarks strictly above `u₀`.
  have hind : ∀ c : ℕ, ∀ u₀ : Fin (l + 2),
      (Finset.univ.filter fun v : Fin (l + 2) => landmark x₁ u₀ < landmark x₁ v).card = c →
      evalNQ (fun t => w₁ (t + (landmark x₁ u₀ + 1) * (p + 1))) φ =
        evalNQ (fun t => w₂ (t + (landmark x₂ u₀ + 1) * (p + 1))) φ := by
    intro c
    induction c using Nat.strong_induction_on with
    | ind c ih =>
      intro u₀ hcard
      by_cases hc0 : c = 0
      · -- Base case: all coordinates are permanently at `sink`!
        have hall1 : ∀ v : Fin (l + 2), landmark x₁ v ≤ landmark x₁ u₀ := by
          intro v
          by_contra hgt; push Not at hgt
          have hpos : 0 < (Finset.univ.filter fun w => landmark x₁ u₀ < landmark x₁ w).card :=
            Finset.card_pos.2 ⟨v, by simp [hgt]⟩
          omega
        have hall2 : ∀ v : Fin (l + 2), landmark x₂ v ≤ landmark x₂ u₀ :=
          fun v => (hef.2 v u₀).1.1 (hall1 v)
        have hstr : (fun t => w₁ (t + (landmark x₁ u₀ + 1) * (p + 1))) =
            fun t => w₂ (t + (landmark x₂ u₀ + 1) * (p + 1)) := by
          funext t i
          have ht1 : t + (landmark x₁ u₀ + 1) * (p + 1) =
              (t / (p + 1) + landmark x₁ u₀ + 1) * (p + 1) + t % (p + 1) := by
            have := Nat.div_add_mod t (p + 1); nlinarith
          have ht2 : t + (landmark x₂ u₀ + 1) * (p + 1) =
              (t / (p + 1) + landmark x₂ u₀ + 1) * (p + 1) + t % (p + 1) := by
            have := Nat.div_add_mod t (p + 1); nlinarith
          have hq1 : qVal (x₁ i) < t / (p + 1) + landmark x₁ u₀ + 1 :=
            Nat.lt_succ_of_le (le_trans (hall1 i.succ.succ) (Nat.le_add_left _ _))
          have hq2 : qVal (x₂ i) < t / (p + 1) + landmark x₂ u₀ + 1 :=
            Nat.lt_succ_of_le (le_trans (hall2 i.succ.succ) (Nat.le_add_left _ _))
          have h1 := hblock_label hn₁ (x₁ i) (t / (p + 1) + landmark x₁ u₀ + 1) (t % (p + 1))
            (by omega) (Nat.mod_lt t (Nat.succ_pos p))
          have h2 := hblock_label hn₂ (x₂ i) (t / (p + 1) + landmark x₂ u₀ + 1) (t % (p + 1))
            (by omega) (Nat.mod_lt t (Nat.succ_pos p))
          change twoChainLabel ((twoChainNext hm hn₁)^[t + (landmark x₁ u₀ + 1) * (p + 1)] (x₁ i)) =
            twoChainLabel ((twoChainNext hm hn₂)^[t + (landmark x₂ u₀ + 1) * (p + 1)] (x₂ i))
          rw [ht1, ht2, h1, h2]
          simp [hq1, hq2]
        rw [hstr]
      · -- Inductive step: pick `v₀` minimizing `landmark x₁ v > landmark x₁ u₀`.
        have hne : (Finset.univ.filter fun v : Fin (l + 2) =>
            landmark x₁ u₀ < landmark x₁ v).Nonempty :=
          Finset.card_pos.1 (by omega)
        obtain ⟨v₀, hv₀_mem, hv₀_min⟩ := Finset.exists_min_image _ (landmark x₁) hne
        have huv1 : landmark x₁ u₀ < landmark x₁ v₀ := (Finset.mem_filter.1 hv₀_mem).2
        have huv2 : landmark x₂ u₀ < landmark x₂ v₀ := by
          have hle := (hef.2 u₀ v₀).1.1 (le_of_lt huv1)
          have hne' : landmark x₂ v₀ ≠ landmark x₂ u₀ := fun h =>
            not_le_of_gt huv1 ((hef.2 v₀ u₀).1.2 (le_of_eq h))
          omega
        -- Cardinality strictly drops at `v₀`.
        have hsub_lt : (Finset.univ.filter fun v : Fin (l + 2) =>
            landmark x₁ v₀ < landmark x₁ v).card < c := by
          rw [← hcard]
          refine Finset.card_lt_card
            (Finset.ssubset_iff_subset_ne.2 ⟨fun v hv => ?_, fun heq => ?_⟩)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
            exact lt_trans huv1 hv
          · have hmem : v₀ ∈ Finset.univ.filter (fun v => landmark x₁ v₀ < landmark x₁ v) := by
              rw [heq]; exact hv₀_mem
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
            exact lt_irrefl _ hmem
        have hih := ih _ hsub_lt v₀ rfl
        -- Step 1: transition block `landmark x₁ v₀` vs `landmark x₂ v₀` is identical!
        have htrans_eq :
            evalNQ (fun t => w₁ (t + landmark x₁ v₀ * (p + 1))) φ =
              evalNQ (fun t => w₂ (t + landmark x₂ v₀ * (p + 1))) φ := by
          rw [evalNQ_eq_stepPrefix φ (fun t => w₁ (t + landmark x₁ v₀ * (p + 1))) (p + 1),
            evalNQ_eq_stepPrefix φ (fun t => w₂ (t + landmark x₂ v₀ * (p + 1))) (p + 1)]
          have hsh1 : (fun t => w₁ (t + (p + 1) + landmark x₁ v₀ * (p + 1))) =
              fun t => w₁ (t + (landmark x₁ v₀ + 1) * (p + 1)) := by
            funext t; congr 1; ring
          have hsh2 : (fun t => w₂ (t + (p + 1) + landmark x₂ v₀ * (p + 1))) =
              fun t => w₂ (t + (landmark x₂ v₀ + 1) * (p + 1)) := by
            funext t; congr 1; ring
          rw [hsh1, hsh2, hih]
          refine stepPrefix_congr (p + 1) (fun d hd => funext fun i => ?_) _
          have hc1 : d + landmark x₁ v₀ * (p + 1) = landmark x₁ v₀ * (p + 1) + d := Nat.add_comm _ _
          have hc2 : d + landmark x₂ v₀ * (p + 1) = landmark x₂ v₀ * (p + 1) + d := Nat.add_comm _ _
          change twoChainLabel ((twoChainNext hm hn₁)^[d + landmark x₁ v₀ * (p + 1)] (x₁ i)) =
            twoChainLabel ((twoChainNext hm hn₂)^[d + landmark x₂ v₀ * (p + 1)] (x₂ i))
          rw [hc1, hc2, hblock_label hn₁ (x₁ i) (landmark x₁ v₀) d (by omega) hd,
            hblock_label hn₂ (x₂ i) (landmark x₂ v₀) d (by omega) hd]
          have hch := stateKindEq_isChain2 (hef.1 i)
          cases hc_i : isChain2 (x₁ i) with
          | false => rw [← hch, hc_i]; simp
          | true =>
            have hr_eq := stateKindEq_rVal hp (hef.1 i) hc_i
            have hch2 : isChain2 (x₂ i) = true := hch.symm.trans hc_i
            have hlt_iff : qVal (x₁ i) < landmark x₁ v₀ ↔ qVal (x₂ i) < landmark x₂ v₀ := by
              have h1 := (hef.2 i.succ.succ v₀).1
              have h2 := (hef.2 v₀ i.succ.succ).1
              simp only [landmark_succ_succ] at h1 h2
              omega
            have heq_iff : qVal (x₁ i) = landmark x₁ v₀ ↔ qVal (x₂ i) = landmark x₂ v₀ := by
              have h1 := (hef.2 i.succ.succ v₀).1
              have h2 := (hef.2 v₀ i.succ.succ).1
              simp only [landmark_succ_succ] at h1 h2
              omega
            simp only [hch2, hr_eq, Bool.true_eq_false, ↓reduceIte]
            by_cases h1 : qVal (x₁ i) < landmark x₁ v₀
            · simp [h1, hlt_iff.1 h1]
            · by_cases h2 : qVal (x₁ i) = landmark x₁ v₀
              · simp [h2, heq_iff.1 h2]
              · simp [h1, mt hlt_iff.2 h1, h2, mt heq_iff.2 h2]
        -- Step 2: constant periodic block across the `g₁` vs `g₂` intermediate blocks.
        let g₁ := landmark x₁ v₀ - landmark x₁ u₀ - 1
        let g₂ := landmark x₂ v₀ - landmark x₂ u₀ - 1
        let B : ℕ → Fin l → Set (Fin 5) := fun d i =>
          if isChain2 (x₁ i) = false then {2}
          else if qVal (x₁ i) ≤ landmark x₁ u₀ then {2}
          else if (p + 1 + rVal (x₁ i) - d) % (p + 1) = 1 then {1} else {0}
        have hper1 : ∀ j < g₁, ∀ d < p + 1,
            w₁ (j * (p + 1) + d + (landmark x₁ u₀ + 1) * (p + 1)) = B d := by
          intro j hj d hd
          funext i
          have hidx : j * (p + 1) + d + (landmark x₁ u₀ + 1) * (p + 1) =
              (landmark x₁ u₀ + 1 + j) * (p + 1) + d := by ring
          change twoChainLabel ((twoChainNext hm hn₁)^[_] (x₁ i)) = B d i
          rw [hidx, hblock_label hn₁ (x₁ i) (landmark x₁ u₀ + 1 + j) d (by omega) hd]
          dsimp only [B]
          cases hc_i : isChain2 (x₁ i) with
          | false => simp
          | true =>
            by_cases hle : qVal (x₁ i) ≤ landmark x₁ u₀
            · have hlt : qVal (x₁ i) < landmark x₁ u₀ + 1 + j := by omega
              simp [hle, hlt]
            · have hge : landmark x₁ v₀ ≤ qVal (x₁ i) := by
                have := hv₀_min i.succ.succ (by simp [landmark_succ_succ]; omega)
                simpa [landmark_succ_succ] using this
              have hgt : landmark x₁ u₀ + 1 + j < qVal (x₁ i) := by omega
              have hnotlt : ¬ (qVal (x₁ i) < landmark x₁ u₀ + 1 + j) := by omega
              have hne : qVal (x₁ i) ≠ landmark x₁ u₀ + 1 + j := by omega
              simp [hle, hnotlt, hne]
        have hper2 : ∀ j < g₂, ∀ d < p + 1,
            w₂ (j * (p + 1) + d + (landmark x₂ u₀ + 1) * (p + 1)) = B d := by
          intro j hj d hd
          funext i
          have hidx : j * (p + 1) + d + (landmark x₂ u₀ + 1) * (p + 1) =
              (landmark x₂ u₀ + 1 + j) * (p + 1) + d := by ring
          change twoChainLabel ((twoChainNext hm hn₂)^[_] (x₂ i)) = B d i
          rw [hidx, hblock_label hn₂ (x₂ i) (landmark x₂ u₀ + 1 + j) d (by omega) hd]
          dsimp only [B]
          have hch := stateKindEq_isChain2 (hef.1 i)
          cases hc_i : isChain2 (x₁ i) with
          | false => rw [← hch, hc_i]; simp
          | true =>
            have hch2 : isChain2 (x₂ i) = true := hch.symm.trans hc_i
            have hr_eq := stateKindEq_rVal hp (hef.1 i) hc_i
            have hle_iff : qVal (x₁ i) ≤ landmark x₁ u₀ ↔ qVal (x₂ i) ≤ landmark x₂ u₀ := by
              simpa [landmark_succ_succ] using (hef.2 i.succ.succ u₀).1
            simp only [hch2, hr_eq, Bool.true_eq_false, ↓reduceIte]
            by_cases hle : qVal (x₁ i) ≤ landmark x₁ u₀
            · have hle2 : qVal (x₂ i) ≤ landmark x₂ u₀ := hle_iff.1 hle
              have hlt : qVal (x₂ i) < landmark x₂ u₀ + 1 + j := by omega
              simp [hle, hlt]
            · have hge1 : landmark x₁ v₀ ≤ qVal (x₁ i) := by
                have := hv₀_min i.succ.succ (by simp [landmark_succ_succ]; omega)
                simpa [landmark_succ_succ] using this
              have hge2 : landmark x₂ v₀ ≤ qVal (x₂ i) := by
                simpa [landmark_succ_succ] using (hef.2 v₀ i.succ.succ).1.1 hge1
              have hnotlt : ¬ (qVal (x₂ i) < landmark x₂ u₀ + 1 + j) := by omega
              have hne : qVal (x₂ i) ≠ landmark x₂ u₀ + 1 + j := by omega
              simp [hle, hnotlt, hne]
        rw [evalNQ_eq_stepPrefix φ
              (fun t => w₁ (t + (landmark x₁ u₀ + 1) * (p + 1))) (g₁ * (p + 1)),
            evalNQ_eq_stepPrefix φ
              (fun t => w₂ (t + (landmark x₂ u₀ + 1) * (p + 1))) (g₂ * (p + 1)),
            stepPrefix_periodic _ B (p + 1) g₁ hper1, stepPrefix_periodic _ B (p + 1) g₂ hper2]
        have hsh1 : (fun t => w₁ (t + g₁ * (p + 1) + (landmark x₁ u₀ + 1) * (p + 1))) =
            fun t => w₁ (t + landmark x₁ v₀ * (p + 1)) := by
          funext t; congr 1
          have h1 : g₁ + (landmark x₁ u₀ + 1) = landmark x₁ v₀ := by omega
          calc t + g₁ * (p + 1) + (landmark x₁ u₀ + 1) * (p + 1)
              = t + (g₁ + (landmark x₁ u₀ + 1)) * (p + 1) := by ring
            _ = t + landmark x₁ v₀ * (p + 1) := by rw [h1]
        have hsh2 : (fun t => w₂ (t + g₂ * (p + 1) + (landmark x₂ u₀ + 1) * (p + 1))) =
            fun t => w₂ (t + landmark x₂ v₀ * (p + 1)) := by
          funext t; congr 1
          have h2 : g₂ + (landmark x₂ u₀ + 1) = landmark x₂ v₀ := by omega
          calc t + g₂ * (p + 1) + (landmark x₂ u₀ + 1) * (p + 1)
              = t + (g₂ + (landmark x₂ u₀ + 1)) * (p + 1) := by ring
            _ = t + landmark x₂ v₀ * (p + 1) := by rw [h2]
        rw [hsh1, hsh2, htrans_eq]
        -- Apply pumping to `(stepPrefix B (p + 1))^[g₁]` vs `[g₂]`!
        have hgap := (hef.2 u₀ v₀).2 (le_of_lt huv1)
        by_cases hlt : landmark x₁ v₀ - landmark x₁ u₀ < R * E ∨
            landmark x₂ v₀ - landmark x₂ u₀ < R * E
        · have heq := hgap.1 hlt
          have hg_eq : g₁ = g₂ := by omega
          rw [hg_eq]
        · push Not at hlt
          have hg1_ge : Fintype.card (NQState φ) ≤ g₁ := by
            have : (N + 2) * E ≤ landmark x₁ v₀ - landmark x₁ u₀ :=
              le_trans (Nat.mul_le_mul_right E hR) hlt.1
            have : N + 2 ≤ landmark x₁ v₀ - landmark x₁ u₀ :=
              le_trans (Nat.le_mul_of_pos_right (N + 2) hEpos) this
            omega
          have hg2_ge : Fintype.card (NQState φ) ≤ g₂ := by
            have : (N + 2) * E ≤ landmark x₂ v₀ - landmark x₂ u₀ :=
              le_trans (Nat.mul_le_mul_right E hR) hlt.2
            have : N + 2 ≤ landmark x₂ v₀ - landmark x₂ u₀ :=
              le_trans (Nat.le_mul_of_pos_right (N + 2) hEpos) this
            omega
          have hg_mod : g₁ % N.factorial = g₂ % N.factorial := by
            have hmod : (g₁ + 1) % N.factorial = (g₂ + 1) % N.factorial := by
              rw [← hE]
              have h1 : g₁ + 1 = landmark x₁ v₀ - landmark x₁ u₀ := by omega
              have h2 : g₂ + 1 = landmark x₂ v₀ - landmark x₂ u₀ := by omega
              rw [h1, h2]; exact hgap.2
            exact Nat.ModEq.add_right_cancel' 1 hmod
          exact iterate_eq_of_mod_factorial (stepPrefix B (p + 1)) (by omega) hg1_ge hg2_ge hg_mod _
  -- Apply `hind` at landmark `0` (`landmark x 0 = 0`, so `(0 + 1) * (p + 1) = p + 1`)!
  have htail := hind _ 0 rfl
  simp only [landmark_zero, zero_add, one_mul] at htail
  -- Step backwards across `[0, p + 1)` where `w₁` and `w₂` agree identically!
  rw [evalNQ_eq_stepPrefix φ w₁ (p + 1), evalNQ_eq_stepPrefix φ w₂ (p + 1), htail]
  refine stepPrefix_congr (p + 1) (fun t ht => funext fun i => ?_) _
  cases t with
  | zero => exact stateKindEq_label_zero (hef.1 i)
  | succ t =>
    rcases hef.1 i with ⟨h1, h2⟩ | ⟨a, b, h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨j₁, j₂, k, h1, h2⟩
    · -- `start1`: identical steps!
      change twoChainLabel ((twoChainNext hm hn₁)^[t + 1] (x₁ i)) =
        twoChainLabel ((twoChainNext hm hn₂)^[t + 1] (x₂ i))
      rw [h1, h2, iterate_twoChainNext_start1, iterate_twoChainNext_start1]
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      split_ifs
      · generalize ((t + 1 - 1) % 2 == 1) = bb; cases bb <;> rfl
      · rfl
    · -- `c1 a b`: reaches `.start1` shifted by `2 * a + 1 + b` steps!
      change twoChainLabel ((twoChainNext hm hn₁)^[t + 1] (x₁ i)) =
        twoChainLabel ((twoChainNext hm hn₂)^[t + 1] (x₂ i))
      have hc1_eq : ∀ {n : ℕ} (hn : 0 < n),
          (twoChainNext hm hn)^[2 * a.1 + 1 + (if b then 1 else 0)]
            (.start1 : TwoChainState m p n) = .c1 a b := by
        intro n hn
        rw [iterate_twoChainNext_start1]
        cases b
        · simp [a.2]
        · simp [Nat.mul_add_div (show 0 < 2 by omega), a.2]
      rw [h1, h2, ← hc1_eq hn₁, ← hc1_eq hn₂, ← Function.iterate_add_apply,
        ← Function.iterate_add_apply, iterate_twoChainNext_start1, iterate_twoChainNext_start1]
      set k := t + 1 + (2 * a.1 + 1 + if b then 1 else 0)
      by_cases hk0 : k = 0
      · simp [hk0]
      · simp only [hk0, ↓reduceIte]
        by_cases hkm : (k - 1) / 2 < m
        · simp only [hkm, ↓reduceDIte]
          generalize ((k - 1) % 2 == 1) = bb; cases bb <;> rfl
        · simp only [hkm, ↓reduceDIte]; rfl
    · -- `sink`: stays at `sink` forever!
      have hs : ∀ {n : ℕ} (hn : 0 < n) (s : ℕ),
          (twoChainNext hm hn)^[s] (.sink : TwoChainState m p n) = .sink := by
        intro n hn s; induction s with
        | zero => rfl
        | succ s ih => rw [Function.iterate_succ_apply', ih]; rfl
      change twoChainLabel ((twoChainNext hm hn₁)^[t + 1] (x₁ i)) =
        twoChainLabel ((twoChainNext hm hn₂)^[t + 1] (x₂ i))
      rw [h1, h2, hs hn₁, hs hn₂]; rfl
    · -- `start2`: `remSteps = n * (p + 1) + 1 > p + 1 > t + 1` in both models!
      change twoChainLabel ((twoChainNext hm hn₁)^[t + 1] (x₁ i)) =
        twoChainLabel ((twoChainNext hm hn₂)^[t + 1] (x₂ i))
      rw [h1, h2, twoChainLabel_iterate_chain2 hm hp hn₁ .start2 rfl (t + 1) (Nat.succ_pos t),
        twoChainLabel_iterate_chain2 hm hp hn₂ .start2 rfl (t + 1) (Nat.succ_pos t)]
      have hgt1 : ¬ (n₁ * (p + 1) + 1 ≤ t + 1) := by nlinarith
      have hgt2 : ¬ (n₂ * (p + 1) + 1 ≤ t + 1) := by nlinarith
      have hmod1 : (n₁ * (p + 1) + 1 - (t + 1)) % (p + 1) = (p + 1 - t) % (p + 1) := by
        have he : n₁ * (p + 1) + 1 - (t + 1) = (n₁ - 1) * (p + 1) + (p + 1 - t) := by
          have : (n₁ - 1) * (p + 1) + (p + 1) = n₁ * (p + 1) := by
            calc (n₁ - 1) * (p + 1) + (p + 1) = (n₁ - 1 + 1) * (p + 1) := by ring
              _ = n₁ * (p + 1) := by rw [Nat.sub_add_cancel hn₁]
          omega
        rw [he, Nat.mul_add_mod_self_right]
      have hmod2 : (n₂ * (p + 1) + 1 - (t + 1)) % (p + 1) = (p + 1 - t) % (p + 1) := by
        have he : n₂ * (p + 1) + 1 - (t + 1) = (n₂ - 1) * (p + 1) + (p + 1 - t) := by
          have : (n₂ - 1) * (p + 1) + (p + 1) = n₂ * (p + 1) := by
            calc (n₂ - 1) * (p + 1) + (p + 1) = (n₂ - 1 + 1) * (p + 1) := by ring
              _ = n₂ * (p + 1) := by rw [Nat.sub_add_cancel hn₂]
          omega
        rw [he, Nat.mul_add_mod_self_right]
      simp only [remSteps_start2, hgt1, hgt2, ↓reduceIte, hmod1, hmod2]
    · -- `c2 j₁ k` vs `c2 j₂ k`: either both have `qVal = 0` (exact same `remSteps`), or both have
      -- `qVal ≥ 1` (so `remSteps ≥ p + 1 > t + 1` and same `(remSteps - (t + 1)) % (p + 1)`!).
      change twoChainLabel ((twoChainNext hm hn₁)^[t + 1] (x₁ i)) =
        twoChainLabel ((twoChainNext hm hn₂)^[t + 1] (x₂ i))
      rw [h1, h2, twoChainLabel_iterate_chain2 hm hp hn₁ (.c2 j₁ k) rfl (t + 1) (Nat.succ_pos t),
        twoChainLabel_iterate_chain2 hm hp hn₂ (.c2 j₂ k) rfl (t + 1) (Nat.succ_pos t)]
      have hq_iff : qVal (m := m) (.c2 j₁ k) = 0 ↔ qVal (m := m) (.c2 j₂ k) = 0 := by
        have hle := (hef.2 i.succ.succ 0).1
        simp only [landmark_succ_succ, landmark_zero, h1, h2, Nat.le_zero] at hle
        exact hle
      have hdiv1 : remSteps (m := m) (.c2 j₁ k) = qVal (m := m) (.c2 j₁ k) * (p + 1) +
          rVal (m := m) (.c2 j₁ k) := by
        simp only [qVal, isChain2, ↓reduceIte, rVal]
        have := (Nat.div_add_mod (remSteps (m := m) (.c2 j₁ k)) (p + 1)).symm
        rwa [mul_comm] at this
      have hdiv2 : remSteps (m := m) (.c2 j₂ k) = qVal (m := m) (.c2 j₂ k) * (p + 1) +
          rVal (m := m) (.c2 j₂ k) := by
        simp only [qVal, isChain2, ↓reduceIte, rVal]
        have := (Nat.div_add_mod (remSteps (m := m) (.c2 j₂ k)) (p + 1)).symm
        rwa [mul_comm] at this
      have hr_eq : rVal (m := m) (.c2 j₁ k) = rVal (m := m) (.c2 j₂ k) := rVal_c2_eq j₁ j₂ k
      by_cases hq0 : qVal (m := m) (.c2 j₁ k) = 0
      · have hq0' : qVal (m := m) (.c2 j₂ k) = 0 := hq_iff.1 hq0
        have hrem_eq : remSteps (m := m) (.c2 j₁ k) = remSteps (m := m) (.c2 j₂ k) := by
          rw [hdiv1, hdiv2, hq0, hq0', hr_eq]
        rw [hrem_eq]
      · have hq0' : qVal (m := m) (.c2 j₂ k) ≠ 0 := mt hq_iff.2 hq0
        have hgt1 : ¬ (remSteps (m := m) (.c2 j₁ k) ≤ t + 1) := by
          have : 1 * (p + 1) ≤ qVal (m := m) (.c2 j₁ k) * (p + 1) :=
            Nat.mul_le_mul_right _ (by omega)
          omega
        have hgt2 : ¬ (remSteps (m := m) (.c2 j₂ k) ≤ t + 1) := by
          have : 1 * (p + 1) ≤ qVal (m := m) (.c2 j₂ k) * (p + 1) :=
            Nat.mul_le_mul_right _ (by omega)
          omega
        have hmod1 : (remSteps (m := m) (.c2 j₁ k) - (t + 1)) % (p + 1) =
            (p + 1 + rVal (m := m) (.c2 j₁ k) - (t + 1)) % (p + 1) := by
          have h1' : remSteps (m := m) (.c2 j₁ k) - (t + 1) =
              (qVal (m := m) (.c2 j₁ k) - 1) * (p + 1) +
                (p + 1 + rVal (m := m) (.c2 j₁ k) - (t + 1)) := by
            have hmul : (qVal (m := m) (.c2 j₁ k) - 1) * (p + 1) + (p + 1) =
                qVal (m := m) (.c2 j₁ k) * (p + 1) := by
              calc (qVal (m := m) (.c2 j₁ k) - 1) * (p + 1) + (p + 1)
                  = (qVal (m := m) (.c2 j₁ k) - 1 + 1) * (p + 1) := by ring
                _ = qVal (m := m) (.c2 j₁ k) * (p + 1) := by rw [Nat.sub_add_cancel (by omega)]
            omega
          rw [h1', Nat.mul_add_mod_self_right]
        have hmod2 : (remSteps (m := m) (.c2 j₂ k) - (t + 1)) % (p + 1) =
            (p + 1 + rVal (m := m) (.c2 j₂ k) - (t + 1)) % (p + 1) := by
          have h2' : remSteps (m := m) (.c2 j₂ k) - (t + 1) =
              (qVal (m := m) (.c2 j₂ k) - 1) * (p + 1) +
                (p + 1 + rVal (m := m) (.c2 j₂ k) - (t + 1)) := by
            have hmul : (qVal (m := m) (.c2 j₂ k) - 1) * (p + 1) + (p + 1) =
                qVal (m := m) (.c2 j₂ k) * (p + 1) := by
              calc (qVal (m := m) (.c2 j₂ k) - 1) * (p + 1) + (p + 1)
                  = (qVal (m := m) (.c2 j₂ k) - 1 + 1) * (p + 1) := by ring
                _ = qVal (m := m) (.c2 j₂ k) * (p + 1) := by rw [Nat.sub_add_cancel (by omega)]
            omega
          rw [h2', Nat.mul_add_mod_self_right]
        simp only [hgt1, hgt2, ↓reduceIte, hmod1, hmod2, hr_eq]

/-- Number of remaining state quantifiers in a `HyperStateFormula`. -/
private def HyperStateFormula.numStateQuants {AP : Type*} {nSched : ℕ} :
    ∀ {nState : ℕ}, HyperStateFormula AP nSched nState → ℕ
  | _, .forallState _ φ => φ.numStateQuants + 1
  | _, .existsState _ φ => φ.numStateQuants + 1
  | _, .ofNQ _ => 0

/-- Backwards automaton cardinality of the body of a `HyperStateFormula`. -/
private def HyperStateFormula.bodyCard {AP : Type*} {nSched : ℕ} :
    ∀ {nState : ℕ}, HyperStateFormula AP nSched nState → ℕ
  | _, .forallState _ φ => φ.bodyCard
  | _, .existsState _ φ => φ.bodyCard
  | _, .ofNQ φ => @Fintype.card (NQState φ) (fintypeNQState φ)

/-- Number of state quantifiers in a `HyperSchedFormula`. -/
private def HyperSchedFormula.numStateQuants {AP : Type*} :
    ∀ {nSched : ℕ}, HyperSchedFormula AP nSched → ℕ
  | _, .forallSched φ => φ.numStateQuants
  | _, .existsSched φ => φ.numStateQuants
  | _, .ofState φ => φ.numStateQuants

/-- Backwards automaton cardinality of the body of a `HyperSchedFormula`. -/
private def HyperSchedFormula.bodyCard {AP : Type*} :
    ∀ {nSched : ℕ}, HyperSchedFormula AP nSched → ℕ
  | _, .forallSched φ => φ.bodyCard
  | _, .existsSched φ => φ.bodyCard
  | _, .ofState φ => φ.bodyCard

/-- Scale function `scale E R r = 3^r * (R * E)`. -/
private def efScale (E R : ℕ) : ℕ → ℕ
  | 0 => R * E
  | r + 1 => 3 * efScale E R r

private theorem efScale_dvd (E R r : ℕ) : E ∣ efScale E R r := by
  induction r with
  | zero => exact dvd_mul_left E R
  | succ r ih => exact dvd_mul_of_dvd_right ih 3

private theorem efScale_ge (E R r : ℕ) : R * E ≤ efScale E R r := by
  induction r with
  | zero => exact le_rfl
  | succ r ih => simp only [efScale]; omega

/-- Induction over `HyperStateFormula`: EF-related tuples satisfy the same formula. -/
private theorem ef_evalHyperState_iff {m p n₁ n₂ nSched nState : ℕ}
    (hm : 0 < m) (hp : 0 < p) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hpm : 2 * m + 2 ≤ p + 1)
    {N E R : ℕ} (hE : E = N.factorial) (hR : N + 2 ≤ R) (hN1 : 1 ≤ N)
    (φ : HyperStateFormula (Fin 5) nSched nState)
    (hcard : φ.bodyCard + 1 ≤ N)
    (x₁ : Fin nState → TwoChainState m p n₁) (x₂ : Fin nState → TwoChainState m p n₂)
    (hef : EFRel E (efScale E R φ.numStateQuants) x₁ x₂) :
    evalHyperStateOnDet (twoChainNext hm hn₁) twoChainLabel φ x₁ ↔
      evalHyperStateOnDet (twoChainNext hm hn₂) twoChainLabel φ x₂ := by
  have hEpos : 0 < E := by rw [hE]; exact Nat.factorial_pos N
  induction φ with
  | forallState _ φ ih =>
    simp only [evalHyperStateOnDet_forallState, HyperStateFormula.numStateQuants, efScale] at hef ⊢
    have hB_ge : E ≤ efScale E R φ.numStateQuants := by
      have h1 := efScale_ge E R φ.numStateQuants
      have h2 : E ≤ R * E := Nat.le_mul_of_pos_left E (by omega)
      exact le_trans h2 h1
    have hB2 : 2 ≤ efScale E R φ.numStateQuants := by
      have h1 := efScale_ge E R φ.numStateQuants
      have h2 : 3 ≤ R * E := by
        have : 3 ≤ R := by omega
        exact le_trans this (Nat.le_mul_of_pos_right R hEpos)
      omega
    constructor
    · intro h s₂
      obtain ⟨s₁, hef'⟩ := ef_extend hp hEpos (efScale_dvd E R φ.numStateQuants) hB_ge hB2
        (efRel_symm hef) s₂
      exact (ih hcard _ _ (efRel_symm hef')).1 (h s₁)
    · intro h s₁
      obtain ⟨s₂, hef'⟩ := ef_extend hp hEpos (efScale_dvd E R φ.numStateQuants) hB_ge hB2 hef s₁
      exact (ih hcard _ _ hef').2 (h s₂)
  | existsState _ φ ih =>
    simp only [evalHyperStateOnDet_existsState, HyperStateFormula.numStateQuants, efScale] at hef ⊢
    have hB_ge : E ≤ efScale E R φ.numStateQuants := by
      have h1 := efScale_ge E R φ.numStateQuants
      have h2 : E ≤ R * E := Nat.le_mul_of_pos_left E (by omega)
      exact le_trans h2 h1
    have hB2 : 2 ≤ efScale E R φ.numStateQuants := by
      have h1 := efScale_ge E R φ.numStateQuants
      have h2 : 3 ≤ R * E := by
        have : 3 ≤ R := by omega
        exact le_trans this (Nat.le_mul_of_pos_right R hEpos)
      omega
    constructor
    · rintro ⟨s₁, hs₁⟩
      obtain ⟨s₂, hef'⟩ := ef_extend hp hEpos (efScale_dvd E R φ.numStateQuants) hB_ge hB2 hef s₁
      exact ⟨s₂, (ih hcard _ _ hef').1 hs₁⟩
    · rintro ⟨s₂, hs₂⟩
      obtain ⟨s₁, hef'⟩ := ef_extend hp hEpos (efScale_dvd E R φ.numStateQuants) hB_ge hB2
        (efRel_symm hef) s₂
      exact ⟨s₁, (ih hcard _ _ (efRel_symm hef')).2 hs₂⟩
  | ofNQ φ =>
    simp only [evalHyperStateOnDet_ofNQ, HyperStateFormula.numStateQuants, efScale] at hef ⊢
    have hev := ef_evalNQ_eq hm hp hn₁ hn₂ hpm φ x₁ x₂ hcard hE hR hef
    rw [← (readNQ_evalNQ_all (AP := Fin 5) (l := _)).1 φ,
      ← (readNQ_evalNQ_all (AP := Fin 5) (l := _)).1 φ, hev]

end EFGame

/-! ### Strict Separation and Full Lemma 1 (`main.tex:995-1006`) -/

/-- **Strict expressiveness separation**: no HyperPCTL formula over `AP = Fin 5` is semantically
equivalent to the AHyperPCTL stutter-equivalence formula `stutterEquivFormula` across all finite
MDPs over `AP = Fin 5`, `Act = Unit`. -/
theorem not_exists_equiv_hyperPCTL_stutterEquiv :
    ¬ ∃ ψ : HyperPCTLFormula (Fin 5),
      ∀ (S : Type) [Fintype S] [Nonempty S] (M : MDP S (Fin 5) Unit),
        M.Satisfies stutterEquivFormula ↔ M.SatisfiesHyperPCTL ψ := by
  rintro ⟨ψ, hψ⟩
  let N := ψ.bodyCard + 1
  let E := N.factorial
  let R := N + 2
  let l := ψ.numStateQuants
  let m := efScale E R l
  let p := 2 * m + 5
  have hEpos : 0 < E := Nat.factorial_pos N
  have hm : 0 < m := by
    have h1 := efScale_ge E R l
    have h2 : 0 < R * E := Nat.mul_pos (by omega) hEpos
    omega
  have hp : 0 < p := by omega
  have hn₂ : 0 < m + E := by omega
  have hpm : 2 * m + 2 ≤ p + 1 := by omega
  -- `twoChainMDP m p m` satisfies `stutterEquivFormula`, while `twoChainMDP m p (m + E)` does not.
  have hsat1 : (twoChainMDP m p m hm hp hm).Satisfies stutterEquivFormula :=
    (twoChainMDP_satisfies_stutterEquiv_iff m p m hm hp hm).2 rfl
  have hnsat2 : ¬ (twoChainMDP m p (m + E) hm hp hn₂).Satisfies stutterEquivFormula := by
    rw [twoChainMDP_satisfies_stutterEquiv_iff]
    omega
  -- Yet `ψ` cannot distinguish `twoChainMDP m p m` from `twoChainMDP m p (m + E)`!
  have heq_hyper : (twoChainMDP m p m hm hp hm).SatisfiesHyperPCTL ψ ↔
      (twoChainMDP m p (m + E) hm hp hn₂).SatisfiesHyperPCTL ψ := by
    rw [twoChainMDP_satisfiesHyperPCTL_iff, twoChainMDP_satisfiesHyperPCTL_iff]
    suffices ∀ {nSched : ℕ} (χ : HyperSchedFormula (Fin 5) nSched),
        χ.numStateQuants = l → χ.bodyCard + 1 ≤ N →
        (evalHyperSchedOnDet (twoChainNext hm hm) twoChainLabel χ ↔
          evalHyperSchedOnDet (twoChainNext hm hn₂) twoChainLabel χ) from
      this ψ rfl le_rfl
    intro nSched χ hl hbc
    induction χ with
    | forallSched χ ih => exact ih hl hbc
    | existsSched χ ih => exact ih hl hbc
    | ofState χ =>
      simp only [evalHyperSchedOnDet_ofState]
      have hef0 : EFRel (m := m) (p := p) (n₁ := m) (n₂ := m + E) E (efScale E R χ.numStateQuants)
          Fin.elim0 Fin.elim0 := by
        rw [show χ.numStateQuants = l from hl]
        refine ⟨fun i => Fin.elim0 i, fun u v => ?_⟩
        have hm_dvd : E ∣ m := efScale_dvd E R l
        have hm_mod : m % E = 0 := Nat.mod_eq_zero_of_dvd hm_dvd
        have hmE_mod : (m + E) % E = 0 := by rw [Nat.add_mod_right, hm_mod]
        refine Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0) u <;>
          refine Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0) v
        · exact ⟨Iff.rfl, fun _ => gapEq_refl E m 0⟩
        · exact ⟨by simp [landmark], fun _ => by
            simp only [landmark, Fin.cases_zero, Fin.cases_succ, Nat.sub_zero]
            exact ⟨fun hlt => by omega, by rw [hm_mod, hmE_mod]⟩⟩
        · refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
          · simp only [landmark, Fin.cases_zero, Fin.cases_succ] at h; omega
          · simp only [landmark, Fin.cases_zero, Fin.cases_succ] at h; omega
          · simp only [landmark, Fin.cases_zero, Fin.cases_succ] at h; omega
        · exact ⟨by simp, fun _ => by
            simp only [landmark, Fin.cases_succ, Fin.cases_zero, Nat.sub_self]
            exact gapEq_refl E m 0⟩
      exact ef_evalHyperState_iff hm hp hm hn₂ hpm rfl le_rfl (by omega) χ hbc
        Fin.elim0 Fin.elim0 hef0
  have h1 := (hψ (TwoChainState m p m) (twoChainMDP m p m hm hp hm)).1 hsat1
  have h2 := (hψ (TwoChainState m p (m + E)) (twoChainMDP m p (m + E) hm hp hn₂)).2
    (heq_hyper.1 h1)
  exact hnsat2 h2

/-- **Lemma 1 (`main.tex:995-1006`)**: AHyperPCTL is strictly more expressive than HyperPCTL:
1. *(At least as expressive)* Every finite MDP `M` and HyperPCTL formula `φ` admits an MDP `M'`
   and an AHyperPCTL formula `φ'` such that `M ⊨_{HyperPCTL} φ ↔ M' ⊨_{AHyperPCTL} φ'`.
2. *(Strictly more expressive)* There exists a fixed AHyperPCTL formula `stutterEquivFormula`
   over `Fin 5` that no HyperPCTL formula over `Fin 5` can express on all finite MDPs. -/
theorem lemma_aHyperPCTL_strictly_more_expressive :
    (∀ (S AP Act : Type) [Fintype S] [Nonempty S] [Fintype Act] [Nonempty Act]
        (M : MDP S AP Act) (φ : HyperPCTLFormula AP),
      M.SatisfiesHyperPCTL φ ↔ M.bipartiteCover.Satisfies (translateHyperPCTL (S := S) φ)) ∧
    (¬ ∃ ψ : HyperPCTLFormula (Fin 5),
      ∀ (S : Type) [Fintype S] [Nonempty S] (M : MDP S (Fin 5) Unit),
        M.Satisfies stutterEquivFormula ↔ M.SatisfiesHyperPCTL ψ) :=
  ⟨fun _ _ _ _ _ _ _ M φ => hyperPCTL_iff_translate_aHyperPCTL M φ,
    not_exists_equiv_hyperPCTL_stutterEquiv⟩

end Papers.arxiv_2307_05282

end
