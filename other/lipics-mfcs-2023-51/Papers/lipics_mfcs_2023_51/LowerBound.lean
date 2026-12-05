module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös, Ziyi Guan, and Tiberiu Mosnoi,
   "Depth-3 Circuits for Inner Product", lipics-mfcs-2023-51, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2023.51. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2023_51.Defs
public import Papers.lipics_mfcs_2023_51.CoveringLP
public import Papers.lipics_mfcs_2023_51.Structure

public import Papers.lipics_mfcs_2023_51.LowerBoundBlocks
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower bound for depth-3 circuits computing inner product (Section 3)

This module proves the exponential lower bound `Σ₃^2(IP_n) ≥ (4 / 9) · (9 / 5)^n` (`n ≥ 1`):

* `pStar`: the optimal Bernoulli parameter `p* = 2 / 3`.
* `cnfProb_maxFormulaNand`, `cnfProb_maxFormulaColl`, `maxProbFormula_pStar` (**Eq. 4**):
  `Pr_{D_p}[φ_Nand^(n)] = (1 - p²)^n`, `Pr_{D_p}[φ_Coll^(n)] = (p² + (1 - p)²)^n`, and at
  `p* = 2 / 3`, `M_{p*}^(n) = (5 / 9)^n`.
* `prob_structuredFormula_le` (**Lemma 8**): every structured formula `ψ ∈ S_n` of width `k`
  satisfies `Pr_{D_{p*}}[ψ] ≤ M_{p*}^(k) = (5 / 9)^k`.
* `prob_consistent_le` (**Lemma 6**): every 2-CNF `φ ∈ Φ_n` consistent with `IP_n` or `¬IP_n`
  satisfies `Pr_{D_{p*}}[φ] ≤ M_{p*}^(n) = (5 / 9)^n`.
* `binomProb_ipFun`, `binomProb_ipFun_pStar_ge`: `Pr_{D_p}[IP_n = 1] = (1 - (1 - 2p²)^n) / 2`,
  which is at least `4 / 9` at `p* = 2 / 3` for every `n ≥ 1`.
* `sigmaThreeSize_ipFun_lower`: `(4 / 9) · (9 / 5)^n ≤ sigmaThreeSize 2 (ipFun n)` for `n ≥ 1`.
-/

@[expose] public section

namespace Papers.lipics_mfcs_2023_51

open Cslib Cslib.Logic.PL Cslib.BitString
open Finset

/-! ### 5. Lemma 8: Probability upper bound for every structured formula -/

private theorem width_le_of_template {n : ℕ} (t : StructuredTemplate n) : t.width ≤ n := by
  cases t with
  | nand hn => exact hn
  | matching _ _ hkn _ _ => exact hkn
  | ladder _ _ hkn _ _ _ _ _ _ _ _ => exact hkn

private theorem width_pos_of_template {n : ℕ} (t : StructuredTemplate n) : 1 ≤ t.width := by
  cases t with
  | nand _ => exact le_rfl
  | matching _ hk1 _ _ _ => exact hk1
  | ladder _ hk2 _ _ _ _ _ _ _ _ _ => exact le_trans (by decide : 1 ≤ 2) hk2

/-- Partition `Fin k ⊕ Fin k` into `k` matched pairs for any `PerfectMatching (Fin k ⊕ Fin k)`. -/
private noncomputable def matchingPairsEquiv {k : ℕ}
    (M : TauCeti.PerfectMatching (Fin k ⊕ Fin k)) :
    Fin k × Fin 2 ≃ Fin k ⊕ Fin k := by
  classical
  let idx : Fin k ⊕ Fin k → ℕ := Sum.elim (fun i => i.1) (fun i => k + i.1)
  have hidx_inj : Function.Injective idx := by
    intro a b hab
    rcases a with i | i <;> rcases b with j | j <;>
      simp only [idx, Sum.elim_inl, Sum.elim_inr] at hab
    · exact congrArg Sum.inl (Fin.ext hab)
    · omega
    · omega
    · exact congrArg Sum.inr (Fin.ext (by omega))
  let S : Finset (Fin k ⊕ Fin k) := univ.filter fun s => idx s < idx (M.val s)
  let T : Finset (Fin k ⊕ Fin k) := S.image M.val
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro s hs hT
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hT
    have h1 : idx (M.val t) < idx (M.val (M.val t)) := (mem_filter.1 hs).2
    have h2 : idx t < idx (M.val t) := (mem_filter.1 ht).2
    rw [M.apply_apply] at h1
    omega
  have hunion : S ∪ T = univ := by
    ext s
    simp only [mem_union, mem_univ, iff_true]
    have hne : idx s ≠ idx (M.val s) := fun h => M.apply_ne s (hidx_inj h).symm
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl (mem_filter.2 ⟨mem_univ _, hlt⟩)
    · refine Or.inr (mem_image.2 ⟨M.val s, mem_filter.2 ⟨mem_univ _, ?_⟩, M.apply_apply s⟩)
      rwa [M.apply_apply]
  have hScard : S.card = k := by
    have htot : (S ∪ T).card = 2 * k := by
      rw [hunion, card_univ, Fintype.card_sum, Fintype.card_fin]; omega
    rw [card_union_of_disjoint hdisj, card_image_of_injective _ M.val.injective] at htot
    omega
  let eS : Fin k ≃ S := (Fintype.equivFinOfCardEq (by simp [hScard])).symm
  refine
    { toFun := fun (i, b) => if b = 0 then (eS i).1 else M.val (eS i).1
      invFun := fun s =>
        if hs : s ∈ S then (eS.symm ⟨s, hs⟩, 0)
        else (eS.symm ⟨M.val s, by
          have hmem : s ∈ S ∪ T := hunion ▸ mem_univ s
          rcases mem_union.1 hmem with h1 | h2
          · exact absurd h1 hs
          · obtain ⟨t, ht, hts⟩ := mem_image.1 h2
            rw [← hts, M.apply_apply]; exact ht⟩, 1)
      left_inv := fun ⟨i, b⟩ => by
        fin_cases b
        · simp [(eS i).2]
        · have hnot : M.val (eS i).1 ∉ S := fun h =>
            Finset.disjoint_left.1 hdisj h (mem_image.2 ⟨(eS i).1, (eS i).2, rfl⟩)
          have h10 : (⟨1, Nat.one_lt_two⟩ : Fin 2) ≠ 0 := by decide
          dsimp only
          simp only [h10, ↓reduceIte, hnot, ↓reduceDIte]
          exact Prod.ext (by simp [M.apply_apply]) rfl
      right_inv := fun s => by
        by_cases hs : s ∈ S
        · simp [hs]
        · simp [hs, M.apply_apply] }

private theorem prod_fin_le_pow {m : ℕ} (f : Fin m → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hf0 : ∀ i, 0 ≤ f i) (hfc : ∀ i, f i ≤ c) :
    ∏ i : Fin m, f i ≤ c ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_succ, pow_succ']
    exact mul_le_mul (hfc 0) (ih _ (fun i => hf0 i.succ) (fun i => hfc i.succ))
      (Finset.prod_nonneg fun i _ => hf0 i.succ) hc

private theorem prob_matching_le {k : ℕ} (pol : Fin k ⊕ Fin k → Bool)
    (M : TauCeti.PerfectMatching (Fin k ⊕ Fin k)) :
    binomProb pStar (fun z : Fin k ⊕ Fin k → Bool =>
      ∀ s : Fin k ⊕ Fin k, (z s == pol s) = (z (M.val s) == pol (M.val s))) ≤
        (5 / 9 : ℝ) ^ k := by
  let e := matchingPairsEquiv M
  have hpair : ∀ i : Fin k, e (i, 1) = M.val (e (i, 0)) := by
    intro i; simp [e, matchingPairsEquiv]
  have hle :
      binomProb pStar (fun z : Fin k ⊕ Fin k → Bool =>
          ∀ s : Fin k ⊕ Fin k, (z s == pol s) = (z (M.val s) == pol (M.val s))) ≤
        binomProb pStar (fun z : Fin k × Fin 2 → Bool =>
          ∀ i : Fin k, (z (i, 0) == pol (e (i, 0))) = (z (i, 1) == pol (e (i, 1)))) := by
    rw [← binomProb_equiv pStar e]
    refine binomProb_mono pStar fun z hz i => ?_
    have h1 := hz (e (i, 0))
    simpa [hpair i] using h1
  refine hle.trans ?_
  rw [binomProb_fin_pairs pStar (fun i w => (w 0 == pol (e (i, 0))) = (w 1 == pol (e (i, 1))))]
  exact prod_fin_le_pow _ (by norm_num) (fun _ => binomProb_nonneg pStar _)
    (fun _ => block_eq2_pStar _ _)

/-- Rung-equivalence predicate on `Fin k ⊕ Fin k` for a ladder of width `k ≥ 2`. -/
private abbrev LadderRungs {k : ℕ} (pol : Fin k ⊕ Fin k → Bool) (z : Fin k ⊕ Fin k → Bool) :
    Prop :=
  ∀ r : Fin (k - 1),
    (z (Sum.inr ⟨r.1, by omega⟩) == pol (Sum.inr ⟨r.1, by omega⟩)) =
      (z (Sum.inl ⟨r.1 + 1, by omega⟩) == pol (Sum.inl ⟨r.1 + 1, by omega⟩))

/-- Helper: map a rung index `r : Fin (k - 1)` to its two vertices `(y_r, x_{r+1})`. -/
private def rungPair {k : ℕ} (r : Fin (k - 1)) (b : Fin 2) : Fin k ⊕ Fin k :=
  if b = 0 then Sum.inr ⟨r.1, by omega⟩ else Sum.inl ⟨r.1 + 1, by omega⟩

/-- Partition `Fin k ⊕ Fin k` into `{x_0, y_{k-1}}` and the `k - 1` rungs `Fin (k - 1) × Fin 2`. -/
private def ladderSplitEnds {k : ℕ} (hk : 2 ≤ k) :
    Fin 2 ⊕ (Fin (k - 1) × Fin 2) ≃ Fin k ⊕ Fin k where
  toFun s := match s with
    | Sum.inl b => if b = 0 then Sum.inl ⟨0, by omega⟩ else Sum.inr ⟨k - 1, by omega⟩
    | Sum.inr (r, b) => rungPair r b
  invFun v := match v with
    | Sum.inl i =>
      if h : i.1 = 0 then Sum.inl 0 else Sum.inr (⟨i.1 - 1, by omega⟩, 1)
    | Sum.inr i =>
      if h : i.1 = k - 1 then Sum.inl 1 else Sum.inr (⟨i.1, by omega⟩, 0)
  left_inv s := by
    rcases s with b | ⟨r, b⟩
    · fin_cases b <;> simp
    · fin_cases b
      · have hne : r.1 ≠ k - 1 := by omega
        simp [rungPair, hne]
      · simp [rungPair]
  right_inv v := by
    rcases v with i | i
    · by_cases h : i.1 = 0
      · simp [h, Fin.ext_iff]
      · have h10 : (1 : Fin 2) ≠ 0 := by decide
        simp only [h, ↓reduceDIte, rungPair, h10, ↓reduceIte]
        exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
    · by_cases h : i.1 = k - 1
      · simp [h, Fin.ext_iff]
      · simp only [h, ↓reduceDIte, rungPair, ↓reduceIte]

/-- Partition `Fin k ⊕ Fin k` into one distinguished rung `r₀` together with `{x_0, y_{k-1}}`
(forming `Fin 4`) and the remaining `k - 2` rungs (`Fin (k - 2) × Fin 2`). -/
private noncomputable def ladderSplit4 {k : ℕ} (hk : 2 ≤ k) (r₀ : Fin (k - 1)) :
    Fin 4 ⊕ (Fin (k - 2) × Fin 2) ≃ Fin k ⊕ Fin k := by
  classical
  let R : Finset (Fin (k - 1)) := univ.erase r₀
  have hRcard : R.card = k - 2 := by
    rw [card_erase_of_mem (mem_univ r₀), card_univ, Fintype.card_fin]; omega
  let eR : Fin (k - 2) ≃ R := (Fintype.equivFinOfCardEq (by simp [hRcard])).symm
  let eMid : Fin 4 ⊕ (Fin (k - 2) × Fin 2) ≃ Fin 2 ⊕ (Fin (k - 1) × Fin 2) :=
    { toFun := fun s => match s with
        | Sum.inl j =>
          match j.1 with
          | 0 => Sum.inl 0
          | 1 => Sum.inl 1
          | 2 => Sum.inr (r₀, 0)
          | _ => Sum.inr (r₀, 1)
        | Sum.inr (i, b) => Sum.inr ((eR i).1, b)
      invFun := fun s => match s with
        | Sum.inl b => if b = 0 then Sum.inl 0 else Sum.inl 1
        | Sum.inr (r, b) =>
          if hr : r = r₀ then if b = 0 then Sum.inl 2 else Sum.inl 3
          else Sum.inr (eR.symm ⟨r, mem_erase.2 ⟨hr, mem_univ r⟩⟩, b)
      left_inv := fun s => by
        rcases s with j | ⟨i, b⟩
        · fin_cases j <;> simp
        · have hne : (eR i).1 ≠ r₀ := (mem_erase.1 (eR i).2).1
          simp [hne]
      right_inv := fun s => by
        rcases s with b | ⟨r, b⟩
        · fin_cases b <;> simp
        · by_cases hr : r = r₀
          · subst hr; fin_cases b <;> simp
          · simp [hr] }
  exact eMid.trans (ladderSplitEnds hk)

/-- Partition `Fin k ⊕ Fin k` (`k ≥ 3`) into two distinct rungs `r₁ ≠ r₂` paired with `x_0` and
`y_{k-1}` (`(Fin 3 ⊕ Fin 3)`) and the remaining `k - 3` rungs (`Fin (k - 3) × Fin 2`). -/
private noncomputable def ladderSplit33 {k : ℕ} (hk : 3 ≤ k) (r₁ r₂ : Fin (k - 1))
    (hne : r₁ ≠ r₂) :
    (Fin 3 ⊕ Fin 3) ⊕ (Fin (k - 3) × Fin 2) ≃ Fin k ⊕ Fin k := by
  classical
  let R : Finset (Fin (k - 1)) := (univ.erase r₁).erase r₂
  have hRcard : R.card = k - 3 := by
    have hmem : r₂ ∈ univ.erase r₁ := mem_erase.2 ⟨hne.symm, mem_univ r₂⟩
    rw [card_erase_of_mem hmem, card_erase_of_mem (mem_univ r₁), card_univ, Fintype.card_fin]
    omega
  let eR : Fin (k - 3) ≃ R := (Fintype.equivFinOfCardEq (by simp [hRcard])).symm
  let eMid : (Fin 3 ⊕ Fin 3) ⊕ (Fin (k - 3) × Fin 2) ≃ Fin 2 ⊕ (Fin (k - 1) × Fin 2) :=
    { toFun := fun s => match s with
        | Sum.inl (Sum.inl j) =>
          match j.1 with
          | 0 => Sum.inl 0
          | 1 => Sum.inr (r₁, 0)
          | _ => Sum.inr (r₁, 1)
        | Sum.inl (Sum.inr j) =>
          match j.1 with
          | 0 => Sum.inl 1
          | 1 => Sum.inr (r₂, 0)
          | _ => Sum.inr (r₂, 1)
        | Sum.inr (i, b) => Sum.inr ((eR i).1, b)
      invFun := fun s => match s with
        | Sum.inl b => if b = 0 then Sum.inl (Sum.inl 0) else Sum.inl (Sum.inr 0)
        | Sum.inr (r, b) =>
          if h1 : r = r₁ then Sum.inl (Sum.inl (if b = 0 then 1 else 2))
          else if h2 : r = r₂ then Sum.inl (Sum.inr (if b = 0 then 1 else 2))
          else Sum.inr (eR.symm ⟨r, mem_erase.2 ⟨h2, mem_erase.2 ⟨h1, mem_univ r⟩⟩⟩, b)
      left_inv := fun s => by
        rcases s with (j | j) | ⟨i, b⟩
        · fin_cases j <;> simp
        · fin_cases j <;> simp [hne.symm]
        · have h2 : (eR i).1 ≠ r₂ := (mem_erase.1 (eR i).2).1
          have h1 : (eR i).1 ≠ r₁ := (mem_erase.1 (mem_erase.1 (eR i).2).2).1
          simp [h1, h2]
      right_inv := fun s => by
        rcases s with b | ⟨r, b⟩
        · fin_cases b <;> simp
        · by_cases h1 : r = r₁
          · subst h1; fin_cases b <;> simp
          · by_cases h2 : r = r₂
            · subst h2; fin_cases b <;> simp [h1]
            · simp [h1, h2] }
  exact eMid.trans (ladderSplitEnds (by omega : 2 ≤ k))

private theorem prob_remaining_rungs_le {k m : ℕ} (pol : Fin k ⊕ Fin k → Bool)
    (f : Fin m → Fin (k - 1)) :
    binomProb pStar (fun z : Fin m × Fin 2 → Bool =>
      ∀ i : Fin m, (z (i, 0) == pol (rungPair (f i) 0)) =
        (z (i, 1) == pol (rungPair (f i) 1))) ≤ (5 / 9 : ℝ) ^ m := by
  rw [binomProb_fin_pairs pStar
    (fun i w => (w 0 == pol (rungPair (f i) 0)) = (w 1 == pol (rungPair (f i) 1)))]
  exact prod_fin_le_pow _ (by norm_num) (fun _ => binomProb_nonneg pStar _)
    (fun _ => block_eq2_pStar _ _)

/-- Classify any vertex in `Fin k ⊕ Fin k` as `x_0`, `y_{k-1}`, or in a rung `r : Fin (k-1)`. -/
private theorem mem_ends_or_rung {k : ℕ} (hk : 2 ≤ k) (s : Fin k ⊕ Fin k) :
    s = Sum.inl ⟨0, by omega⟩ ∨ s = Sum.inr ⟨k - 1, by omega⟩ ∨
      ∃ r : Fin (k - 1), s = rungPair r 0 ∨ s = rungPair r 1 := by
  rcases s with i | i
  · by_cases h : i.1 = 0
    · exact Or.inl (congrArg Sum.inl (Fin.ext h))
    · right; right
      refine ⟨⟨i.1 - 1, by omega⟩, Or.inr ?_⟩
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [rungPair, h10, ↓reduceIte]
      exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
  · by_cases h : i.1 = k - 1
    · exact Or.inr (Or.inl (congrArg Sum.inr (Fin.ext h)))
    · right; right
      refine ⟨⟨i.1, by omega⟩, Or.inl ?_⟩
      simp [rungPair]

/-- Factored 3+3+remaining-rungs probability bound for ladders of width `k ≥ 3`. -/
private theorem prob_split33_le {k : ℕ} (hk3 : 3 ≤ k) (pol : Fin k ⊕ Fin k → Bool)
    (e : (Fin 3 ⊕ Fin 3) ⊕ (Fin (k - 3) × Fin 2) ≃ Fin k ⊕ Fin k)
    (f : Fin (k - 3) → Fin (k - 1))
    (P₁L P₁R : (Fin 3 → Bool) → Prop) [DecidablePred P₁L] [DecidablePred P₁R]
    (Q : (Fin k ⊕ Fin k → Bool) → Prop) [DecidablePred Q]
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (h1 : binomProb pStar P₁L ≤ c₁)
    (h2 : binomProb pStar P₁R ≤ c₂) (h12 : c₁ * c₂ ≤ (5 / 9 : ℝ) ^ 3)
    (himp : ∀ z, Q z →
      P₁L (fun j => z (e (Sum.inl (Sum.inl j)))) ∧
        P₁R (fun j => z (e (Sum.inl (Sum.inr j)))) ∧
        ∀ i : Fin (k - 3),
          (z (e (Sum.inr (i, 0))) == pol (rungPair (f i) 0)) =
            (z (e (Sum.inr (i, 1))) == pol (rungPair (f i) 1))) :
    binomProb pStar Q ≤ (5 / 9 : ℝ) ^ k := by
  let P₁ : (Fin 3 ⊕ Fin 3 → Bool) → Prop := fun w => P₁L (w ∘ Sum.inl) ∧ P₁R (w ∘ Sum.inr)
  let P₂ : (Fin (k - 3) × Fin 2 → Bool) → Prop := fun w =>
    ∀ i : Fin (k - 3), (w (i, 0) == pol (rungPair (f i) 0)) =
      (w (i, 1) == pol (rungPair (f i) 1))
  have hle : binomProb pStar Q ≤
      binomProb pStar (fun z : (Fin 3 ⊕ Fin 3) ⊕ (Fin (k - 3) × Fin 2) → Bool =>
        P₁ (z ∘ Sum.inl) ∧ P₂ (z ∘ Sum.inr)) := by
    rw [← binomProb_equiv pStar e]
    refine binomProb_mono pStar fun z hz => ?_
    obtain ⟨hL, hR, hrest⟩ := himp z hz
    exact ⟨⟨hL, hR⟩, hrest⟩
  refine hle.trans ?_
  rw [binomProb_sum_and pStar P₁ P₂, binomProb_sum_and pStar P₁L P₁R]
  have h3 := prob_remaining_rungs_le pol f
  have hc12 : 0 ≤ c₁ * c₂ := mul_nonneg hc₁ ((binomProb_nonneg pStar P₁R).trans h2)
  calc _ ≤ (c₁ * c₂) * (5 / 9 : ℝ) ^ (k - 3) :=
        mul_le_mul (mul_le_mul h1 h2 (binomProb_nonneg pStar _) hc₁) h3
          (binomProb_nonneg pStar _) hc12
    _ ≤ (5 / 9 : ℝ) ^ 3 * (5 / 9 : ℝ) ^ (k - 3) :=
        mul_le_mul_of_nonneg_right h12 (by positivity)
    _ = (5 / 9 : ℝ) ^ k := by rw [← pow_add, show 3 + (k - 3) = k by omega]

/-- Bound for a `BB` ladder of width `k ≥ 2`. -/
private theorem prob_ladder_BB_le {k : ℕ} (hk : 2 ≤ k) (pol : Fin k ⊕ Fin k → Bool)
    (lTerm : Fin k ⊕ Fin k) (hlNe : lTerm ≠ Sum.inl ⟨0, by omega⟩)
    (rTerm : Fin k ⊕ Fin k) (hrNe : rTerm ≠ Sum.inr ⟨k - 1, by omega⟩) :
    binomProb pStar (fun z : Fin k ⊕ Fin k → Bool =>
      LadderRungs pol z ∧
        (z (Sum.inl ⟨0, by omega⟩) == pol (Sum.inl ⟨0, by omega⟩)) =
          (z lTerm == pol lTerm) ∧
        (z (Sum.inr ⟨k - 1, by omega⟩) == pol (Sum.inr ⟨k - 1, by omega⟩)) =
          (z rTerm == pol rTerm)) ≤ (5 / 9 : ℝ) ^ k := by
  let x0 : Fin k ⊕ Fin k := Sum.inl ⟨0, by omega⟩
  let yk : Fin k ⊕ Fin k := Sum.inr ⟨k - 1, by omega⟩
  -- Case 1: `lTerm = yk` or `rTerm = x0` => `x0` and `yk` are equivalent, giving `k` disjoint pairs
  by_cases hcross : lTerm = yk ∨ rTerm = x0
  · let P₁ : (Fin 2 → Bool) → Prop := fun w => (w 0 == pol x0) = (w 1 == pol yk)
    let P₂ : (Fin (k - 1) × Fin 2 → Bool) → Prop := fun w =>
      ∀ r : Fin (k - 1), (w (r, 0) == pol (rungPair r 0)) = (w (r, 1) == pol (rungPair r 1))
    have hle :
        binomProb pStar (fun z : Fin k ⊕ Fin k → Bool =>
            LadderRungs pol z ∧ (z x0 == pol x0) = (z lTerm == pol lTerm) ∧
              (z yk == pol yk) = (z rTerm == pol rTerm)) ≤
          binomProb pStar (fun z : Fin 2 ⊕ (Fin (k - 1) × Fin 2) → Bool =>
            P₁ (z ∘ Sum.inl) ∧ P₂ (z ∘ Sum.inr)) := by
      rw [← binomProb_equiv pStar (ladderSplitEnds hk)]
      refine binomProb_mono pStar fun z ⟨hrungs, hl, hr⟩ => ?_
      refine ⟨?_, fun r => by simpa [ladderSplitEnds, rungPair] using hrungs r⟩
      rcases hcross with rfl | rfl
      · simpa [P₁, ladderSplitEnds, x0, yk] using hl
      · simpa [P₁, ladderSplitEnds, x0, yk] using hr.symm
    refine hle.trans ?_
    rw [binomProb_sum_and pStar P₁ P₂]
    have h1 := block_eq2_pStar (pol x0) (pol yk)
    have h2 := prob_remaining_rungs_le pol (id : Fin (k - 1) → Fin (k - 1))
    have hmul : (5 / 9 : ℝ) * (5 / 9 : ℝ) ^ (k - 1) = (5 / 9 : ℝ) ^ k := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    calc _ ≤ (5 / 9 : ℝ) * (5 / 9 : ℝ) ^ (k - 1) :=
          mul_le_mul h1 h2 (binomProb_nonneg pStar _) (by norm_num)
      _ = (5 / 9 : ℝ) ^ k := hmul
  -- Case 2: both `lTerm` and `rTerm` lie in rungs `rL, rR : Fin (k - 1)`
  push Not at hcross
  obtain ⟨rL, hrL⟩ : ∃ r : Fin (k - 1), lTerm = rungPair r 0 ∨ lTerm = rungPair r 1 := by
    rcases mem_ends_or_rung hk lTerm with h | h | h
    · exact absurd h hlNe
    · exact absurd h hcross.1
    · exact h
  obtain ⟨rR, hrR⟩ : ∃ r : Fin (k - 1), rTerm = rungPair r 0 ∨ rTerm = rungPair r 1 := by
    rcases mem_ends_or_rung hk rTerm with h | h | h
    · exact absurd h hcross.2
    · exact absurd h hrNe
    · exact h
  by_cases hsame : rL = rR
  · -- Subcase 2a: same rung `rL = rR` -> 4-equiv block `{x0, yk, y_{rL}, x_{rL+1}}` + `k - 2` pairs
    subst hsame
    let e := ladderSplit4 hk rL
    have he0 : e (Sum.inl 0) = x0 := rfl
    have he1 : e (Sum.inl 1) = yk := rfl
    have he2 : e (Sum.inl 2) = rungPair rL 0 := rfl
    have he3 : e (Sum.inl 3) = rungPair rL 1 := rfl
    have heR : ∀ i : Fin (k - 2), ∃ r : Fin (k - 1),
        e (Sum.inr (i, 0)) = rungPair r 0 ∧ e (Sum.inr (i, 1)) = rungPair r 1 := by
      intro i
      classical
      let R : Finset (Fin (k - 1)) := univ.erase rL
      have hRcard : R.card = k - 2 := by
        rw [card_erase_of_mem (mem_univ rL), card_univ, Fintype.card_fin]; omega
      let eR : Fin (k - 2) ≃ R := (Fintype.equivFinOfCardEq (by simp [hRcard])).symm
      exact ⟨(eR i).1, rfl, rfl⟩
    choose f hf0 hf1 using heR
    let P₁ : (Fin 4 → Bool) → Prop := fun w =>
      (w 0 == pol x0) = (w 1 == pol yk) ∧
        (w 1 == pol yk) = (w 2 == pol (rungPair rL 0)) ∧
        (w 2 == pol (rungPair rL 0)) = (w 3 == pol (rungPair rL 1))
    let P₂ : (Fin (k - 2) × Fin 2 → Bool) → Prop := fun w =>
      ∀ i : Fin (k - 2), (w (i, 0) == pol (rungPair (f i) 0)) =
        (w (i, 1) == pol (rungPair (f i) 1))
    have hle :
        binomProb pStar (fun z : Fin k ⊕ Fin k → Bool =>
            LadderRungs pol z ∧ (z x0 == pol x0) = (z lTerm == pol lTerm) ∧
              (z yk == pol yk) = (z rTerm == pol rTerm)) ≤
          binomProb pStar (fun z : Fin 4 ⊕ (Fin (k - 2) × Fin 2) → Bool =>
            P₁ (z ∘ Sum.inl) ∧ P₂ (z ∘ Sum.inr)) := by
      rw [← binomProb_equiv pStar e]
      refine binomProb_mono pStar fun z ⟨hrungs, hl, hr⟩ => ?_
      have hr0 : (z (rungPair rL 0) == pol (rungPair rL 0)) =
          (z (rungPair rL 1) == pol (rungPair rL 1)) := by
        simpa [rungPair] using hrungs rL
      have hl' : (z x0 == pol x0) = (z (rungPair rL 0) == pol (rungPair rL 0)) := by
        rcases hrL with rfl | rfl
        · exact hl
        · exact hl.trans hr0.symm
      have hr' : (z yk == pol yk) = (z (rungPair rL 0) == pol (rungPair rL 0)) := by
        rcases hrR with rfl | rfl
        · exact hr
        · exact hr.trans hr0.symm
      refine ⟨⟨?_, ?_, ?_⟩, fun i => ?_⟩
      · simpa [he0, he1] using hl'.trans hr'.symm
      · simpa [he1, he2] using hr'
      · simpa [he2, he3] using hr0
      · have hri := hrungs (f i)
        simpa [hf0 i, hf1 i, rungPair] using hri
    refine hle.trans ?_
    rw [binomProb_sum_and pStar P₁ P₂]
    have h1 := block_eq4_pStar (pol x0) (pol yk) (pol (rungPair rL 0)) (pol (rungPair rL 1))
    have h2 := prob_remaining_rungs_le pol f
    have hmul : (25 / 81 : ℝ) * (5 / 9 : ℝ) ^ (k - 2) = (5 / 9 : ℝ) ^ k := by
      have : (25 / 81 : ℝ) = (5 / 9 : ℝ) ^ 2 := by norm_num
      rw [this, ← pow_add, show 2 + (k - 2) = k by omega]
    calc _ ≤ (25 / 81 : ℝ) * (5 / 9 : ℝ) ^ (k - 2) :=
          mul_le_mul h1 h2 (binomProb_nonneg pStar _) (by norm_num)
      _ = (5 / 9 : ℝ) ^ k := hmul
  · -- Subcase 2b: distinct rungs `rL ≠ rR` (so `k ≥ 3`) -> two 3-equiv blocks + `k - 3` pairs
    have hk3 : 3 ≤ k := by
      by_contra hlt
      exact hsame (Fin.ext (by omega))
    let e := ladderSplit33 hk3 rL rR hsame
    have heR : ∀ i : Fin (k - 3), ∃ r : Fin (k - 1),
        e (Sum.inr (i, 0)) = rungPair r 0 ∧ e (Sum.inr (i, 1)) = rungPair r 1 := by
      intro i
      classical
      let R : Finset (Fin (k - 1)) := (univ.erase rL).erase rR
      have hRcard : R.card = k - 3 := by
        have hmem : rR ∈ univ.erase rL := mem_erase.2 ⟨Ne.symm hsame, mem_univ rR⟩
        rw [card_erase_of_mem hmem, card_erase_of_mem (mem_univ rL), card_univ, Fintype.card_fin]
        omega
      let eR : Fin (k - 3) ≃ R := (Fintype.equivFinOfCardEq (by simp [hRcard])).symm
      exact ⟨(eR i).1, rfl, rfl⟩
    choose f hf0 hf1 using heR
    let P₁L : (Fin 3 → Bool) → Prop := fun w =>
      (w 0 == pol x0) = (w 1 == pol (rungPair rL 0)) ∧
        (w 1 == pol (rungPair rL 0)) = (w 2 == pol (rungPair rL 1))
    let P₁R : (Fin 3 → Bool) → Prop := fun w =>
      (w 0 == pol yk) = (w 1 == pol (rungPair rR 0)) ∧
        (w 1 == pol (rungPair rR 0)) = (w 2 == pol (rungPair rR 1))
    refine prob_split33_le hk3 pol e f P₁L P₁R _ (by norm_num)
      (block_eq3_pStar (pol x0) (pol (rungPair rL 0)) (pol (rungPair rL 1)))
      (block_eq3_pStar (pol yk) (pol (rungPair rR 0)) (pol (rungPair rR 1)))
      (by norm_num) fun z ⟨hrungs, hl, hr⟩ => ?_
    have hrL0 : (z (rungPair rL 0) == pol (rungPair rL 0)) =
        (z (rungPair rL 1) == pol (rungPair rL 1)) := by simpa [rungPair] using hrungs rL
    have hrR0 : (z (rungPair rR 0) == pol (rungPair rR 0)) =
        (z (rungPair rR 1) == pol (rungPair rR 1)) := by simpa [rungPair] using hrungs rR
    have hl' : (z x0 == pol x0) = (z (rungPair rL 0) == pol (rungPair rL 0)) := by
      rcases hrL with rfl | rfl
      · exact hl
      · exact hl.trans hrL0.symm
    have hr' : (z yk == pol yk) = (z (rungPair rR 0) == pol (rungPair rR 0)) := by
      rcases hrR with rfl | rfl
      · exact hr
      · exact hr.trans hrR0.symm
    refine ⟨⟨hl', hrL0⟩, ⟨hr', hrR0⟩, fun i => ?_⟩
    simpa [hf0 i, hf1 i, rungPair] using hrungs (f i)

/-- Bound for a `PP` ladder of width `k ≥ 2`. -/
private theorem prob_ladder_PP_le {k : ℕ} (hk : 2 ≤ k) (pol : Fin k ⊕ Fin k → Bool) :
    binomProb pStar (fun z : Fin k ⊕ Fin k → Bool =>
      LadderRungs pol z ∧
        (z (Sum.inr ⟨0, by omega⟩) = true → z (Sum.inl ⟨0, by omega⟩) = true) ∧
        (z (Sum.inl ⟨k - 1, by omega⟩) = true → z (Sum.inr ⟨k - 1, by omega⟩) = true)) ≤
        (5 / 9 : ℝ) ^ k := by
  by_cases hk2 : k = 2
  · subst hk2
    let e : Fin 4 ≃ Fin 2 ⊕ Fin 2 :=
      { toFun := fun j => match j.1 with
          | 0 => Sum.inl 0
          | 1 => Sum.inr 0
          | 2 => Sum.inl 1
          | _ => Sum.inr 1
        invFun := fun s => match s with
          | Sum.inl i => if i = 0 then 0 else 2
          | Sum.inr i => if i = 0 then 1 else 3
        left_inv := fun j => by fin_cases j <;> rfl
        right_inv := fun s => by rcases s with i | i <;> fin_cases i <;> rfl }
    have hle :
        binomProb pStar (fun z : Fin 2 ⊕ Fin 2 → Bool =>
            LadderRungs pol z ∧
              (z (Sum.inr ⟨0, by omega⟩) = true → z (Sum.inl ⟨0, by omega⟩) = true) ∧
              (z (Sum.inl ⟨1, by omega⟩) = true → z (Sum.inr ⟨1, by omega⟩) = true)) ≤
          binomProb pStar (fun z : Fin 4 → Bool =>
            (z 1 = true → z 0 = true) ∧ (z 2 = true → z 3 = true) ∧
              (z 1 == pol (Sum.inr 0)) = (z 2 == pol (Sum.inl 1))) := by
      rw [← binomProb_equiv pStar e]
      refine binomProb_mono pStar fun z ⟨hrungs, hl, hr⟩ => ?_
      exact ⟨hl, hr, hrungs 0⟩
    refine hle.trans ?_
    have h1 := block_pp4_pStar (pol (Sum.inr 0)) (pol (Sum.inl 1))
    linarith [show (5 / 9 : ℝ) ^ 2 = 25 / 81 by norm_num]
  · have hk3 : 3 ≤ k := by omega
    let r0 : Fin (k - 1) := ⟨0, by omega⟩
    let rLast : Fin (k - 1) := ⟨k - 2, by omega⟩
    have hne : r0 ≠ rLast := by
      intro h; have := congrArg Fin.val h; dsimp [r0, rLast] at this; omega
    let e := ladderSplit33 hk3 r0 rLast hne
    have heR : ∀ i : Fin (k - 3), ∃ r : Fin (k - 1),
        e (Sum.inr (i, 0)) = rungPair r 0 ∧ e (Sum.inr (i, 1)) = rungPair r 1 := by
      intro i
      classical
      let R : Finset (Fin (k - 1)) := (univ.erase r0).erase rLast
      have hRcard : R.card = k - 3 := by
        have hmem : rLast ∈ univ.erase r0 := mem_erase.2 ⟨hne.symm, mem_univ rLast⟩
        rw [card_erase_of_mem hmem, card_erase_of_mem (mem_univ r0), card_univ, Fintype.card_fin]
        omega
      let eR : Fin (k - 3) ≃ R := (Fintype.equivFinOfCardEq (by simp [hRcard])).symm
      exact ⟨(eR i).1, rfl, rfl⟩
    choose f hf0 hf1 using heR
    -- Reorder `(Fin 3)` indices so `z 0` is the antecedent of the positive implication
    let swapL : Fin 3 ≃ Fin 3 := Equiv.swap 0 1
    let swapR : Fin 3 ≃ Fin 3 :=
      { toFun := fun j => match j.1 with | 0 => 2 | 1 => 0 | _ => 1
        invFun := fun j => match j.1 with | 0 => 1 | 1 => 2 | _ => 0
        left_inv := fun j => by fin_cases j <;> rfl
        right_inv := fun j => by fin_cases j <;> rfl }
    let e' : (Fin 3 ⊕ Fin 3) ⊕ (Fin (k - 3) × Fin 2) ≃ Fin k ⊕ Fin k :=
      (Equiv.sumCongr (Equiv.sumCongr swapL swapR) (Equiv.refl _)).trans e
    let P₁L : (Fin 3 → Bool) → Prop := fun w =>
      (w 0 = true → w 1 = true) ∧
        (w 0 == pol (rungPair r0 0)) = (w 2 == pol (rungPair r0 1))
    let P₁R : (Fin 3 → Bool) → Prop := fun w =>
      (w 0 = true → w 1 = true) ∧
        (w 0 == pol (rungPair rLast 1)) = (w 2 == pol (rungPair rLast 0))
    refine prob_split33_le hk3 pol e' f P₁L P₁R _ (by norm_num)
      (block_pos3_pStar (pol (rungPair r0 0)) (pol (rungPair r0 1)))
      (block_pos3_pStar (pol (rungPair rLast 1)) (pol (rungPair rLast 0)))
      (by norm_num) fun z ⟨hrungs, hl, hr⟩ => ?_
    have heL0 : e' (Sum.inl (Sum.inl 0)) = rungPair r0 0 := rfl
    have heL1 : e' (Sum.inl (Sum.inl 1)) = Sum.inl ⟨0, by omega⟩ := rfl
    have heL2 : e' (Sum.inl (Sum.inl 2)) = rungPair r0 1 := rfl
    have heR0 : e' (Sum.inl (Sum.inr 0)) = rungPair rLast 1 := rfl
    have heR1 : e' (Sum.inl (Sum.inr 1)) = Sum.inr ⟨k - 1, by omega⟩ := rfl
    have heR2 : e' (Sum.inl (Sum.inr 2)) = rungPair rLast 0 := rfl
    have hr0_eq := hrungs r0
    have hrL_eq := hrungs rLast
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, fun i => ?_⟩
    · simpa [heL0, heL1, rungPair, r0] using hl
    · simpa [heL0, heL2, rungPair, r0] using hr0_eq
    · have hIdx : (⟨rLast.1 + 1, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ :=
        Fin.ext (by simp [rLast]; omega)
      simpa [heR0, heR1, rungPair, hIdx] using hr
    · simpa [heR0, heR2, rungPair] using hrL_eq.symm
    · simpa [e', hf0 i, hf1 i, rungPair] using hrungs (f i)

/-- Bound for a `BP` ladder of width `k ≥ 2`. -/
private theorem prob_ladder_BP_le {k : ℕ} (hk : 2 ≤ k) (pol : Fin k ⊕ Fin k → Bool)
    (lTerm : Fin k ⊕ Fin k) (hlNe : lTerm ≠ Sum.inl ⟨0, by omega⟩) :
    binomProb pStar (fun z : Fin k ⊕ Fin k → Bool =>
      LadderRungs pol z ∧
        (z (Sum.inl ⟨0, by omega⟩) == pol (Sum.inl ⟨0, by omega⟩)) =
          (z lTerm == pol lTerm) ∧
        (z (Sum.inl ⟨k - 1, by omega⟩) = true → z (Sum.inr ⟨k - 1, by omega⟩) = true)) ≤
        (5 / 9 : ℝ) ^ k := by
  let x0 : Fin k ⊕ Fin k := Sum.inl ⟨0, by omega⟩
  let yk : Fin k ⊕ Fin k := Sum.inr ⟨k - 1, by omega⟩
  let rLast : Fin (k - 1) := ⟨k - 2, by omega⟩
  have hxk_eq : rungPair rLast 1 = Sum.inl ⟨k - 1, by omega⟩ := by
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [rungPair, h10, ↓reduceIte]
    exact congrArg Sum.inl (Fin.ext (by simp [rLast]; omega))
  -- Case 1: `lTerm = yk` -> `block_bp4_end` on `{x0, yk, x_{k-1}, y_{k-2}}` + `k - 2` rungs
  by_cases hly : lTerm = yk
  · subst hly
    let perm4 : Fin 4 ≃ Fin 4 := Equiv.swap 2 3
    let e := (Equiv.sumCongr perm4 (Equiv.refl _)).trans (ladderSplit4 hk rLast)
    have heR : ∀ i : Fin (k - 2), ∃ r : Fin (k - 1),
        e (Sum.inr (i, 0)) = rungPair r 0 ∧ e (Sum.inr (i, 1)) = rungPair r 1 := by
      intro i
      classical
      let R : Finset (Fin (k - 1)) := univ.erase rLast
      have hRcard : R.card = k - 2 := by
        rw [card_erase_of_mem (mem_univ rLast), card_univ, Fintype.card_fin]; omega
      let eR : Fin (k - 2) ≃ R := (Fintype.equivFinOfCardEq (by simp [hRcard])).symm
      exact ⟨(eR i).1, rfl, rfl⟩
    choose f hf0 hf1 using heR
    let P₁ : (Fin 4 → Bool) → Prop := fun w =>
      (w 0 == pol x0) = (w 1 == pol yk) ∧
        (w 2 == pol (rungPair rLast 1)) = (w 3 == pol (rungPair rLast 0)) ∧
        (w 2 = true → w 1 = true)
    let P₂ : (Fin (k - 2) × Fin 2 → Bool) → Prop := fun w =>
      ∀ i : Fin (k - 2), (w (i, 0) == pol (rungPair (f i) 0)) =
        (w (i, 1) == pol (rungPair (f i) 1))
    have hle :
        binomProb pStar (fun z : Fin k ⊕ Fin k → Bool =>
            LadderRungs pol z ∧ (z x0 == pol x0) = (z yk == pol yk) ∧
              (z (Sum.inl ⟨k - 1, by omega⟩) = true → z yk = true)) ≤
          binomProb pStar (fun z : Fin 4 ⊕ (Fin (k - 2) × Fin 2) → Bool =>
            P₁ (z ∘ Sum.inl) ∧ P₂ (z ∘ Sum.inr)) := by
      rw [← binomProb_equiv pStar e]
      refine binomProb_mono pStar fun z ⟨hrungs, hl, hr⟩ => ?_
      have he0 : e (Sum.inl 0) = x0 := rfl
      have he1 : e (Sum.inl 1) = yk := rfl
      have he2 : e (Sum.inl 2) = rungPair rLast 1 := rfl
      have he3 : e (Sum.inl 3) = rungPair rLast 0 := rfl
      refine ⟨⟨?_, ?_, ?_⟩, fun i => ?_⟩
      · simpa [he0, he1] using hl
      · simpa [he2, he3, rungPair] using (hrungs rLast).symm
      · simpa [he1, he2, hxk_eq] using hr
      · dsimp only [Function.comp_apply]; rw [hf0 i, hf1 i]; simpa [rungPair] using hrungs (f i)
    refine hle.trans ?_
    rw [binomProb_sum_and pStar P₁ P₂]
    have h1 := block_bp4_end_pStar (pol x0) (pol (rungPair rLast 0))
      (pol (rungPair rLast 1)) (pol yk)
    have h2 := prob_remaining_rungs_le pol f
    have hmul : (25 / 81 : ℝ) * (5 / 9 : ℝ) ^ (k - 2) = (5 / 9 : ℝ) ^ k := by
      have : (25 / 81 : ℝ) = (5 / 9 : ℝ) ^ 2 := by norm_num
      rw [this, ← pow_add, show 2 + (k - 2) = k by omega]
    calc _ ≤ (25 / 81 : ℝ) * (5 / 9 : ℝ) ^ (k - 2) :=
          mul_le_mul h1 h2 (binomProb_nonneg pStar _) (by norm_num)
      _ = (5 / 9 : ℝ) ^ k := hmul
  -- Case 2: `lTerm` lies in some rung `rL : Fin (k - 1)`
  obtain ⟨rL, hrL⟩ : ∃ r : Fin (k - 1), lTerm = rungPair r 0 ∨ lTerm = rungPair r 1 := by
    rcases mem_ends_or_rung hk lTerm with h | h | h
    · exact absurd h hlNe
    · exact absurd h hly
    · exact h
  by_cases hlast : rL = rLast
  · -- Subcase 2a: `rL = rLast` -> `block_bp4_rung` on 4-block + `k - 2` rungs
    subst hlast
    let perm4 : Fin 4 ≃ Fin 4 :=
      { toFun := fun j => match j.1 with | 0 => 0 | 1 => 2 | 2 => 3 | _ => 1
        invFun := fun j => match j.1 with | 0 => 0 | 1 => 3 | 2 => 1 | _ => 2
        left_inv := fun j => by fin_cases j <;> rfl
        right_inv := fun j => by fin_cases j <;> rfl }
    let e := (Equiv.sumCongr perm4 (Equiv.refl _)).trans (ladderSplit4 hk rLast)
    have heR : ∀ i : Fin (k - 2), ∃ r : Fin (k - 1),
        e (Sum.inr (i, 0)) = rungPair r 0 ∧ e (Sum.inr (i, 1)) = rungPair r 1 := by
      intro i
      classical
      let R : Finset (Fin (k - 1)) := univ.erase rLast
      have hRcard : R.card = k - 2 := by
        rw [card_erase_of_mem (mem_univ rLast), card_univ, Fintype.card_fin]; omega
      let eR : Fin (k - 2) ≃ R := (Fintype.equivFinOfCardEq (by simp [hRcard])).symm
      exact ⟨(eR i).1, rfl, rfl⟩
    choose f hf0 hf1 using heR
    let P₁ : (Fin 4 → Bool) → Prop := fun w =>
      (w 0 == pol x0) = (w 2 == pol (rungPair rLast 1)) ∧
        (w 1 == pol (rungPair rLast 0)) = (w 2 == pol (rungPair rLast 1)) ∧
        (w 2 = true → w 3 = true)
    let P₂ : (Fin (k - 2) × Fin 2 → Bool) → Prop := fun w =>
      ∀ i : Fin (k - 2), (w (i, 0) == pol (rungPair (f i) 0)) =
        (w (i, 1) == pol (rungPair (f i) 1))
    have hle :
        binomProb pStar (fun z : Fin k ⊕ Fin k → Bool =>
            LadderRungs pol z ∧ (z x0 == pol x0) = (z lTerm == pol lTerm) ∧
              (z (Sum.inl ⟨k - 1, by omega⟩) = true → z yk = true)) ≤
          binomProb pStar (fun z : Fin 4 ⊕ (Fin (k - 2) × Fin 2) → Bool =>
            P₁ (z ∘ Sum.inl) ∧ P₂ (z ∘ Sum.inr)) := by
      rw [← binomProb_equiv pStar e]
      refine binomProb_mono pStar fun z ⟨hrungs, hl, hr⟩ => ?_
      have he0 : e (Sum.inl 0) = x0 := rfl
      have he1 : e (Sum.inl 1) = rungPair rLast 0 := rfl
      have he2 : e (Sum.inl 2) = rungPair rLast 1 := rfl
      have he3 : e (Sum.inl 3) = yk := rfl
      have hrLast : (z (rungPair rLast 0) == pol (rungPair rLast 0)) =
          (z (rungPair rLast 1) == pol (rungPair rLast 1)) := by
        simpa [rungPair] using hrungs rLast
      have hl' : (z x0 == pol x0) = (z (rungPair rLast 1) == pol (rungPair rLast 1)) := by
        rcases hrL with rfl | rfl
        · exact hl.trans hrLast
        · exact hl
      refine ⟨⟨?_, ?_, ?_⟩, fun i => ?_⟩
      · simpa [he0, he2] using hl'
      · simpa [he1, he2] using hrLast
      · simpa [he2, he3, hxk_eq] using hr
      · dsimp only [Function.comp_apply]; rw [hf0 i, hf1 i]; simpa [rungPair] using hrungs (f i)
    refine hle.trans ?_
    rw [binomProb_sum_and pStar P₁ P₂]
    have h1 := block_bp4_rung_pStar (pol x0) (pol (rungPair rLast 0))
      (pol (rungPair rLast 1)) (pol (rungPair rLast 1))
    have h2 := prob_remaining_rungs_le pol f
    have hmul : (25 / 81 : ℝ) * (5 / 9 : ℝ) ^ (k - 2) = (5 / 9 : ℝ) ^ k := by
      have : (25 / 81 : ℝ) = (5 / 9 : ℝ) ^ 2 := by norm_num
      rw [this, ← pow_add, show 2 + (k - 2) = k by omega]
    calc _ ≤ (25 / 81 : ℝ) * (5 / 9 : ℝ) ^ (k - 2) :=
          mul_le_mul h1 h2 (binomProb_nonneg pStar _) (by norm_num)
      _ = (5 / 9 : ℝ) ^ k := hmul
  · -- Subcase 2b: `rL ≠ rLast` (so `k ≥ 3`) -> 3-equiv + `block_pos3` + `k - 3` rungs
    have hk3 : 3 ≤ k := by
      by_contra hlt
      exact hlast (Fin.ext (by omega))
    let swapR : Fin 3 ≃ Fin 3 :=
      { toFun := fun j => match j.1 with | 0 => 2 | 1 => 0 | _ => 1
        invFun := fun j => match j.1 with | 0 => 1 | 1 => 2 | _ => 0
        left_inv := fun j => by fin_cases j <;> rfl
        right_inv := fun j => by fin_cases j <;> rfl }
    let e := (Equiv.sumCongr (Equiv.sumCongr (Equiv.refl _) swapR) (Equiv.refl _)).trans
      (ladderSplit33 hk3 rL rLast hlast)
    have heR : ∀ i : Fin (k - 3), ∃ r : Fin (k - 1),
        e (Sum.inr (i, 0)) = rungPair r 0 ∧ e (Sum.inr (i, 1)) = rungPair r 1 := by
      intro i
      classical
      let R : Finset (Fin (k - 1)) := (univ.erase rL).erase rLast
      have hRcard : R.card = k - 3 := by
        have hmem : rLast ∈ univ.erase rL := mem_erase.2 ⟨Ne.symm hlast, mem_univ rLast⟩
        rw [card_erase_of_mem hmem, card_erase_of_mem (mem_univ rL), card_univ, Fintype.card_fin]
        omega
      let eR : Fin (k - 3) ≃ R := (Fintype.equivFinOfCardEq (by simp [hRcard])).symm
      exact ⟨(eR i).1, rfl, rfl⟩
    choose f hf0 hf1 using heR
    let P₁L : (Fin 3 → Bool) → Prop := fun w =>
      (w 0 == pol x0) = (w 1 == pol (rungPair rL 0)) ∧
        (w 1 == pol (rungPair rL 0)) = (w 2 == pol (rungPair rL 1))
    let P₁R : (Fin 3 → Bool) → Prop := fun w =>
      (w 0 = true → w 1 = true) ∧
        (w 0 == pol (rungPair rLast 1)) = (w 2 == pol (rungPair rLast 0))
    refine prob_split33_le hk3 pol e f P₁L P₁R _ (by norm_num)
      (block_eq3_pStar (pol x0) (pol (rungPair rL 0)) (pol (rungPair rL 1)))
      (block_pos3_pStar (pol (rungPair rLast 1)) (pol (rungPair rLast 0)))
      (by norm_num) fun z ⟨hrungs, hl, hr⟩ => ?_
    have heL0 : e (Sum.inl (Sum.inl 0)) = x0 := rfl
    have heL1 : e (Sum.inl (Sum.inl 1)) = rungPair rL 0 := rfl
    have heL2 : e (Sum.inl (Sum.inl 2)) = rungPair rL 1 := rfl
    have heR0 : e (Sum.inl (Sum.inr 0)) = rungPair rLast 1 := rfl
    have heR1 : e (Sum.inl (Sum.inr 1)) = yk := rfl
    have heR2 : e (Sum.inl (Sum.inr 2)) = rungPair rLast 0 := rfl
    have hrL0 : (z (rungPair rL 0) == pol (rungPair rL 0)) =
        (z (rungPair rL 1) == pol (rungPair rL 1)) := by simpa [rungPair] using hrungs rL
    have hl' : (z x0 == pol x0) = (z (rungPair rL 0) == pol (rungPair rL 0)) := by
      rcases hrL with rfl | rfl
      · exact hl
      · exact hl.trans hrL0.symm
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, fun i => ?_⟩
    · simpa [heL0, heL1] using hl'
    · simpa [heL1, heL2] using hrL0
    · simpa [heR0, heR1, hxk_eq] using hr
    · simpa [heR0, heR2, rungPair] using (hrungs rLast).symm
    · rw [hf0 i, hf1 i]; simpa [rungPair] using hrungs (f i)

/-- Bound for a `PB` ladder of width `k ≥ 2`, by reversing coordinates and swapping `x ↔ y`. -/
private theorem prob_ladder_PB_le {k : ℕ} (hk : 2 ≤ k) (pol : Fin k ⊕ Fin k → Bool)
    (rTerm : Fin k ⊕ Fin k) (hrNe : rTerm ≠ Sum.inr ⟨k - 1, by omega⟩) :
    binomProb pStar (fun z : Fin k ⊕ Fin k → Bool =>
      LadderRungs pol z ∧
        (z (Sum.inr ⟨0, by omega⟩) = true → z (Sum.inl ⟨0, by omega⟩) = true) ∧
        (z (Sum.inr ⟨k - 1, by omega⟩) == pol (Sum.inr ⟨k - 1, by omega⟩)) =
          (z rTerm == pol rTerm)) ≤ (5 / 9 : ℝ) ^ k := by
  let rev : Fin k ⊕ Fin k ≃ Fin k ⊕ Fin k :=
    { toFun := fun s => match s with
        | Sum.inl i => Sum.inr ⟨k - 1 - i.1, by omega⟩
        | Sum.inr i => Sum.inl ⟨k - 1 - i.1, by omega⟩
      invFun := fun s => match s with
        | Sum.inl i => Sum.inr ⟨k - 1 - i.1, by omega⟩
        | Sum.inr i => Sum.inl ⟨k - 1 - i.1, by omega⟩
      left_inv := fun s => by
        rcases s with i | i <;> simp only [Sum.inl.injEq, Sum.inr.injEq, Fin.ext_iff] <;> omega
      right_inv := fun s => by
        rcases s with i | i <;> simp only [Sum.inl.injEq, Sum.inr.injEq, Fin.ext_iff] <;> omega }
  let pol' : Fin k ⊕ Fin k → Bool := pol ∘ rev
  let lTerm' : Fin k ⊕ Fin k := rev rTerm
  have hlNe' : lTerm' ≠ Sum.inl ⟨0, by omega⟩ := by
    intro h
    apply hrNe
    have h1 := congrArg rev h
    have hinv : rev lTerm' = rTerm := rev.left_inv rTerm
    rw [hinv] at h1
    simpa [rev] using h1
  have hle :
      binomProb pStar (fun z : Fin k ⊕ Fin k → Bool =>
          LadderRungs pol z ∧
            (z (Sum.inr ⟨0, by omega⟩) = true → z (Sum.inl ⟨0, by omega⟩) = true) ∧
            (z (Sum.inr ⟨k - 1, by omega⟩) == pol (Sum.inr ⟨k - 1, by omega⟩)) =
              (z rTerm == pol rTerm)) ≤
        binomProb pStar (fun z : Fin k ⊕ Fin k → Bool =>
          LadderRungs pol' z ∧
            (z (Sum.inl ⟨0, by omega⟩) == pol' (Sum.inl ⟨0, by omega⟩)) =
              (z lTerm' == pol' lTerm') ∧
            (z (Sum.inl ⟨k - 1, by omega⟩) = true → z (Sum.inr ⟨k - 1, by omega⟩) = true)) := by
    rw [← binomProb_equiv pStar rev]
    have hrev_inv : ∀ s : Fin k ⊕ Fin k, rev (rev s) = s := rev.left_inv
    refine binomProb_mono pStar fun z ⟨hrungs, hl, hr⟩ => ?_
    refine ⟨fun r => ?_, ?_, ?_⟩
    · have hr' := hrungs ⟨k - 2 - r.1, by omega⟩
      have h1 : rev (Sum.inr ⟨r.1, by omega⟩) = Sum.inl ⟨(k - 2 - r.1) + 1, by omega⟩ := by
        simp only [rev, Equiv.coe_fn_mk, Sum.inl.injEq, Fin.ext_iff]; omega
      have h2 : rev (Sum.inl ⟨r.1 + 1, by omega⟩) = Sum.inr ⟨k - 2 - r.1, by omega⟩ := by
        simp only [rev, Equiv.coe_fn_mk, Sum.inr.injEq, Fin.ext_iff]; omega
      have h1' : rev (Sum.inl ⟨(k - 2 - r.1) + 1, by omega⟩) = Sum.inr ⟨r.1, by omega⟩ := by
        rw [← h1]; exact hrev_inv _
      have h2' : rev (Sum.inr ⟨k - 2 - r.1, by omega⟩) = Sum.inl ⟨r.1 + 1, by omega⟩ := by
        rw [← h2]; exact hrev_inv _
      dsimp only [Function.comp_apply] at hr'
      dsimp only [pol', Function.comp_apply]
      rw [h1, h2]
      rw [h1', h2'] at hr'
      exact hr'.symm
    · have hrev0 : rev (Sum.inl ⟨0, by omega⟩) = Sum.inr ⟨k - 1, by omega⟩ := by
        simp [rev]
      have hrev0' : rev (Sum.inr ⟨k - 1, by omega⟩) = Sum.inl ⟨0, by omega⟩ := by
        rw [← hrev0]; exact hrev_inv _
      have hrevL : rev lTerm' = rTerm := hrev_inv rTerm
      dsimp only [Function.comp_apply] at hr
      dsimp only [pol', Function.comp_apply]
      rw [hrev0, hrevL]
      rw [hrev0'] at hr
      exact hr
    · have ha : rev (Sum.inl ⟨k - 1, by omega⟩) = Sum.inr ⟨0, by omega⟩ := by
        simp [rev]
      have hb : rev (Sum.inr ⟨k - 1, by omega⟩) = Sum.inl ⟨0, by omega⟩ := by
        simp [rev]
      have ha' : rev (Sum.inr ⟨0, by omega⟩) = Sum.inl ⟨k - 1, by omega⟩ := by
        rw [← ha]; exact hrev_inv _
      have hb' : rev (Sum.inl ⟨0, by omega⟩) = Sum.inr ⟨k - 1, by omega⟩ := by
        rw [← hb]; exact hrev_inv _
      dsimp only [Function.comp_apply] at hl
      rw [ha', hb'] at hl
      exact hl
  exact hle.trans (prob_ladder_BP_le hk pol' lTerm' hlNe')

/-- **Lemma 8**: every structured formula `ψ ∈ S_n` of width `k` satisfies
`Pr_{D_{p*}}[ψ] ≤ M_{p*}^(k) = (5 / 9)^k`. -/
theorem prob_structuredFormula_le {n : ℕ} (ψ : StructuredFormula n) :
    cnfProb pStar ψ.toCNF ≤ maxProbFormula pStar ψ.template.width := by
  rcases ψ with ⟨g, t⟩
  dsimp only
  rw [StructuredFormula.toCNF_eq_relabel, cnfProb_relabel, maxProbFormula_pStar]
  cases t with
  | nand hn =>
    rw [cnfProb_template_eq_left pStar (.nand hn) hn]
    dsimp only [StructuredTemplate.width_nand, StructuredTemplate.toCNF_nand]
    let e : Fin 2 ≃ Fin 1 ⊕ Fin 1 :=
      { toFun := fun b => if b = 0 then Sum.inl 0 else Sum.inr 0
        invFun := fun s => match s with | Sum.inl _ => 0 | Sum.inr _ => 1
        left_inv := fun b => by fin_cases b <;> rfl
        right_inv := fun s => by rcases s with i | i <;> fin_cases i <;> rfl }
    have hcongr :
        binomProb pStar (fun zL : Fin 1 ⊕ Fin 1 → Bool =>
            CNF.eval (joinCoords hn zL (fun _ => false))
              [[(Fin.castAdd n ⟨0, hn⟩, false), (Fin.natAdd n ⟨0, hn⟩, false)]] = true) =
          binomProb pStar (fun z : Fin 2 → Bool => z 0 = false ∨ z 1 = false) := by
      rw [← binomProb_equiv pStar e]
      refine binomProb_congr pStar fun zL => ?_
      rw [CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_cons, Clause.eval_nil,
        Literal.eval, Literal.eval]
      have h1 := joinCoords_castAdd_lt hn zL (fun _ => false) (0 : Fin 1)
      have h2 := joinCoords_natAdd_lt hn zL (fun _ => false) (0 : Fin 1)
      dsimp only [Fin.val_zero] at h1 h2
      rw [h1, h2]
      simp [e]
    exact hcongr.le.trans (by rw [block_nand2]; simp [pStar_val]; norm_num)
  | matching k hk1 hkn' pol M =>
    rw [cnfProb_template_eq_left pStar (.matching k hk1 hkn' pol M) hkn']
    dsimp only [StructuredTemplate.width_matching, StructuredTemplate.toCNF_matching]
    refine (binomProb_mono pStar fun zL hzL => ?_).trans (prob_matching_le pol M)
    rw [CNF.eval_flatMap_eq_true_iff] at hzL
    intro s
    rcases s with i | i
    · have hi := hzL i (List.mem_finRange i)
      rw [CNF.eval_append, Bool.and_eq_true, joinCoords_eval_equivCNF] at hi
      exact hi.1
    · have hi := hzL i (List.mem_finRange i)
      rw [CNF.eval_append, Bool.and_eq_true, joinCoords_eval_equivCNF,
        joinCoords_eval_equivCNF] at hi
      exact hi.2
  | ladder k hk2 hkn' L R xPol yPol lTerm hlNe rTerm hrNe =>
    rw [cnfProb_template_eq_left pStar
      (.ladder k hk2 hkn' L R xPol yPol lTerm hlNe rTerm hrNe) hkn']
    dsimp only [StructuredTemplate.width_ladder]
    rw [StructuredTemplate.toCNF_ladder]
    let pol : Fin k ⊕ Fin k → Bool := Sum.elim xPol yPol
    have extract_rungs (zL : Fin k ⊕ Fin k → Bool)
        (h : CNF.eval (joinCoords hkn' zL (fun _ => false))
            ((List.finRange (k - 1)).flatMap fun i =>
              equivCNF (templateLit hkn' pol (Sum.inr ⟨i.1, by omega⟩))
                (templateLit hkn' pol (Sum.inl ⟨i.1 + 1, by omega⟩))) = true) :
        LadderRungs pol zL := by
      rw [CNF.eval_flatMap_eq_true_iff] at h
      intro r
      exact (joinCoords_eval_equivCNF hkn' pol zL (fun _ => false) _ _).1
        (h r (List.mem_finRange r))
    have extract_posL (zL : Fin k ⊕ Fin k → Bool)
        (h : CNF.eval (joinCoords hkn' zL (fun _ => false))
            [[(Fin.natAdd n ⟨0, by omega⟩, false), (Fin.castAdd n ⟨0, by omega⟩, true)]] = true) :
        zL (Sum.inr ⟨0, by omega⟩) = true → zL (Sum.inl ⟨0, by omega⟩) = true := by
      rw [CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_cons, Clause.eval_nil,
        Literal.eval, Literal.eval] at h
      have h1 := joinCoords_castAdd_lt hkn' zL (fun _ => false) ⟨0, by omega⟩
      have h2 := joinCoords_natAdd_lt hkn' zL (fun _ => false) ⟨0, by omega⟩
      rw [h1, h2] at h
      intro hy; rw [hy] at h; simpa using h
    have extract_posR (zL : Fin k ⊕ Fin k → Bool)
        (h : CNF.eval (joinCoords hkn' zL (fun _ => false))
            [[(Fin.castAdd n ⟨k - 1, by omega⟩, false),
              (Fin.natAdd n ⟨k - 1, by omega⟩, true)]] = true) :
        zL (Sum.inl ⟨k - 1, by omega⟩) = true → zL (Sum.inr ⟨k - 1, by omega⟩) = true := by
      rw [CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_cons, Clause.eval_nil,
        Literal.eval, Literal.eval] at h
      have h1 := joinCoords_castAdd_lt hkn' zL (fun _ => false) ⟨k - 1, by omega⟩
      have h2 := joinCoords_natAdd_lt hkn' zL (fun _ => false) ⟨k - 1, by omega⟩
      rw [h1, h2] at h
      intro hx; rw [hx] at h; simpa using h
    cases L <;> cases R
    · refine (binomProb_mono pStar fun zL hzL => ?_).trans
        (prob_ladder_BB_le hk2 pol lTerm hlNe rTerm hrNe)
      rw [CNF.eval_append, CNF.eval_append, Bool.and_eq_true, Bool.and_eq_true] at hzL
      exact ⟨extract_rungs zL hzL.1.1,
        (joinCoords_eval_equivCNF hkn' pol zL (fun _ => false) _ _).1 hzL.1.2,
        (joinCoords_eval_equivCNF hkn' pol zL (fun _ => false) _ _).1 hzL.2⟩
    · refine (binomProb_mono pStar fun zL hzL => ?_).trans
        (prob_ladder_BP_le hk2 pol lTerm hlNe)
      rw [CNF.eval_append, CNF.eval_append, Bool.and_eq_true, Bool.and_eq_true] at hzL
      exact ⟨extract_rungs zL hzL.1.1,
        (joinCoords_eval_equivCNF hkn' pol zL (fun _ => false) _ _).1 hzL.1.2,
        extract_posR zL hzL.2⟩
    · refine (binomProb_mono pStar fun zL hzL => ?_).trans
        (prob_ladder_PB_le hk2 pol rTerm hrNe)
      rw [CNF.eval_append, CNF.eval_append, Bool.and_eq_true, Bool.and_eq_true] at hzL
      exact ⟨extract_rungs zL hzL.1.1, extract_posL zL hzL.1.2,
        (joinCoords_eval_equivCNF hkn' pol zL (fun _ => false) _ _).1 hzL.2⟩
    · refine (binomProb_mono pStar fun zL hzL => ?_).trans (prob_ladder_PP_le hk2 pol)
      rw [CNF.eval_append, CNF.eval_append, Bool.and_eq_true, Bool.and_eq_true] at hzL
      exact ⟨extract_rungs zL hzL.1.1, extract_posL zL hzL.1.2, extract_posR zL hzL.2⟩

/-! ### 6. Lemma 6 and exponential lower bound for `Σ₃^2(IP_n)` -/

/-- **Lemma 6**: every 2-CNF `φ ∈ Φ_n` consistent with `IP_n` or `¬IP_n` satisfies
`Pr_{D_{p*}}[φ] ≤ M_{p*}^(n) = (5 / 9)^n`. -/
theorem prob_consistent_le (n : ℕ) :
    ∀ {φ : CNF (Fin (n + n))}, ConsistentSigned2CNF n φ →
      cnfProb pStar φ ≤ maxProbFormula pStar n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro φ hφ
    rw [maxProbFormula_pStar]
    by_cases hn0 : n = 0
    · subst hn0
      rw [pow_zero, cnfProb_eq_binomProb]
      exact (binomProb_mono pStar (Q := fun _ => True) fun _ _ => trivial).trans_eq
        (binomProb_true pStar)
    · have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
      by_cases hsat : φ.Satisfiable
      · obtain ⟨ψ, hψ⟩ := structure_lemma hn hφ hsat
        let g := ψ.sym
        let t := ψ.template
        let φ' : CNF (Fin (n + n)) := φ.relabel g.toPerm.symm
        have hφ' : ConsistentSigned2CNF n φ' := hφ.relabel_toPerm_symm g
        have hent' : Entails φ' t.toCNF := by
          intro z hz
          rw [CNF.eval_relabel] at hz
          have h1 := hψ (z ∘ g.toPerm.symm) hz
          rw [StructuredFormula.toCNF_eq_relabel, CNF.eval_relabel] at h1
          have hcomp : (z ∘ g.toPerm.symm) ∘ g.toPerm = z := by
            funext v; simp
          rwa [hcomp] at h1
        have hprob_eq : cnfProb pStar φ = cnfProb pStar φ' :=
          (cnfProb_relabel pStar g.toPerm.symm φ).symm
        rw [hprob_eq]
        let k := t.width
        have hk1 : 1 ≤ k := width_pos_of_template t
        have hkn : k ≤ n := width_le_of_template t
        have hlt : n - k < n := by omega
        -- Factor `cnfProb pStar φ'` across `splitCoordsEquiv hkn`
        rw [cnfProb_eq_binomProb, ← binomProb_equiv pStar (splitCoordsEquiv hkn)]
        let ePair : ((Fin k ⊕ Fin k) ⊕ Fin ((n - k) + (n - k)) → Bool) ≃
            (Fin k ⊕ Fin k → Bool) × BitString ((n - k) + (n - k)) :=
          Equiv.sumArrowEquivProdArrow _ _ Bool
        have hfactor :
            binomProb pStar (fun z : (Fin k ⊕ Fin k) ⊕ Fin ((n - k) + (n - k)) → Bool =>
                φ'.eval (z ∘ splitCoordsEquiv hkn) = true) =
              ∑ zL : Fin k ⊕ Fin k → Bool,
                binomWeight pStar zL * cnfProb pStar (restrictLeft hkn φ' zL) := by
          rw [binomProb_eq_sum]
          let gPair : (Fin k ⊕ Fin k → Bool) × BitString ((n - k) + (n - k)) → ℝ := fun p =>
            if φ'.eval (joinCoords hkn p.1 p.2) = true then
              binomWeight pStar p.1 * binomWeight pStar p.2
            else 0
          refine (Fintype.sum_equiv ePair _ gPair fun z => ?_).trans ?_
          · have hcomp : z ∘ splitCoordsEquiv hkn =
                joinCoords hkn (z ∘ Sum.inl) (z ∘ Sum.inr) := by
              funext v
              dsimp only [joinCoords_eq_comp, Function.comp_apply]
              cases splitCoordsEquiv hkn v <;> rfl
            have hw : binomWeight pStar z =
                binomWeight pStar (z ∘ Sum.inl) * binomWeight pStar (z ∘ Sum.inr) := by
              rw [binomWeight_eq_prod, binomWeight_eq_prod, binomWeight_eq_prod,
                Fintype.prod_sum_type]; rfl
            change (if φ'.eval (z ∘ splitCoordsEquiv hkn) = true then
                binomWeight pStar z else 0) = gPair (z ∘ Sum.inl, z ∘ Sum.inr)
            rw [hcomp, hw]
          · rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun zL _ => ?_
            rw [cnfProb_eq_binomProb, binomProb_eq_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun zR _ => ?_
            rw [eval_restrictLeft]
            dsimp only [gPair]
            by_cases h : φ'.eval (joinCoords hkn zL zR) = true <;> simp [h]
        rw [hfactor]
        have hterm : ∀ zL : Fin k ⊕ Fin k → Bool,
            binomWeight pStar zL * cnfProb pStar (restrictLeft hkn φ' zL) ≤
              (if t.toCNF.eval (joinCoords hkn zL (fun _ => false)) = true then
                binomWeight pStar zL else 0) * (5 / 9 : ℝ) ^ (n - k) := by
          intro zL
          by_cases htL : t.toCNF.eval (joinCoords hkn zL (fun _ => false)) = true
          · simp only [htL, ↓reduceIte]
            have hih := ih (n - k) hlt (consistentSigned2CNF_restrictLeft hkn hφ' zL)
            rw [maxProbFormula_pStar] at hih
            exact mul_le_mul_of_nonneg_left hih (binomWeight_nonneg pStar zL)
          · simp only [htL, Bool.false_eq_true, ↓reduceIte, zero_mul]
            have hzero : cnfProb pStar (restrictLeft hkn φ' zL) = 0 := by
              rw [cnfProb_eq_binomProb, binomProb_eq_sum]
              refine Finset.sum_eq_zero fun zR _ => ?_
              have hfalse : (restrictLeft hkn φ' zL).eval zR ≠ true := by
                intro htr
                rw [eval_restrictLeft] at htr
                have h1 := hent' (joinCoords hkn zL zR) htr
                rw [eval_template_joinCoords_indep t hkn zL zR (fun _ => false)] at h1
                exact htL h1
              simp [hfalse]
            rw [hzero, mul_zero]
        have hsum_le :
            ∑ zL : Fin k ⊕ Fin k → Bool,
                binomWeight pStar zL * cnfProb pStar (restrictLeft hkn φ' zL) ≤
              cnfProb pStar t.toCNF * (5 / 9 : ℝ) ^ (n - k) := by
          calc _ ≤ ∑ zL : Fin k ⊕ Fin k → Bool,
                (if t.toCNF.eval (joinCoords hkn zL (fun _ => false)) = true then
                  binomWeight pStar zL else 0) * (5 / 9 : ℝ) ^ (n - k) :=
                Finset.sum_le_sum fun zL _ => hterm zL
            _ = (∑ zL : Fin k ⊕ Fin k → Bool,
                if t.toCNF.eval (joinCoords hkn zL (fun _ => false)) = true then
                  binomWeight pStar zL else 0) * (5 / 9 : ℝ) ^ (n - k) := by
                rw [Finset.sum_mul]
            _ = cnfProb pStar t.toCNF * (5 / 9 : ℝ) ^ (n - k) := by
                rw [cnfProb_template_eq_left pStar t hkn, binomProb_eq_sum]
        have ht_le : cnfProb pStar t.toCNF ≤ (5 / 9 : ℝ) ^ k := by
          have h8 := prob_structuredFormula_le ψ
          rw [StructuredFormula.toCNF_eq_relabel, cnfProb_relabel, maxProbFormula_pStar] at h8
          exact h8
        calc _ ≤ cnfProb pStar t.toCNF * (5 / 9 : ℝ) ^ (n - k) := hsum_le
          _ ≤ (5 / 9 : ℝ) ^ k * (5 / 9 : ℝ) ^ (n - k) :=
              mul_le_mul_of_nonneg_right ht_le (by positivity)
          _ = (5 / 9 : ℝ) ^ n := by rw [← pow_add, Nat.add_sub_of_le hkn]
      · -- Unsatisfiable `φ` has probability `0 ≤ (5 / 9)^n`
        have hzero : cnfProb pStar φ = 0 := by
          rw [cnfProb_eq_binomProb, binomProb_eq_sum]
          refine Finset.sum_eq_zero fun z _ => ?_
          have hne : φ.eval z ≠ true := fun h => hsat ⟨z, h⟩
          simp [hne]
        rw [hzero]
        positivity

/-- Exact probability `Pr_{D_p}[IP_n(X, Y) = 1] = (1 - (1 - 2p²)^n) / 2`. -/
theorem binomProb_ipFun (p : unitInterval) (n : ℕ) :
    binomProb p (fun z : BitString (n + n) => ipFun n z = true) =
      (1 - (1 - 2 * (p : ℝ) ^ 2) ^ n) / 2 := by
  induction n with
  | zero =>
    have h0 : ∀ z : BitString (0 + 0), ipFun 0 z = false := fun z => by
      simp [ipFun_eq_dotProduct, dotProduct]; rfl
    rw [binomProb_congr p (Q := fun _ => False) (fun z => by simp [h0 z]), binomProb_false]
    norm_num
  | succ n ih =>
    have h1n : 1 ≤ n + 1 := Nat.succ_pos n
    let e := splitCoordsEquiv (n := n + 1) (k := 1) h1n
    let e1 : (Fin 1 ⊕ Fin 1) ⊕ Fin ((n + 1 - 1) + (n + 1 - 1)) ≃ Fin 2 ⊕ Fin (n + n) :=
      Equiv.sumCongr
        { toFun := fun s => match s with | Sum.inl _ => 0 | Sum.inr _ => 1
          invFun := fun b => if b = 0 then Sum.inl 0 else Sum.inr 0
          left_inv := fun s => by rcases s with i | i <;> fin_cases i <;> rfl
          right_inv := fun b => by fin_cases b <;> rfl }
        (finCongr (by omega))
    let eAll : Fin ((n + 1) + (n + 1)) ≃ Fin 2 ⊕ Fin (n + n) := e.trans e1
    let Ptt : (Fin 2 → Bool) → Prop := fun w => w 0 = true ∧ w 1 = true
    let Pnand : (Fin 2 → Bool) → Prop := fun w => w 0 = false ∨ w 1 = false
    let Pip : (Fin (n + n) → Bool) → Prop := fun w => ipFun n w = true
    have hstep :
        binomProb p (fun z : BitString ((n + 1) + (n + 1)) => ipFun (n + 1) z = true) =
          binomProb p (fun z : Fin 2 ⊕ Fin (n + n) → Bool =>
            Ptt (z ∘ Sum.inl) ∧ ¬ Pip (z ∘ Sum.inr)) +
          binomProb p (fun z : Fin 2 ⊕ Fin (n + n) → Bool =>
            Pnand (z ∘ Sum.inl) ∧ Pip (z ∘ Sum.inr)) := by
      rw [← binomProb_equiv p eAll]
      rw [binomProb_eq_sum, binomProb_eq_sum, binomProb_eq_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hjoin : z ∘ eAll =
          joinCoords h1n
            (fun s => match s with | Sum.inl _ => z (Sum.inl 0) | Sum.inr _ => z (Sum.inl 1))
            (fun w => z (Sum.inr ⟨w.1, by omega⟩)) := by
        funext v
        dsimp only [eAll, e1, e, Equiv.trans_apply, Equiv.sumCongr_apply,
          joinCoords_eq_comp, Function.comp_apply]
        cases hsp : splitCoordsEquiv h1n v with
        | inl s => rcases s with i | i <;> rfl
        | inr w => rfl
      have hip : ipFun (n + 1) (z ∘ eAll) =
          xor (z (Sum.inl 0) && z (Sum.inl 1)) (ipFun n (z ∘ Sum.inr)) := by
        rw [hjoin, ipFun_joinCoords]
        have hL :
            decide (Odd #{i : Fin 1 |
              (match (Sum.inl i : Fin 1 ⊕ Fin 1) with
                | Sum.inl _ => z (Sum.inl 0) | Sum.inr _ => z (Sum.inl 1)) = true ∧
              (match (Sum.inr i : Fin 1 ⊕ Fin 1) with
                | Sum.inl _ => z (Sum.inl 0) | Sum.inr _ => z (Sum.inl 1)) = true}) =
            (z (Sum.inl 0) && z (Sum.inl 1)) := by
          cases z (Sum.inl 0) <;> cases z (Sum.inl 1) <;> decide
        have hR : ipFun (n + 1 - 1) (fun w => z (Sum.inr ⟨w.1, by omega⟩)) =
            ipFun n (z ∘ Sum.inr) := rfl
        rw [hL, hR]
      rw [hip]
      dsimp only [Ptt, Pnand, Pip, Function.comp_apply]
      by_cases ha : z (Sum.inl 0) = true <;> by_cases hb : z (Sum.inl 1) = true <;>
        by_cases hc : ipFun n (z ∘ Sum.inr) = true <;> simp [ha, hb, hc]
    rw [hstep, binomProb_sum_and p Ptt (fun w => ¬ Pip w), binomProb_sum_and p Pnand Pip,
      binomProb_compl, block_nand2]
    have htt : binomProb p Ptt = (p : ℝ) ^ 2 := by
      rw [binomProb_fin2]
      simp only [Ptt, Fintype.sum_bool, Matrix.cons_val_zero, Matrix.cons_val_one, bitWeight_eq_ite]
      norm_num; ring
    rw [htt, ih]
    ring

/-- At `p* = 2 / 3`, `Pr_{D_{p*}}[IP_n(X, Y) = 1] ≥ 4 / 9` for every `n ≥ 1`. -/
theorem binomProb_ipFun_pStar_ge {n : ℕ} (hn : 1 ≤ n) :
    (4 / 9 : ℝ) ≤ ((binomDist n pStar).toOuterMeasure {z | ipFun n z = true}).toReal := by
  have hmeas :
      ((binomDist n pStar).toOuterMeasure {z | ipFun n z = true}).toReal =
        binomProb pStar (fun z : BitString (n + n) => ipFun n z = true) := by
    rw [PMF.toOuterMeasure_apply_fintype, binomProb_eq_sum]
    simp only [Set.indicator_apply]
    rw [ENNReal.toReal_sum fun z _ => by split_ifs <;> [exact PMF.apply_ne_top _ _; simp]]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : ipFun n z = true
    · simp only [Set.mem_ofPred_eq, hz, ↓reduceIte, binomDist_eq_iid,
      Cslib.Probability.PMF.iid_apply,
        binomWeight_eq_prod, ENNReal.toReal_prod, Cslib.Probability.PMF.coin_apply_toReal,
          bitWeight_eq_ite]
    · simp [hz]
  rw [hmeas, binomProb_ipFun]
  have hp : 1 - 2 * (pStar : ℝ) ^ 2 = 1 / 9 := by simp [pStar_val]; norm_num
  rw [hp]
  have hpow : (1 / 9 : ℝ) ^ n ≤ 1 / 9 := by
    calc (1 / 9 : ℝ) ^ n ≤ (1 / 9 : ℝ) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
      _ = 1 / 9 := pow_one _
  linarith

/-- **Section 3 main lower bound**: `Σ₃^2(IP_n) ≥ (4 / 9) · (9 / 5)^n` for every `n ≥ 1`. -/
theorem sigmaThreeSize_ipFun_lower {n : ℕ} (hn : 1 ≤ n) :
    (4 / 9 : ℝ) * (9 / 5 : ℝ) ^ n ≤ (sigmaThreeSize 2 (ipFun n) : ℝ) := by
  have hbound : (4 / 9 : ℝ) ≤ (5 / 9 : ℝ) ^ n * (sigmaThreeSize 2 (ipFun n) : ℝ) := by
    refine le_mul_sigmaThreeSize_of_prob_bound (ipFun n) (binomDist n pStar)
      (binomProb_ipFun_pStar_ge hn) fun φ htwo hcons => ?_
    have h6 := prob_consistent_le n ⟨htwo, Or.inl hcons⟩
    rw [maxProbFormula_pStar] at h6
    exact h6
  have hpos : (0 : ℝ) < (9 / 5 : ℝ) ^ n := by positivity
  have hmul := mul_le_mul_of_nonneg_left hbound hpos.le
  have hcancel : (9 / 5 : ℝ) ^ n * (5 / 9 : ℝ) ^ n = 1 := by
    rw [← mul_pow]; norm_num
  nlinarith

end Papers.lipics_mfcs_2023_51
