module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Emek, Yuval Gil, Maciej Pacut, Stefan
   Schmid, "Online Algorithms with Randomly Infused Advice", arXiv:2302.05366,
   https://arxiv.org/abs/2302.05366. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05366.UniformMTSDefs
public import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 1.1 & 6.2: Refutation of Lazy Uniform MTS Lower Bound
(`intro-theorem:unif-mts-lazy-lower-bound`)

This module proves that Theorem `intro-theorem:unif-mts-lazy-lower-bound` (`main.tex:324-330`) of
`arXiv:2302.05366` is FALSE on `n = 3` states (`Fin 3`) at infusion parameter `α = 2 / 3`:
whereas the theorem claims no lazy randomness-oblivious uniform MTS algorithm with RIA can beat
`min H_{3 - 1} (1 / α) = min (3 / 2) (3 / 2) = 3 / 2 = 1.5`, we construct an explicit, 14-bit,
`α`-oblivious, lazy, randomness-oblivious algorithm `lazyMTS3Alg` with oracle `lazyMTS3Oracle`
(`BitBufferRIAAlg` with `bufLen = 14`) and prove:

1. `lazyMTS3Alg` + `lazyMTS3Oracle` is 100% lazy (`isLazyMTSRIA_lazyMTS3`): whenever `r cur = 0`
   (indeed whenever `r cur = min_j r j`), the algorithm stays deterministically at `cur`.
2. `lazyMTS3Alg` + `lazyMTS3Oracle` is **strictly `29 / 20`-competitive (`1.45 < 1.5`, `b = 0`)**
   at `α = 2 / 3` (`lazyMTS3_strictly_competitive`), certified by the exact rational potential
   `Φ(s, s*, acc) = if s = s* then (9 / 20) * acc else (29 / 20) - acc`.
3. Combining (1)–(2) yields the 0-sorry refutation `not_unifMTS_lazy_lower_bound` under standard
   Lean axioms, together with the standing-hypothesis witness
   `unifMTS_lazy_lowerBound_refutation_nonvacuous`.

Note: Theorem `intro-theorem:unif-mts-lower-bound` (`main.tex:332-338`) depends directly on the
refuted paging lower bound `thm:lb_paging` (`not_paging_lower_bound`) and is omitted per Case 2.
-/

open scoped ENNReal NNReal

public section

namespace Papers.arxiv_2302_05366

section LazyMTS3Counterexample

/-! ### Exact 3-state decomposition, optimal offline schedule, and excess accumulator -/

/-- Canonical pair of the two states in `Fin 3` distinct from `s`. -/
private def otherPair3 (s : Fin 3) : Fin 3 × Fin 3 :=
  match s with
  | 0 => (1, 2)
  | 1 => (0, 2)
  | 2 => (0, 1)

/-- Cheaper other state `u₁ ≠ s` for incoming task `r`. -/
private noncomputable def cheapOther3 (r : Fin 3 → ℝ≥0) (s : Fin 3) : Fin 3 :=
  let (a, b) := otherPair3 s
  if r a ≤ r b then a else b

/-- More expensive other state `u₂ ≠ s` for incoming task `r`. -/
private noncomputable def expOther3 (r : Fin 3 → ℝ≥0) (s : Fin 3) : Fin 3 :=
  let (a, b) := otherPair3 s
  if r a ≤ r b then b else a

private theorem other3_spec (r : Fin 3 → ℝ≥0) (s : Fin 3) :
    cheapOther3 r s ≠ s ∧ expOther3 r s ≠ s ∧ cheapOther3 r s ≠ expOther3 r s ∧
      r (cheapOther3 r s) ≤ r (expOther3 r s) ∧
      ∀ z : Fin 3, z = s ∨ z = cheapOther3 r s ∨ z = expOther3 r s := by
  fin_cases s
  · by_cases h : r 1 ≤ r 2
    · simp only [cheapOther3, expOther3, otherPair3, h, ↓reduceIte]
      exact ⟨by decide, by decide, by decide, trivial, fun z => by fin_cases z <;> decide⟩
    · simp only [cheapOther3, expOther3, otherPair3, h, ↓reduceIte]
      exact ⟨by decide, by decide, by decide, le_of_not_ge h, fun z => by fin_cases z <;> decide⟩
  · by_cases h : r 0 ≤ r 2
    · simp only [cheapOther3, expOther3, otherPair3, h, ↓reduceIte]
      exact ⟨by decide, by decide, by decide, trivial, fun z => by fin_cases z <;> decide⟩
    · simp only [cheapOther3, expOther3, otherPair3, h, ↓reduceIte]
      exact ⟨by decide, by decide, by decide, le_of_not_ge h, fun z => by fin_cases z <;> decide⟩
  · by_cases h : r 0 ≤ r 1
    · simp only [cheapOther3, expOther3, otherPair3, h, ↓reduceIte]
      exact ⟨by decide, by decide, by decide, trivial, fun z => by fin_cases z <;> decide⟩
    · simp only [cheapOther3, expOther3, otherPair3, h, ↓reduceIte]
      exact ⟨by decide, by decide, by decide, le_of_not_ge h, fun z => by fin_cases z <;> decide⟩

/-- Minimum task cost across all 3 states. -/
private noncomputable def taskMin3 (r : Fin 3 → ℝ≥0) (s : Fin 3) : ℝ :=
  min (r s : ℝ) (r (cheapOther3 r s) : ℝ)

private theorem taskMin3_le (r : Fin 3 → ℝ≥0) (s z : Fin 3) :
    taskMin3 r s ≤ (r z : ℝ) := by
  have h := other3_spec r s
  rcases h.2.2.2.2 z with rfl | rfl | rfl
  · exact min_le_left _ _
  · exact min_le_right _ _
  · exact (min_le_right _ _).trans (by exact_mod_cast h.2.2.2.1)

private theorem taskMin3_nonneg (r : Fin 3 → ℝ≥0) (s : Fin 3) : 0 ≤ taskMin3 r s :=
  le_min (r s).coe_nonneg (r (cheapOther3 r s)).coe_nonneg

/-- Single-step update of the deterministic excess accumulator `acc ∈ [0, 1 / 40)`. -/
private noncomputable def mtsExcessStep (r : Fin 3 → ℝ≥0) (s : Fin 3) (acc : ℝ) : ℝ :=
  let x := (r s : ℝ) - taskMin3 r s
  if acc + x < (1 / 40 : ℝ) then acc + x else 0

private noncomputable def mtsExcessGo (s : Fin 3) (acc : ℝ) :
    List (Fin 3 → ℝ≥0) → List (Fin 3) → ℝ
  | [], _ => acc
  | _, [] => acc
  | r :: rs, s' :: ss => mtsExcessGo s' (mtsExcessStep r s acc) rs ss

/-- Deterministic accumulated excess cost `acc ∈ [0, 1 / 40)` reconstructed from `(pastReqs,
pastAns)` alone. -/
private noncomputable def mtsExcess (s₀ : Fin 3) (pastReqs : List (Fin 3 → ℝ≥0))
    (pastAns : List (Fin 3)) : ℝ :=
  mtsExcessGo s₀ 0 pastReqs pastAns

private theorem mtsExcessStep_bounds (r : Fin 3 → ℝ≥0) (s : Fin 3) {acc : ℝ} (h0 : 0 ≤ acc) :
    0 ≤ mtsExcessStep r s acc ∧ mtsExcessStep r s acc < (1 / 40 : ℝ) := by
  unfold mtsExcessStep
  dsimp only
  have hx : 0 ≤ (r s : ℝ) - taskMin3 r s := sub_nonneg.mpr (taskMin3_le r s s)
  split_ifs with h
  · exact ⟨by linarith, h⟩
  · exact ⟨le_rfl, by norm_num⟩

private theorem mtsExcess_bounds (s₀ : Fin 3) (pastReqs : List (Fin 3 → ℝ≥0))
    (pastAns : List (Fin 3)) :
    0 ≤ mtsExcess s₀ pastReqs pastAns ∧ mtsExcess s₀ pastReqs pastAns < (1 / 40 : ℝ) := by
  have hgo : ∀ (rs : List (Fin 3 → ℝ≥0)) (as : List (Fin 3)) (s : Fin 3) (acc : ℝ),
      0 ≤ acc → acc < (1 / 40 : ℝ) →
      0 ≤ mtsExcessGo s acc rs as ∧ mtsExcessGo s acc rs as < (1 / 40 : ℝ) := by
    intro rs
    induction rs with
    | nil => intro as s acc h0 hlt; exact ⟨h0, hlt⟩
    | cons r rest ih =>
      intro as s acc h0 hlt
      cases as with
      | nil => exact ⟨h0, hlt⟩
      | cons s' ss =>
        obtain ⟨h1, h2⟩ := mtsExcessStep_bounds r s h0
        exact ih ss s' (mtsExcessStep r s acc) h1 h2
  exact hgo pastReqs pastAns s₀ 0 le_rfl (by norm_num)

private theorem mtsExcess_append_singleton (s₀ : Fin 3) (pastReqs : List (Fin 3 → ℝ≥0))
    (pastAns : List (Fin 3)) (hlen : pastAns.length = pastReqs.length)
    (r : Fin 3 → ℝ≥0) (s' : Fin 3) :
    mtsExcess s₀ (pastReqs ++ [r]) (pastAns ++ [s']) =
      mtsExcessStep r (pastAns.getLastD s₀) (mtsExcess s₀ pastReqs pastAns) := by
  have hgo : ∀ (rs : List (Fin 3 → ℝ≥0)) (as : List (Fin 3)) (s : Fin 3) (acc : ℝ),
      as.length = rs.length →
      mtsExcessGo s acc (rs ++ [r]) (as ++ [s']) =
        mtsExcessStep r (as.getLastD s) (mtsExcessGo s acc rs as) := by
    intro rs
    induction rs with
    | nil =>
      intro as s acc hl
      cases as with
      | nil => rfl
      | cons _ _ => simp at hl
    | cons r0 rest ih =>
      intro as s acc hl
      cases as with
      | nil => simp at hl
      | cons a0 as =>
        simp only [List.length_cons, Nat.succ.injEq] at hl
        simp only [List.cons_append, mtsExcessGo]
        simpa only [List.getLastD_cons] using ih as a0 (mtsExcessStep r0 s acc) hl
  exact hgo pastReqs pastAns s₀ 0 hlen

/-- An optimal offline schedule `optSchedule3 s₀ σ : List (Fin 3)` achieving
`(unifMTSGame (Fin 3) s₀).optCost σ`. -/
private noncomputable def optSchedule3 (s₀ : Fin 3) (σ : List (Fin 3 → ℝ≥0)) : List (Fin 3) :=
  let f := (Finset.exists_min_image (Finset.univ : Finset (Fin σ.length → Fin 3))
    (fun g => mtsScheduleCost s₀ σ (List.ofFn g)) Finset.univ_nonempty).choose
  List.ofFn f

private theorem optSchedule3_spec (s₀ : Fin 3) (σ : List (Fin 3 → ℝ≥0)) :
    (optSchedule3 s₀ σ).length = σ.length ∧
      (mtsScheduleCost s₀ σ (optSchedule3 s₀ σ) : ℝ≥0∞) = (unifMTSGame (Fin 3) s₀).optCost σ := by
  unfold optSchedule3
  set f := (Finset.exists_min_image (Finset.univ : Finset (Fin σ.length → Fin 3))
    (fun g => mtsScheduleCost s₀ σ (List.ofFn g)) Finset.univ_nonempty).choose
  have hf := (Finset.exists_min_image (Finset.univ : Finset (Fin σ.length → Fin 3))
    (fun g => mtsScheduleCost s₀ σ (List.ofFn g)) Finset.univ_nonempty).choose_spec
  have hlen : (List.ofFn f).length = σ.length := List.length_ofFn
  refine ⟨hlen, le_antisymm ?_ (unifMTSGame_optCost_le hlen)⟩
  refine RAGame.le_optCost _ fun ans hans => ?_
  rw [unifMTSGame_cost_of_length_eq hans]
  let g : Fin σ.length → Fin 3 := fun i => ans[i.val]'(by omega)
  have hg : List.ofFn g = ans := by
    refine List.ext_getElem (by simp [hans]) fun i h1 h2 => by simp [g]
  have hle := hf.2 g (Finset.mem_univ g)
  rw [hg] at hle
  exact_mod_cast hle

/-! ### The 14-bit lazy randomness-oblivious algorithm `lazyMTS3Alg` and oracle `lazyMTS3Oracle` -/

/-- Canonical bijection `{0, 1}^14 ≃ Fin 16384`. -/
private noncomputable def bufEquiv14 : (Fin 14 → Bool) ≃ Fin 16384 :=
  Fintype.equivFinOfCardEq (by simp)

/-- Action decoded from code `idx : Fin 16384` on a reset step (`X ≥ 1 / 40`). -/
private noncomputable def decodeMTS3 (u₀ u₁ u₂ : Fin 3) (X y : ℝ) (idx : Fin 16384) : Fin 3 :=
  let k_tot : ℕ := min 16382 (Nat.floor ((16382 : ℝ) * (X / 2)))
  let k₁ : ℕ := if y ≤ (3 / 10 : ℝ) then k_tot / 2 else k_tot
  let k₂ : ℕ := if y ≤ (3 / 10 : ℝ) then k_tot / 2 else 0
  if idx.val = 0 then (if X ≤ 3 then u₀ else u₁)
  else if idx.val = 1 then (if y ≤ 3 then u₂ else u₁)
  else if idx.val < 2 + k₁ then u₁
  else if idx.val < 2 + k₁ + k₂ then u₂
  else u₀

/-- **14-bit, `α`-oblivious, lazy, randomness-oblivious uniform MTS algorithm `lazyMTS3Alg`** on
`Fin 3`:
- Accumulates excess cost `acc < 1 / 40` deterministically from `(pastReqs, pastAns)`.
- Stays deterministically at `s` whenever `acc + (r s - min r) < 1 / 40` (in particular whenever
  `r s = 0`, ensuring 100% laziness).
- Otherwise resets `acc` and decodes the 14-bit buffer via `decodeMTS3` (2 magic advice codes +
  16382 randomized probability-splitting codes). -/
noncomputable def lazyMTS3Alg (s₀ : Fin 3) : BitBufferRIAAlg (Fin 3 → ℝ≥0) (Fin 3) where
  bufLen := 14
  step pastReqs r pastAns buf :=
    let s := pastAns.getLastD s₀
    let acc := mtsExcess s₀ pastReqs pastAns
    let u₁ := cheapOther3 r s
    let u₂ := expOther3 r s
    let m := taskMin3 r s
    let X := acc + ((r s : ℝ) - m)
    let y := (r u₂ : ℝ) - m
    if X < (1 / 40 : ℝ) then s
    else decodeMTS3 s u₁ u₂ X y (bufEquiv14 buf)

/-- **Omniscient 14-bit oracle `lazyMTS3Oracle`** for `lazyMTS3Alg`: computes the optimal offline
schedule `off = optSchedule3 s₀ σ` for `σ = pastReqs ++ r :: futReqs`, looks up `s* = off[t]`, and
outputs the magic buffer code directing `decodeMTS3` to `s*` (when within cap `3`, else `u₁`). -/
noncomputable def lazyMTS3Oracle (s₀ : Fin 3) :
    BitBufferOracle (Fin 3 → ℝ≥0) (Fin 3) (lazyMTS3Alg s₀).bufLen where
  advice pastReqs r futReqs pastAns :=
    let s := pastAns.getLastD s₀
    let acc := mtsExcess s₀ pastReqs pastAns
    let u₁ := cheapOther3 r s
    let u₂ := expOther3 r s
    let m := taskMin3 r s
    let X := acc + ((r s : ℝ) - m)
    let y := (r u₂ : ℝ) - m
    let σ := pastReqs ++ r :: futReqs
    let sStar := (optSchedule3 s₀ σ).getD pastReqs.length s₀
    let targetCode : Fin 16384 :=
      if sStar = s ∧ X ≤ 3 then ⟨0, by omega⟩
      else if sStar = u₂ ∧ y ≤ 3 then ⟨1, by omega⟩
      else if sStar = u₁ then
        if X > 3 then ⟨0, by omega⟩
        else if y > 3 then ⟨1, by omega⟩
        else ⟨2, by omega⟩
      else ⟨2, by omega⟩
    bufEquiv14.symm targetCode

/-- `lazyMTS3Alg` with `lazyMTS3Oracle` is 100% lazy (`IsLazyMTSRIA`, `main.tex:320-322`): whenever
`r cur = 0`, both `randStep` and `oracleStep` return `PMF.pure cur`. -/
theorem isLazyMTSRIA_lazyMTS3 (s₀ : Fin 3) :
    IsLazyMTSRIA s₀ (lazyMTS3Alg s₀).toPMF ((lazyMTS3Oracle s₀).toPMF (lazyMTS3Alg s₀)) := by
  intro pastReqs r futReqs pastAns hzero
  set s := pastAns.getLastD s₀
  have hm0 : taskMin3 r s = 0 := by
    have hle : taskMin3 r s ≤ (r s : ℝ) := taskMin3_le r s s
    have hnn : 0 ≤ taskMin3 r s := taskMin3_nonneg r s
    have hrs : (r s : ℝ) = 0 := by exact_mod_cast hzero
    linarith
  have hacc_lt : mtsExcess s₀ pastReqs pastAns < (1 / 40 : ℝ) :=
    (mtsExcess_bounds s₀ pastReqs pastAns).2
  have hX_lt : mtsExcess s₀ pastReqs pastAns + ((r s : ℝ) - taskMin3 r s) < (1 / 40 : ℝ) := by
    have hrs : (r s : ℝ) = 0 := by exact_mod_cast hzero
    linarith
  have hstep : ∀ buf, (lazyMTS3Alg s₀).step pastReqs r pastAns buf = s := fun buf => by
    dsimp only [lazyMTS3Alg]
    simp only [s, hX_lt, ↓reduceIte]
  constructor
  · rw [BitBufferRIAAlg.toPMF_randStep]
    ext x
    simp only [PMF.map_apply, PMF.pure_apply]
    simp_rw [hstep]
    by_cases hx : x = s
    · subst hx
      simp only [↓reduceIte, PMF.tsum_coe]
    · simp only [hx, ↓reduceIte, tsum_zero]
  · rw [BitBufferOracle.toPMF_oracleStep, hstep]

/-! ### Exact closed-form code-count sum & potential inequality (`c = 29 / 20`, `α = 2 / 3`) -/

private theorem sum_decodeMTS3 (u₀ u₁ u₂ : Fin 3) (X y : ℝ) (f : Fin 3 → ℝ) :
    let k_tot : ℕ := min 16382 (Nat.floor ((16382 : ℝ) * (X / 2)))
    let k₁ : ℕ := if y ≤ (3 / 10 : ℝ) then k_tot / 2 else k_tot
    let k₂ : ℕ := if y ≤ (3 / 10 : ℝ) then k_tot / 2 else 0
    (∑ idx : Fin 16384, f (decodeMTS3 u₀ u₁ u₂ X y idx)) =
      f (if X ≤ 3 then u₀ else u₁) + f (if y ≤ 3 then u₂ else u₁) +
        (k₁ : ℝ) * f u₁ + (k₂ : ℝ) * f u₂ + ((16382 - k₁ - k₂ : ℕ) : ℝ) * f u₀ := by
  dsimp only
  set k_tot : ℕ := min 16382 (Nat.floor ((16382 : ℝ) * (X / 2)))
  set k₁ : ℕ := if y ≤ (3 / 10 : ℝ) then k_tot / 2 else k_tot
  set k₂ : ℕ := if y ≤ (3 / 10 : ℝ) then k_tot / 2 else 0
  have hk_le : k₁ + k₂ ≤ 16382 := by
    have hkt : k_tot ≤ 16382 := min_le_left _ _
    dsimp only [k₁, k₂]; split_ifs <;> omega
  have hsum_range : ∀ (n : ℕ) (g : ℕ → ℝ),
      (∑ idx : Fin n, g idx.val) = ∑ i ∈ Finset.range n, g i := fun n g => by
    rw [Fin.sum_univ_eq_sum_range]
  have hsplit : ∀ (a b : ℕ) (g : ℕ → ℝ), a ≤ b →
      (∑ i ∈ Finset.range b, g i) =
        (∑ i ∈ Finset.range a, g i) + ∑ i ∈ Finset.Ico a b, g i := fun a b g hab => by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun x hx1 hx2 => by
      simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega)]
    congr 1; ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  let g : ℕ → ℝ := fun i =>
    if i = 0 then f (if X ≤ 3 then u₀ else u₁)
    else if i = 1 then f (if y ≤ 3 then u₂ else u₁)
    else if i < 2 + k₁ then f u₁
    else if i < 2 + k₁ + k₂ then f u₂
    else f u₀
  have hmatch : (∑ idx : Fin 16384, f (decodeMTS3 u₀ u₁ u₂ X y idx)) =
      ∑ i ∈ Finset.range 16384, g i := by
    rw [← hsum_range]
    refine Finset.sum_congr rfl fun idx _ => ?_
    dsimp only [decodeMTS3, g, k₁, k₂, k_tot]
    split_ifs <;> rfl
  rw [hmatch]
  rw [hsplit (2 + k₁ + k₂) 16384 g (by omega),
    hsplit (2 + k₁) (2 + k₁ + k₂) g (by omega),
    hsplit 2 (2 + k₁) g (by omega)]
  have h01 : (∑ i ∈ Finset.range 2, g i) =
      f (if X ≤ 3 then u₀ else u₁) + f (if y ≤ 3 then u₂ else u₁) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [g]
  have h1 : (∑ i ∈ Finset.Ico 2 (2 + k₁), g i) = (k₁ : ℝ) * f u₁ := by
    calc (∑ i ∈ Finset.Ico 2 (2 + k₁), g i)
        = ∑ _i ∈ Finset.Ico 2 (2 + k₁), f u₁ := Finset.sum_congr rfl fun i hi => by
          simp only [Finset.mem_Ico] at hi
          have h0 : i ≠ 0 := by omega
          have h1 : i ≠ 1 := by omega
          simp [g, h0, h1, hi.2]
      _ = (k₁ : ℝ) * f u₁ := by simp [Nat.card_Ico]
  have h2 : (∑ i ∈ Finset.Ico (2 + k₁) (2 + k₁ + k₂), g i) = (k₂ : ℝ) * f u₂ := by
    calc (∑ i ∈ Finset.Ico (2 + k₁) (2 + k₁ + k₂), g i)
        = ∑ _i ∈ Finset.Ico (2 + k₁) (2 + k₁ + k₂), f u₂ := Finset.sum_congr rfl fun i hi => by
          simp only [Finset.mem_Ico] at hi
          have h0 : i ≠ 0 := by omega
          have h1 : i ≠ 1 := by omega
          have h2 : ¬ i < 2 + k₁ := by omega
          simp [g, h0, h1, h2, hi.2]
      _ = (k₂ : ℝ) * f u₂ := by
          rw [Finset.sum_const, Nat.card_Ico, show 2 + k₁ + k₂ - (2 + k₁) = k₂ by omega,
            nsmul_eq_mul]
  have h3 : (∑ i ∈ Finset.Ico (2 + k₁ + k₂) 16384, g i) =
      ((16382 - k₁ - k₂ : ℕ) : ℝ) * f u₀ := by
    calc (∑ i ∈ Finset.Ico (2 + k₁ + k₂) 16384, g i)
        = ∑ _i ∈ Finset.Ico (2 + k₁ + k₂) 16384, f u₀ := Finset.sum_congr rfl fun i hi => by
          simp only [Finset.mem_Ico] at hi
          have h0 : i ≠ 0 := by omega
          have h1 : i ≠ 1 := by omega
          have h2 : ¬ i < 2 + k₁ := by omega
          have h3 : ¬ i < 2 + k₁ + k₂ := by omega
          simp [g, h0, h1, h2, h3]
      _ = ((16382 - k₁ - k₂ : ℕ) : ℝ) * f u₀ := by
          rw [Finset.sum_const, Nat.card_Ico,
            show 16384 - (2 + k₁ + k₂) = 16382 - k₁ - k₂ by omega, nsmul_eq_mul]
  rw [h01, h1, h2, h3]

/-- Rational potential `Φ(s, s*, acc) = if s = s* then (9 / 20) * acc else (29 / 20) - acc`. -/
private noncomputable def mts3Pot (s sStar : Fin 3) (acc : ℝ) : ℝ :=
  if s = sStar then (9 / 20 : ℝ) * acc else (29 / 20 : ℝ) - acc

private theorem mts3Pot_nonneg (s sStar : Fin 3) {acc : ℝ} (h0 : 0 ≤ acc)
    (hlt : acc < (1 / 40 : ℝ)) : 0 ≤ mts3Pot s sStar acc := by
  unfold mts3Pot; split_ifs <;> linarith

private theorem mts3Pot_move_le (s sStar sStar' : Fin 3) {acc : ℝ} (h0 : 0 ≤ acc)
    (hlt : acc < (1 / 40 : ℝ)) :
    mts3Pot s sStar' acc ≤ mts3Pot s sStar acc + (29 / 20 : ℝ) * (unifDist sStar sStar' : ℝ) := by
  fin_cases s <;> fin_cases sStar <;> fin_cases sStar' <;>
    simp [mts3Pot, unifDist] <;> linarith

/-- Pure real algebraic verification for Case 3 (`sStar = u₂`) of `reset_step_real_ineq`. -/
private theorem reset_step_alg_u2 {acc x y v0 v1 : ℝ}
    (hacc0 : 0 ≤ acc) (hacc_lt : acc < (1 / 40 : ℝ))
    (hx0 : 0 ≤ x) (hX_ge : (1 / 40 : ℝ) ≤ acc + x) (hy0 : 0 ≤ y)
    (hv0 : v0 ≤ 89 / 20) (hv1 : v1 ≤ 4) :
    let X := acc + x
    let k_tot : ℕ := min 16382 (Nat.floor ((16382 : ℝ) * (X / 2)))
    let k₁ : ℕ := if y ≤ (3 / 10 : ℝ) then k_tot / 2 else k_tot
    let k₂ : ℕ := if y ≤ (3 / 10 : ℝ) then k_tot / 2 else 0
    let q₁ : ℝ := (k₁ : ℝ) / 16384
    let q₂ : ℝ := (k₂ : ℝ) / 16384
    let q₀ : ℝ := (16382 - (k₁ : ℝ) - (k₂ : ℝ)) / 16384
    (2 / 3 : ℝ) * (if y ≤ 3 then 1 + y else 49 / 20) +
      (1 / 3 : ℝ) * ((1 / 16384 : ℝ) * v0 + (1 / 16384 : ℝ) * v1 +
        q₁ * (49 / 20) + q₂ * (1 + y) + q₀ * (x + 29 / 20)) ≤
      (29 / 20 : ℝ) - acc + (29 / 20 : ℝ) * y := by
  intro X k_tot k₁ k₂ q₁ q₂ q₀
  have hXdef : X = acc + x := rfl
  have hk_le : k₁ + k₂ ≤ 16382 := by
    have hkt : k_tot ≤ 16382 := min_le_left _ _
    dsimp only [k₁, k₂]; split_ifs <;> omega
  have hq1_nn : 0 ≤ q₁ := by dsimp only [q₁]; positivity
  have hq0_nn : 0 ≤ q₀ := by
    dsimp only [q₀]
    have : (k₁ : ℝ) + (k₂ : ℝ) ≤ 16382 := by exact_mod_cast hk_le
    linarith
  have hq_sum : q₀ + q₁ + q₂ = 16382 / 16384 := by dsimp only [q₀, q₁, q₂]; ring
  have hkt_le_X : (k_tot : ℝ) ≤ (16382 : ℝ) * (X / 2) := by
    calc (k_tot : ℝ) ≤ (Nat.floor ((16382 : ℝ) * (X / 2)) : ℝ) := by
          exact_mod_cast min_le_right 16382 _
      _ ≤ (16382 : ℝ) * (X / 2) := Nat.floor_le (by linarith)
  have hq12_le : q₁ + q₂ ≤ X / 2 := by
    have hk12 : (k₁ : ℝ) + (k₂ : ℝ) ≤ (k_tot : ℝ) := by
      have : k₁ + k₂ ≤ k_tot := by dsimp only [k₁, k₂]; split_ifs <;> omega
      exact_mod_cast this
    dsimp only [q₁, q₂]; linarith
  have hkt_ge_X : X ≤ 2 → (16382 : ℝ) * (X / 2) - 1 ≤ (k_tot : ℝ) := by
    intro hX2
    have hle16382 : Nat.floor ((16382 : ℝ) * (X / 2)) ≤ 16382 :=
      Nat.floor_le_of_le (by linarith)
    have heq : k_tot = Nat.floor ((16382 : ℝ) * (X / 2)) := min_eq_right hle16382
    rw [heq]; exact (Nat.sub_one_lt_floor _).le
  have hkt_eq_max : 2 ≤ X → k_tot = 16382 := fun hX2 =>
    min_eq_left (Nat.le_floor (by linarith))
  by_cases hy3 : y ≤ 3
  · simp only [hy3, ↓reduceIte]
    by_cases hX2 : X ≤ 2
    · have hkt_lb := hkt_ge_X hX2
      by_cases hy310 : y ≤ (3 / 10 : ℝ)
      · have hq1_eq : q₁ = q₂ := by simp [q₁, q₂, k₁, k₂, hy310]
        have hq12_lb : (16382 * (X / 2) - 2) / 16384 ≤ q₁ + q₂ := by
          have hk12r : (k_tot : ℝ) - 1 ≤ (k₁ : ℝ) + (k₂ : ℝ) := by
            have : k_tot ≤ k₁ + k₂ + 1 := by
              dsimp only [k₁, k₂]; simp only [hy310, ↓reduceIte]; omega
            have : (k_tot : ℝ) ≤ (k₁ : ℝ) + (k₂ : ℝ) + 1 := by exact_mod_cast this
            linarith
          dsimp only [q₁, q₂]; linarith
        have hq0_ub : q₀ ≤ 1 - X / 2 + 2 / 16384 := by linarith [hq_sum, hq12_lb]
        have hq0_lb : 1 - X / 2 - 2 / 16384 ≤ q₀ := by linarith [hq_sum, hq12_le]
        have hq1_ub : q₁ ≤ X / 4 := by linarith [hq1_eq, hq12_le]
        have hq0x : q₀ * x ≤ (1 - X / 2 + 2 / 16384) * X :=
          (mul_le_mul_of_nonneg_right hq0_ub hx0).trans
            (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
        have hq2y : q₂ * y ≤ (1 / 2 : ℝ) * y :=
          mul_le_mul_of_nonneg_right (by linarith) hy0
        have hsq : 0 ≤ (X - 91 / 80) ^ 2 := sq_nonneg _
        linarith [hq_sum, hq1_eq, hq0_ub, hq0_lb, hq1_ub, hq0x, hq2y, hv0, hv1,
          hacc0, hacc_lt, hX_ge, hX2, hy0, hsq]
      · push Not at hy310
        have hq20 : q₂ = 0 := by simp [q₂, k₂, not_le.mpr hy310]
        have hq1_lb : (16382 * (X / 2) - 1) / 16384 ≤ q₁ := by
          have hk1 : k₁ = k_tot := by simp [k₁, not_le.mpr hy310]
          dsimp only [q₁]; rw [hk1]; linarith
        have hq0_ub : q₀ ≤ 1 - X / 2 + 1 / 16384 := by linarith [hq_sum, hq20, hq1_lb]
        have hq0_lb : 1 - X / 2 - 2 / 16384 ≤ q₀ := by linarith [hq_sum, hq20, hq12_le]
        have hq0x : q₀ * x ≤ (1 - X / 2 + 1 / 16384) * X :=
          (mul_le_mul_of_nonneg_right hq0_ub hx0).trans
            (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
        have hsq : 0 ≤ (X - 3 / 2) ^ 2 := sq_nonneg _
        rw [hq20]
        linarith [hq_sum, hq20, hq0_ub, hq0_lb, hq0x, hv0, hv1,
          hacc0, hacc_lt, hX_ge, hX2, hy310, hsq]
    · push Not at hX2
      have hk_max : k_tot = 16382 := hkt_eq_max hX2.le
      have hq0_zero : q₀ = 0 := by
        dsimp only [q₀, k₁, k₂]; rw [hk_max]; split_ifs <;> norm_num
      by_cases hy310 : y ≤ (3 / 10 : ℝ)
      · have hq1_val : q₁ = 8191 / 16384 := by
          dsimp only [q₁, k₁]; rw [hk_max]; simp only [hy310, ↓reduceIte]; norm_num
        have hq2_val : q₂ = 8191 / 16384 := by
          dsimp only [q₂, k₂]; rw [hk_max]; simp only [hy310, ↓reduceIte]; norm_num
        rw [hq0_zero, hq1_val, hq2_val]
        linarith [hv0, hv1, hacc0, hacc_lt, hy0]
      · push Not at hy310
        have hq2_val : q₂ = 0 := by simp [q₂, k₂, not_le.mpr hy310]
        have hq1_val : q₁ = 16382 / 16384 := by
          dsimp only [q₁, k₁]; rw [hk_max]; simp only [not_le.mpr hy310, ↓reduceIte]; norm_num
        rw [hq0_zero, hq1_val, hq2_val]
        linarith [hv0, hv1, hacc0, hacc_lt, hy310]
  · push Not at hy3
    simp only [not_le.mpr hy3, ↓reduceIte]
    have hq20 : q₂ = 0 := by simp [q₂, k₂, show ¬ y ≤ (3 / 10 : ℝ) by linarith]
    rw [hq20]
    have hq0x : q₀ * x ≤ 2 := by
      by_cases hX2 : X ≤ 2
      · have hq01 : q₀ ≤ 1 := by linarith [hq_sum, hq1_nn, hq20]
        have h1 : q₀ * x ≤ 1 * x := mul_le_mul_of_nonneg_right hq01 hx0
        linarith
      · push Not at hX2
        have hk_max : k_tot = 16382 := hkt_eq_max hX2.le
        have hq0_zero : q₀ = 0 := by
          dsimp only [q₀, k₁, k₂]; rw [hk_max]; split_ifs <;> norm_num
        rw [hq0_zero]; norm_num
    linarith [hq_sum, hq0_nn, hq1_nn, hq20, hq0x, hv0, hv1, hacc0, hacc_lt, hy3]

/-- Master real inequality for a reset step (`X := acc + x ≥ 1 / 40`, `acc ∈ [0, 1 / 40)`,
`y ≥ 0`, `α = 2 / 3`, `c = 29 / 20`). -/
private theorem reset_step_real_ineq (u₀ u₁ u₂ sStar : Fin 3)
    (hu01 : u₀ ≠ u₁) (hu02 : u₀ ≠ u₂) (hu12 : u₁ ≠ u₂)
    (hsStar : sStar = u₀ ∨ sStar = u₁ ∨ sStar = u₂)
    {acc x y : ℝ} (hacc0 : 0 ≤ acc) (hacc_lt : acc < (1 / 40 : ℝ))
    (hx0 : 0 ≤ x) (hX_ge : (1 / 40 : ℝ) ≤ acc + x) (hy0 : 0 ≤ y) :
    let X := acc + x
    let eStar : ℝ := if sStar = u₀ then x else if sStar = u₁ then 0 else y
    let val : Fin 3 → ℝ := fun z =>
      (if u₀ = z then (0 : ℝ) else 1) +
        (if z = u₀ then x else if z = u₁ then 0 else y) +
        mts3Pot z sStar 0
    let targetCode : Fin 16384 :=
      if sStar = u₀ ∧ X ≤ 3 then ⟨0, by omega⟩
      else if sStar = u₂ ∧ y ≤ 3 then ⟨1, by omega⟩
      else if sStar = u₁ then
        if X > 3 then ⟨0, by omega⟩
        else if y > 3 then ⟨1, by omega⟩
        else ⟨2, by omega⟩
      else ⟨2, by omega⟩
    (2 / 3 : ℝ) * val (decodeMTS3 u₀ u₁ u₂ X y targetCode) +
      (1 / 3 : ℝ) * ((1 / 16384 : ℝ) * ∑ idx : Fin 16384, val (decodeMTS3 u₀ u₁ u₂ X y idx)) ≤
      mts3Pot u₀ sStar acc + (29 / 20 : ℝ) * eStar := by
  dsimp only
  set X := acc + x
  set eStar : ℝ := if sStar = u₀ then x else if sStar = u₁ then 0 else y
  set val : Fin 3 → ℝ := fun z =>
    (if u₀ = z then (0 : ℝ) else 1) +
      (if z = u₀ then x else if z = u₁ then 0 else y) +
      mts3Pot z sStar 0
  set targetCode : Fin 16384 :=
    if sStar = u₀ ∧ X ≤ 3 then ⟨0, by omega⟩
    else if sStar = u₂ ∧ y ≤ 3 then ⟨1, by omega⟩
    else if sStar = u₁ then
      if X > 3 then ⟨0, by omega⟩
      else if y > 3 then ⟨1, by omega⟩
      else ⟨2, by omega⟩
    else ⟨2, by omega⟩
  change (2 / 3 : ℝ) * val (decodeMTS3 u₀ u₁ u₂ X y targetCode) +
      (1 / 3 : ℝ) * ((1 / 16384 : ℝ) * ∑ idx : Fin 16384, val (decodeMTS3 u₀ u₁ u₂ X y idx)) ≤
    mts3Pot u₀ sStar acc + (29 / 20 : ℝ) * eStar
  set k_tot : ℕ := min 16382 (Nat.floor ((16382 : ℝ) * (X / 2)))
  set k₁ : ℕ := if y ≤ (3 / 10 : ℝ) then k_tot / 2 else k_tot
  set k₂ : ℕ := if y ≤ (3 / 10 : ℝ) then k_tot / 2 else 0
  have hk_le : k₁ + k₂ ≤ 16382 := by
    have hkt : k_tot ≤ 16382 := min_le_left _ _
    dsimp only [k₁, k₂]; split_ifs <;> omega
  have hkt_pos_X : (k_tot : ℝ) ≤ (16382 : ℝ) * (X / 2) := by
    calc (k_tot : ℝ) ≤ (Nat.floor ((16382 : ℝ) * (X / 2)) : ℝ) := by
          exact_mod_cast min_le_right 16382 _
      _ ≤ (16382 : ℝ) * (X / 2) := Nat.floor_le (by linarith)
  have hkt_ge_1 : 1 ≤ k_tot := by
    have h1 : (1 : ℝ) ≤ (16382 : ℝ) * (X / 2) := by linarith
    have hf : 1 ≤ Nat.floor ((16382 : ℝ) * (X / 2)) :=
      Nat.le_floor (by exact_mod_cast h1)
    exact le_min (by omega) hf
  have hkt_ge_X : X ≤ 2 → (16382 : ℝ) * (X / 2) - 1 ≤ (k_tot : ℝ) := by
    intro hX2
    have hle16382 : Nat.floor ((16382 : ℝ) * (X / 2)) ≤ 16382 := by
      exact Nat.floor_le_of_le (by linarith)
    have heq : k_tot = Nat.floor ((16382 : ℝ) * (X / 2)) := min_eq_right hle16382
    rw [heq]
    exact (Nat.sub_one_lt_floor _).le
  have hkt_eq_max : 2 ≤ X → k_tot = 16382 := by
    intro hX2
    have hge : 16382 ≤ Nat.floor ((16382 : ℝ) * (X / 2)) :=
      Nat.le_floor (by linarith)
    exact min_eq_left hge
  have hk0_cast : ((16382 - k₁ - k₂ : ℕ) : ℝ) = 16382 - (k₁ : ℝ) - (k₂ : ℝ) := by
    have h1 : k₁ + k₂ ≤ 16382 := hk_le
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    norm_num
  have hsum := sum_decodeMTS3 u₀ u₁ u₂ X y val
  dsimp only at hsum
  rw [hsum, hk0_cast]
  have hcode2 : decodeMTS3 u₀ u₁ u₂ X y ⟨2, by omega⟩ = u₁ := by
    unfold decodeMTS3
    have hk1_pos : 1 ≤ k₁ := by
      dsimp only [k₁]
      split_ifs
      · have h2 : (2 : ℝ) ≤ (16382 : ℝ) * (X / 2) := by linarith
        have hf : 2 ≤ Nat.floor ((16382 : ℝ) * (X / 2)) := Nat.le_floor (by exact_mod_cast h2)
        have hkt2 : 2 ≤ k_tot := le_min (by omega) hf
        omega
      · exact hkt_ge_1
    have hlt2 : 2 < 2 + k₁ := by omega
    simp [hlt2, k₁, k_tot]
  have hcode0 : decodeMTS3 u₀ u₁ u₂ X y ⟨0, by omega⟩ = if X ≤ 3 then u₀ else u₁ := by
    simp [decodeMTS3]
  have hcode1 : decodeMTS3 u₀ u₁ u₂ X y ⟨1, by omega⟩ = if y ≤ 3 then u₂ else u₁ := by
    simp [decodeMTS3]
  set q₁ : ℝ := (k₁ : ℝ) / 16384
  set q₂ : ℝ := (k₂ : ℝ) / 16384
  set q₀ : ℝ := (16382 - (k₁ : ℝ) - (k₂ : ℝ)) / 16384
  have hq1_nn : 0 ≤ q₁ := by dsimp only [q₁]; positivity
  have hq2_nn : 0 ≤ q₂ := by dsimp only [q₂]; positivity
  have hq0_nn : 0 ≤ q₀ := by
    dsimp only [q₀]
    have : (k₁ : ℝ) + (k₂ : ℝ) ≤ 16382 := by exact_mod_cast hk_le
    linarith
  have hq_sum : q₀ + q₁ + q₂ = 16382 / 16384 := by dsimp only [q₀, q₁, q₂]; ring
  have hq12_le : q₁ + q₂ ≤ X / 2 := by
    have h1 : (k₁ : ℝ) + (k₂ : ℝ) ≤ (k_tot : ℝ) := by
      have : k₁ + k₂ ≤ k_tot := by dsimp only [k₁, k₂]; split_ifs <;> omega
      exact_mod_cast this
    dsimp only [q₁, q₂]
    linarith [hkt_pos_X]
  have havg_eq : (1 / 16384 : ℝ) * (val (if X ≤ 3 then u₀ else u₁) +
        val (if y ≤ 3 then u₂ else u₁) + (k₁ : ℝ) * val u₁ + (k₂ : ℝ) * val u₂ +
        (16382 - (k₁ : ℝ) - (k₂ : ℝ)) * val u₀) =
      (1 / 16384 : ℝ) * val (if X ≤ 3 then u₀ else u₁) +
        (1 / 16384 : ℝ) * val (if y ≤ 3 then u₂ else u₁) +
        q₁ * val u₁ + q₂ * val u₂ + q₀ * val u₀ := by
    dsimp only [q₀, q₁, q₂]; ring
  rw [havg_eq]
  -- Case split on `sStar ∈ {u₀, u₁, u₂}`
  rcases hsStar with hs0 | hs1 | hs2
  · -- CASE 1: `sStar = u₀`
    subst sStar
    have hv0 : val u₀ = x := by simp [val, mts3Pot]
    have hv1 : val u₁ = 49 / 20 := by
      simp [val, mts3Pot, hu01, hu01.symm]; norm_num
    have hv2 : val u₂ = 49 / 20 + y := by
      simp [val, mts3Pot, hu02, hu02.symm, hu12.symm]; ring
    have heS : eStar = x := by simp [eStar]
    have hpot : mts3Pot u₀ u₀ acc = (9 / 20 : ℝ) * acc := by simp [mts3Pot]
    have hv_idx1 : val (if y ≤ 3 then u₂ else u₁) ≤ 109 / 20 := by
      split_ifs with hy3 <;> linarith [hv1, hv2]
    rw [heS, hpot]
    by_cases hX3 : X ≤ 3
    · have horc_val : val (decodeMTS3 u₀ u₁ u₂ X y targetCode) = x := by
        have htc : targetCode = ⟨0, by omega⟩ := by simp [targetCode, hX3]
        rw [htc, hcode0]; simp [hX3, hv0]
      rw [horc_val]
      have hv_idx0 : val (if X ≤ 3 then u₀ else u₁) = x := by simp [hX3, hv0]
      rw [hv_idx0, hv0, hv1, hv2]
      have hq2y : q₂ * y ≤ (3 / 20 : ℝ) * (q₁ + q₂) := by
        by_cases hy310 : y ≤ (3 / 10 : ℝ)
        · have hqeq : q₁ = q₂ := by simp [q₁, q₂, k₁, k₂, hy310]
          have h1 : q₂ * y ≤ q₂ * (3 / 10 : ℝ) := mul_le_mul_of_nonneg_left hy310 hq2_nn
          linarith
        · have hq20 : q₂ = 0 := by simp [q₂, k₂, hy310]
          rw [hq20]; linarith [hq1_nn]
      have hXdef : X = acc + x := rfl
      by_cases hx26 : x ≤ 13 / 5
      · have h1 : (q₁ + q₂) * ((13 / 5 : ℝ) - x) ≤ (X / 2) * ((13 / 5 : ℝ) - x) :=
          mul_le_mul_of_nonneg_right hq12_le (by linarith)
        have h2 : 0 ≤ X * (X - acc) := mul_nonneg (by linarith) (by linarith)
        have hq0x : q₀ * x = (16382 / 16384 - (q₁ + q₂)) * x := by rw [← hq_sum]; ring
        linarith [hq_sum, hq2y, hv_idx1, hacc0, hacc_lt, hX_ge, hx0, h1, h2, hXdef, hq0x]
      · have h1 : (q₁ + q₂) * ((13 / 5 : ℝ) - x) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
        have hq0x : q₀ * x = (16382 / 16384 - (q₁ + q₂)) * x := by rw [← hq_sum]; ring
        linarith [hq_sum, hq2y, hv_idx1, hacc0, hx26, h1, hq0x]
    · push Not at hX3
      have hk_max : k_tot = 16382 := hkt_eq_max (by linarith)
      have hq0_zero : q₀ = 0 := by
        dsimp only [q₀, k₁, k₂]; rw [hk_max]; split_ifs <;> norm_num
      have horc_val : val (decodeMTS3 u₀ u₁ u₂ X y targetCode) = 49 / 20 := by
        have htc : targetCode = ⟨2, by omega⟩ := by
          simp [targetCode, not_le.mpr hX3, hu01, hu02]
        rw [htc, hcode2, hv1]
      rw [horc_val]
      have hv_idx0 : val (if X ≤ 3 then u₀ else u₁) = 49 / 20 := by
        simp [not_le.mpr hX3, hv1]
      rw [hv_idx0, hv0, hv1, hv2, hq0_zero]
      have hq2y : q₂ * y ≤ 3 / 20 := by
        by_cases hy310 : y ≤ (3 / 10 : ℝ)
        · have hq2_half : q₂ ≤ 1 / 2 := by
            dsimp only [q₂, k₂]; rw [hk_max]; simp only [hy310, ↓reduceIte]; norm_num
          have h1 : q₂ * y ≤ q₂ * (3 / 10 : ℝ) := mul_le_mul_of_nonneg_left hy310 hq2_nn
          linarith
        · have hq20 : q₂ = 0 := by simp [q₂, k₂, hy310]
          rw [hq20]; norm_num
      have hXdef : X = acc + x := rfl
      linarith [hq_sum, hq0_zero, hv_idx1, hacc0, hacc_lt, hX3, hq2y, hXdef]
  · -- CASE 2: `sStar = u₁`
    subst sStar
    have hv0 : val u₀ = x + 29 / 20 := by
      simp [val, mts3Pot, hu01]
    have hv1 : val u₁ = 1 := by simp [val, mts3Pot, hu01, hu01.symm]
    have hv2 : val u₂ = 49 / 20 + y := by
      simp [val, mts3Pot, hu02, hu02.symm, hu12.symm]; ring
    have heS : eStar = 0 := by simp [eStar, hu01.symm]
    have hpot : mts3Pot u₀ u₁ acc = (29 / 20 : ℝ) - acc := by simp [mts3Pot, hu01]
    have hv_idx0 : val (if X ≤ 3 then u₀ else u₁) ≤ 89 / 20 := by
      split_ifs with hX3 <;> linarith [hv0, hv1, hacc0]
    have hv_idx1 : val (if y ≤ 3 then u₂ else u₁) ≤ 109 / 20 := by
      split_ifs with hy3 <;> linarith [hv1, hv2]
    have horc_val : val (decodeMTS3 u₀ u₁ u₂ X y targetCode) = 1 := by
      dsimp only [targetCode]
      simp only [hu01.symm, hu12, false_and, ↓reduceIte]
      split_ifs with hX3 hy3
      · rw [hcode0]; simp only [not_le.mpr hX3, ↓reduceIte, hv1]
      · rw [hcode1]; simp only [not_le.mpr hy3, ↓reduceIte, hv1]
      · rw [hcode2, hv1]
    rw [heS, hpot, horc_val, hv0, hv1, hv2]
    by_cases hX2 : X ≤ 2
    · have hkt_lb := hkt_ge_X hX2
      by_cases hy310 : y ≤ (3 / 10 : ℝ)
      · have hq1_eq : q₁ = q₂ := by simp [q₁, q₂, k₁, k₂, hy310]
        have hq2_lb : (16382 * (X / 2) - 2) / 16384 ≤ q₁ + q₂ := by
          have hk12 : k_tot - 1 ≤ k₁ + k₂ := by
            dsimp only [k₁, k₂]; simp only [hy310, ↓reduceIte]; omega
          have hk12r : (k_tot : ℝ) - 1 ≤ (k₁ : ℝ) + (k₂ : ℝ) := by
            have : (k_tot : ℝ) ≤ (k₁ : ℝ) + (k₂ : ℝ) + 1 := by
              exact_mod_cast (by omega : k_tot ≤ k₁ + k₂ + 1)
            linarith
          dsimp only [q₁, q₂]; linarith
        have hq0_ub : q₀ ≤ 1 - X / 2 + 2 / 16384 := by linarith [hq_sum, hq2_lb]
        have hq0_lb : 1 - X / 2 - 2 / 16384 ≤ q₀ := by linarith [hq_sum, hq12_le]
        have hq2_ub : q₂ ≤ X / 4 := by linarith [hq1_eq, hq12_le]
        have hXdef : X = acc + x := rfl
        have hq0x : q₀ * x ≤ (1 - X / 2 + 2 / 16384) * X :=
          (mul_le_mul_of_nonneg_right hq0_ub hx0).trans
            (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
        have hq2y : q₂ * y ≤ (X / 4) * (3 / 10 : ℝ) :=
          (mul_le_mul_of_nonneg_left hy310 hq2_nn).trans
            (mul_le_mul_of_nonneg_right hq2_ub (by norm_num))
        have hsq : 0 ≤ (X - 97 / 80) ^ 2 := sq_nonneg _
        linarith [hq_sum, hq1_eq, hq0_ub, hq0_lb, hq2_ub, hq0x, hq2y, hv_idx0, hv_idx1,
          hacc0, hacc_lt, hX_ge, hX2, hsq]
      · have hq20 : q₂ = 0 := by simp [q₂, k₂, hy310]
        have hq1_lb : (16382 * (X / 2) - 1) / 16384 ≤ q₁ := by
          have hk1 : k₁ = k_tot := by simp [k₁, hy310]
          dsimp only [q₁]; rw [hk1]; linarith
        have hq0_ub : q₀ ≤ 1 - X / 2 + 1 / 16384 := by linarith [hq_sum, hq20, hq1_lb]
        have hq0_lb : 1 - X / 2 - 2 / 16384 ≤ q₀ := by linarith [hq_sum, hq20, hq12_le]
        have hXdef : X = acc + x := rfl
        have hq0x : q₀ * x ≤ (1 - X / 2 + 1 / 16384) * X :=
          (mul_le_mul_of_nonneg_right hq0_ub hx0).trans
            (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
        have hsq : 0 ≤ (X - 31 / 40) ^ 2 := sq_nonneg _
        rw [hq20]
        linarith [hq_sum, hq20, hq0_ub, hq0_lb, hq0x, hv_idx0, hv_idx1,
          hacc0, hacc_lt, hX_ge, hX2, hsq]
    · push Not at hX2
      have hk_max : k_tot = 16382 := hkt_eq_max hX2.le
      have hq0_zero : q₀ = 0 := by
        dsimp only [q₀, k₁, k₂]; rw [hk_max]; split_ifs <;> norm_num
      by_cases hy310 : y ≤ (3 / 10 : ℝ)
      · have hq2_val : q₂ = 8191 / 16384 := by
          dsimp only [q₂, k₂]; rw [hk_max]; simp only [hy310, ↓reduceIte]; norm_num
        have hq1_val : q₁ = 8191 / 16384 := by
          dsimp only [q₁, k₁]; rw [hk_max]; simp only [hy310, ↓reduceIte]; norm_num
        rw [hq0_zero, hq1_val, hq2_val]
        linarith [hv_idx0, hv_idx1, hacc0, hacc_lt, hy0, hy310]
      · have hq2_val : q₂ = 0 := by simp [q₂, k₂, hy310]
        have hq1_val : q₁ = 16382 / 16384 := by
          dsimp only [q₁, k₁]; rw [hk_max]; simp only [hy310, ↓reduceIte]; norm_num
        rw [hq0_zero, hq1_val, hq2_val]
        linarith [hv_idx0, hv_idx1, hacc0, hacc_lt]
  · -- CASE 3: `sStar = u₂`
    subst sStar
    have hv0 : val u₀ = x + 29 / 20 := by
      simp [val, mts3Pot, hu02]
    have hv1 : val u₁ = 49 / 20 := by
      simp [val, mts3Pot, hu01, hu01.symm, hu12]; norm_num
    have hv2 : val u₂ = 1 + y := by
      simp [val, mts3Pot, hu02, hu02.symm, hu12.symm]
    have heS : eStar = y := by simp [eStar, hu02.symm, hu12.symm]
    have hpot : mts3Pot u₀ u₂ acc = (29 / 20 : ℝ) - acc := by simp [mts3Pot, hu02]
    have hv_idx0 : val (if X ≤ 3 then u₀ else u₁) ≤ 89 / 20 := by
      split_ifs with hX3 <;> linarith [hv0, hv1, hacc0]
    have hv_idx1 : val (if y ≤ 3 then u₂ else u₁) ≤ 4 := by
      split_ifs with hy3 <;> linarith [hv1, hv2]
    have horc_val :
        val (decodeMTS3 u₀ u₁ u₂ X y targetCode) = if y ≤ 3 then 1 + y else 49 / 20 := by
      by_cases hy3 : y ≤ 3
      · have htc : targetCode = ⟨1, by omega⟩ := by simp [targetCode, hu02.symm, hy3]
        rw [htc, hcode1]; simp [hy3, hv2]
      · have htc : targetCode = ⟨2, by omega⟩ := by
          simp [targetCode, hu02.symm, hu12.symm, hy3]
        rw [htc, hcode2]; simp [hy3, hv1]
    rw [heS, hpot, horc_val, hv0, hv1, hv2]
    exact reset_step_alg_u2 hacc0 hacc_lt hx0 hX_ge hy0 hv_idx0 hv_idx1

private theorem tsum_pure_mul_mts3 {α : Type} (a : α) (f : α → ℝ≥0∞) :
    (∑' x, PMF.pure a x * f x) = f a := by
  rw [tsum_eq_single a (fun b hb => by simp [PMF.pure_apply, hb])]
  simp [PMF.pure_apply]

private theorem lazyMTS3_expectedAdditive_le (s₀ : Fin 3) (σ : List (Fin 3 → ℝ≥0)) :
    ∀ (remReqs pastReqs : List (Fin 3 → ℝ≥0)) (pastAns : List (Fin 3)) (sStar : Fin 3)
      (remOff : List (Fin 3)),
      pastReqs ++ remReqs = σ →
      pastAns.length = pastReqs.length →
      remOff = (optSchedule3 s₀ σ).drop pastReqs.length →
      expectedAdditiveFrom (mtsStepCostFn s₀) (lazyMTS3Alg s₀).toPMF
          ((lazyMTS3Oracle s₀).toPMF (lazyMTS3Alg s₀)) (2 / 3) (by norm_num) (by norm_num)
          pastReqs remReqs pastAns ≤
        ENNReal.ofReal (mts3Pot (pastAns.getLastD s₀) sStar (mtsExcess s₀ pastReqs pastAns) +
          (29 / 20 : ℝ) * (mtsScheduleCost sStar remReqs remOff : ℝ)) := by
  intro remReqs
  induction remReqs with
  | nil =>
    intro pastReqs pastAns sStar remOff _ _ _
    simp [expectedAdditiveFrom_nil]
  | cons r rest ih =>
    intro pastReqs pastAns sStar remOff hσ hlen hdrop
    set s := pastAns.getLastD s₀
    set acc := mtsExcess s₀ pastReqs pastAns
    obtain ⟨hacc0, hacc_lt⟩ := mtsExcess_bounds s₀ pastReqs pastAns
    have hopt_len : (optSchedule3 s₀ σ).length = σ.length := (optSchedule3_spec s₀ σ).1
    have hlt_len : pastReqs.length < (optSchedule3 s₀ σ).length := by
      rw [hopt_len, ← hσ]; simp
    set sStar' : Fin 3 := (optSchedule3 s₀ σ).getD pastReqs.length s₀
    have hremOff_eq : remOff = sStar' :: (optSchedule3 s₀ σ).drop (pastReqs.length + 1) := by
      rw [hdrop]
      have hget : (optSchedule3 s₀ σ)[pastReqs.length]'hlt_len = sStar' := by
        simp [sStar', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_len]
      rw [← hget]
      exact List.drop_eq_getElem_cons hlt_len
    set tailOff := (optSchedule3 s₀ σ).drop (pastReqs.length + 1)
    have hsched_eq : (mtsScheduleCost sStar (r :: rest) remOff : ℝ) =
        (unifDist sStar sStar' : ℝ) + (r sStar' : ℝ) +
          (mtsScheduleCost sStar' rest tailOff : ℝ) := by
      rw [hremOff_eq, mtsScheduleCost_cons, mtsStepCost_eq]
      simp only [NNReal.coe_add, add_assoc]
    have hstep_ih : ∀ z : Fin 3,
        mtsStepCostFn s₀ pastReqs r pastAns z +
          expectedAdditiveFrom (mtsStepCostFn s₀) (lazyMTS3Alg s₀).toPMF
            ((lazyMTS3Oracle s₀).toPMF (lazyMTS3Alg s₀)) (2 / 3) (by norm_num) (by norm_num)
            (pastReqs ++ [r]) rest (pastAns ++ [z]) ≤
          ENNReal.ofReal (((unifDist s z : ℝ) + (r z : ℝ) +
            mts3Pot z sStar' (mtsExcessStep r s acc)) +
            (29 / 20 : ℝ) * (mtsScheduleCost sStar' rest tailOff : ℝ)) := by
      intro z
      have hrec := ih (pastReqs ++ [r]) (pastAns ++ [z]) sStar' tailOff
        (by simpa [List.append_assoc] using hσ) (by simp [hlen])
        (by simp [tailOff])
      rw [List.getLastD_concat, mtsExcess_append_singleton s₀ pastReqs pastAns hlen r z] at hrec
      have hcost_z : mtsStepCostFn s₀ pastReqs r pastAns z =
          ENNReal.ofReal ((unifDist s z : ℝ) + (r z : ℝ)) := by
        rw [mtsStepCostFn_eq, mtsStepCost_eq]
        rw [ENNReal.ofReal_eq_coe_nnreal (by positivity)]
        congr 1
      rw [hcost_z]
      have hpot_nn : 0 ≤ mts3Pot z sStar' (mtsExcessStep r s acc) :=
        mts3Pot_nonneg z sStar' (mtsExcessStep_bounds r s hacc0).1
          (mtsExcessStep_bounds r s hacc0).2
      refine (add_le_add_right hrec _).trans_eq ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; ring
    set u₁ := cheapOther3 r s
    set u₂ := expOther3 r s
    set m := taskMin3 r s
    set x := (r s : ℝ) - m
    set X := acc + x
    set y := (r u₂ : ℝ) - m
    have hu := other3_spec r s
    have hu01 : s ≠ u₁ := hu.1.symm
    have hu02 : s ≠ u₂ := hu.2.1.symm
    have hu12 : u₁ ≠ u₂ := hu.2.2.1
    have hms_le : m ≤ (r s : ℝ) := taskMin3_le r s s
    have hmu1_le : m ≤ (r u₁ : ℝ) := taskMin3_le r s u₁
    have hmu2_le : m ≤ (r u₂ : ℝ) := taskMin3_le r s u₂
    have hm_nn : 0 ≤ m := taskMin3_nonneg r s
    have hx_nn : 0 ≤ x := sub_nonneg.mpr hms_le
    have hy_nn : 0 ≤ y := sub_nonneg.mpr hmu2_le
    have h23 : ENNReal.ofReal (2 / 3 : ℝ) = ENNReal.ofReal (2 / 3 : ℝ) := rfl
    have h13 : ENNReal.ofReal (1 - (2 / 3 : ℝ)) = ENNReal.ofReal (1 / 3 : ℝ) := by norm_num
    rw [expectedAdditiveFrom_cons, tsum_mixPMF_mul, BitBufferOracle.toPMF_oracleStep,
      tsum_pure_mul_mts3, BitBufferRIAAlg.tsum_toPMF_randStep_mul, h13]
    have h2_14 : (((2 ^ (lazyMTS3Alg s₀).bufLen : ℕ) : ℝ≥0∞)⁻¹) =
        ENNReal.ofReal (1 / 16384 : ℝ) := by
      simp only [lazyMTS3Alg]
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, one_div]
      norm_num
    rw [h2_14]
    by_cases hX_lt : X < (1 / 40 : ℝ)
    · -- Branch 1: STAY deterministically at `s`, `acc' = acc + x`
      have hstep_s : ∀ buf, (lazyMTS3Alg s₀).step pastReqs r pastAns buf = s := fun buf => by
        change (if X < (1 / 40 : ℝ) then s else decodeMTS3 s u₁ u₂ X y (bufEquiv14 buf)) = s
        simp only [hX_lt, ↓reduceIte]
      simp_rw [hstep_s]
      have hsum_const : (∑ _buf : Fin (lazyMTS3Alg s₀).bufLen → Bool,
            (mtsStepCostFn s₀ pastReqs r pastAns s +
              expectedAdditiveFrom (mtsStepCostFn s₀) (lazyMTS3Alg s₀).toPMF
                ((lazyMTS3Oracle s₀).toPMF (lazyMTS3Alg s₀)) (2 / 3) (by norm_num) (by norm_num)
                (pastReqs ++ [r]) rest (pastAns ++ [s]))) =
          (16384 : ℝ≥0∞) * (mtsStepCostFn s₀ pastReqs r pastAns s +
            expectedAdditiveFrom (mtsStepCostFn s₀) (lazyMTS3Alg s₀).toPMF
              ((lazyMTS3Oracle s₀).toPMF (lazyMTS3Alg s₀)) (2 / 3) (by norm_num) (by norm_num)
              (pastReqs ++ [r]) rest (pastAns ++ [s])) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul]
        dsimp only [lazyMTS3Alg]
        norm_num
      rw [hsum_const, ← mul_assoc (ENNReal.ofReal (1 / 16384 : ℝ)),
        show ENNReal.ofReal (1 / 16384 : ℝ) * (16384 : ℝ≥0∞) = 1 by
          rw [show (16384 : ℝ≥0∞) = ENNReal.ofReal 16384 by norm_num,
            ← ENNReal.ofReal_mul (by norm_num)]; norm_num,
        one_mul, ← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
        show (2 / 3 : ℝ) + 1 / 3 = 1 by norm_num, ENNReal.ofReal_one, one_mul]
      refine (hstep_ih s).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [hsched_eq]
      have hacc_next : mtsExcessStep r s acc = acc + x := by
        change (if X < (1 / 40 : ℝ) then X else 0) = acc + x
        simp only [hX_lt, ↓reduceIte]; rfl
      have hmove := mts3Pot_move_le s sStar sStar' hacc0 hacc_lt
      have hstay : (r s : ℝ) + mts3Pot s sStar' (acc + x) ≤
          mts3Pot s sStar' acc + (29 / 20 : ℝ) * (r sStar' : ℝ) := by
        have hmsStar : m ≤ (r sStar' : ℝ) := taskMin3_le r s sStar'
        unfold mts3Pot
        by_cases hss : s = sStar'
        · have hxeq : x = (r sStar' : ℝ) - m := by rw [← hss]
          rw [hss]; simp only [↓reduceIte]; linarith [hm_nn, hx_nn, hxeq]
        · simp only [hss, ↓reduceIte]; linarith [hm_nn, hmsStar]
      have hd0 : (unifDist s s : ℝ) = 0 := by rw [unifDist_self]; rfl
      rw [hacc_next, hd0, zero_add]
      linarith
    · -- Branch 2: RESET (`X ≥ 1 / 40`), decode 14-bit buffer
      push Not at hX_lt
      have hmu1_eq : (r u₁ : ℝ) = m := by
        have hlt_rs : m < (r s : ℝ) := by linarith
        unfold m taskMin3 at hlt_rs ⊢
        rcases le_total (r s : ℝ) (r u₁ : ℝ) with hle | hle
        · rw [min_eq_left hle] at hlt_rs; linarith
        · exact (min_eq_right hle).symm
      have hacc_next : mtsExcessStep r s acc = 0 := by
        change (if X < (1 / 40 : ℝ) then X else 0) = 0
        simp only [not_lt.mpr hX_lt, ↓reduceIte]
      have hstep_dec : ∀ buf, (lazyMTS3Alg s₀).step pastReqs r pastAns buf =
          decodeMTS3 s u₁ u₂ X y (bufEquiv14 buf) := fun buf => by
        change (if X < (1 / 40 : ℝ) then s else decodeMTS3 s u₁ u₂ X y (bufEquiv14 buf)) = _
        simp only [not_lt.mpr hX_lt, ↓reduceIte]
      set targetCode : Fin 16384 :=
        if sStar' = s ∧ X ≤ 3 then ⟨0, by omega⟩
        else if sStar' = u₂ ∧ y ≤ 3 then ⟨1, by omega⟩
        else if sStar' = u₁ then
          if X > 3 then ⟨0, by omega⟩
          else if y > 3 then ⟨1, by omega⟩
          else ⟨2, by omega⟩
        else ⟨2, by omega⟩
      have horc_dec : (lazyMTS3Alg s₀).step pastReqs r pastAns
          ((lazyMTS3Oracle s₀).advice pastReqs r rest pastAns) =
          decodeMTS3 s u₁ u₂ X y targetCode := by
        rw [hstep_dec]
        dsimp only [lazyMTS3Oracle]
        have hσeq : pastReqs ++ r :: rest = σ := hσ
        simp only [s, acc, u₁, u₂, m, x, X, y, hσeq, sStar', targetCode, Equiv.apply_symm_apply]
      let val : Fin 3 → ℝ := fun z =>
        (if s = z then (0 : ℝ) else 1) +
          (if z = s then x else if z = u₁ then 0 else y) +
          mts3Pot z sStar' 0
      have hval_nn : ∀ z : Fin 3, 0 ≤ val z := fun z => by
        have hp : 0 ≤ mts3Pot z sStar' 0 := mts3Pot_nonneg z sStar' le_rfl (by norm_num)
        dsimp only [val]
        split_ifs <;> linarith
      have hval_eq : ∀ z : Fin 3,
          (unifDist s z : ℝ) + (r z : ℝ) + mts3Pot z sStar' 0 = m + val z := by
        intro z
        have hd : (unifDist s z : ℝ) = if s = z then 0 else 1 := unifDist_coe_eq_ite s z
        rw [hd]
        dsimp only [val]
        have hz : z = s ∨ z = u₁ ∨ z = u₂ := hu.2.2.2.2 z
        rcases hz with rfl | rfl | rfl
        · simp only [↓reduceIte, x]; ring
        · simp only [hu01, hu01.symm, ↓reduceIte, hmu1_eq]; ring
        · simp only [hu02, hu02.symm, hu12.symm, ↓reduceIte]; dsimp only [y]; ring
      set T : ℝ := (29 / 20 : ℝ) * (mtsScheduleCost sStar' rest tailOff : ℝ)
      have hT_nn : 0 ≤ T := by positivity
      have hbound_z : ∀ z : Fin 3,
          mtsStepCostFn s₀ pastReqs r pastAns z +
            expectedAdditiveFrom (mtsStepCostFn s₀) (lazyMTS3Alg s₀).toPMF
              ((lazyMTS3Oracle s₀).toPMF (lazyMTS3Alg s₀)) (2 / 3) (by norm_num) (by norm_num)
              (pastReqs ++ [r]) rest (pastAns ++ [z]) ≤
            ENNReal.ofReal (m + T + val z) := fun z => by
        refine (hstep_ih z).trans_eq ?_
        rw [hacc_next, hval_eq z]
        congr 1; ring
      have hsum_buf : (∑ buf : Fin (lazyMTS3Alg s₀).bufLen → Bool,
            ENNReal.ofReal (m + T + val ((lazyMTS3Alg s₀).step pastReqs r pastAns buf))) =
          ENNReal.ofReal (∑ idx : Fin 16384, (m + T + val (decodeMTS3 s u₁ u₂ X y idx))) := by
        rw [ENNReal.ofReal_sum_of_nonneg
          (fun idx _ => by linarith [hval_nn (decodeMTS3 s u₁ u₂ X y idx)])]
        simp_rw [hstep_dec]
        exact Equiv.sum_comp bufEquiv14
          (fun idx => ENNReal.ofReal (m + T + val (decodeMTS3 s u₁ u₂ X y idx)))
      have hstep_comb :
          ENNReal.ofReal (2 / 3 : ℝ) *
              (mtsStepCostFn s₀ pastReqs r pastAns
                  ((lazyMTS3Alg s₀).step pastReqs r pastAns
                    ((lazyMTS3Oracle s₀).advice pastReqs r rest pastAns)) +
                expectedAdditiveFrom (mtsStepCostFn s₀) (lazyMTS3Alg s₀).toPMF
                  ((lazyMTS3Oracle s₀).toPMF (lazyMTS3Alg s₀)) (2 / 3) (by norm_num) (by norm_num)
                  (pastReqs ++ [r]) rest
                  (pastAns ++ [(lazyMTS3Alg s₀).step pastReqs r pastAns
                    ((lazyMTS3Oracle s₀).advice pastReqs r rest pastAns)])) +
            ENNReal.ofReal (1 / 3 : ℝ) * (ENNReal.ofReal (1 / 16384 : ℝ) *
              ∑ buf : Fin (lazyMTS3Alg s₀).bufLen → Bool,
                (mtsStepCostFn s₀ pastReqs r pastAns
                    ((lazyMTS3Alg s₀).step pastReqs r pastAns buf) +
                  expectedAdditiveFrom (mtsStepCostFn s₀) (lazyMTS3Alg s₀).toPMF
                    ((lazyMTS3Oracle s₀).toPMF (lazyMTS3Alg s₀)) (2 / 3) (by norm_num) (by norm_num)
                    (pastReqs ++ [r]) rest
                    (pastAns ++ [(lazyMTS3Alg s₀).step pastReqs r pastAns buf]))) ≤
          ENNReal.ofReal ((2 / 3 : ℝ) * (m + T + val (decodeMTS3 s u₁ u₂ X y targetCode)) +
            (1 / 3 : ℝ) * ((1 / 16384 : ℝ) *
              ∑ idx : Fin 16384, (m + T + val (decodeMTS3 s u₁ u₂ X y idx)))) := by
        have h1 := mul_le_mul_right
          (hbound_z ((lazyMTS3Alg s₀).step pastReqs r pastAns
            ((lazyMTS3Oracle s₀).advice pastReqs r rest pastAns)))
          (ENNReal.ofReal (2 / 3 : ℝ))
        conv at h1 => rhs; rw [horc_dec]
        have h2 : (∑ buf : Fin (lazyMTS3Alg s₀).bufLen → Bool,
              (mtsStepCostFn s₀ pastReqs r pastAns
                  ((lazyMTS3Alg s₀).step pastReqs r pastAns buf) +
                expectedAdditiveFrom (mtsStepCostFn s₀) (lazyMTS3Alg s₀).toPMF
                  ((lazyMTS3Oracle s₀).toPMF (lazyMTS3Alg s₀)) (2 / 3) (by norm_num) (by norm_num)
                  (pastReqs ++ [r]) rest
                  (pastAns ++ [(lazyMTS3Alg s₀).step pastReqs r pastAns buf]))) ≤
            ENNReal.ofReal (∑ idx : Fin 16384, (m + T + val (decodeMTS3 s u₁ u₂ X y idx))) := by
          rw [← hsum_buf]
          exact Finset.sum_le_sum fun buf _ => hbound_z _
        refine (add_le_add h1 (mul_le_mul_right (mul_le_mul_right h2 _) _)).trans_eq ?_
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add]
        · exact mul_nonneg (by norm_num) (by linarith [hval_nn (decodeMTS3 s u₁ u₂ X y targetCode)])
        · exact mul_nonneg (by norm_num) (mul_nonneg (by norm_num)
            (Finset.sum_nonneg fun idx _ => by linarith [hval_nn (decodeMTS3 s u₁ u₂ X y idx)]))
      refine hstep_comb.trans (ENNReal.ofReal_le_ofReal ?_)
      have hsum_split : (∑ idx : Fin 16384, (m + T + val (decodeMTS3 s u₁ u₂ X y idx))) =
          16384 * (m + T) + ∑ idx : Fin 16384, val (decodeMTS3 s u₁ u₂ X y idx) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        norm_num
      rw [hsum_split, hsched_eq]
      have hmain : (2 / 3 : ℝ) * val (decodeMTS3 s u₁ u₂ X y targetCode) +
            (1 / 3 : ℝ) * ((1 / 16384 : ℝ) *
              ∑ idx : Fin 16384, val (decodeMTS3 s u₁ u₂ X y idx)) ≤
          mts3Pot s sStar' acc +
            (29 / 20 : ℝ) * (if sStar' = s then x else if sStar' = u₁ then 0 else y) :=
        reset_step_real_ineq s u₁ u₂ sStar' hu01 hu02 hu12 (hu.2.2.2.2 sStar')
          hacc0 hacc_lt hx_nn hX_lt hy_nn
      have hmove : mts3Pot s sStar' acc ≤
          mts3Pot s sStar acc + (29 / 20 : ℝ) * (unifDist sStar sStar' : ℝ) :=
        mts3Pot_move_le s sStar sStar' hacc0 hacc_lt
      have hrstar : (r sStar' : ℝ) =
          m + (if sStar' = s then x else if sStar' = u₁ then 0 else y) := by
        have hs' : sStar' = s ∨ sStar' = u₁ ∨ sStar' = u₂ := hu.2.2.2.2 sStar'
        rcases hs' with h0 | h1 | h2
        · rw [h0]; simp only [↓reduceIte, x]; ring
        · rw [h1]; simp only [hu01.symm, ↓reduceIte, hmu1_eq]; ring
        · rw [h2]; simp only [hu02.symm, hu12.symm, ↓reduceIte]; dsimp only [y]; ring
      rw [hrstar]
      have hTeq : T = (29 / 20 : ℝ) * (mtsScheduleCost sStar' rest tailOff : ℝ) := rfl
      linarith [hmain, hmove, hm_nn, hTeq]

/-- `lazyMTS3Alg` with `lazyMTS3Oracle` is **strictly `29 / 20`-competitive (`1.45 < 1.5`,
`b = 0`)** at `α = 2 / 3` on the 3-state uniform MTS `unifMTSGame (Fin 3) s₀`. -/
theorem lazyMTS3_strictly_competitive (s₀ : Fin 3) :
    (lazyMTS3Alg s₀).IsStrictlyCompetitive (unifMTSGame (Fin 3) s₀) (lazyMTS3Oracle s₀)
      (2 / 3) (by norm_num) (by norm_num) (ENNReal.ofReal (29 / 20 : ℝ)) := by
  intro σ
  change expectedCost (unifMTSGame (Fin 3) s₀) (lazyMTS3Alg s₀).toPMF
      ((lazyMTS3Oracle s₀).toPMF (lazyMTS3Alg s₀)) (2 / 3) (by norm_num) (by norm_num) σ ≤ _
  rw [unifMTSGame_expectedCost_eq]
  have hle := lazyMTS3_expectedAdditive_le s₀ σ σ [] [] s₀ (optSchedule3 s₀ σ) rfl rfl (by simp)
  have hacc0 : mtsExcess s₀ [] [] = 0 := rfl
  have hpot0 : mts3Pot (([] : List (Fin 3)).getLastD s₀) s₀ (mtsExcess s₀ [] []) = 0 := by
    simp [hacc0, mts3Pot]
  rw [hpot0, zero_add, ENNReal.ofReal_mul (by norm_num)] at hle
  have hopt := (optSchedule3_spec s₀ σ).2
  rw [ENNReal.ofReal_eq_coe_nnreal (mtsScheduleCost s₀ σ (optSchedule3 s₀ σ)).coe_nonneg] at hle
  have hcoe : (↑(mtsScheduleCost s₀ σ (optSchedule3 s₀ σ) : ℝ≥0) : ℝ≥0∞) =
      (unifMTSGame (Fin 3) s₀).optCost σ := hopt
  simpa [hcoe] using hle

/-- **Case-2 Refutation of Theorem `intro-theorem:unif-mts-lazy-lower-bound` (`main.tex:324-330`)**:
On `n = 3` states (`Fin 3`) at infusion parameter `α = 2 / 3`, it is FALSE that every lazy
randomness-oblivious uniform MTS algorithm with RIA has competitive ratio at least
`min H_{3 - 1} (1 / α) = 3 / 2`: `lazyMTS3Alg s₀` with `lazyMTS3Oracle s₀` is 100% lazy,
14-bit randomness-oblivious, and strictly `29 / 20`-competitive (`1.45 < 1.5`, `b = 0`). -/
theorem not_unifMTS_lazy_lower_bound (s₀ : Fin 3) :
    ¬ (∀ (A : BitBufferRIAAlg (Fin 3 → ℝ≥0) (Fin 3))
        (O : BitBufferOracle (Fin 3 → ℝ≥0) (Fin 3) A.bufLen) (c : ℝ≥0∞),
        IsLazyMTSRIA s₀ A.toPMF (O.toPMF A) →
        A.IsCompetitive (unifMTSGame (Fin 3) s₀) O (2 / 3) (by norm_num) (by norm_num) c →
        min (ENNReal.ofReal (harmonic (3 - 1))) (1 / ENNReal.ofReal (2 / 3 : ℝ)) ≤ c) := by
  intro h
  have hle := h (lazyMTS3Alg s₀) (lazyMTS3Oracle s₀) (ENNReal.ofReal (29 / 20 : ℝ))
    (isLazyMTSRIA_lazyMTS3 s₀) (lazyMTS3_strictly_competitive s₀).isCompetitive
  have hh2 : ENNReal.ofReal (harmonic (3 - 1)) = ENNReal.ofReal (3 / 2 : ℝ) := by
    have hq : (harmonic 2 : ℚ) = 3 / 2 := by simp [harmonic]; norm_num
    have hr : ((harmonic 2 : ℚ) : ℝ) = 3 / 2 := by rw [hq]; norm_num
    simpa using congrArg ENNReal.ofReal hr
  have hinv : (1 : ℝ≥0∞) / ENNReal.ofReal (2 / 3 : ℝ) = ENNReal.ofReal (3 / 2 : ℝ) := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by norm_num,
      ← ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  rw [hh2, hinv, min_self] at hle
  have hlt : ENNReal.ofReal (29 / 20 : ℝ) < ENNReal.ofReal (3 / 2 : ℝ) :=
    (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  exact not_lt_of_ge hle hlt

/-- Non-vacuity witness for the Section 1.1 / 6.2 lazy uniform MTS refutation on `Fin 3`, initial
state `0`, and `α = 2 / 3`. -/
theorem unifMTS_lazy_lowerBound_refutation_nonvacuous :
    Fintype.card (Fin 3) = 3 ∧
      IsLazyMTSRIA (0 : Fin 3) (lazyMTS3Alg 0).toPMF ((lazyMTS3Oracle 0).toPMF (lazyMTS3Alg 0)) ∧
      (lazyMTS3Alg 0).IsStrictlyCompetitive (unifMTSGame (Fin 3) 0) (lazyMTS3Oracle 0)
        (2 / 3) (by norm_num) (by norm_num) (ENNReal.ofReal (29 / 20 : ℝ)) :=
  ⟨by decide, isLazyMTSRIA_lazyMTS3 0, lazyMTS3_strictly_competitive 0⟩

end LazyMTS3Counterexample

end Papers.arxiv_2302_05366
