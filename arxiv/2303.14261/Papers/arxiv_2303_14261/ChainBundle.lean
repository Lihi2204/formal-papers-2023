module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Dukhovny, "Maximum Relative
   Divergence Principle for Grading Functions on Direct Products of Chains", arXiv:2303.14261,
   https://arxiv.org/abs/2303.14261. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_14261.Basic
public import PaperLib.Order.MobiusInversion.MaximalChainBound
public import Mathlib.Order.Fin.Tuple
public import Mathlib.Order.Interval.Finset.Fin

/-!
# Chain Bundles, Maximal Chains, and Relative Divergence on Product Posets

Formalizes Section 3 of Alexander Dukhovny,
*Maximum Relative Divergence Principle for Grading Functions on Direct Products of Chains*
(`arXiv:2303.14261`).

## Main declarations

- `Papers.arxiv_2303_14261.ChainBundle`: direct product `∏ r : Fin R, Fin (n r + 1)` of `R`
  finite totally ordered chains equipped with the componentwise partial order.
- `Papers.arxiv_2303_14261.height` and `naturalGF`: height function
  `N(\vec{i}) = i_1 + \dots + i_R` and proof that it is strictly order-monotone.
- `Papers.arxiv_2303_14261.MaximalChain`: step-by-step maximal chain from `⊥` to `⊤` of
  step length `L = \sum_{r=1}^R n_r` (`L + 1` elements), connected to
  `PosetChain.IsMaximalChainIcc`, together with existence (`canonicalMaximalChain`) and
  covering (`exists_maximalChain_through`).
- `Papers.arxiv_2303_14261.relDivAlong` and `bundleRelDiv`: relative divergence along a
  maximal chain and minimum relative divergence `\mathcal{D}(F \Vert G)\vert_W` across all
  maximal chains in `W`.
- `Papers.arxiv_2303_14261.singleChainLinearFeasibleInfeasible`,
  `singleChainLagrange_imp_exp`, `singleChainExpFamily_isMax`, and
  `singleChainGeometric_specialCase`: single-chain MRDP under a linear increment constraint.

## Source correspondence

- `\label{RD and MRDP on Bundles}` (Section 3): `ChainBundle`, `height`, `naturalGF`,
  `IsAdjacent`, `MaximalChain`, `canonicalMaximalChain`, `exists_maximalChain_through`.
- `\label{RD on W}`: `relDivAlong`, `bundleRelDiv`, `bundleRelDiv_le_relDivAlong`,
  `exists_maximalChain_bundleRelDiv_eq`.
- `\label{one chain, mu}`: `singleChainLinearFeasibleInfeasible`, `singleChainLinearConstCoeff`,
  `singleChainLagrange_imp_exp`, `singleChainExpFamily_isMax`,
  `singleChainGeometric_specialCase`.

## Formalization Notes

- In Section 3 (`main.tex` lines 201 and 220), the text writes that maximal chains have
  `K = 1 + n_1 + \dots + n_R` elements and indexes them `k = 0, 1, \dots, K` with `K`
  increments `k = 1, \dots, K`. The number of vertices is `1 + \sum_{r=1}^R n_r`, while the
  number of increments (steps) is `L = \sum_{r=1}^R n_r`; `MaximalChain` indexes vertices by
  `Fin (totalSteps n + 1)` and increments by `Fin (totalSteps n)`.
-/

@[expose] public section

namespace Papers.arxiv_2303_14261

open scoped BigOperators

/-! ### Chain Bundles and Natural Height Grading Function -/

/-- Direct product (chain bundle) `W = X_1 \times \dots \times X_R` where each chain `X_r` is
order-isomorphic to `{0, 1, ..., n_r}`. -/
abbrev ChainBundle {R : ℕ} (n : Fin R → ℕ) : Type :=
  (r : Fin R) → Fin (n r + 1)

/-- Total number of unit steps `L = \sum_{r=1}^R n_r` in any maximal chain of `ChainBundle n`. -/
def totalSteps {R : ℕ} (n : Fin R → ℕ) : ℕ :=
  ∑ r : Fin R, n r

theorem totalSteps_def {R : ℕ} (n : Fin R → ℕ) :
    totalSteps n = ∑ r : Fin R, n r :=
  rfl

@[simp]
theorem totalSteps_zero (n : Fin 0 → ℕ) :
    totalSteps n = 0 := by
  simp [totalSteps_def]

theorem totalSteps_succ {R : ℕ} (n : Fin (R + 1) → ℕ) :
    totalSteps n = n 0 + totalSteps (Fin.tail n) := by
  simp only [totalSteps_def, Fin.sum_univ_succ]
  rfl

/-- Integer height `N(\vec{i}) = \sum_{r=1}^R i_r` of an element in a chain bundle. -/
def height {R : ℕ} {n : Fin R → ℕ} (x : ChainBundle n) : ℕ :=
  ∑ r : Fin R, (x r : ℕ)

theorem height_def {R : ℕ} {n : Fin R → ℕ} (x : ChainBundle n) :
    height x = ∑ r : Fin R, (x r : ℕ) :=
  rfl

@[simp]
theorem height_bot {R : ℕ} (n : Fin R → ℕ) :
    height (⊥ : ChainBundle n) = 0 := by
  simp only [height_def]
  exact Finset.sum_eq_zero fun _ _ ↦ rfl

@[simp]
theorem height_top {R : ℕ} (n : Fin R → ℕ) :
    height (⊤ : ChainBundle n) = totalSteps n := by
  simp [height_def, totalSteps_def, Pi.top_apply]

theorem height_le_totalSteps {R : ℕ} {n : Fin R → ℕ} (x : ChainBundle n) :
    height x ≤ totalSteps n := by
  simp only [height_def, totalSteps_def]
  exact Finset.sum_le_sum fun r _ ↦ Nat.lt_succ_iff.mp (x r).2

theorem height_strictMono {R : ℕ} {n : Fin R → ℕ} :
    StrictMono (height (n := n)) := by
  intro x y hxy
  rw [Pi.lt_def] at hxy
  obtain ⟨hle, r₀, hlt⟩ := hxy
  simp only [height_def]
  exact Finset.sum_lt_sum (fun r _ ↦ hle r) ⟨r₀, Finset.mem_univ r₀, hlt⟩

/-- Real-valued natural height grading function `N(\vec{i}) = i_1 + \dots + i_R` on
`ChainBundle n`. -/
def naturalGF {R : ℕ} {n : Fin R → ℕ} (x : ChainBundle n) : ℝ :=
  (height x : ℝ)

theorem naturalGF_apply {R : ℕ} {n : Fin R → ℕ} (x : ChainBundle n) :
    naturalGF x = (height x : ℝ) :=
  rfl

@[simp]
theorem naturalGF_bot {R : ℕ} (n : Fin R → ℕ) :
    naturalGF (⊥ : ChainBundle n) = 0 := by
  simp [naturalGF_apply]

@[simp]
theorem naturalGF_top {R : ℕ} (n : Fin R → ℕ) :
    naturalGF (⊤ : ChainBundle n) = (totalSteps n : ℝ) := by
  simp [naturalGF_apply]

/-- The natural height function `N` is a strictly order-monotone grading function on
`ChainBundle n`. -/
theorem strictMono_naturalGF {R : ℕ} (n : Fin R → ℕ) :
    StrictMono (naturalGF (n := n)) := by
  intro x y hxy
  exact Nat.cast_lt.mpr (height_strictMono hxy)

/-! ### Adjacency and Maximal Chains in Chain Bundles -/

/-- Two elements `x, y` of a chain bundle are adjacent (`y` covers `x`) if they agree on all
coordinates except one `r₀`, where `y r₀ = x r₀ + 1`. -/
def IsAdjacent {R : ℕ} {n : Fin R → ℕ} (x y : ChainBundle n) : Prop :=
  ∃ r₀ : Fin R, (y r₀ : ℕ) = (x r₀ : ℕ) + 1 ∧ ∀ r ≠ r₀, y r = x r

theorem IsAdjacent.lt {R : ℕ} {n : Fin R → ℕ} {x y : ChainBundle n} (h : IsAdjacent x y) :
    x < y := by
  obtain ⟨r₀, hr₀, hrest⟩ := h
  rw [Pi.lt_def]
  refine ⟨fun r ↦ ?_, r₀, ?_⟩
  · by_cases hr : r = r₀
    · subst hr
      exact Fin.le_iff_val_le_val.mpr (by omega)
    · rw [hrest r hr]
  · exact Fin.lt_def.mpr (by omega)

theorem IsAdjacent.height_succ {R : ℕ} {n : Fin R → ℕ} {x y : ChainBundle n}
    (h : IsAdjacent x y) :
    height y = height x + 1 := by
  obtain ⟨r₀, hr₀, hrest⟩ := h
  simp only [height_def]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₀),
    ← Finset.add_sum_erase _ (fun r ↦ (x r : ℕ)) (Finset.mem_univ r₀)]
  have hsum : ∑ r ∈ Finset.univ.erase r₀, (y r : ℕ) =
      ∑ r ∈ Finset.univ.erase r₀, (x r : ℕ) := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [hrest r (Finset.ne_of_mem_erase hr)]
  omega

/-- A maximal chain `MC` in `ChainBundle n` is a step-by-step sequence
`\vec{i}(0), \vec{i}(1), \dots, \vec{i}(L)` of adjacent elements from `\vec{0}` to `\vec{n}`,
where `L = totalSteps n`. -/
@[ext]
structure MaximalChain {R : ℕ} (n : Fin R → ℕ) where
  /-- Sequence of vertices along the maximal chain. -/
  step : Fin (totalSteps n + 1) → ChainBundle n
  /-- Starts at the minimal element `\vec{0}`. -/
  step_zero : step 0 = ⊥
  /-- Ends at the maximal element `\vec{n}`. -/
  step_last : step (Fin.last (totalSteps n)) = ⊤
  /-- Consecutive vertices differ by `+1` in a single coordinate. -/
  step_adj : ∀ k : Fin (totalSteps n), IsAdjacent (step k.castSucc) (step k.succ)

theorem MaximalChain.strictMono_step {R : ℕ} {n : Fin R → ℕ} (mc : MaximalChain n) :
    StrictMono mc.step :=
  Fin.strictMono_iff_lt_succ.mpr fun k ↦ (mc.step_adj k).lt

theorem MaximalChain.height_step {R : ℕ} {n : Fin R → ℕ} (mc : MaximalChain n)
    (k : Fin (totalSteps n + 1)) :
    height (mc.step k) = (k : ℕ) := by
  induction k using Fin.inductionOn with
  | zero =>
    rw [mc.step_zero, height_bot, Fin.val_zero]
  | succ i ih =>
    rw [(mc.step_adj i).height_succ, ih, Fin.val_succ, Fin.val_castSucc]

/-- The vertex set of every `MaximalChain n` is a maximal chain in `[⊥, ⊤]` in the sense of
`PosetChain.IsMaximalChainIcc`. -/
theorem MaximalChain.isMaximalChainIcc {R : ℕ} {n : Fin R → ℕ} (mc : MaximalChain n) :
    let _ : DecidableLE (ChainBundle n) := Classical.decRel _
    let _ : DecidableLT (ChainBundle n) := Classical.decRel _
    let _ : LocallyFiniteOrder (ChainBundle n) := Fintype.toLocallyFiniteOrder
    PosetChain.IsMaximalChainIcc (⊥ : ChainBundle n) (⊤ : ChainBundle n)
      (Finset.univ.image mc.step) := by
  let _ : DecidableLE (ChainBundle n) := Classical.decRel _
  let _ : DecidableLT (ChainBundle n) := Classical.decRel _
  let _ : LocallyFiniteOrder (ChainBundle n) := Fintype.toLocallyFiniteOrder
  rw [PosetChain.isMaximalChainIcc_iff, PosetChain.mem_strictChainFinsetsIcc]
  refine ⟨⟨fun x _ ↦ Finset.mem_Icc.mpr ⟨bot_le, le_top⟩, ?_, ?_, ?_⟩, ?_⟩
  · intro x hx y hy hne
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact Or.inl (mc.strictMono_step hij)
    · exact absurd rfl hne
    · exact Or.inr (mc.strictMono_step hji)
  · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, mc.step_zero⟩
  · exact Finset.mem_image.mpr
      ⟨Fin.last (totalSteps n), Finset.mem_univ _, mc.step_last⟩
  · intro x _ hx hchain
    have hbot : ⊥ ∈ (↑(insert x (Finset.univ.image mc.step)) : Set (ChainBundle n)) :=
      Finset.mem_coe.mpr (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, mc.step_zero⟩))
    have htop : ⊤ ∈ (↑(insert x (Finset.univ.image mc.step)) : Set (ChainBundle n)) :=
      Finset.mem_coe.mpr (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨Fin.last (totalSteps n), Finset.mem_univ _, mc.step_last⟩))
    have hxmem : x ∈ (↑(insert x (Finset.univ.image mc.step)) : Set (ChainBundle n)) :=
      Finset.mem_coe.mpr (Finset.mem_insert_self x _)
    have hx_ne_bot : x ≠ ⊥ := fun h ↦ hx (h ▸
      Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, mc.step_zero⟩)
    have hx_ne_top : x ≠ ⊤ := fun h ↦ hx (h ▸
      Finset.mem_image.mpr ⟨Fin.last (totalSteps n), Finset.mem_univ _, mc.step_last⟩)
    have hlt_top : x < ⊤ := by
      rcases hchain hxmem htop hx_ne_top with h | h
      · exact h
      · exact absurd h (not_lt_of_ge le_top)
    have hlt_steps : height x < totalSteps n := by
      rw [← height_top n]
      exact height_strictMono hlt_top
    let idx : Fin (totalSteps n + 1) := ⟨height x, Nat.lt_succ_of_lt hlt_steps⟩
    have hymem : mc.step idx ∈ (↑(insert x (Finset.univ.image mc.step)) : Set (ChainBundle n)) :=
      Finset.mem_coe.mpr (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨idx, Finset.mem_univ idx, rfl⟩))
    have hxy_ne : x ≠ mc.step idx := fun h ↦ hx (h ▸
      Finset.mem_image.mpr ⟨idx, Finset.mem_univ idx, rfl⟩)
    rcases hchain hxmem hymem hxy_ne with hlt | hgt
    · have hh := height_strictMono hlt
      rw [mc.height_step] at hh
      exact lt_irrefl _ hh
    · have hh := height_strictMono hgt
      rw [mc.height_step] at hh
      exact lt_irrefl _ hh

private theorem step_congr {R : ℕ} {n : Fin R → ℕ} (mc : MaximalChain n)
    {j₁ j₂ : Fin (totalSteps n + 1)} (h : j₁ = j₂) :
    mc.step j₁ = mc.step j₂ :=
  congr_arg mc.step h

private theorem bundle_bot_val {R : ℕ} {n : Fin R → ℕ} (r : Fin R) :
    ((⊥ : ChainBundle n) r : ℕ) = 0 := rfl

private theorem bundle_top_val {R : ℕ} {n : Fin R → ℕ} (r : Fin R) :
    ((⊤ : ChainBundle n) r : ℕ) = n r := rfl

/-- Step map prepending chain `0` before a maximal chain `mcTail` on `Fin.tail n`. -/
def consStep {R : ℕ} (n : Fin (R + 1) → ℕ)
    (mcTail : MaximalChain (Fin.tail n))
    (k : Fin (totalSteps n + 1)) : ChainBundle n :=
  if hk : (k : ℕ) ≤ n 0 then
    Fin.cons ⟨k, Nat.lt_succ_of_le hk⟩ (⊥ : ChainBundle (Fin.tail n))
  else
    Fin.cons (Fin.last (n 0))
      (mcTail.step ⟨(k : ℕ) - n 0, by
        have hlen := totalSteps_succ n
        have hklt := k.2
        omega⟩)

theorem consStep_zero {R : ℕ} (n : Fin (R + 1) → ℕ)
    (mcTail : MaximalChain (Fin.tail n)) :
    consStep n mcTail 0 = ⊥ := by
  ext r
  rw [consStep, dite_eq_left]
  swap
  · simp only [Fin.val_zero]
    exact Nat.zero_le _
  refine Fin.cases ?_ ?_ r
  · rfl
  · intro j
    rfl

theorem consStep_last {R : ℕ} (n : Fin (R + 1) → ℕ)
    (mcTail : MaximalChain (Fin.tail n)) :
    consStep n mcTail (Fin.last (totalSteps n)) = ⊤ := by
  have hlen := totalSteps_succ n
  by_cases hn0 : totalSteps (Fin.tail n) = 0
  · ext r
    rw [consStep, dite_eq_left]
    swap
    · simp only [Fin.val_last]
      omega
    refine Fin.cases ?_ ?_ r
    · change (Fin.last (totalSteps n) : ℕ) = ((⊤ : ChainBundle n) 0 : ℕ)
      rw [bundle_top_val]
      simp only [Fin.val_last]
      omega
    · intro j
      have hnj : Fin.tail n j = 0 := by
        have hle : Fin.tail n j ≤ totalSteps (Fin.tail n) :=
          Finset.single_le_sum (f := Fin.tail n) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
        omega
      change ((⊥ : ChainBundle (Fin.tail n)) j : ℕ) = ((⊤ : ChainBundle n) j.succ : ℕ)
      rw [bundle_bot_val, bundle_top_val]
      change 0 = Fin.tail n j
      omega
  · ext r
    rw [consStep, dite_eq_right]
    swap
    · simp only [Fin.val_last]
      omega
    have hidx : (⟨(Fin.last (totalSteps n) : ℕ) - n 0, by simp only [Fin.val_last]; omega⟩ :
        Fin (totalSteps (Fin.tail n) + 1)) = Fin.last (totalSteps (Fin.tail n)) := by
      ext
      simp only [Fin.val_last]
      omega
    simp only [step_congr mcTail hidx, mcTail.step_last]
    refine Fin.cases ?_ ?_ r
    · rfl
    · intro j
      rfl

theorem consStep_adj {R : ℕ} (n : Fin (R + 1) → ℕ)
    (mcTail : MaximalChain (Fin.tail n)) (k : Fin (totalSteps n)) :
    IsAdjacent (consStep n mcTail k.castSucc) (consStep n mcTail k.succ) := by
  have hlen := totalSteps_succ n
  by_cases hk : (k : ℕ) + 1 ≤ n 0
  · refine ⟨0, ?_, fun r hr ↦ ?_⟩
    · rw [consStep, dite_eq_left, consStep, dite_eq_left]
      · change (k.succ : ℕ) = (k.castSucc : ℕ) + 1
        simp only [Fin.val_succ, Fin.val_castSucc]
      · simp only [Fin.val_castSucc]
        omega
      · simp only [Fin.val_succ]
        omega
    · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hr
      ext
      rw [consStep, dite_eq_left, consStep, dite_eq_left]
      · rfl
      · simp only [Fin.val_castSucc]
        omega
      · simp only [Fin.val_succ]
        omega
  · by_cases hkeq : (k : ℕ) = n 0
    · have htail_pos : 0 < totalSteps (Fin.tail n) := by
        have hklt := k.2
        omega
      let k0 : Fin (totalSteps (Fin.tail n)) := ⟨0, htail_pos⟩
      have hidx0 : (⟨(k.succ : ℕ) - n 0, by simp only [Fin.val_succ]; omega⟩ :
          Fin (totalSteps (Fin.tail n) + 1)) = k0.succ := by
        ext
        simp only [Fin.val_succ, k0]
        omega
      obtain ⟨j₀, hj₀_val, hj₀_rest⟩ := mcTail.step_adj k0
      have h0_val : (mcTail.step k0.castSucc j₀ : ℕ) = 0 := by
        have hk0c : k0.castSucc = 0 := rfl
        rw [step_congr mcTail hk0c, mcTail.step_zero, bundle_bot_val]
      refine ⟨j₀.succ, ?_, ?_⟩
      · rw [consStep, dite_eq_right, consStep, dite_eq_left]
        · simp only [step_congr mcTail hidx0]
          change (mcTail.step k0.succ j₀ : ℕ) = ((⊥ : ChainBundle (Fin.tail n)) j₀ : ℕ) + 1
          rw [bundle_bot_val]
          omega
        · simp only [Fin.val_castSucc]
          omega
        · simp only [Fin.val_succ]
          omega
      · intro r hr
        ext
        rw [consStep, dite_eq_right, consStep, dite_eq_left]
        · simp only [step_congr mcTail hidx0]
          cases r using Fin.cases with
          | zero =>
            change (Fin.last (n 0) : ℕ) = (k.castSucc : ℕ)
            simp only [Fin.val_last, Fin.val_castSucc]
            exact hkeq.symm
          | succ j =>
            have hne : j ≠ j₀ := fun h ↦ hr (congr_arg Fin.succ h)
            have hrestj := congr_arg Fin.val (hj₀_rest j hne)
            have hk0c : k0.castSucc = 0 := rfl
            rw [step_congr mcTail hk0c, mcTail.step_zero] at hrestj
            exact hrestj
        · simp only [Fin.val_castSucc]
          omega
        · simp only [Fin.val_succ]
          omega
    · let k' : Fin (totalSteps (Fin.tail n)) := ⟨(k : ℕ) - n 0, by omega⟩
      have hk'c : (⟨(k.castSucc : ℕ) - n 0, by simp only [Fin.val_castSucc]; omega⟩ :
          Fin (totalSteps (Fin.tail n) + 1)) = k'.castSucc := by
        ext
        simp [k']
      have hk's : (⟨(k.succ : ℕ) - n 0, by simp only [Fin.val_succ]; omega⟩ :
          Fin (totalSteps (Fin.tail n) + 1)) = k'.succ := by
        ext
        simp only [Fin.val_succ, k']
        omega
      obtain ⟨j₀, hj₀_val, hj₀_rest⟩ := mcTail.step_adj k'
      refine ⟨j₀.succ, ?_, ?_⟩
      · rw [consStep, dite_eq_right, consStep, dite_eq_right]
        · simp only [step_congr mcTail hk'c, step_congr mcTail hk's]
          exact hj₀_val
        · simp only [Fin.val_castSucc]
          omega
        · simp only [Fin.val_succ]
          omega
      · intro r hr
        ext
        rw [consStep, dite_eq_right, consStep, dite_eq_right]
        · simp only [step_congr mcTail hk'c, step_congr mcTail hk's]
          cases r using Fin.cases with
          | zero => rfl
          | succ j =>
            exact congr_arg Fin.val (hj₀_rest j (fun h ↦ hr (congr_arg Fin.succ h)))
        · simp only [Fin.val_castSucc]
          omega
        · simp only [Fin.val_succ]
          omega

/-- Explicit canonical maximal chain in `ChainBundle n` obtained by incrementing coordinates
sequentially from `0` to `R - 1`. -/
def canonicalMaximalChain {R : ℕ} (n : Fin R → ℕ) : MaximalChain n := by
  induction R with
  | zero =>
    refine ⟨fun _ ↦ ⊥, rfl, ?_, fun k ↦ Fin.elim0 (by
      have hk := k.2
      simp at hk)⟩
    ext r
    exact Fin.elim0 r
  | succ R ih =>
    let mcTail := ih (Fin.tail n)
    exact ⟨consStep n mcTail, consStep_zero n mcTail, consStep_last n mcTail,
      consStep_adj n mcTail⟩

instance instNonemptyMaximalChain {R : ℕ} (n : Fin R → ℕ) : Nonempty (MaximalChain n) :=
  ⟨canonicalMaximalChain n⟩

instance instFiniteMaximalChain {R : ℕ} (n : Fin R → ℕ) : Finite (MaximalChain n) :=
  Finite.of_injective MaximalChain.step fun _ _ h ↦ MaximalChain.ext h

/-- Every element `x` of a chain bundle `W` lies on at least one maximal chain (`main.tex`
line 201). -/
theorem exists_maximalChain_through {R : ℕ} {n : Fin R → ℕ} (x : ChainBundle n) :
    ∃ (mc : MaximalChain n) (k : Fin (totalSteps n + 1)), mc.step k = x := by
  let nLo : Fin R → ℕ := fun r ↦ (x r : ℕ)
  let nHi : Fin R → ℕ := fun r ↦ n r - (x r : ℕ)
  let mcLo := canonicalMaximalChain nLo
  let mcHi := canonicalMaximalChain nHi
  have hsum : totalSteps nLo + totalSteps nHi = totalSteps n := by
    simp only [totalSteps_def, nLo, nHi, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hle : (x r : ℕ) ≤ n r := Nat.lt_succ_iff.mp (x r).2
    omega
  let step : Fin (totalSteps n + 1) → ChainBundle n := fun k ↦
    if hk : (k : ℕ) ≤ totalSteps nLo then
      fun r ↦ ⟨(mcLo.step ⟨k, Nat.lt_succ_of_le hk⟩ r : ℕ), by
        have h1 := (mcLo.step ⟨k, Nat.lt_succ_of_le hk⟩ r).2
        have h2 := (x r).2
        dsimp [nLo] at h1
        omega⟩
    else
      fun r ↦ ⟨(x r : ℕ) + (mcHi.step ⟨(k : ℕ) - totalSteps nLo, by
          have hklt := k.2
          omega⟩ r : ℕ), by
        have h1 := (mcHi.step ⟨(k : ℕ) - totalSteps nLo, by
          have hklt := k.2
          omega⟩ r).2
        have h2 := (x r).2
        dsimp [nHi] at h1
        omega⟩
  have hstep0 : step 0 = ⊥ := by
    simp only [step, Fin.val_zero, Nat.zero_le, ↓reduceDIte]
    ext r
    have h0 : (⟨(0 : ℕ), Nat.lt_succ_of_le (Nat.zero_le _)⟩ : Fin (totalSteps nLo + 1)) = 0 := rfl
    simp only [step_congr mcLo h0, mcLo.step_zero]
    rfl
  have hsteplast : step (Fin.last (totalSteps n)) = ⊤ := by
    by_cases hhi0 : totalSteps nHi = 0
    · simp only [step, Fin.val_last, show totalSteps n ≤ totalSteps nLo by omega, ↓reduceDIte]
      have hlast_eq : (⟨totalSteps n, by omega⟩ : Fin (totalSteps nLo + 1)) =
          Fin.last (totalSteps nLo) := by
        ext
        simp only [Fin.val_last]
        omega
      ext r
      simp only [step_congr mcLo hlast_eq, mcLo.step_last]
      have hnr : nHi r = 0 := by
        have hle : nHi r ≤ totalSteps nHi :=
          Finset.single_le_sum (f := nHi) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
        omega
      have hle : (x r : ℕ) ≤ n r := Nat.lt_succ_iff.mp (x r).2
      change ((⊤ : ChainBundle nLo) r : ℕ) = ((⊤ : ChainBundle n) r : ℕ)
      rw [bundle_top_val, bundle_top_val]
      dsimp [nHi, nLo] at hnr ⊢
      omega
    · simp only [step, Fin.val_last, show ¬ totalSteps n ≤ totalSteps nLo by omega, ↓reduceDIte]
      have hlast_eq : (⟨totalSteps n - totalSteps nLo, by omega⟩ : Fin (totalSteps nHi + 1)) =
          Fin.last (totalSteps nHi) := by
        ext
        simp only [Fin.val_last]
        omega
      ext r
      simp only [step_congr mcHi hlast_eq, mcHi.step_last]
      have hle : (x r : ℕ) ≤ n r := Nat.lt_succ_iff.mp (x r).2
      change (x r : ℕ) + ((⊤ : ChainBundle nHi) r : ℕ) = ((⊤ : ChainBundle n) r : ℕ)
      rw [bundle_top_val, bundle_top_val]
      dsimp [nHi]
      omega
  have hadj : ∀ k : Fin (totalSteps n), IsAdjacent (step k.castSucc) (step k.succ) := by
    intro k
    by_cases hk : (k : ℕ) + 1 ≤ totalSteps nLo
    · simp only [step, Fin.val_castSucc, Fin.val_succ, show (k : ℕ) ≤ totalSteps nLo by omega,
        hk, ↓reduceDIte]
      let k' : Fin (totalSteps nLo) := ⟨k, by omega⟩
      have hk'c : (⟨(k : ℕ), by omega⟩ : Fin (totalSteps nLo + 1)) = k'.castSucc := rfl
      have hk's : (⟨(k : ℕ) + 1, by omega⟩ : Fin (totalSteps nLo + 1)) = k'.succ := rfl
      obtain ⟨r₀, hr₀_val, hr₀_rest⟩ := mcLo.step_adj k'
      refine ⟨r₀, ?_, fun r hr ↦ ?_⟩
      · simp only [step_congr mcLo hk's, step_congr mcLo hk'c]
        exact hr₀_val
      · ext
        simp only [step_congr mcLo hk's, step_congr mcLo hk'c]
        exact congr_arg Fin.val (hr₀_rest r hr)
    · by_cases hkeq : (k : ℕ) = totalSteps nLo
      · simp only [step, Fin.val_castSucc, Fin.val_succ,
          show (k : ℕ) ≤ totalSteps nLo by omega, show ¬ (k : ℕ) + 1 ≤ totalSteps nLo by omega,
          ↓reduceDIte]
        have hhi_pos : 0 < totalSteps nHi := by
          have hklt := k.2
          omega
        let k0 : Fin (totalSteps nHi) := ⟨0, hhi_pos⟩
        have hlast_eq : (⟨(k : ℕ), by omega⟩ : Fin (totalSteps nLo + 1)) =
            Fin.last (totalSteps nLo) := by
          ext
          simp [hkeq]
        have hsucc_eq : (⟨(k : ℕ) + 1 - totalSteps nLo, by have := k.2; omega⟩ :
            Fin (totalSteps nHi + 1)) = k0.succ := by
          ext
          simp [hkeq, k0]
        simp only [step_congr mcLo hlast_eq, mcLo.step_last, step_congr mcHi hsucc_eq]
        obtain ⟨r₀, hr₀_val, hr₀_rest⟩ := mcHi.step_adj k0
        have h0 : mcHi.step k0.castSucc = ⊥ := mcHi.step_zero
        rw [h0] at hr₀_val hr₀_rest
        rw [bundle_bot_val] at hr₀_val
        refine ⟨r₀, ?_, fun r hr ↦ ?_⟩
        · change (x r₀ : ℕ) + (mcHi.step k0.succ r₀ : ℕ) = ((⊤ : ChainBundle nLo) r₀ : ℕ) + 1
          rw [bundle_top_val]
          dsimp [nLo]
          omega
        · ext
          change (x r : ℕ) + (mcHi.step k0.succ r : ℕ) = ((⊤ : ChainBundle nLo) r : ℕ)
          rw [bundle_top_val]
          have hrestj := congr_arg Fin.val (hr₀_rest r hr)
          rw [bundle_bot_val] at hrestj
          dsimp [nLo]
          omega
      · simp only [step, Fin.val_castSucc, Fin.val_succ,
          show ¬ (k : ℕ) ≤ totalSteps nLo by omega,
          show ¬ (k : ℕ) + 1 ≤ totalSteps nLo by omega, ↓reduceDIte]
        let k' : Fin (totalSteps nHi) := ⟨(k : ℕ) - totalSteps nLo, by have := k.2; omega⟩
        have hk'c : (⟨(k : ℕ) - totalSteps nLo, by have := k.2; omega⟩ :
            Fin (totalSteps nHi + 1)) = k'.castSucc := rfl
        have hk's : (⟨(k : ℕ) + 1 - totalSteps nLo, by have := k.2; omega⟩ :
            Fin (totalSteps nHi + 1)) = k'.succ := by
          ext
          simp only [Fin.val_succ, k']
          omega
        simp only [step_congr mcHi hk'c, step_congr mcHi hk's]
        obtain ⟨r₀, hr₀_val, hr₀_rest⟩ := mcHi.step_adj k'
        refine ⟨r₀, ?_, fun r hr ↦ ?_⟩
        · simp only
          omega
        · ext
          simp only
          have := congr_arg Fin.val (hr₀_rest r hr)
          omega
  let mc : MaximalChain n := ⟨step, hstep0, hsteplast, hadj⟩
  let kx : Fin (totalSteps n + 1) := ⟨totalSteps nLo, by omega⟩
  refine ⟨mc, kx, ?_⟩
  simp only [mc, step, kx, le_refl, ↓reduceDIte]
  have hlast_eq : (⟨totalSteps nLo, Nat.lt_succ_of_le (le_refl _)⟩ : Fin (totalSteps nLo + 1)) =
      Fin.last (totalSteps nLo) := rfl
  ext r
  simp only [step_congr mcLo hlast_eq, mcLo.step_last]
  rfl

/-! ### Relative Divergence on Chain Bundles -/

/-- The `k`-th step increment `f_{MC}(\vec{i}(k)) = F(\vec{i}(k)) - F(\vec{i}(k - 1))` of `F`
along a maximal chain `MC`. -/
def chainStepIncrement {R : ℕ} {n : Fin R → ℕ} (mc : MaximalChain n)
    (F : ChainBundle n → ℝ) (k : Fin (totalSteps n)) : ℝ :=
  chainIncrement (fun j ↦ F (mc.step j)) k

theorem chainStepIncrement_apply {R : ℕ} {n : Fin R → ℕ} (mc : MaximalChain n)
    (F : ChainBundle n → ℝ) (k : Fin (totalSteps n)) :
    chainStepIncrement mc F k = F (mc.step k.succ) - F (mc.step k.castSucc) :=
  rfl

/-- Along any maximal chain, the natural height function `N` has constant unit increments
`f_{MC}(\vec{i}(k)) = 1` (`main.tex` line 235). -/
@[simp]
theorem chainStepIncrement_naturalGF {R : ℕ} {n : Fin R → ℕ} (mc : MaximalChain n)
    (k : Fin (totalSteps n)) :
    chainStepIncrement mc (naturalGF (n := n)) k = 1 := by
  rw [chainStepIncrement_apply, naturalGF_apply, naturalGF_apply, (mc.step_adj k).height_succ,
    Nat.cast_add, Nat.cast_one]
  ring

/-- Relative divergence `\mathcal{D}(F \Vert G)\vert_{MC}` along a specific maximal chain `MC`. -/
noncomputable def relDivAlong {R : ℕ} {n : Fin R → ℕ} (mc : MaximalChain n)
    (F G : ChainBundle n → ℝ) : ℝ :=
  chainRelDiv (fun j ↦ F (mc.step j)) (fun j ↦ G (mc.step j))

theorem relDivAlong_def {R : ℕ} {n : Fin R → ℕ} (mc : MaximalChain n)
    (F G : ChainBundle n → ℝ) :
    relDivAlong mc F G = chainRelDiv (fun j ↦ F (mc.step j)) (fun j ↦ G (mc.step j)) :=
  rfl

/-- Relative divergence `\mathcal{D}(F \Vert G)\vert_W := \min_{MC \subset W}
\mathcal{D}(F \Vert G)\vert_{MC}` on a chain bundle. -/
noncomputable def bundleRelDiv {R : ℕ} {n : Fin R → ℕ} (F G : ChainBundle n → ℝ) : ℝ :=
  sInf (Set.range fun mc : MaximalChain n ↦ relDivAlong mc F G)

theorem bundleRelDiv_def {R : ℕ} {n : Fin R → ℕ} (F G : ChainBundle n → ℝ) :
    bundleRelDiv F G = sInf (Set.range fun mc : MaximalChain n ↦ relDivAlong mc F G) :=
  rfl

/-- For every maximal chain `mc`, `\mathcal{D}(F \Vert G)\vert_W` is bounded above by
`\mathcal{D}(F \Vert G)\vert_{mc}`. -/
theorem bundleRelDiv_le_relDivAlong {R : ℕ} {n : Fin R → ℕ} (mc : MaximalChain n)
    (F G : ChainBundle n → ℝ) :
    bundleRelDiv F G ≤ relDivAlong mc F G := by
  rw [bundleRelDiv_def]
  exact csInf_le (Set.finite_range _).bddBelow (Set.mem_range_self mc)

/-- The minimum defining `\mathcal{D}(F \Vert G)\vert_W` is attained by some maximal chain. -/
theorem exists_maximalChain_bundleRelDiv_eq {R : ℕ} {n : Fin R → ℕ}
    (F G : ChainBundle n → ℝ) :
    ∃ mc : MaximalChain n, bundleRelDiv F G = relDivAlong mc F G := by
  rw [bundleRelDiv_def]
  have hfin := Set.finite_range (fun mc : MaximalChain n ↦ relDivAlong mc F G)
  obtain ⟨mc, hmc⟩ := hfin.isClosed.csInf_mem (Set.range_nonempty _) hfin.bddBelow
  exact ⟨mc, hmc.symm⟩

theorem le_bundleRelDiv_iff {R : ℕ} {n : Fin R → ℕ} (F G : ChainBundle n → ℝ) (c : ℝ) :
    c ≤ bundleRelDiv F G ↔ ∀ mc : MaximalChain n, c ≤ relDivAlong mc F G := by
  refine ⟨fun h mc ↦ le_trans h (bundleRelDiv_le_relDivAlong mc F G), fun h ↦ ?_⟩
  obtain ⟨mc, hmc⟩ := exists_maximalChain_bundleRelDiv_eq F G
  rw [hmc]
  exact h mc

/-- Shift invariance on a chain bundle: `\mathcal{D}((c_1 + F) \Vert (c_2 + G))\vert_W =
\mathcal{D}(F \Vert G)\vert_W`. -/
@[simp]
theorem bundleRelDiv_add_const {R : ℕ} {n : Fin R → ℕ} (c₁ c₂ : ℝ)
    (F G : ChainBundle n → ℝ) :
    bundleRelDiv (fun x ↦ c₁ + F x) (fun x ↦ c₂ + G x) = bundleRelDiv F G := by
  simp only [bundleRelDiv_def, relDivAlong_def, chainRelDiv_add_const]

/-- Positive homogeneity on a chain bundle: `\mathcal{D}(c F \Vert c G)\vert_W =
c \mathcal{D}(F \Vert G)\vert_W` for `c > 0`. -/
theorem bundleRelDiv_smul_smul {R : ℕ} {n : Fin R → ℕ} {c : ℝ} (hc : 0 < c)
    (F G : ChainBundle n → ℝ) :
    bundleRelDiv (fun x ↦ c * F x) (fun x ↦ c * G x) = c * bundleRelDiv F G := by
  apply le_antisymm
  · obtain ⟨mc, hmc⟩ := exists_maximalChain_bundleRelDiv_eq F G
    calc
      bundleRelDiv (fun x ↦ c * F x) (fun x ↦ c * G x)
          ≤ relDivAlong mc (fun x ↦ c * F x) (fun x ↦ c * G x) := bundleRelDiv_le_relDivAlong mc _ _
      _ = c * relDivAlong mc F G := chainRelDiv_smul_smul hc _ _
      _ = c * bundleRelDiv F G := by rw [hmc]
  · obtain ⟨mc, hmc⟩ := exists_maximalChain_bundleRelDiv_eq (fun x ↦ c * F x) (fun x ↦ c * G x)
    calc
      c * bundleRelDiv F G
          ≤ c * relDivAlong mc F G :=
            mul_le_mul_of_nonneg_left (bundleRelDiv_le_relDivAlong mc F G) (le_of_lt hc)
      _ = relDivAlong mc (fun x ↦ c * F x) (fun x ↦ c * G x) :=
            (chainRelDiv_smul_smul hc _ _).symm
      _ = bundleRelDiv (fun x ↦ c * F x) (fun x ↦ c * G x) := hmc.symm

/-! ### Single-Chain MRDP with a Linear Increment Constraint -/

/-- **Domain emptiness (`main.tex` line 263)**: When `M > 0` and `n ≥ 1`, if either
`c_i > \mu / M` for all `i` or `c_i < \mu / M` for all `i`, there is no nonnegative increment
vector `f` satisfying `\sum_{i=1}^n f_i = M` and `\sum_{i=1}^n c_i f_i = \mu`. -/
theorem singleChainLinearFeasibleInfeasible {n : ℕ} (hn : 0 < n) {M μ : ℝ} (hM : 0 < M)
    (c : Fin n → ℝ)
    (hc : (∀ i : Fin n, μ / M < c i) ∨ (∀ i : Fin n, c i < μ / M))
    (f : Fin n → ℝ) (hf0 : ∀ i, 0 ≤ f i) (hfM : ∑ i : Fin n, f i = M) :
    ∑ i : Fin n, c i * f i ≠ μ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hex : ∃ i : Fin n, 0 < f i := by
    by_contra h
    push Not at h
    have hf_zero : ∀ i : Fin n, f i = 0 := fun i ↦ le_antisymm (h i) (hf0 i)
    simp [hf_zero] at hfM
    linarith
  obtain ⟨i₀, hi₀⟩ := hex
  rcases hc with hgt | hlt
  · have hsum : ∑ i : Fin n, (μ / M) * f i < ∑ i : Fin n, c i * f i := by
      refine Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_right (le_of_lt (hgt i)) (hf0 i))
        ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_right (hgt i₀) hi₀⟩
    rw [← Finset.mul_sum, hfM, div_mul_cancel₀ _ (ne_of_gt hM)] at hsum
    exact ne_of_gt hsum
  · have hsum : ∑ i : Fin n, c i * f i < ∑ i : Fin n, (μ / M) * f i := by
      refine Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_right (le_of_lt (hlt i)) (hf0 i))
        ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_right (hlt i₀) hi₀⟩
    rw [← Finset.mul_sum, hfM, div_mul_cancel₀ _ (ne_of_gt hM)] at hsum
    exact ne_of_lt hsum

/-- **Constant coefficient case (`main.tex` line 265)**: When `c_i = \mu / M` for all `i`,
every increment vector summing to `M` automatically satisfies `\sum c_i f_i = \mu`, and the
linear grading function `F^*(i) = i (M / n)` maximizes `\mathcal{D}(F \Vert I)\vert_W`. -/
theorem singleChainLinearConstCoeff {n : ℕ} (hn : 0 < n) {M μ : ℝ} (hM : 0 < M)
    (c : Fin n → ℝ) (hc : ∀ i : Fin n, c i = μ / M)
    (F : Fin (n + 1) → ℝ) (hF : StrictMono F) (hF0 : F 0 = 0) (hFLast : F (Fin.last n) = M) :
    (∑ i : Fin n, c i * chainIncrement F i = μ) ∧
      chainRelDiv F (ordinalGF n) ≤
        chainRelDiv (fun i : Fin (n + 1) ↦ (i : ℝ) * (M / (n : ℝ))) (ordinalGF n) := by
  refine ⟨?_, ?_⟩
  · simp_rw [hc, ← Finset.mul_sum, sum_chainIncrement, hFLast, hF0, sub_zero]
    exact div_mul_cancel₀ _ (ne_of_gt hM)
  · have hlin : (fun i : Fin (n + 1) ↦ (i : ℝ) * (M / (n : ℝ))) =
        fun i : Fin (n + 1) ↦ M * ((i : ℝ) / (n : ℝ)) := by
      ext i
      ring
    rw [hlin, chainRelDiv_linearGF hn hM]
    let knots : Fin 2 → ℕ := ![0, n]
    let vals : Fin 2 → ℝ := ![0, M]
    have hk0 : knots 0 = 0 := rfl
    have hkLast : knots (Fin.last 1) = n := rfl
    have hmono : StrictMono knots := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
      fin_cases i
      exact hn
    have hvals : StrictMono vals := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
      fin_cases i
      exact hM
    have hknots : ∀ k : Fin 2,
        F ⟨knots k, Nat.lt_succ_of_le (hkLast ▸ hmono.monotone (Fin.le_last k))⟩ = vals k := by
      intro k
      fin_cases k
      · exact hF0
      · exact hFLast
    have hle := chainRelDiv_le_piecewiseLinearGF knots vals hk0 hkLast hmono hvals F hF hknots
    rw [chainRelDiv_piecewiseLinearGF knots vals hk0 hkLast hmono hvals] at hle
    simpa [knots, vals] using hle

/-- **Lagrange multiplier formula (`\label{one chain, mu}`, lines 269–282)**: Any positive
increment vector `f_i > 0` satisfying `-\ln f_i - 1 - \alpha - c_i \beta = 0` has the
exponential-family form `f_i = a b^{c_i}` with `a = \exp(-1 - \alpha) > 0` and
`b = \exp(-\beta) > 0`, and the linear constraints become `a \sum b^{c_i} = M` and
`a \sum c_i b^{c_i} = \mu`. -/
theorem singleChainLagrange_imp_exp {n : ℕ} {M μ α β : ℝ} (c f : Fin n → ℝ)
    (hf_pos : ∀ i : Fin n, 0 < f i)
    (hlag : ∀ i : Fin n, -Real.log (f i) - 1 - α - c i * β = 0)
    (hfM : ∑ i : Fin n, f i = M) (hfμ : ∑ i : Fin n, c i * f i = μ) :
    let a := Real.exp (-1 - α)
    let b := Real.exp (-β)
    0 < a ∧ 0 < b ∧ (∀ i : Fin n, f i = a * b ^ (c i)) ∧
      a * (∑ i : Fin n, b ^ (c i)) = M ∧
      a * (∑ i : Fin n, c i * b ^ (c i)) = μ := by
  dsimp only
  have hlog : ∀ i : Fin n, Real.log (f i) = -1 - α - c i * β := fun i ↦ by linarith [hlag i]
  have hf_eq : ∀ i : Fin n, f i = Real.exp (-1 - α) * (Real.exp (-β)) ^ (c i) := by
    intro i
    calc
      f i = Real.exp (Real.log (f i)) := (Real.exp_log (hf_pos i)).symm
      _ = Real.exp ((-1 - α) + (-β) * c i) := by
        rw [hlog i]
        congr 1
        ring
      _ = Real.exp (-1 - α) * Real.exp ((-β) * c i) := Real.exp_add _ _
      _ = Real.exp (-1 - α) * (Real.exp (-β)) ^ (c i) := by
        rw [Real.rpow_def_of_pos (Real.exp_pos (-β)), Real.log_exp]
  refine ⟨Real.exp_pos _, Real.exp_pos _, hf_eq, ?_, ?_⟩
  · calc
      Real.exp (-1 - α) * ∑ i : Fin n, (Real.exp (-β)) ^ (c i)
          = ∑ i : Fin n, Real.exp (-1 - α) * (Real.exp (-β)) ^ (c i) := Finset.mul_sum _ _ _
      _ = ∑ i : Fin n, f i := Finset.sum_congr rfl fun i _ ↦ (hf_eq i).symm
      _ = M := hfM
  · calc
      Real.exp (-1 - α) * ∑ i : Fin n, c i * (Real.exp (-β)) ^ (c i)
          = ∑ i : Fin n, c i * (Real.exp (-1 - α) * (Real.exp (-β)) ^ (c i)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ i : Fin n, c i * f i := Finset.sum_congr rfl fun i _ ↦ by rw [hf_eq i]
      _ = μ := hfμ

/-- **Global optimality of the exponential-family solution**: If `f*_i = a b^{c_i}` (`a > 0`,
`b > 0`) satisfies `\sum f*_i = M` and `\sum c_i f*_i = \mu`, then `f*` uniquely maximizes
`-\sum_{i=1}^n f_i \ln f_i` over all nonnegative increment vectors `f` satisfying the same
two linear constraints. -/
theorem singleChainExpFamily_isMax {n : ℕ} {a b M μ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (c f : Fin n → ℝ)
    (hstarM : ∑ i : Fin n, a * b ^ (c i) = M)
    (hstarμ : ∑ i : Fin n, c i * (a * b ^ (c i)) = μ)
    (hf0 : ∀ i : Fin n, 0 ≤ f i)
    (hfM : ∑ i : Fin n, f i = M)
    (hfμ : ∑ i : Fin n, c i * f i = μ) :
    ∑ i : Fin n, Real.negMulLog (f i) ≤ ∑ i : Fin n, Real.negMulLog (a * b ^ (c i)) := by
  let fstar : Fin n → ℝ := fun i ↦ a * b ^ (c i)
  have hfstar_pos : ∀ i : Fin n, 0 < fstar i := fun i ↦ mul_pos ha (Real.rpow_pos_of_pos hb _)
  have hlog_star : ∀ i : Fin n, Real.log (fstar i) = Real.log a + c i * Real.log b := by
    intro i
    dsimp [fstar]
    rw [Real.log_mul (ne_of_gt ha) (ne_of_gt (Real.rpow_pos_of_pos hb _)),
      Real.log_rpow hb]
  have hcross : ∑ i : Fin n, f i * Real.log (fstar i) =
      ∑ i : Fin n, fstar i * Real.log (fstar i) := by
    have h1 : ∑ i : Fin n, f i * Real.log (fstar i) = M * Real.log a + μ * Real.log b := by
      simp_rw [hlog_star, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hfM]
      have hmul : ∑ i : Fin n, f i * (c i * Real.log b) =
          (∑ i : Fin n, c i * f i) * Real.log b := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hmul, hfμ]
    have h2 : ∑ i : Fin n, fstar i * Real.log (fstar i) = M * Real.log a + μ * Real.log b := by
      simp_rw [hlog_star, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      rw [hstarM]
      have hmul : ∑ i : Fin n, fstar i * (c i * Real.log b) =
          (∑ i : Fin n, c i * fstar i) * Real.log b := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hmul, hstarμ]
    rw [h1, h2]
  have hkl : 0 ≤ ∑ i : Fin n, (f i * Real.log (f i) - f i * Real.log (fstar i)) := by
    have hsub : ∑ i : Fin n, (f i - fstar i) = 0 := by
      rw [Finset.sum_sub_distrib, hfM, hstarM, sub_self]
    rw [← hsub]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hlog := Real.self_sub_one_le_mul_log (x := f i / fstar i)
      (div_nonneg (hf0 i) (le_of_lt (hfstar_pos i)))
    have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt (hfstar_pos i))
    have h1 : fstar i * (f i / fstar i - 1) = f i - fstar i := by
      field_simp [ne_of_gt (hfstar_pos i)]
    have h2 : fstar i * ((f i / fstar i) * Real.log (f i / fstar i)) =
        f i * Real.log (f i) - f i * Real.log (fstar i) := by
      by_cases hfi : f i = 0
      · simp [hfi]
      · rw [Real.log_div hfi (ne_of_gt (hfstar_pos i))]
        field_simp [ne_of_gt (hfstar_pos i)]
    linarith
  simp only [Real.negMulLog_def, neg_mul, Finset.sum_neg_distrib]
  rw [Finset.sum_sub_distrib, hcross] at hkl
  linarith

/-- **Truncated geometric distribution specialization (`main.tex` line 285)**: When `M = 1`
and `c_i = i` (`i = 1, ..., n`), the geometric distribution `f*_i = a b^i` (`a > 0`, `b > 0`)
maximizes Shannon entropy subject to `\sum_{i=1}^n f_i = 1` and `\sum_{i=1}^n i f_i = \mu`. -/
theorem singleChainGeometric_specialCase {n : ℕ} {a b μ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (f : Fin n → ℝ)
    (hstar1 : ∑ i : Fin n, a * b ^ ((i : ℕ) + 1) = 1)
    (hstarμ : ∑ i : Fin n, ((i : ℝ) + 1) * (a * b ^ ((i : ℕ) + 1)) = μ)
    (hf0 : ∀ i : Fin n, 0 ≤ f i)
    (hf1 : ∑ i : Fin n, f i = 1)
    (hfμ : ∑ i : Fin n, ((i : ℝ) + 1) * f i = μ) :
    ∑ i : Fin n, Real.negMulLog (f i) ≤ ∑ i : Fin n, Real.negMulLog (a * b ^ ((i : ℕ) + 1)) := by
  let c : Fin n → ℝ := fun i ↦ (i : ℝ) + 1
  have hrpow : ∀ i : Fin n, a * b ^ (c i) = a * b ^ ((i : ℕ) + 1) := by
    intro i
    dsimp [c]
    norm_cast
  have hstarM' : ∑ i : Fin n, a * b ^ (c i) = 1 := by
    simp_rw [hrpow]
    exact hstar1
  have hstarμ' : ∑ i : Fin n, c i * (a * b ^ (c i)) = μ := by
    simp_rw [hrpow]
    exact hstarμ
  have hopt := singleChainExpFamily_isMax ha hb c f hstarM' hstarμ' hf0 hf1 hfμ
  simp_rw [hrpow] at hopt
  exact hopt

end Papers.arxiv_2303_14261
