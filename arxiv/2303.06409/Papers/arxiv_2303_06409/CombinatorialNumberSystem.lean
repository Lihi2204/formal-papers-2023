module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Valentini, Marco Chiani, "An
   Implementation of the Optimal Scheme for Energy Efficient Bus Encoding", arXiv:2303.06409
   (v1), https://arxiv.org/abs/2303.06409. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.HilbertScheme.MacaulayCascade
public import PaperLib.InformationTheory.Coding.SpherePacking
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Order.Bounds.Defs
public import Papers.arxiv_2303_06409.Defs

import PaperLib.InformationTheory.Coding.WeightShell
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.Hamming

/-!
# Optimal Bus Encoding via the Combinatorial Number System and MPPM

This module formalizes Section III.D (`subsec:GeneralOptimalScheme`) and Figures 3–4 of Valentini
and Chiani (`arXiv:2303.06409v1`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):
- **Combinatorial number system and greedy representation (`eq:Macaulay_u`, `eq:Macaulay_s_h`)**:
  bounded Macaulay cascade indices $j \le s_{j+1} \le n - m + j < n$ for $x < \binom{n}{m}$,
  literal greedy maximum characterization $s_\ell = \max\{i < n : \binom{i}{\ell} \le x -
  \sum_{r=\ell+1}^m \binom{s_r}{r}\}$, and equivalence with the top-down recursive greedy procedure.
- **MPPM encoder, decoder, and Fig. 3 sequential circuit (`fig:OptSchemeImpl`)**: constant-weight
  bijection between $\mathrm{Fin}\,\binom{n}{m}$ and weight-$m$ binary $n$-tuples, plus the
  $m$-clock parallel-compare / accumulator-OR sequential implementation.
- **Optimal CNS bus encoder and decoder (`eq:findmpulses`, `eq:MPPMFormulation`)**: pulse-weight
  selection, differential MPPM encoding, exact decoding, invertibility, achievement of
  `dOpt k b` (both per-state and uniformly), and the $m$-clock bound $2m \le n$ for $b > 0$.
- **Table size, average gate complexity, and Fig. 4 (`fig:optimum_k11`)**: $m(n - m + 1)$
  precomputed coefficient table, hardware reuse across $m \le d_{\max}$, expected circuit cost
  $((n + 2) D_{\mathrm{opt}}(k,b) + d_{\max} + 1)\mathcal{C}_\mathrm{c}(n)$, and exact $k=11$
  energy-saving values and PPM upper bound.

## Source correspondence

- `eq:Macaulay_u`, `eq:Macaulay_s_h` (`subsec:GeneralOptimalScheme`): `Nat.macaulayCascade`,
  `macaulayCascade_lt_of_lt_choose`, `macaulayCascade_le_sub_add`, `isGreatest_macaulayCascade`,
  `max'_macaulayCandidateSet`, `greedyMacaulay_eq_macaulayCascade`.
- `fig:OptSchemeImpl` (`SchemaOttimo.tex`): `mppmEncode`, `mppmDecode`, `mppmEquiv`,
  `mppmCompare`, `mppmSelectIndex`, `mppmClockStep`, `mppmClockRun`,
  `mppmClockRun_acc_eq_mppmEncode`.
- `eq:findmpulses`, `eq:MPPMFormulation` (`subsec:GeneralOptimalScheme`): `optPulseWeight`,
  `optCnsDiffEncode`, `optCnsEncoder`, `optCnsDecoder`, `optCnsDecoder_optCnsEncoder`,
  `isInvertibleBusEncoder_optCnsEncoder`, `avgHammingDist_optCnsEncoder`,
  `uniformAvgHammingDist_optCnsEncoder`, `two_mul_hammingNorm_optCnsDiffEncode_le`.
- Precomputed table, complexity, and `fig:optimum_k11` (`EnergySaving_OptimumBound.tex`):
  `mppmCoeffIndexSet`, `card_mppmCoeffIndexSet`, `mppmSharedTableSet`, `mppmStepCost`,
  `avgStepCost_optCnsDiffEncode`, `totalAvgComplexity_optCnsEncoder`, `energySaving`,
  `energySaving_mono_redundancy`, `energySaving_11_0`, `energySaving_11_1`, `energySaving_11_12`,
  `energySaving_11_2036`, `energySaving_11_le`.

## Formalization Notes

None in Section III.D. (In `EnergySaving_OptimumBound.tex`, the `PPM_0` legend marker is plotted at
$x = n = 2047$ rather than $b = n - k = 2036$; since `energySaving 11 b` is constant for all
$b \ge 2036$, both $b = 2036$ and $b = 2047$ attain the exact same bound $9217 / 11264$.)
-/

public section

namespace Papers.arxiv_2303_06409

open TauCeti

private lemma zmod2_add_self {n : ℕ} (x : Fin n → ZMod 2) : x + x = 0 :=
  funext fun i ↦ CharTwo.add_self_eq_zero (x i)

private lemma zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · left; rfl
  · right; rfl

private lemma strictMono_add_sub_le {m : ℕ} {a : Fin m → ℕ} (ha : StrictMono a)
    {i j : Fin m} (hij : i ≤ j) : a i + (j.1 - i.1) ≤ a j := by
  induction hd : j.1 - i.1 generalizing i with
  | zero =>
    have heq : i = j := Fin.ext (by omega)
    subst heq
    simp
  | succ d ih =>
    let i' : Fin m := ⟨i.1 + 1, by omega⟩
    have hi' : a i + 1 ≤ a i' := ha (show i < i' by simp [Fin.lt_def, i'])
    have hrec := ih (show i' ≤ j by simp [Fin.le_def, i']; omega) (by simp [i']; omega)
    omega

private lemma macaulayBinomVal_lt_choose_last :
    ∀ {m : ℕ} {a : Fin (m + 1) → ℕ}, StrictMono a →
      ∑ r : Fin (m + 1), (a r).choose (r.1 + 1) < (a (Fin.last m) + 1).choose (m + 1)
  | 0, a, _ => by
    simp [Nat.choose_one_right]
  | m + 1, a, ha => by
    rw [Fin.sum_univ_castSucc]
    let a' : Fin (m + 1) → ℕ := fun r ↦ a r.castSucc
    have ha' : StrictMono a' := fun i j hij ↦ ha (Fin.castSucc_lt_castSucc_iff.mpr hij)
    have hlt := macaulayBinomVal_lt_choose_last ha'
    have hlast : a' (Fin.last m) + 1 ≤ a (Fin.last (m + 1)) := by
      have hltFin : (Fin.last m).castSucc < Fin.last (m + 1) := by simp [Fin.lt_def]
      exact ha hltFin
    have hchoose : (a' (Fin.last m) + 1).choose (m + 1) ≤
        (a (Fin.last (m + 1))).choose (m + 1) := Nat.choose_le_choose _ hlast
    have hsum_le :
        ∑ r : Fin (m + 1), (a r.castSucc).choose (r.1 + 1) <
          (a (Fin.last (m + 1))).choose (m + 1) := hlt.trans_le hchoose
    have hpas :
        (a (Fin.last (m + 1)) + 1).choose (m + 2) =
          (a (Fin.last (m + 1))).choose (m + 1) + (a (Fin.last (m + 1))).choose (m + 2) :=
      Nat.choose_succ_succ _ _
    have hval : (Fin.last (m + 1)).1 + 1 = m + 2 := rfl
    rw [hval, hpas]
    simp only [Fin.val_castSucc] at hsum_le ⊢
    omega

section CombinatorialNumberSystem

/-- Every entry `a j` of a strictly increasing `m`-tuple satisfies `j.1 ≤ a j`. -/
theorem le_of_strictMono_fin {m : ℕ} {a : Fin m → ℕ} (ha : StrictMono a) (j : Fin m) :
    j.1 ≤ a j := by
  let z : Fin m := ⟨0, lt_of_le_of_lt (Nat.zero_le _) j.2⟩
  have h := strictMono_add_sub_le ha (show z ≤ j by simp [Fin.le_def, z])
  simp only [z, Nat.sub_zero] at h
  omega

/-- Every entry of `Nat.macaulayCascade m c` dominates its coordinate index: `j.1 ≤ s_{j+1}`. -/
theorem le_macaulayCascade (m c : ℕ) (j : Fin m) :
    j.1 ≤ Nat.macaulayCascade m c j :=
  le_of_strictMono_fin (Nat.strictMono_macaulayCascade m c) j

/-- Upper slot bound (`eq:Macaulay_u`): if `x < n.choose m`, then every combinadic digit
`Nat.macaulayCascade m x j` satisfies `Nat.macaulayCascade m x j < n`. -/
theorem macaulayCascade_lt_of_lt_choose {n m x : ℕ} (hx : x < n.choose m) (j : Fin m) :
    Nat.macaulayCascade m x j < n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact j.elim0
  · let last : Fin m := ⟨m - 1, by omega⟩
    have hle_last : Nat.macaulayCascade m x j ≤ Nat.macaulayCascade m x last :=
      (Nat.strictMono_macaulayCascade m x).monotone
        (show j ≤ last by simp [Fin.le_def, last]; omega)
    have hterm_le :
        (Nat.macaulayCascade m x last).choose m ≤
          Nat.macaulayBinomVal m (Nat.macaulayCascade m x) := by
      rw [Nat.macaulayBinomVal_def]
      have hsingle := Finset.single_le_sum
        (f := fun i : Fin m ↦ (Nat.macaulayCascade m x i).choose (i.1 + 1))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ last)
      simpa [last, Nat.sub_add_cancel hm] using hsingle
    rw [Nat.macaulayBinomVal_macaulayCascade hm x] at hterm_le
    by_contra! hge
    have hchoose : n.choose m ≤ (Nat.macaulayCascade m x last).choose m :=
      Nat.choose_le_choose m (hle_last.trans' hge)
    omega

/-- Range bound for precomputed binomial coefficients (`subsec:GeneralOptimalScheme`):
whenever `x < n.choose m`, every combinadic digit satisfies `j.1 ≤ s_{j+1} ≤ n - m + j.1`
(giving `n - m + 1` candidate slots per pulse index `j`). -/
theorem macaulayCascade_le_sub_add {n m x : ℕ} (hx : x < n.choose m) (j : Fin m) :
    Nat.macaulayCascade m x j ≤ n - m + j.1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact j.elim0
  · let last : Fin m := ⟨m - 1, by omega⟩
    have hlt_n : Nat.macaulayCascade m x last < n := macaulayCascade_lt_of_lt_choose hx last
    have hsub := strictMono_add_sub_le (Nat.strictMono_macaulayCascade m x)
      (show j ≤ last by simp [Fin.le_def, last]; omega)
    have hle := le_macaulayCascade m x last
    change Nat.macaulayCascade m x j + (m - 1 - j.1) ≤ Nat.macaulayCascade m x last at hsub
    change m - 1 ≤ Nat.macaulayCascade m x last at hle
    omega

/-- Residual input `x - ∑_{r > j} choose(s_{r+1}, r + 1)` appearing in the greedy selection
formula `eq:Macaulay_s_h`. -/
def macaulayRem (m x : ℕ) (j : Fin m) : ℕ :=
  x - ∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ j < r),
    (Nat.macaulayCascade m x r).choose (r.1 + 1)

/-- Definitional expansion of `macaulayRem`. -/
theorem macaulayRem_def (m x : ℕ) (j : Fin m) :
    macaulayRem m x j =
      x - ∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ j < r),
        (Nat.macaulayCascade m x r).choose (r.1 + 1) := by rfl

/-- Exact prefix-sum formula for `macaulayRem m x j`. -/
theorem macaulayRem_eq_sum_le {m : ℕ} (x : ℕ) (j : Fin m) :
    macaulayRem m x j =
      ∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ r ≤ j),
        (Nat.macaulayCascade m x r).choose (r.1 + 1) := by
  have hm : 1 ≤ m := by
    have hlt := j.isLt
    omega
  let S_le := Finset.univ.filter (fun r : Fin m ↦ r ≤ j)
  let S_gt := Finset.univ.filter (fun r : Fin m ↦ j < r)
  have hunion : S_le ∪ S_gt = Finset.univ := by
    ext r
    simp [S_le, S_gt, le_or_gt]
  have hdisj : Disjoint S_le S_gt :=
    Finset.disjoint_left.mpr fun r h1 h2 ↦ by
      simp only [S_le, S_gt, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact absurd h1 (not_le_of_gt h2)
  have hval :
      ∑ r ∈ S_le, (Nat.macaulayCascade m x r).choose (r.1 + 1) +
          ∑ r ∈ S_gt, (Nat.macaulayCascade m x r).choose (r.1 + 1) = x := by
    rw [← Finset.sum_union hdisj, hunion, ← Nat.macaulayBinomVal_def]
    exact Nat.macaulayBinomVal_macaulayCascade hm x
  rw [macaulayRem_def]
  change x - ∑ r ∈ S_gt, (Nat.macaulayCascade m x r).choose (r.1 + 1) =
    ∑ r ∈ S_le, (Nat.macaulayCascade m x r).choose (r.1 + 1)
  omega

/-- Finite set of candidate indices `{i < n | choose(i, j + 1) ≤ rem}` in `eq:Macaulay_s_h`. -/
def macaulayCandidateSet (n m x : ℕ) (j : Fin m) : Finset ℕ :=
  (Finset.range n).filter (fun i ↦ i.choose (j.1 + 1) ≤ macaulayRem m x j)

/-- Definitional expansion of `macaulayCandidateSet`. -/
theorem macaulayCandidateSet_def (n m x : ℕ) (j : Fin m) :
    macaulayCandidateSet n m x j =
      (Finset.range n).filter (fun i ↦ i.choose (j.1 + 1) ≤ macaulayRem m x j) := by rfl

/-- Membership characterization for `macaulayCandidateSet`. -/
@[simp]
theorem mem_macaulayCandidateSet {n m x : ℕ} {j : Fin m} {i : ℕ} :
    i ∈ macaulayCandidateSet n m x j ↔ i < n ∧ i.choose (j.1 + 1) ≤ macaulayRem m x j := by
  simp [macaulayCandidateSet_def]

/-- Upper bound `macaulayRem m x j < (s_{j+1} + 1).choose (j + 1)`, proving maximality in
`eq:Macaulay_s_h`. -/
theorem macaulayRem_lt_succ_choose {m : ℕ} (x : ℕ) (j : Fin m) :
    macaulayRem m x j < (Nat.macaulayCascade m x j + 1).choose (j.1 + 1) := by
  rw [macaulayRem_eq_sum_le]
  let a' : Fin (j.1 + 1) → ℕ := fun r ↦ Nat.macaulayCascade m x ⟨r.1, by omega⟩
  have ha' : StrictMono a' := fun r₁ r₂ hr ↦
    Nat.strictMono_macaulayCascade m x (show (⟨r₁.1, by omega⟩ : Fin m) < ⟨r₂.1, by omega⟩ from hr)
  have hsum_eq :
      ∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ r ≤ j),
          (Nat.macaulayCascade m x r).choose (r.1 + 1) =
        ∑ r : Fin (j.1 + 1), (a' r).choose (r.1 + 1) := by
    refine Finset.sum_bij (fun r hr ↦ ⟨r.1, by
        have hle := (Finset.mem_filter.mp hr).2
        rw [Fin.le_def] at hle
        omega⟩) ?_ ?_ ?_ ?_
    · intro r _
      exact Finset.mem_univ _
    · intro r₁ _ r₂ _ h
      exact Fin.ext (Fin.mk.inj h)
    · intro r _
      refine ⟨⟨r.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simp [Fin.le_def]; omega⟩, Fin.ext rfl⟩
    · intro r _
      rfl
  rw [hsum_eq]
  simpa [a', Fin.val_last] using macaulayBinomVal_lt_choose_last ha'

/-- Every `i` satisfying `i.choose (j + 1) ≤ macaulayRem m x j` is at most
`Nat.macaulayCascade m x j`. -/
theorem le_macaulayCascade_of_choose_le_rem {m x : ℕ} {j : Fin m} {i : ℕ}
    (hi : i.choose (j.1 + 1) ≤ macaulayRem m x j) :
    i ≤ Nat.macaulayCascade m x j := by
  by_contra! hlt
  have hle : (Nat.macaulayCascade m x j + 1).choose (j.1 + 1) ≤ i.choose (j.1 + 1) :=
    Nat.choose_le_choose _ hlt
  have hrem := macaulayRem_lt_succ_choose x j
  omega

/-- The combinadic digit `Nat.macaulayCascade m x j` lies in `macaulayCandidateSet n m x j` when
`x < n.choose m`. -/
theorem macaulayCascade_mem_candidateSet {n m x : ℕ} (hx : x < n.choose m) (j : Fin m) :
    Nat.macaulayCascade m x j ∈ macaulayCandidateSet n m x j := by
  rw [mem_macaulayCandidateSet]
  refine ⟨macaulayCascade_lt_of_lt_choose hx j, ?_⟩
  rw [macaulayRem_eq_sum_le]
  exact Finset.single_le_sum
    (f := fun r : Fin m ↦ (Nat.macaulayCascade m x r).choose (r.1 + 1))
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ j, le_rfl⟩)

/-- **Greedy Formula (`eq:Macaulay_s_h`)**: for `x < n.choose m`, `Nat.macaulayCascade m x j` is
the greatest element of `{i < n | i.choose (j.1 + 1) ≤ macaulayRem m x j}`. -/
theorem isGreatest_macaulayCascade {n m x : ℕ} (hx : x < n.choose m) (j : Fin m) :
    IsGreatest {i : ℕ | i < n ∧ i.choose (j.1 + 1) ≤ macaulayRem m x j}
      (Nat.macaulayCascade m x j) := by
  have hmem := mem_macaulayCandidateSet.mp (macaulayCascade_mem_candidateSet hx j)
  exact ⟨hmem, fun _ hi ↦ le_macaulayCascade_of_choose_le_rem hi.2⟩

/-- `Finset.max'` formulation of `eq:Macaulay_s_h`. -/
theorem max'_macaulayCandidateSet {n m x : ℕ} (hx : x < n.choose m) (j : Fin m) :
    (macaulayCandidateSet n m x j).max'
        ⟨Nat.macaulayCascade m x j, macaulayCascade_mem_candidateSet hx j⟩ =
      Nat.macaulayCascade m x j :=
  le_antisymm
    (Finset.max'_le _ _ _ fun _ hi ↦
      le_macaulayCascade_of_choose_le_rem (mem_macaulayCandidateSet.mp hi).2)
    (Finset.le_max' _ _ (macaulayCascade_mem_candidateSet hx j))

/-- Hardware comparison predicate (`Compare ≤` in Fig. 3): checks whether `choose(i, ℓ) ≤ rem`
for wire `i : Fin n`. -/
def mppmCompare (n ℓ rem : ℕ) (i : Fin n) : Bool :=
  decide (i.1.choose ℓ ≤ rem)

/-- Definitional expansion of `mppmCompare`. -/
@[simp]
theorem mppmCompare_apply (n ℓ rem : ℕ) (i : Fin n) :
    mppmCompare n ℓ rem i = decide (i.1.choose ℓ ≤ rem) := by rfl

/-- Hardware priority-encoder block (`Result` in Fig. 3): selects the greatest `i < n` with
`i.choose ℓ ≤ rem` (returning `0` when `n = 0`). -/
def mppmSelectIndex (n ℓ rem : ℕ) : ℕ :=
  if n = 0 then 0 else Nat.findGreatest (fun i ↦ i.choose ℓ ≤ rem) (n - 1)

/-- Definitional expansion of `mppmSelectIndex`. -/
theorem mppmSelectIndex_def (n ℓ rem : ℕ) :
    mppmSelectIndex n ℓ rem =
      if n = 0 then 0 else Nat.findGreatest (fun i ↦ i.choose ℓ ≤ rem) (n - 1) := by rfl

/-- When `1 ≤ n`, `mppmSelectIndex n ℓ rem < n`. -/
theorem mppmSelectIndex_lt {n : ℕ} (hn : 1 ≤ n) (ℓ rem : ℕ) :
    mppmSelectIndex n ℓ rem < n := by
  rw [mppmSelectIndex_def, ite_eq_right_iff.mpr (by omega)]
  have hle : Nat.findGreatest (fun i ↦ i.choose ℓ ≤ rem) (n - 1) ≤ n - 1 := Nat.findGreatest_le _
  omega

/-- When `1 ≤ n` and `1 ≤ ℓ`, `choose (mppmSelectIndex n ℓ rem) ℓ ≤ rem`. -/
theorem choose_mppmSelectIndex_le {n ℓ : ℕ} (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (rem : ℕ) :
    (mppmSelectIndex n ℓ rem).choose ℓ ≤ rem := by
  rw [mppmSelectIndex_def, ite_eq_right_iff.mpr (by omega)]
  refine Nat.findGreatest_spec (P := fun i ↦ i.choose ℓ ≤ rem) (Nat.zero_le (n - 1)) ?_
  cases ℓ with
  | zero => omega
  | succ k => simp

/-- Every `i < n` satisfying `choose i ℓ ≤ rem` is at most `mppmSelectIndex n ℓ rem`. -/
theorem le_mppmSelectIndex {n ℓ rem i : ℕ} (hi : i < n) (hle : i.choose ℓ ≤ rem) :
    i ≤ mppmSelectIndex n ℓ rem := by
  rw [mppmSelectIndex_def, ite_eq_right_iff.mpr (fun h ↦ by omega)]
  exact Nat.le_findGreatest (by omega) hle

/-- Exact specification of `mppmSelectIndex` as the greatest index `< n` with `choose i ℓ ≤ rem`.
-/
theorem isGreatest_mppmSelectIndex {n ℓ : ℕ} (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (rem : ℕ) :
    IsGreatest {i : ℕ | i < n ∧ i.choose ℓ ≤ rem} (mppmSelectIndex n ℓ rem) :=
  ⟨⟨mppmSelectIndex_lt hn ℓ rem, choose_mppmSelectIndex_le hn hℓ rem⟩,
    fun _ hi ↦ le_mppmSelectIndex hi.1 hi.2⟩

/-- The priority-encoder index `mppmSelectIndex n ℓ rem` satisfies the hardware comparator
`mppmCompare` (`fig:OptSchemeImpl`). -/
theorem mppmCompare_mppmSelectIndex {n ℓ : ℕ} (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (rem : ℕ) :
    mppmCompare n ℓ rem ⟨mppmSelectIndex n ℓ rem, mppmSelectIndex_lt hn ℓ rem⟩ = true := by
  simp [mppmCompare_apply, choose_mppmSelectIndex_le hn hℓ rem]

/-- Any wire `i : Fin n` passing `mppmCompare n ℓ rem i = true` is at most
`mppmSelectIndex n ℓ rem`. -/
theorem le_mppmSelectIndex_of_mppmCompare {n ℓ rem : ℕ} {i : Fin n}
    (hi : mppmCompare n ℓ rem i = true) :
    i.1 ≤ mppmSelectIndex n ℓ rem := by
  simp only [mppmCompare_apply, decide_eq_true_eq] at hi
  exact le_mppmSelectIndex i.2 hi

/-- Equality between `Nat.macaulayCascade` and `mppmSelectIndex` with `macaulayRem`
(`eq:Macaulay_s_h`). -/
theorem macaulayCascade_eq_mppmSelectIndex {n m x : ℕ} (hx : x < n.choose m) (j : Fin m) :
    Nat.macaulayCascade m x j = mppmSelectIndex n (j.1 + 1) (macaulayRem m x j) := by
  have hn : 1 ≤ n := by
    have hlt := macaulayCascade_lt_of_lt_choose hx j
    omega
  exact (isGreatest_macaulayCascade hx j).unique
    (isGreatest_mppmSelectIndex hn (by omega) (macaulayRem m x j))

/-- Top-down recursive greedy Macaulay algorithm (`ℓ = m, ..., 1`) directly implementing
`eq:Macaulay_s_h`. -/
def greedyMacaulay (n : ℕ) : (m : ℕ) → ℕ → Fin m → ℕ
  | 0, _ => Fin.elim0
  | d + 1, x =>
    let s := mppmSelectIndex n (d + 1) x
    Fin.snoc (α := fun _ ↦ ℕ) (greedyMacaulay n d (x - s.choose (d + 1))) s

/-- Base case `m = 0` of `greedyMacaulay`. -/
@[simp]
theorem greedyMacaulay_zero (n x : ℕ) (i : Fin 0) : greedyMacaulay n 0 x i = i.elim0 :=
  i.elim0

/-- Recursive step of `greedyMacaulay`. -/
theorem greedyMacaulay_succ (n d x : ℕ) :
    greedyMacaulay n (d + 1) x =
      Fin.snoc (α := fun _ ↦ ℕ)
        (greedyMacaulay n d (x - (mppmSelectIndex n (d + 1) x).choose (d + 1)))
        (mppmSelectIndex n (d + 1) x) := by rfl

/-- **Top-Down Greedy Correctness**: for `x < n.choose m`, the top-down greedy algorithm
`greedyMacaulay n m x` coincides pointwise with `Nat.macaulayCascade m x`. -/
theorem greedyMacaulay_eq_macaulayCascade :
    ∀ {n m x : ℕ}, x < n.choose m → greedyMacaulay n m x = Nat.macaulayCascade m x
  | _, 0, _, _ => funext fun i ↦ i.elim0
  | n, d + 1, x, hx => by
    have hn : 1 ≤ n := by
      by_contra! h0
      have hn0 : n = 0 := by omega
      subst hn0
      simp at hx
    let s := mppmSelectIndex n (d + 1) x
    let a := Nat.macaulayCascade (d + 1) x
    have hrem_last : macaulayRem (d + 1) x (Fin.last d) = x := by
      rw [macaulayRem_def]
      have hemp : Finset.univ.filter (fun r : Fin (d + 1) ↦ Fin.last d < r) = ∅ := by
        ext r
        simp [not_lt.mpr (Fin.le_last r)]
      rw [hemp, Finset.sum_empty, Nat.sub_zero]
    have hs_eq : s = a (Fin.last d) := by
      have h := macaulayCascade_eq_mppmSelectIndex hx (Fin.last d)
      rw [Fin.val_last, hrem_last] at h
      exact h.symm
    have hs_lt : s < n := mppmSelectIndex_lt hn (d + 1) x
    have hpas : x < (s + 1).choose (d + 1) := by
      by_cases htop : s + 1 < n
      · by_contra! hle
        have hle_s := le_mppmSelectIndex htop hle
        omega
      · have heq : s + 1 = n := by omega
        rwa [heq]
    have hs_le : s.choose (d + 1) ≤ x := choose_mppmSelectIndex_le hn (by omega) x
    have hrem_lt_choose_s : x - s.choose (d + 1) < s.choose d := by
      rw [Nat.choose_succ_succ s d] at hpas
      change x < s.choose d + s.choose (d + 1) at hpas
      omega
    have ih := greedyMacaulay_eq_macaulayCascade
      (hrem_lt_choose_s.trans_le (Nat.choose_le_choose d hs_lt.le))
    let aHead : Fin d → ℕ := fun i ↦ a i.castSucc
    have haHead_mono : StrictMono aHead := fun i j hij ↦
      Nat.strictMono_macaulayCascade (d + 1) x (Fin.castSucc_lt_castSucc_iff.mpr hij)
    have haHead_val : Nat.macaulayBinomVal d aHead = x - s.choose (d + 1) := by
      have hfull := Nat.macaulayBinomVal_macaulayCascade (by omega : 1 ≤ d + 1) x
      rw [Nat.macaulayBinomVal_def, Fin.sum_univ_castSucc] at hfull
      simp only [Fin.val_castSucc, Fin.val_last] at hfull
      change ∑ i : Fin d, (a i.castSucc).choose (i.1 + 1) + (a (Fin.last d)).choose (d + 1) = x
        at hfull
      rw [← hs_eq] at hfull
      rw [Nat.macaulayBinomVal_def]
      change ∑ i : Fin d, (a i.castSucc).choose (i.1 + 1) = x - s.choose (d + 1)
      omega
    have hcas_eq : Nat.macaulayCascade d (x - s.choose (d + 1)) = aHead := by
      rw [← haHead_val]
      exact Nat.eq_macaulayCascade_of_strictMono haHead_mono
    rw [greedyMacaulay_succ]
    change Fin.snoc (α := fun _ ↦ ℕ) (greedyMacaulay n d (x - s.choose (d + 1))) s = a
    rw [ih, hcas_eq, hs_eq]
    ext i
    refine Fin.lastCases (by simp) (fun j ↦ by simp [aHead]) i

end CombinatorialNumberSystem

section MPPMScheme

/-- Strictly increasing embedding of the `m` pulse positions `s_1 < ... < s_m < n` associated
with `x : Fin (n.choose m)`. -/
def mppmPulsePos (n m : ℕ) (x : Fin (n.choose m)) : Fin m ↪o Fin n where
  toFun j := ⟨Nat.macaulayCascade m x.1 j, macaulayCascade_lt_of_lt_choose x.2 j⟩
  inj' j₁ j₂ h := (Nat.strictMono_macaulayCascade m x.1).injective (Fin.mk.inj h)
  map_rel_iff' := by
    intro j₁ j₂
    exact (Nat.strictMono_macaulayCascade m x.1).le_iff_le

/-- Coordinate value of `mppmPulsePos`. -/
@[simp]
theorem mppmPulsePos_apply (n m : ℕ) (x : Fin (n.choose m)) (j : Fin m) :
    (mppmPulsePos n m x j : ℕ) = Nat.macaulayCascade m x.1 j := by rfl

/-- **MPPM encoder (`subsec:GeneralOptimalScheme`)**: maps `x : Fin (n.choose m)` to the binary
`n`-tuple having `1` at the `m` pulse slots `Nat.macaulayCascade m x.1 j` and `0` elsewhere. -/
def mppmEncode (n m : ℕ) (x : Fin (n.choose m)) : Fin n → ZMod 2 :=
  fun i ↦ if ∃ j : Fin m, Nat.macaulayCascade m x.1 j = i.1 then 1 else 0

/-- Definitional expansion of `mppmEncode`. -/
theorem mppmEncode_def (n m : ℕ) (x : Fin (n.choose m)) :
    mppmEncode n m x =
      fun i ↦ if ∃ j : Fin m, Nat.macaulayCascade m x.1 j = i.1 then 1 else 0 := by rfl

/-- Coordinate evaluation of `mppmEncode`. -/
@[simp]
theorem mppmEncode_apply (n m : ℕ) (x : Fin (n.choose m)) (i : Fin n) :
    mppmEncode n m x i =
      if ∃ j : Fin m, Nat.macaulayCascade m x.1 j = i.1 then 1 else 0 := by rfl

/-- When `m = 0`, `mppmEncode` produces the all-zero `n`-tuple. -/
@[simp]
theorem mppmEncode_zero (n : ℕ) (x : Fin (n.choose 0)) :
    mppmEncode n 0 x = 0 := by
  ext i
  simp [mppmEncode_apply]

/-- A binary `n`-tuple emitted by `mppmEncode n m x` has Hamming weight `m`. -/
@[simp]
theorem hammingNorm_mppmEncode (n m : ℕ) (x : Fin (n.choose m)) :
    hammingNorm (mppmEncode n m x) = m := by
  have hsupp :
      Finset.univ.filter (fun i : Fin n ↦ mppmEncode n m x i ≠ 0) =
        Finset.univ.image (mppmPulsePos n m x) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, mppmEncode_apply]
    constructor
    · intro hi
      have hex : ∃ j : Fin m, Nat.macaulayCascade m x.1 j = i.1 := by
        by_contra hno
        simp [hno] at hi
      rcases hex with ⟨j, hj⟩
      exact ⟨j, Fin.ext hj⟩
    · rintro ⟨j, rfl⟩
      have hex : ∃ k : Fin m, Nat.macaulayCascade m x.1 k = (mppmPulsePos n m x j).1 :=
        ⟨j, rfl⟩
      simp only [hex, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true]
  change (Finset.univ.filter (fun i : Fin n ↦ mppmEncode n m x i ≠ 0)).card = m
  rw [hsupp, Finset.card_image_of_injective _ (mppmPulsePos n m x).injective, Finset.card_univ,
    Fintype.card_fin]

/-- **MPPM decoder (`eq:Macaulay_u`)**: given an `n`-bit word `d`, extracts the sorted pulse
positions `0 ≤ s_1 < ... < s_m < n` where `d` equals `1` and sums `∑ j, choose (s_{j+1}, j + 1)`.
-/
def mppmDecode (n : ℕ) (d : Fin n → ZMod 2) : ℕ :=
  let supp := Finset.univ.filter (fun i : Fin n ↦ d i ≠ 0)
  let emb := supp.orderEmbOfFin (rfl : supp.card = hammingNorm d)
  Nat.macaulayBinomVal (hammingNorm d) (fun j ↦ (emb j).1)

/-- Definitional expansion of `mppmDecode`. -/
theorem mppmDecode_def (n : ℕ) (d : Fin n → ZMod 2) :
    mppmDecode n d =
      let supp := Finset.univ.filter (fun i : Fin n ↦ d i ≠ 0)
      let emb := supp.orderEmbOfFin (rfl : supp.card = hammingNorm d)
      ∑ j : Fin (hammingNorm d), (emb j).1.choose (j.1 + 1) := by rfl

/-- `mppmDecode` maps the all-zero word to `0`. -/
@[simp]
theorem mppmDecode_zero (n : ℕ) : mppmDecode n 0 = 0 := by
  rw [mppmDecode_def]
  simp

private lemma orderEmbOfFin_cast {n k₁ k₂ : ℕ} (s : Finset (Fin n)) (h1 : s.card = k₁)
    (h2 : s.card = k₂) (e : Fin k₁ ≃o Fin k₂) (j : Fin k₁) :
    s.orderEmbOfFin h1 j = s.orderEmbOfFin h2 (e j) := by
  have heq : (fun x ↦ s.orderEmbOfFin h2 (e x)) = s.orderEmbOfFin h1 :=
    Finset.orderEmbOfFin_unique h1 (fun x ↦ Finset.orderEmbOfFin_mem _ _ _)
      ((s.orderEmbOfFin h2).strictMono.comp e.strictMono)
  exact (congrFun heq j).symm

private lemma mppmDecode_eq_sum_orderEmb {n m : ℕ} {d : Fin n → ZMod 2}
    (hcard : (Finset.univ.filter (fun i : Fin n ↦ d i ≠ 0)).card = m) :
    mppmDecode n d =
      ∑ j : Fin m,
        ((Finset.univ.filter (fun i : Fin n ↦ d i ≠ 0)).orderEmbOfFin hcard j).1.choose
          (j.1 + 1) := by
  rw [mppmDecode_def]
  let supp := Finset.univ.filter (fun i : Fin n ↦ d i ≠ 0)
  have hm_eq : hammingNorm d = m := hcard
  let e : Fin (hammingNorm d) ≃o Fin m := Fin.castOrderIso hm_eq
  refine Fintype.sum_equiv e _ _ fun j ↦ ?_
  have hcast := orderEmbOfFin_cast supp (rfl : supp.card = hammingNorm d) hcard e j
  change (supp.orderEmbOfFin (rfl : supp.card = hammingNorm d) j).1.choose (j.1 + 1) =
    (supp.orderEmbOfFin hcard (e j)).1.choose ((e j).1 + 1)
  rw [hcast]
  rfl

/-- Decoding an encoded message `mppmEncode n m x` recovers `x.1`. -/
@[simp]
theorem mppmDecode_mppmEncode (n m : ℕ) (x : Fin (n.choose m)) :
    mppmDecode n (mppmEncode n m x) = x.1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hx0 : x.1 = 0 := by
      have hx : (x : ℕ) < 1 := by simpa [Nat.choose_zero_right] using x.2
      omega
    rw [mppmEncode_zero, mppmDecode_zero, hx0]
  · let d := mppmEncode n m x
    let supp := Finset.univ.filter (fun i : Fin n ↦ d i ≠ 0)
    have hcard : supp.card = m := hammingNorm_mppmEncode n m x
    have hf_mem : ∀ j : Fin m, mppmPulsePos n m x j ∈ supp := by
      intro j
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, d, mppmEncode_apply]
      have hex : ∃ k : Fin m, Nat.macaulayCascade m x.1 k = (mppmPulsePos n m x j).1 :=
        ⟨j, rfl⟩
      simp only [hex, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true]
    have hf_eq : (mppmPulsePos n m x : Fin m → Fin n) = supp.orderEmbOfFin hcard :=
      Finset.orderEmbOfFin_unique hcard hf_mem (mppmPulsePos n m x).strictMono
    rw [mppmDecode_eq_sum_orderEmb hcard]
    have hsum :
        ∑ j : Fin m, (supp.orderEmbOfFin hcard j).1.choose (j.1 + 1) =
          ∑ j : Fin m, (Nat.macaulayCascade m x.1 j).choose (j.1 + 1) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj := congrFun hf_eq j
      rw [← hj, mppmPulsePos_apply]
    rw [hsum, ← Nat.macaulayBinomVal_def]
    exact Nat.macaulayBinomVal_macaulayCascade hm x.1

/-- Output range bound for `mppmDecode`: `mppmDecode n d < n.choose (hammingNorm d)`. -/
theorem mppmDecode_lt_choose (n : ℕ) (d : Fin n → ZMod 2) :
    mppmDecode n d < n.choose (hammingNorm d) := by
  rcases Nat.eq_zero_or_pos (hammingNorm d) with hm0 | hm_pos
  · have hcard0 : (Finset.univ.filter (fun i : Fin n ↦ d i ≠ 0)).card = 0 := hm0
    rw [mppmDecode_eq_sum_orderEmb hcard0, hm0]
    simp
  · let m' := hammingNorm d - 1
    have hcard : (Finset.univ.filter (fun i : Fin n ↦ d i ≠ 0)).card = m' + 1 := by
      change hammingNorm d = m' + 1
      omega
    let supp := Finset.univ.filter (fun i : Fin n ↦ d i ≠ 0)
    let emb := supp.orderEmbOfFin hcard
    let a : Fin (m' + 1) → ℕ := fun j ↦ (emb j).1
    have ha_mono : StrictMono a := fun j₁ j₂ hj ↦ emb.strictMono hj
    have hlt_last := macaulayBinomVal_lt_choose_last ha_mono
    have hlast_lt_n : a (Fin.last m') + 1 ≤ n := (emb (Fin.last m')).2
    rw [mppmDecode_eq_sum_orderEmb hcard]
    change ∑ j : Fin (m' + 1), (a j).choose (j.1 + 1) < n.choose (hammingNorm d)
    have hm_eq : hammingNorm d = m' + 1 := hcard
    rw [hm_eq]
    exact hlt_last.trans_le (Nat.choose_le_choose _ hlast_lt_n)

/-- Re-encoding `mppmDecode n d` at weight `hammingNorm d` recovers `d` identically. -/
@[simp]
theorem mppmEncode_mppmDecode (n : ℕ) (d : Fin n → ZMod 2) :
    mppmEncode n (hammingNorm d) ⟨mppmDecode n d, mppmDecode_lt_choose n d⟩ = d := by
  let m := hammingNorm d
  let supp := Finset.univ.filter (fun i : Fin n ↦ d i ≠ 0)
  let emb := supp.orderEmbOfFin (rfl : supp.card = hammingNorm d)
  let a : Fin m → ℕ := fun j ↦ (emb j).1
  have ha_mono : StrictMono a := fun j₁ j₂ hj ↦ emb.strictMono hj
  have hdec_val : mppmDecode n d = Nat.macaulayBinomVal m a := rfl
  have hcas : Nat.macaulayCascade m (mppmDecode n d) = a := by
    rw [hdec_val]
    exact Nat.eq_macaulayCascade_of_strictMono ha_mono
  ext i
  rw [mppmEncode_apply]
  change (if ∃ j : Fin m, Nat.macaulayCascade m (mppmDecode n d) j = i.1 then 1 else 0) = d i
  rw [hcas]
  have hiff : (∃ j : Fin m, a j = i.1) ↔ d i ≠ 0 := by
    constructor
    · rintro ⟨j, hj⟩
      have hmem : emb j ∈ supp := Finset.orderEmbOfFin_mem _ _ _
      have heq : emb j = i := Fin.ext hj
      rw [heq] at hmem
      exact (Finset.mem_filter.mp hmem).2
    · intro hi
      have hmem : i ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      have hrange : i ∈ Set.range emb := by
        rw [Finset.range_orderEmbOfFin]
        exact hmem
      rcases hrange with ⟨j, hj⟩
      exact ⟨j, congrArg Fin.val hj⟩
  rcases zmod2_eq_zero_or_one (d i) with h0 | h1
  · have hno : ¬ ∃ j : Fin m, a j = i.1 := fun h ↦ absurd h0 (hiff.mp h)
    simp [hno, h0]
  · have hyes : ∃ j : Fin m, a j = i.1 := hiff.mpr (by rw [h1]; decide)
    simp [hyes, h1]

/-- **MPPM Equivalence (`subsec:GeneralOptimalScheme`)**: explicit bijection between
`Fin (n.choose m)` and the Hamming weight-`m` shell in `Fin n → ZMod 2`. -/
def mppmEquiv (n m : ℕ) :
    Fin (n.choose m) ≃ {d : Fin n → ZMod 2 // hammingNorm d = m} where
  toFun x := ⟨mppmEncode n m x, hammingNorm_mppmEncode n m x⟩
  invFun d :=
    ⟨mppmDecode n d.1, by have h := mppmDecode_lt_choose n d.1; rwa [d.2] at h⟩
  left_inv x := Fin.ext (mppmDecode_mppmEncode n m x)
  right_inv := by
    rintro ⟨d, rfl⟩
    exact Subtype.ext (mppmEncode_mppmDecode n d)

/-- Forward evaluation of `mppmEquiv`. -/
@[simp]
theorem mppmEquiv_apply (n m : ℕ) (x : Fin (n.choose m)) :
    (mppmEquiv n m x : Fin n → ZMod 2) = mppmEncode n m x := by rfl

/-- Inverse evaluation of `mppmEquiv`. -/
@[simp]
theorem mppmEquiv_symm_apply (n m : ℕ) (d : {d : Fin n → ZMod 2 // hammingNorm d = m}) :
    ((mppmEquiv n m).symm d : ℕ) = mppmDecode n d.1 := by rfl

/-- Single-wire pulse vector (`Pulse` in Fig. 3): `1` at slot `s` and `0` elsewhere. -/
def mppmPulseVec (n s : ℕ) : Fin n → ZMod 2 :=
  fun i ↦ if i.1 = s then 1 else 0

/-- Coordinate evaluation of `mppmPulseVec`. -/
@[simp]
theorem mppmPulseVec_apply (n s : ℕ) (i : Fin n) :
    mppmPulseVec n s i = if i.1 = s then 1 else 0 := by rfl

/-- One clock cycle (`ℓ`-th stage) of the sequential circuit in Fig. 3 (`fig:OptSchemeImpl`),
updating `(rem, acc)` by selecting `s = mppmSelectIndex n ℓ rem`, subtracting `s.choose ℓ` from
`rem`, and XOR/OR-pulsing slot `s` into `acc`. -/
def mppmClockStep (n ℓ : ℕ) (st : ℕ × (Fin n → ZMod 2)) : ℕ × (Fin n → ZMod 2) :=
  let s := mppmSelectIndex n ℓ st.1
  (st.1 - s.choose ℓ, st.2 + mppmPulseVec n s)

/-- Definitional expansion of `mppmClockStep`. -/
theorem mppmClockStep_def (n ℓ : ℕ) (st : ℕ × (Fin n → ZMod 2)) :
    mppmClockStep n ℓ st =
      let s := mppmSelectIndex n ℓ st.1
      (st.1 - s.choose ℓ, st.2 + mppmPulseVec n s) := by rfl

/-- `m`-clock execution of the Fig. 3 sequential circuit, counting down `ℓ = m, m - 1, ..., 1`. -/
def mppmClockRun (n : ℕ) : ℕ → ℕ × (Fin n → ZMod 2) → ℕ × (Fin n → ZMod 2)
  | 0, st => st
  | ℓ + 1, st => mppmClockRun n ℓ (mppmClockStep n (ℓ + 1) st)

/-- Zero-clock base case of `mppmClockRun`. -/
@[simp]
theorem mppmClockRun_zero (n : ℕ) (st : ℕ × (Fin n → ZMod 2)) :
    mppmClockRun n 0 st = st := by rfl

/-- Recursive clock-step unfolding for `mppmClockRun`. -/
theorem mppmClockRun_succ (n ℓ : ℕ) (st : ℕ × (Fin n → ZMod 2)) :
    mppmClockRun n (ℓ + 1) st = mppmClockRun n ℓ (mppmClockStep n (ℓ + 1) st) := by rfl

private lemma mppmClockRun_general :
    ∀ (n m x : ℕ) (acc : Fin n → ZMod 2),
      (mppmClockRun n m (x, acc)).2 =
        acc + ∑ j : Fin m, mppmPulseVec n (greedyMacaulay n m x j) ∧
      (mppmClockRun n m (x, acc)).1 =
        x - ∑ j : Fin m, (greedyMacaulay n m x j).choose (j.1 + 1)
  | n, 0, x, acc => by simp [mppmClockRun_zero]
  | n, d + 1, x, acc => by
    let s := mppmSelectIndex n (d + 1) x
    have ih := mppmClockRun_general n d (x - s.choose (d + 1)) (acc + mppmPulseVec n s)
    rw [mppmClockRun_succ, mppmClockStep_def]
    change (mppmClockRun n d (x - s.choose (d + 1), acc + mppmPulseVec n s)).2 = _ ∧
      (mppmClockRun n d (x - s.choose (d + 1), acc + mppmPulseVec n s)).1 = _
    rw [ih.1, ih.2, greedyMacaulay_succ]
    refine ⟨?_, ?_⟩
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      abel
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_last]
      rw [Nat.sub_sub, add_comm (s.choose (d + 1))]
      rfl

/-- Whenever every already-set wire in `acc` lies strictly above `mppmSelectIndex n (d + 1) x`,
the accumulator update `acc + pulse` in Fig. 3 equals bitwise OR. -/
theorem mppmClockRun_step_or_equiv (n d x : ℕ) (acc : Fin n → ZMod 2)
    (hacc : ∀ i : Fin n, acc i ≠ 0 → mppmSelectIndex n (d + 1) x < i.1) :
    (mppmClockStep n (d + 1) (x, acc)).2 =
      fun i ↦ if acc i ≠ 0 ∨ i.1 = mppmSelectIndex n (d + 1) x then 1 else 0 := by
  ext i
  rw [mppmClockStep_def]
  simp only [Pi.add_apply, mppmPulseVec_apply]
  by_cases hi : i.1 = mppmSelectIndex n (d + 1) x
  · have hacc0 : acc i = 0 := by
      by_contra hne
      have hlt := hacc i hne
      omega
    simp [hi, hacc0]
  · rcases zmod2_eq_zero_or_one (acc i) with h0 | h1
    · simp [hi, h0]
    · simp [hi, h1]

/-- **Fig. 3 Sequential Circuit Correctness (`fig:OptSchemeImpl`)**: after `m` clock cycles
initialized at `(x.1, 0)`, the output accumulator equals `mppmEncode n m x`. -/
theorem mppmClockRun_acc_eq_mppmEncode (n m : ℕ) (x : Fin (n.choose m)) :
    (mppmClockRun n m (x.1, 0)).2 = mppmEncode n m x := by
  have hgen := (mppmClockRun_general n m x.1 0).1
  rw [hgen, zero_add, greedyMacaulay_eq_macaulayCascade x.2]
  ext i
  rw [mppmEncode_apply, Finset.sum_apply]
  by_cases hex : ∃ j : Fin m, Nat.macaulayCascade m x.1 j = i.1
  · rcases hex with ⟨j₀, hj₀⟩
    have huniq : ∀ j : Fin m, j ≠ j₀ → Nat.macaulayCascade m x.1 j ≠ i.1 := by
      intro j hj heq
      exact hj ((Nat.strictMono_macaulayCascade m x.1).injective (heq.trans hj₀.symm))
    rw [Finset.sum_eq_single j₀]
    · have h1 : mppmPulseVec n (Nat.macaulayCascade m x.1 j₀) i = 1 := by simp [hj₀]
      have h2 :
          (if ∃ j : Fin m, Nat.macaulayCascade m x.1 j = i.1 then (1 : ZMod 2) else 0) = 1 := by
        have hex' : ∃ j : Fin m, Nat.macaulayCascade m x.1 j = i.1 := ⟨j₀, hj₀⟩
        simp [hex']
      rw [h1, h2]
    · intro j _ hj
      simp [(huniq j hj).symm]
    · intro hmem
      exact absurd (Finset.mem_univ j₀) hmem
  · simp only [hex, ↓reduceIte]
    exact Finset.sum_eq_zero fun j _ ↦ by
      have hne : Nat.macaulayCascade m x.1 j ≠ i.1 := fun h ↦ hex ⟨j, h⟩
      simp [hne.symm]

/-- After `m ≥ 1` clock cycles initialized at `(x.1, 0)`, the residual register in Fig. 3 empties
to `0`. -/
theorem mppmClockRun_rem_eq_zero {n m : ℕ} (hm : 1 ≤ m) (x : Fin (n.choose m)) :
    (mppmClockRun n m (x.1, 0)).1 = 0 := by
  have hgen := (mppmClockRun_general n m x.1 0).2
  rw [hgen, greedyMacaulay_eq_macaulayCascade x.2, ← Nat.macaulayBinomVal_def,
    Nat.macaulayBinomVal_macaulayCascade hm x.1, Nat.sub_self]

end MPPMScheme

section OptimalCNSScheme

private lemma exists_lt_hammingBallVolume_of_lt {n u : ℕ} (hu : u < 2 ^ n) :
    ∃ m : ℕ, u < hammingBallVolume 2 n m :=
  ⟨n, by simpa [hammingBallVolume_self (by decide : 1 ≤ 2)] using hu⟩

/-- Optimal pulse weight (`eq:findmpulses`): minimum `m` such that `u < hammingBallVolume 2 n m`
(returning `0` outside the valid range `u < 2 ^ n`). -/
noncomputable def optPulseWeight (n u : ℕ) : ℕ := by
  classical
  exact if h : u < 2 ^ n then Nat.find (exists_lt_hammingBallVolume_of_lt h) else 0

private lemma optPulseWeight_eq_find {n u : ℕ} (hu : u < 2 ^ n) :
    optPulseWeight n u = Nat.find (exists_lt_hammingBallVolume_of_lt hu) := by
  rw [optPulseWeight]
  split
  · rfl
  · contradiction

/-- Defining specification of `optPulseWeight`: for `u < 2 ^ n`,
`u < hammingBallVolume 2 n (optPulseWeight n u)`. -/
theorem optPulseWeight_spec {n u : ℕ} (hu : u < 2 ^ n) :
    u < hammingBallVolume 2 n (optPulseWeight n u) := by
  rw [optPulseWeight_eq_find hu]
  exact Nat.find_spec (exists_lt_hammingBallVolume_of_lt hu)

/-- Minimality of `optPulseWeight`: for `u < 2 ^ n` and `m < optPulseWeight n u`,
`hammingBallVolume 2 n m ≤ u`. -/
theorem optPulseWeight_min {n u m : ℕ} (hu : u < 2 ^ n) (hm : m < optPulseWeight n u) :
    hammingBallVolume 2 n m ≤ u := by
  rw [optPulseWeight_eq_find hu] at hm
  exact Nat.le_of_not_lt (Nat.find_min (exists_lt_hammingBallVolume_of_lt hu) hm)

/-- Equivalence characterization `optPulseWeight n u ≤ m ↔ u < hammingBallVolume 2 n m`
for `u < 2 ^ n`. -/
theorem optPulseWeight_le_iff {n u m : ℕ} (hu : u < 2 ^ n) :
    optPulseWeight n u ≤ m ↔ u < hammingBallVolume 2 n m := by
  constructor
  · intro hm
    rw [optPulseWeight_eq_find hu] at hm
    have hspec := Nat.find_spec (exists_lt_hammingBallVolume_of_lt hu)
    refine hspec.trans_le ?_
    rw [hammingBallVolume_def, hammingBallVolume_def]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.add_le_add_right hm 1))
  · intro hlt
    rw [optPulseWeight_eq_find hu]
    exact Nat.find_le hlt

/-- Exact uniqueness characterization of `optPulseWeight n u = m` for `u < 2 ^ n`. -/
theorem optPulseWeight_eq_iff {n u m : ℕ} (hu : u < 2 ^ n) :
    optPulseWeight n u = m ↔
      u < hammingBallVolume 2 n m ∧ (m = 0 ∨ hammingBallVolume 2 n (m - 1) ≤ u) := by
  constructor
  · rintro rfl
    refine ⟨optPulseWeight_spec hu, ?_⟩
    rcases Nat.eq_zero_or_pos (optPulseWeight n u) with h0 | hpos
    · exact Or.inl h0
    · exact Or.inr (optPulseWeight_min hu (Nat.sub_lt hpos zero_lt_one))
  · rintro ⟨hlt, h0 | hle⟩
    · subst h0
      exact Nat.eq_zero_of_le_zero ((optPulseWeight_le_iff hu).mpr hlt)
    · refine le_antisymm ((optPulseWeight_le_iff hu).mpr hlt) ?_
      by_contra! hlt'
      have hle' := (optPulseWeight_le_iff hu).mp (Nat.le_sub_one_of_lt hlt')
      exact absurd hle' (Nat.not_lt_of_le hle)

/-- At `u = 0`, `optPulseWeight n 0 = 0`. -/
@[simp]
theorem optPulseWeight_zero (n : ℕ) : optPulseWeight n 0 = 0 :=
  (optPulseWeight_eq_iff (n := n) (u := 0) (by positivity)).mpr (by simp)

/-- For any `(k + b)`-bit message `u : Fin k → ZMod 2`, its optimal pulse weight is at most
`dMax k b`. -/
theorem optPulseWeight_le_dMax (k b : ℕ) (u : Fin k → ZMod 2) :
    optPulseWeight (k + b) (bitsToNat u) ≤ dMax k b := by
  have hu : bitsToNat u < 2 ^ (k + b) :=
    (bitsToNat_lt u).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_right k b))
  exact (optPulseWeight_le_iff hu).mpr ((bitsToNat_lt u).trans_le (dMax_spec k b))

/-- Within-shell MPPM index `u - ∑_{i=0}^{m-1} choose(n, i)` (`eq:MPPMFormulation`). -/
noncomputable def optCnsOffset (n u : ℕ) : ℕ :=
  let m := optPulseWeight n u
  if m = 0 then 0 else u - hammingBallVolume 2 n (m - 1)

/-- Definitional expansion of `optCnsOffset`. -/
theorem optCnsOffset_def (n u : ℕ) :
    optCnsOffset n u =
      let m := optPulseWeight n u
      if m = 0 then 0 else u - hammingBallVolume 2 n (m - 1) := by rfl

private lemma hammingBallVolume_succ_sub_one {n m : ℕ} (hm : 0 < m) :
    hammingBallVolume 2 n m = hammingBallVolume 2 n (m - 1) + n.choose m := by
  have hs := hammingBallVolume_succ 2 n (m - 1)
  rw [Nat.sub_add_cancel hm, hammingSphereVolume_def] at hs
  simpa using hs

/-- When `u < 2 ^ n`, `optCnsOffset n u < n.choose (optPulseWeight n u)`. -/
theorem optCnsOffset_lt_choose {n u : ℕ} (hu : u < 2 ^ n) :
    optCnsOffset n u < n.choose (optPulseWeight n u) := by
  rw [optCnsOffset_def]
  set m := optPulseWeight n u
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · simp [hm0]
  · simp only [hm_pos.ne', ↓reduceIte]
    have hspec := optPulseWeight_spec hu
    have hmin := optPulseWeight_min hu (Nat.sub_lt hm_pos zero_lt_one)
    change u < hammingBallVolume 2 n m at hspec
    change hammingBallVolume 2 n (m - 1) ≤ u at hmin
    have hvol := hammingBallVolume_succ_sub_one (n := n) hm_pos
    omega

/-- **Differential CNS-MPPM Encoder (`eq:MPPMFormulation`)**: maps `u : Fin k → ZMod 2` to the
optimal low-weight differential word `d : Fin (k + b) → ZMod 2`. -/
noncomputable def optCnsDiffEncode (k b : ℕ) (u : Fin k → ZMod 2) : Fin (k + b) → ZMod 2 :=
  let uNat := bitsToNat u
  let m := optPulseWeight (k + b) uNat
  have hu : uNat < 2 ^ (k + b) :=
    (bitsToNat_lt u).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_right k b))
  mppmEncode (k + b) m ⟨optCnsOffset (k + b) uNat, optCnsOffset_lt_choose hu⟩

/-- Definitional expansion of `optCnsDiffEncode`. -/
theorem optCnsDiffEncode_def (k b : ℕ) (u : Fin k → ZMod 2) :
    optCnsDiffEncode k b u =
      let uNat := bitsToNat u
      let m := optPulseWeight (k + b) uNat
      have hu : uNat < 2 ^ (k + b) :=
        (bitsToNat_lt u).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_right k b))
      mppmEncode (k + b) m ⟨optCnsOffset (k + b) uNat, optCnsOffset_lt_choose hu⟩ := by rfl

/-- The Hamming weight of `optCnsDiffEncode k b u` equals `optPulseWeight (k + b) (bitsToNat u)`.
-/
@[simp]
theorem hammingNorm_optCnsDiffEncode (k b : ℕ) (u : Fin k → ZMod 2) :
    hammingNorm (optCnsDiffEncode k b u) = optPulseWeight (k + b) (bitsToNat u) := by
  rw [optCnsDiffEncode_def]
  exact hammingNorm_mppmEncode _ _ _

/-- **Sequential Circuit Realization (`eq:MPPMFormulation`, `fig:OptSchemeImpl`)**: the
differential CNS-MPPM codeword `optCnsDiffEncode k b u` is the exact output accumulator of the
`m`-clock sequential circuit `mppmClockRun` started from `(optCnsOffset (k + b) uNat, 0)` where
`m = optPulseWeight (k + b) uNat`. -/
theorem optCnsDiffEncode_eq_mppmClockRun (k b : ℕ) (u : Fin k → ZMod 2) :
    optCnsDiffEncode k b u =
      (mppmClockRun (k + b) (optPulseWeight (k + b) (bitsToNat u))
        (optCnsOffset (k + b) (bitsToNat u), 0)).2 := by
  rw [optCnsDiffEncode_def]
  exact (mppmClockRun_acc_eq_mppmEncode _ _ _).symm

/-- **Section III.D clock bound**: for `0 < b`, every pulse count `m` produced by
`optCnsDiffEncode` satisfies `2 * m ≤ k + b` (at most half as many clocks as `n`). -/
theorem two_mul_hammingNorm_optCnsDiffEncode_le {k b : ℕ} (hb : 0 < b) (u : Fin k → ZMod 2) :
    2 * hammingNorm (optCnsDiffEncode k b u) ≤ k + b := by
  rw [hammingNorm_optCnsDiffEncode]
  have hm := optPulseWeight_le_dMax k b u
  have hd := two_mul_dMax_le_of_pos (k := k) hb
  omega

/-- **Full Optimal CNS Bus Encoder (`subsec:GeneralOptimalScheme`)**:
`optCnsEncoder k b u xPrev = xPrev + optCnsDiffEncode k b u`. -/
noncomputable def optCnsEncoder (k b : ℕ) (u : Fin k → ZMod 2)
    (xPrev : Fin (k + b) → ZMod 2) : Fin (k + b) → ZMod 2 :=
  xPrev + optCnsDiffEncode k b u

/-- Evaluation of `optCnsEncoder`. -/
@[simp]
theorem optCnsEncoder_apply (k b : ℕ) (u : Fin k → ZMod 2) (xPrev : Fin (k + b) → ZMod 2) :
    optCnsEncoder k b u xPrev = xPrev + optCnsDiffEncode k b u := by rfl

/-- **Full Optimal CNS Bus Decoder (`subsec:GeneralOptimalScheme`)**: recovers `u` from
`(x, xPrev)` by computing `d = x + xPrev`, its pulse weight `m = hammingNorm d`, its MPPM index
`mppmDecode (k + b) d`, and adding `∑_{i=0}^{m-1} choose(k + b, i)`. -/
def optCnsDecoder (k b : ℕ) (x xPrev : Fin (k + b) → ZMod 2) : Fin k → ZMod 2 :=
  let d := x + xPrev
  let m := hammingNorm d
  let uNat := if m = 0 then 0 else mppmDecode (k + b) d + hammingBallVolume 2 (k + b) (m - 1)
  natToBits k uNat

/-- Definitional expansion of `optCnsDecoder`. -/
theorem optCnsDecoder_def (k b : ℕ) (x xPrev : Fin (k + b) → ZMod 2) :
    optCnsDecoder k b x xPrev =
      let d := x + xPrev
      let m := hammingNorm d
      let uNat := if m = 0 then 0 else mppmDecode (k + b) d + hammingBallVolume 2 (k + b) (m - 1)
      natToBits k uNat := by rfl

/-- **Decoder Correctness**: `optCnsDecoder` is a left inverse to `optCnsEncoder` for all
previous states `xPrev`. -/
theorem optCnsDecoder_optCnsEncoder (k b : ℕ) (u : Fin k → ZMod 2)
    (xPrev : Fin (k + b) → ZMod 2) :
    optCnsDecoder k b (optCnsEncoder k b u xPrev) xPrev = u := by
  have hdiff : optCnsEncoder k b u xPrev + xPrev = optCnsDiffEncode k b u := by
    rw [optCnsEncoder_apply, add_comm xPrev, add_assoc, zmod2_add_self, add_zero]
  rw [optCnsDecoder_def, hdiff]
  dsimp only
  rw [hammingNorm_optCnsDiffEncode]
  set uNat := bitsToNat u
  set m := optPulseWeight (k + b) uNat
  have hu : uNat < 2 ^ (k + b) :=
    (bitsToNat_lt u).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_right k b))
  have hdec : mppmDecode (k + b) (optCnsDiffEncode k b u) = optCnsOffset (k + b) uNat := by
    rw [optCnsDiffEncode_def]
    exact mppmDecode_mppmEncode _ _ _
  have huNat_eq :
      (if m = 0 then 0
        else mppmDecode (k + b) (optCnsDiffEncode k b u) +
          hammingBallVolume 2 (k + b) (m - 1)) = uNat := by
    rw [hdec, optCnsOffset_def]
    dsimp only
    rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
    · have hm0' : optPulseWeight (k + b) uNat = 0 := hm0
      simp only [hm0, ↓reduceIte]
      have hspec := optPulseWeight_spec hu
      rw [hm0', hammingBallVolume_zero_right] at hspec
      omega
    · have hne : optPulseWeight (k + b) uNat ≠ 0 := hm_pos.ne'
      simp only [hm_pos.ne', hne, ↓reduceIte]
      have hmin := optPulseWeight_min hu (Nat.sub_lt hm_pos zero_lt_one)
      exact Nat.sub_add_cancel hmin
  change natToBits k _ = u
  rw [huNat_eq]
  exact natToBits_bitsToNat u

/-- **Encoder Invertibility**: `optCnsEncoder k b` is an invertible bus encoder. -/
theorem isInvertibleBusEncoder_optCnsEncoder (k b : ℕ) :
    IsInvertibleBusEncoder (optCnsEncoder k b) :=
  (isInvertibleBusEncoder_iff_exists_decoder _).mpr
    ⟨optCnsDecoder k b, optCnsDecoder_optCnsEncoder k b⟩

private lemma mppmEncode_eq_of_eq {n m₁ m₂ : ℕ} {x₁ : Fin (n.choose m₁)}
    {x₂ : Fin (n.choose m₂)} (hm : m₁ = m₂) (hx : x₁.1 = x₂.1) :
    mppmEncode n m₁ x₁ = mppmEncode n m₂ x₂ := by
  subst hm
  congr 1
  exact Fin.ext hx

/-- **Main Optimality Theorem (`subsec:GeneralOptimalScheme`)**: for every previous bus word
`xPrev`, `optCnsEncoder k b` attains the exact minimum achievable average Hamming distance
`dOpt k b`. -/
theorem avgHammingDist_optCnsEncoder (k b : ℕ) (xPrev : Fin (k + b) → ZMod 2) :
    avgHammingDist (optCnsEncoder k b) xPrev = dOpt k b := by
  refine (avgHammingDist_eq_dOpt_iff (isInvertibleBusEncoder_optCnsEncoder k b) xPrev).mpr
    ⟨?_, ?_⟩
  · intro d hd
    rw [mem_diffCodebook]
    set m := hammingNorm d
    let x := mppmDecode (k + b) d
    have hx : x < (k + b).choose m := mppmDecode_lt_choose (k + b) d
    let uNat := if m = 0 then 0 else x + hammingBallVolume 2 (k + b) (m - 1)
    have hdMax_pos : 0 < dMax k b := Nat.lt_of_le_of_lt (Nat.zero_le m) hd
    have huNat_lt : uNat < 2 ^ k := by
      rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
      · simp [uNat, hm0]
      · simp only [uNat, hm_pos.ne', ↓reduceIte]
        have hvol_m := hammingBallVolume_succ_sub_one (n := k + b) hm_pos
        have hmono :
            hammingBallVolume 2 (k + b) m ≤ hammingBallVolume 2 (k + b) (dMax k b - 1) := by
          rw [hammingBallVolume_def, hammingBallVolume_def]
          exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
        have hmin := dMax_min (Nat.sub_lt hdMax_pos zero_lt_one)
        omega
    have huNat_lt_n : uNat < 2 ^ (k + b) :=
      huNat_lt.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_right k b))
    let u := natToBits k uNat
    have hbits : bitsToNat u = uNat := bitsToNat_natToBits huNat_lt
    have hm_opt : optPulseWeight (k + b) uNat = m := by
      refine (optPulseWeight_eq_iff huNat_lt_n).mpr ⟨?_, ?_⟩
      · rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
        · simp [uNat, hm0]
        · simp only [uNat, hm_pos.ne', ↓reduceIte]
          have hvol_m := hammingBallVolume_succ_sub_one (n := k + b) hm_pos
          omega
      · rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
        · exact Or.inl hm0
        · exact Or.inr (by simp [uNat, hm_pos.ne'])
    have hoff : optCnsOffset (k + b) uNat = x := by
      rw [optCnsOffset_def]; dsimp only; rw [hm_opt]
      rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
      · simp only [hm0, ↓reduceIte]
        have hx0 : x < (k + b).choose 0 := hm0 ▸ hx
        rw [Nat.choose_zero_right] at hx0; omega
      · simp [uNat, hm_pos.ne']
    refine ⟨u, ?_⟩
    rw [optCnsEncoder_apply, add_comm xPrev, add_assoc, zmod2_add_self, add_zero,
      optCnsDiffEncode_def]
    dsimp only
    have hbits_lt : bitsToNat u < 2 ^ (k + b) := hbits ▸ huNat_lt_n
    have henc :
        mppmEncode (k + b) (optPulseWeight (k + b) (bitsToNat u))
            ⟨optCnsOffset (k + b) (bitsToNat u), optCnsOffset_lt_choose hbits_lt⟩ =
          mppmEncode (k + b) m ⟨x, hx⟩ :=
      mppmEncode_eq_of_eq (by rw [hbits, hm_opt]) (by dsimp only; rw [hbits, hoff])
    rw [henc]
    exact mppmEncode_mppmDecode (k + b) d
  · intro d hd
    rw [mem_diffCodebook] at hd
    rcases hd with ⟨u, rfl⟩
    rw [optCnsEncoder_apply, add_comm xPrev, add_assoc, zmod2_add_self, add_zero,
      hammingNorm_optCnsDiffEncode]
    exact optPulseWeight_le_dMax k b u

/-- Under any distribution `w` on `xPrev` independent of `u`, `optCnsEncoder k b` achieves
`jointAvgHammingDist = dOpt k b`. -/
theorem jointAvgHammingDist_optCnsEncoder {k b : ℕ} {w : (Fin (k + b) → ZMod 2) → ℝ}
    (hw_sum : ∑ x, w x = 1) :
    jointAvgHammingDist (optCnsEncoder k b) w = dOpt k b := by
  rw [jointAvgHammingDist_def]
  simp only [avgHammingDist_optCnsEncoder, ← Finset.sum_mul, hw_sum, one_mul]

/-- Under the uniform distribution on `(u, xPrev)`, `optCnsEncoder k b` achieves
`uniformAvgHammingDist = dOpt k b`. -/
theorem uniformAvgHammingDist_optCnsEncoder (k b : ℕ) :
    uniformAvgHammingDist (optCnsEncoder k b) = dOpt k b := by
  rw [uniformAvgHammingDist_def]
  simp only [avgHammingDist_optCnsEncoder, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, ZMod.card, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hpow : (2 : ℝ) ^ (k + b) ≠ 0 := by positivity
  field_simp

end OptimalCNSScheme

section ComplexityAndFigureFour

/-- Precomputed binomial coefficient index set `{(i, j) | j < m ∧ j ≤ i ≤ n - m + j}` required
by `eq:Macaulay_u` and `eq:Macaulay_s_h` (`ℓ = j + 1 ∈ {1, ..., m}`). -/
def mppmCoeffIndexSet (n m : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range m).biUnion (fun j ↦ (Finset.Icc j (n - m + j)).image (fun i ↦ (i, j)))

/-- Definitional expansion of `mppmCoeffIndexSet`. -/
theorem mppmCoeffIndexSet_def (n m : ℕ) :
    mppmCoeffIndexSet n m =
      (Finset.range m).biUnion (fun j ↦ (Finset.Icc j (n - m + j)).image (fun i ↦ (i, j))) := by
  rfl

/-- Membership characterization of `mppmCoeffIndexSet`. -/
@[simp]
theorem mem_mppmCoeffIndexSet {n m i j : ℕ} :
    (i, j) ∈ mppmCoeffIndexSet n m ↔ j < m ∧ j ≤ i ∧ i ≤ n - m + j := by
  simp only [mppmCoeffIndexSet_def, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
    Finset.mem_Icc, Prod.mk.injEq]
  constructor
  · rintro ⟨j', hj', i', ⟨hlo, hhi⟩, rfl, rfl⟩
    exact ⟨hj', hlo, hhi⟩
  · rintro ⟨hj, hlo, hhi⟩
    exact ⟨j, hj, i, ⟨hlo, hhi⟩, rfl, rfl⟩

/-- **Precomputed Table Size (`subsec:GeneralOptimalScheme`)**: when `m ≤ n`, the required
coefficient table has exact cardinality `m * (n - m + 1)`. -/
theorem card_mppmCoeffIndexSet {n m : ℕ} (hmn : m ≤ n) :
    (mppmCoeffIndexSet n m).card = m * (n - m + 1) := by
  rw [mppmCoeffIndexSet_def, Finset.card_biUnion]
  · have hrow : ∀ j ∈ Finset.range m,
        ((Finset.Icc j (n - m + j)).image (fun i ↦ (i, j))).card = n - m + 1 := by
      intro j _
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Nat.card_Icc]
      omega
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, Finset.card_range, smul_eq_mul]
  · intro j₁ _ j₂ _ hne
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
    simp only [Finset.mem_image] at hp₁ hp₂
    rcases hp₁ with ⟨_, _, rfl⟩
    rcases hp₂ with ⟨_, _, heq⟩
    exact hne (Prod.mk.inj heq).2.symm

/-- Every combinadic coefficient index `(Nat.macaulayCascade m x j, j.1)` used for
`x < n.choose m` belongs to `mppmCoeffIndexSet n m`. -/
theorem macaulayCascade_mem_mppmCoeffIndexSet {n m x : ℕ} (hx : x < n.choose m) (j : Fin m) :
    (Nat.macaulayCascade m x j, j.1) ∈ mppmCoeffIndexSet n m :=
  mem_mppmCoeffIndexSet.mpr ⟨j.2, le_macaulayCascade m x j, macaulayCascade_le_sub_add hx j⟩

/-- Full shared coefficient table `Finset.range n ×ˢ Finset.range dMaxVal` stored in the Fig. 3
hardware architecture, enabling reuse across all `m ≤ dMaxVal`. -/
def mppmSharedTableSet (n dMaxVal : ℕ) : Finset (ℕ × ℕ) :=
  Finset.range n ×ˢ Finset.range dMaxVal

/-- Definitional expansion of `mppmSharedTableSet`. -/
theorem mppmSharedTableSet_def (n dMaxVal : ℕ) :
    mppmSharedTableSet n dMaxVal = Finset.range n ×ˢ Finset.range dMaxVal := by rfl

/-- Cardinality of `mppmSharedTableSet n dMaxVal`. -/
@[simp]
theorem card_mppmSharedTableSet (n dMaxVal : ℕ) :
    (mppmSharedTableSet n dMaxVal).card = n * dMaxVal := by
  simp [mppmSharedTableSet_def]

/-- Monotonicity of `mppmSharedTableSet` in `m ≤ dMaxVal` (hardware reuse across pulse counts).
-/
theorem mppmSharedTableSet_mono {n m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    mppmSharedTableSet n m₁ ⊆ mppmSharedTableSet n m₂ :=
  Finset.product_subset_product_right (Finset.range_mono hm)

/-- Every coefficient index in `mppmCoeffIndexSet n m` (`m ≤ n`, `m ≤ dMaxVal`) lies inside the
shared hardware table `mppmSharedTableSet n dMaxVal`. -/
theorem mppmCoeffIndexSet_subset_mppmSharedTableSet {n m dMaxVal : ℕ}
    (hmn : m ≤ n) (hmd : m ≤ dMaxVal) :
    mppmCoeffIndexSet n m ⊆ mppmSharedTableSet n dMaxVal := by
  intro ⟨i, j⟩ hij
  rw [mem_mppmCoeffIndexSet] at hij
  rw [mppmSharedTableSet_def, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  exact ⟨by omega, by omega⟩

/-- Every precomputed binomial coefficient `i.choose ℓ` for `i < n` satisfies `i.choose ℓ < 2 ^ n`,
fitting in an `n`-bit unsigned register (`arxiv2024.tex:385`). -/
theorem choose_lt_two_pow_of_lt {n i ℓ : ℕ} (hi : i < n) : i.choose ℓ < 2 ^ n := by
  have h1 : i.choose ℓ ≤ 2 ^ i := by
    calc i.choose ℓ ≤ ∑ r ∈ Finset.range (i + 1), i.choose r := by
          by_cases hle : ℓ ≤ i
          · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
          · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_le hle)]
            exact Nat.zero_le _
      _ = 2 ^ i := Nat.sum_range_choose i
  exact h1.trans_lt (Nat.pow_lt_pow_right (by decide) hi)

/-- Combinational/sequential cost of encoding an `m`-pulse word on an `n`-line bus with
comparison cost `Cc` and addition/subtraction cost `Ca`: `n * m * Cc + 2 * m * Ca`. -/
noncomputable def mppmStepCost (n : ℕ) (Cc Ca : ℝ) (m : ℕ) : ℝ :=
  (n : ℝ) * (m : ℝ) * Cc + 2 * (m : ℝ) * Ca

/-- Definitional expansion of `mppmStepCost`. -/
theorem mppmStepCost_def (n : ℕ) (Cc Ca : ℝ) (m : ℕ) :
    mppmStepCost n Cc Ca m = (n : ℝ) * (m : ℝ) * Cc + 2 * (m : ℝ) * Ca := by rfl

/-- Average circuit cost over all `u : Fin k → ZMod 2` for `optCnsDiffEncode k b`:
`(n * Cc + 2 * Ca) * dOpt k b` where `n = k + b`. -/
theorem avgStepCost_optCnsDiffEncode (k b : ℕ) (Cc Ca : ℝ) :
    (∑ u : Fin k → ZMod 2,
        mppmStepCost (k + b) Cc Ca (hammingNorm (optCnsDiffEncode k b u))) / (2 ^ k : ℝ) =
      (((k + b : ℕ) : ℝ) * Cc + 2 * Ca) * dOpt k b := by
  have havg :
      (∑ u : Fin k → ZMod 2, (hammingNorm (optCnsDiffEncode k b u) : ℝ)) / (2 ^ k : ℝ) =
        dOpt k b := by
    have h0 := avgHammingDist_optCnsEncoder k b 0
    rw [avgHammingDist_eq_sum_hammingNorm_add] at h0
    simpa [optCnsEncoder_apply] using h0
  have hlin :
      ∑ u : Fin k → ZMod 2,
          mppmStepCost (k + b) Cc Ca (hammingNorm (optCnsDiffEncode k b u)) =
        (((k + b : ℕ) : ℝ) * Cc + 2 * Ca) *
          ∑ u : Fin k → ZMod 2, (hammingNorm (optCnsDiffEncode k b u) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [mppmStepCost_def]
    ring
  rw [hlin, mul_div_assoc, havg]

/-- **Total Expected Encoding Complexity (`subsec:GeneralOptimalScheme`)**: when `Ca = Cc`,
combining the Fig. 3 circuit average cost with `(dMax k b + 1) * Cc` for pulse-count detection
yields `((n + 2) * dOpt k b + dMax k b + 1) * Cc` (`n = k + b`). -/
theorem totalAvgComplexity_optCnsEncoder (k b : ℕ) (Cc : ℝ) :
    (∑ u : Fin k → ZMod 2,
          mppmStepCost (k + b) Cc Cc (hammingNorm (optCnsDiffEncode k b u))) / (2 ^ k : ℝ) +
        ((dMax k b : ℝ) + 1) * Cc =
      ((((k + b : ℕ) : ℝ) + 2) * dOpt k b + (dMax k b : ℝ) + 1) * Cc := by
  rw [avgStepCost_optCnsDiffEncode k b Cc Cc]
  ring

/-- Fractional energy saving `1 - dOpt k b / dUnc k` plotted in Fig. 4 (`fig:optimum_k11`). -/
noncomputable def energySaving (k b : ℕ) : ℝ :=
  1 - dOpt k b / dUnc k

/-- Definitional expansion of `energySaving`. -/
theorem energySaving_def (k b : ℕ) :
    energySaving k b = 1 - dOpt k b / dUnc k := by rfl

/-- `energySaving k b` is monotone non-decreasing in the redundancy `b`. -/
theorem energySaving_mono_redundancy {k b₁ b₂ : ℕ} (hb : b₁ ≤ b₂) :
    energySaving k b₁ ≤ energySaving k b₂ := by
  rw [energySaving_def, energySaving_def]
  have hd : dOpt k b₂ ≤ dOpt k b₁ := dOpt_antitone_redundancy hb
  have hunc : 0 ≤ dUnc k := by rw [dUnc_def]; positivity
  linarith [div_le_div_of_nonneg_right hd hunc]

/-- `energySaving k b` is at most `1` for all `k, b : ℕ`. -/
theorem energySaving_le_one (k b : ℕ) : energySaving k b ≤ 1 := by
  rw [energySaving_def]
  have hd : 0 ≤ dOpt k b := dOpt_nonneg k b
  have hunc : 0 ≤ dUnc k := by rw [dUnc_def]; positivity
  linarith [div_nonneg hd hunc]

/-- `energySaving k b` is non-negative for all `k, b : ℕ`. -/
theorem energySaving_nonneg (k b : ℕ) : 0 ≤ energySaving k b := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [energySaving_def, dUnc_def]
  · have hmono := energySaving_mono_redundancy (k := k) (Nat.zero_le b)
    have h0 : energySaving k 0 = 0 := by
      rw [energySaving_def, dOpt_zero_right]
      have hunc : dUnc k ≠ 0 := by rw [dUnc_def]; positivity
      rw [div_self hunc, sub_self]
    linarith

/-- Universal lower bound `1 - 2 ^ (-k) ≤ dOpt k b` (`eq:DPPM`) for all `k, b : ℕ`. -/
theorem one_sub_inv_two_pow_le_dOpt (k b : ℕ) :
    1 - 1 / (2 ^ k : ℝ) ≤ dOpt k b := by
  obtain ⟨D, hcard, havg⟩ := exists_optimalCodebook k b
  have hdiff : ((2 ^ k - 1 : ℕ) : ℕ) ≤ (D.erase 0).card := by
    have := Finset.card_erase_le (s := D) (a := (0 : Fin (k + b) → ZMod 2))
    by_cases h0 : (0 : Fin (k + b) → ZMod 2) ∈ D
    · rw [Finset.card_erase_of_mem h0, hcard]
    · rw [Finset.erase_eq_of_notMem h0, hcard]
      omega
  have hsum_nat : 2 ^ k - 1 ≤ ∑ x ∈ D, hammingNorm x := by
    calc 2 ^ k - 1 ≤ (D.erase 0).card := hdiff
      _ = ∑ _ ∈ D.erase 0, 1 := by simp
      _ ≤ ∑ x ∈ D.erase 0, hammingNorm x := by
        refine Finset.sum_le_sum fun x hx ↦ ?_
        have hne : x ≠ 0 := (Finset.mem_erase.mp hx).1
        exact Nat.pos_of_ne_zero fun h0 ↦ hne (hammingNorm_eq_zero.mp h0)
      _ ≤ ∑ x ∈ D, hammingNorm x :=
        Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
  have hpos : (1 : ℕ) ≤ 2 ^ k := Nat.one_le_two_pow
  have hsum_real : (2 : ℝ) ^ k - 1 ≤ ∑ x ∈ D, (hammingNorm x : ℝ) := by
    have hr := Nat.cast_le (α := ℝ).mpr hsum_nat
    rw [Nat.cast_sub hpos, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, Nat.cast_sum] at hr
    exact hr
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rw [← havg]
  have hdiv := div_le_div_of_nonneg_right hsum_real hpow_pos.le
  have heq : ((2 : ℝ) ^ k - 1) / (2 : ℝ) ^ k = 1 - 1 / (2 : ℝ) ^ k := by
    have hne : (2 : ℝ) ^ k ≠ 0 := hpow_pos.ne'
    field_simp
  linarith

/-- Exact optimal distance for the maximum-redundancy `PPM_0` scheme (`eq:DPPM`):
`dOpt k (2 ^ k - 1 - k) = 1 - 1 / 2 ^ k`. -/
theorem dOpt_ppm0 (k : ℕ) :
    dOpt k (2 ^ k - 1 - k) = 1 - 1 / (2 ^ k : ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [show 2 ^ 0 - 1 - 0 = 0 by norm_num, dOpt_zero_left]
    norm_num
  · have hpow_ge : k + 1 ≤ 2 ^ k := by
      clear hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ']
        omega
    have hlen : k + (2 ^ k - 1 - k) = 2 ^ k - 1 := by omega
    have hdm : dMax k (2 ^ k - 1 - k) = 1 := by
      refine dMax_eq_iff.mpr ⟨?_, Or.inr ?_⟩
      · rw [hammingBallVolume_succ, hammingBallVolume_zero_right, hammingSphereVolume_def, hlen]
        simp only [Nat.reduceSub, one_pow, mul_one]
        rw [show (0 + 1 : ℕ) = 1 from rfl, Nat.choose_one_right]
        omega
      · rw [Nat.sub_self, hammingBallVolume_zero_right]
        exact Nat.one_lt_two_pow hk.ne'
    rw [dOpt_def, hdm]
    simp only [Finset.range_one, Finset.sum_singleton, tsub_zero, Nat.cast_one,
      Nat.choose_zero_right]
    ring

private lemma choose_two_val (n : ℕ) : n.choose 2 = n * (n - 1) / 2 :=
  Nat.choose_two_right n

private lemma choose_three_val (n : ℕ) : n.choose 3 * 6 = n * (n - 1) * (n - 2) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose n 3
  have hdesc : n.descFactorial 3 = n * (n - 1) * (n - 2) := by
    simp [Nat.descFactorial_succ, Nat.descFactorial_zero]
    ring
  have hfac : Nat.factorial 3 = 6 := by decide
  rw [hdesc, hfac] at h
  linarith

/-- Exact `dMax 11 1 = 6` (`n = 12`, Data Bus Inversion). -/
theorem dMax_11_1 : dMax 11 1 = 6 := by
  refine dMax_eq_iff.mpr ⟨?_, Or.inr ?_⟩ <;>
    rw [hammingBallVolume_def] <;>
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.reduceAdd, Nat.reduceSub, one_pow, mul_one] <;>
    decide

/-- Exact `dMax 11 12 = 3` (`n = 23`, Golay `(23, 12)` tight sphere packing). -/
theorem dMax_11_12 : dMax 11 12 = 3 := by
  have hc2 : (23 : ℕ).choose 2 = 253 := by rw [choose_two_val]
  have hc3 : (23 : ℕ).choose 3 = 1771 := by have h := choose_three_val 23; omega
  refine dMax_eq_iff.mpr ⟨?_, Or.inr ?_⟩ <;>
    rw [hammingBallVolume_def] <;>
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.reduceAdd, Nat.reduceSub, one_pow, mul_one, Nat.choose_zero_right,
      Nat.choose_one_right, hc2, hc3] <;>
    norm_num

/-- Exact `dMax 11 2036 = 1` (`n = 2047`, `PPM_0`). -/
theorem dMax_11_2036 : dMax 11 2036 = 1 := by
  refine dMax_eq_iff.mpr ⟨?_, Or.inr ?_⟩
  · rw [hammingBallVolume_succ, hammingBallVolume_zero_right, hammingSphereVolume_def]; simp
  · simp

/-- Exact energy saving at `k = 11, b = 0` (uncoded): `0`. -/
theorem energySaving_11_0 : energySaving 11 0 = 0 := by
  rw [energySaving_def, dOpt_zero_right]
  have hunc : dUnc 11 ≠ 0 := by rw [dUnc_def]; norm_num
  rw [div_self hunc, sub_self]

/-- Exact energy saving at `k = 11, b = 1` (DBI, Fig. 4): `437 / 2816`. -/
theorem energySaving_11_1 : energySaving 11 1 = 437 / 2816 := by
  rw [energySaving_def, dOpt_def, dMax_11_1, dUnc_def]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have hc : (12 : ℕ).choose 0 = 1 ∧ (12 : ℕ).choose 1 = 12 ∧ (12 : ℕ).choose 2 = 66 ∧
      (12 : ℕ).choose 3 = 220 ∧ (12 : ℕ).choose 4 = 495 ∧ (12 : ℕ).choose 5 = 792 := by decide
  norm_num [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2]

/-- Exact energy saving at `k = 11, b = 12` (Golay `(23, 12)`, Fig. 4): `2711 / 5632`. -/
theorem energySaving_11_12 : energySaving 11 12 = 2711 / 5632 := by
  have hc2 : (23 : ℕ).choose 2 = 253 := by rw [choose_two_val]
  rw [energySaving_def, dOpt_def, dMax_11_12, dUnc_def]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [Nat.choose_zero_right, Nat.choose_one_right, hc2]

/-- Exact energy saving at `k = 11, b = 2036` (`PPM_0`, Fig. 4): `9217 / 11264`. -/
theorem energySaving_11_2036 : energySaving 11 2036 = 9217 / 11264 := by
  rw [energySaving_def, show (2036 : ℕ) = 2 ^ 11 - 1 - 11 by norm_num, dOpt_ppm0, dUnc_def]
  norm_num

/-- **PPM Upper Bound for `k = 11` (Fig. 4)**: for every redundancy `b : ℕ`,
`energySaving 11 b ≤ 9217 / 11264`. -/
theorem energySaving_11_le (b : ℕ) : energySaving 11 b ≤ 9217 / 11264 := by
  rw [energySaving_def, dUnc_def]
  have hle : (2047 : ℝ) / 2048 ≤ dOpt 11 b := by
    have h := one_sub_inv_two_pow_le_dOpt 11 b
    norm_num at h
    exact h
  linarith

/-- For all `b ≥ 2036`, `energySaving 11 b` saturates at `9217 / 11264`. -/
theorem energySaving_11_eq_of_ge {b : ℕ} (hb : 2036 ≤ b) :
    energySaving 11 b = 9217 / 11264 :=
  le_antisymm (energySaving_11_le b)
    (energySaving_11_2036 ▸ energySaving_mono_redundancy hb)

end ComplexityAndFigureFour

end Papers.arxiv_2303_06409
