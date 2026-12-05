module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Arndt, Josh Ascher, Kirk Pruhs, "An
   $O(\log n)$-Competitive Posted-Price Algorithm for Online Matching on the Line",
   arXiv:2310.12394, https://arxiv.org/abs/2310.12394. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Papers.arxiv_2310_12394.Algorithm
public import Papers.arxiv_2310_12394.CostHelpers
public import Papers.arxiv_2310_12394.Defs
public import Papers.arxiv_2310_12394.Harmonic
public import Papers.arxiv_2310_12394.LineMatching

import CslibFrontier.Probability.PMF.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Phase Decomposition and Coupled Phase Execution for MDH

Formalizes the deterministic guess-and-double phase decomposition (`main.tex:497-521`), prefix
marginalization of MDH expected costs, Lemma `lemma:costMi` (`main.tex:595-605`), and the coupled
phase execution `mdhPhaseCoupled` linking `mdhRun` and `harmonicRun` across each non-trigger phase
for Stephen Arndt, Josh Ascher, and Kirk Pruhs,
*"An $O(\log n)$-Competitive Posted-Price Algorithm for Online Matching on the Line"*
(`arXiv:2310.12394`).

## Main definitions

* `mdhConst`: the explicit $O(\log n)$ constant `C(n) = (6 / 5) * harmonicBaseConst n =
  (24 / 5) * (1 + 3 * Real.log n)`.
* `reqPrefix`, `optAt`, `expAt`, `zAt`, `phaseExps`, `numPhases`, `phaseExp`, `phaseZ`,
  `phaseStart`, `phaseEnd`: deterministic phase decomposition of a request sequence.
* `mdhStepCostAt`, `mdhPrefixExpCost`, `mdhPhaseNonTriggerCost`, `mdhTriggerCost`,
  `mdhTotalExpectedCost`: expected costs $\mathbb{E}[|W_i|]$, $\mathbb{E}[|e_i|]$, and
  $\mathbb{E}[|W|]$.
* `mdhPhaseCoupled`: coupled real/imaginary execution `(σ, μ)` across a non-trigger phase.

## Main results

* `sum_phaseZ_le_div_nine`, `sum_all_phaseZ_le`: geometric phase-estimate sum bounds.
* `mdhStepCostAt_castLE`, `mdhPrefixExpCost_phaseStart`, `mdhTotalExpectedCost_eq_sum_phases`:
  prefix marginalization and exact phase decomposition of total expected MDH cost.
* `phase0_cost_eq_zero`: $\mathbb{E}[|W_0|] = 0$ under `UnitSeparated`.
* `cost_Mi_le`: Lemma `lemma:costMi` (`main.tex:595-605`).
* `mdhPhaseCoupled_support_inv`, `mdhPhaseCoupled_mdh_marginal`,
  `mdhPhaseCoupled_harmonic_marginal`: full-phase Lemma `lemma:ec_invariant` and exact marginal
  equivalences.
-/

public section

namespace Papers.arxiv_2310_12394

open scoped ENNReal

/-! ### The Explicit $O(\log n)$ Constant `C(n)` -/

section Constants

/-- Explicit $O(\log n)$ constant `C(n) = (6 / 5) * harmonicBaseConst n =
(24 / 5) * (1 + 3 * log n)` satisfying both Lemma `lemma:EV_ideal` and Lemma `lemma:bound_ei`
with the paper's exact constants (`2`, `8C`, `5C`, `150C`). -/
@[expose] public noncomputable def mdhConst (n : ℕ) : ℝ :=
  (6 / 5 : ℝ) * harmonicBaseConst n

/-- `mdhConst n ≥ 0` for all `n`. -/
public theorem mdhConst_nonneg (n : ℕ) : 0 ≤ mdhConst n := by
  unfold mdhConst
  have := harmonicBaseConst_nonneg n
  linarith

/-- `harmonicBaseConst n ≤ mdhConst n`. -/
public theorem harmonicBaseConst_le_mdhConst (n : ℕ) : harmonicBaseConst n ≤ mdhConst n := by
  unfold mdhConst
  have := harmonicBaseConst_nonneg n
  linarith

/-- Relationship `mdhConst n = (6 / 5) * harmonicBaseConst n`. -/
public theorem mdhConst_eq_mul (n : ℕ) : mdhConst n = (6 / 5 : ℝ) * harmonicBaseConst n := rfl

/-- Explicit logarithmic formula `mdhConst n = (24 / 5) * (1 + 3 * Real.log n)`. -/
public theorem mdhConst_eq (n : ℕ) : mdhConst n = (24 / 5 : ℝ) * (1 + 3 * Real.log n) := by
  unfold mdhConst
  rw [harmonicBaseConst_eq_log]
  ring

end Constants

/-! ### Deterministic Phase Decomposition (`main.tex:497-505`) -/

section PhaseDecomposition

variable {n : ℕ}

/-- Prefix of the first `t ≤ n` requests of `req : Fin n → Fin n`. -/
@[expose] public def reqPrefix (req : Fin n → Fin n) (t : ℕ) (ht : t ≤ n) : Fin t → Fin n :=
  fun q ↦ req (Fin.castLE ht q)

/-- Evaluation of `reqPrefix` at index `q : Fin t`. -/
public theorem reqPrefix_apply (req : Fin n → Fin n) (t : ℕ) (ht : t ≤ n) (q : Fin t) :
    reqPrefix req t ht q = req (Fin.castLE ht q) := rfl

/-- Optimal offline cost `OPT(t)` of the first `t ≤ n` requests. -/
@[expose] public noncomputable def optAt (S : ServerConfig n) (req : Fin n → Fin n) (t : ℕ)
    (ht : t ≤ n) : ℝ :=
  optPrefixCost S.loc (S.loc ∘ reqPrefix req t ht) ht

/-- Estimate exponent `k(t)` with `OPT(t) < 10 ^ k(t)`. -/
@[expose] public noncomputable def expAt (S : ServerConfig n) (req : Fin n → Fin n) (t : ℕ)
    (ht : t ≤ n) : ℕ :=
  estimateExp (optAt S req t ht)

/-- Geometric estimate `Z(t) = 10 ^ k(t)` after `t` requests. -/
@[expose] public noncomputable def zAt (S : ServerConfig n) (req : Fin n → Fin n) (t : ℕ)
    (ht : t ≤ n) : ℝ :=
  estimateZ (optAt S req t ht)

/-- `histSnoc` of `reqPrefix req t` and `req ⟨t, ht⟩` equals `reqPrefix req (t + 1)`. -/
public theorem histSnoc_reqPrefix (req : Fin n → Fin n) {t : ℕ} (ht : t < n) :
    histSnoc (reqPrefix req t (Nat.le_of_succ_le ht)) (req ⟨t, ht⟩) = reqPrefix req (t + 1) ht := by
  funext q
  refine Fin.lastCases ?_ (fun j ↦ ?_) q
  · rw [histSnoc_last, reqPrefix_apply]; congr 1
  · rw [histSnoc_castSucc, reqPrefix_apply, reqPrefix_apply]; rfl

/-- `optAt S req 0 = 0`. -/
public theorem optAt_zero (S : ServerConfig n) (req : Fin n → Fin n) :
    optAt S req 0 (Nat.zero_le n) = 0 :=
  optPrefixCost_zero S.loc _

/-- `expAt S req 0 = 0`. -/
public theorem expAt_zero (S : ServerConfig n) (req : Fin n → Fin n) :
    expAt S req 0 (Nat.zero_le n) = 0 := by
  unfold expAt
  rw [optAt_zero, estimateExp_eq_zero_iff]
  norm_num

/-- `zAt S req 0 = 1`. -/
public theorem zAt_zero (S : ServerConfig n) (req : Fin n → Fin n) :
    zAt S req 0 (Nat.zero_le n) = 1 := by
  unfold zAt
  rw [estimateZ_eq_pow, show estimateExp (optAt S req 0 (Nat.zero_le n)) = 0 from expAt_zero S req,
    pow_zero]

/-- `optAt` is monotone in `t`. -/
public theorem optAt_mono (S : ServerConfig n) (req : Fin n → Fin n) {t₁ t₂ : ℕ}
    (h12 : t₁ ≤ t₂) (h₂ : t₂ ≤ n) :
    optAt S req t₁ (le_trans h12 h₂) ≤ optAt S req t₂ h₂ := by
  unfold optAt
  rcases exists_optPrefixCost_eq S.loc (S.loc ∘ reqPrefix req t₂ h₂) h₂ with ⟨φ, hφ⟩
  rw [← hφ]
  let φ₁ : Fin t₁ ↪ Fin n := (Fin.castLEEmb h12).trans φ
  refine le_trans (optPrefixCost_le S.loc _ (le_trans h12 h₂) φ₁) ?_
  rw [injMatchCost_eq_sum, injMatchCost_eq_sum]
  calc ∑ j : Fin t₁, |(S.loc ∘ reqPrefix req t₁ (le_trans h12 h₂)) j - S.loc (φ₁ j)|
      = ∑ j ∈ Finset.univ.image (Fin.castLEEmb h12),
          |(S.loc ∘ reqPrefix req t₂ h₂) j - S.loc (φ j)| := by
        rw [Finset.sum_image (fun a _ b _ h ↦ (Fin.castLEEmb h12).injective h)]
        rfl
    _ ≤ ∑ j : Fin t₂, |(S.loc ∘ reqPrefix req t₂ h₂) j - S.loc (φ j)| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ abs_nonneg _)

/-- `expAt` is monotone in `t`. -/
public theorem expAt_mono (S : ServerConfig n) (req : Fin n → Fin n) {t₁ t₂ : ℕ}
    (h12 : t₁ ≤ t₂) (h₂ : t₂ ≤ n) :
    expAt S req t₁ (le_trans h12 h₂) ≤ expAt S req t₂ h₂ :=
  estimateExp_mono (optAt_mono S req h12 h₂)

/-- `zAt t = (10 : ℝ) ^ expAt t`. -/
public theorem zAt_eq_pow (S : ServerConfig n) (req : Fin n → Fin n) (t : ℕ) (ht : t ≤ n) :
    zAt S req t ht = (10 : ℝ) ^ expAt S req t ht := by
  unfold zAt expAt
  exact estimateZ_eq_pow _

/-- Length-transport equality for `optAt`. -/
public theorem optAt_eq_of_eq (S : ServerConfig n) (req : Fin n → Fin n) {t₁ t₂ : ℕ}
    (h : t₁ = t₂) (h₁ : t₁ ≤ n) (h₂ : t₂ ≤ n) :
    optAt S req t₁ h₁ = optAt S req t₂ h₂ := by
  subst h; rfl

/-- Length-transport equivalence for `IsTriggerPoint` on `reqPrefix`. -/
public theorem isTriggerPoint_reqPrefix_iff_of_eq (S : ServerConfig n) (Z : ℝ)
    (req : Fin n → Fin n) {t₁ t₂ : ℕ} (h : t₁ = t₂) (h₁ : t₁ < n) (h₂ : t₂ < n) (y : Fin n) :
    IsTriggerPoint S Z (reqPrefix req t₁ (Nat.le_of_succ_le h₁)) h₁ y ↔
      IsTriggerPoint S Z (reqPrefix req t₂ (Nat.le_of_succ_le h₂)) h₂ y := by
  subst h; rfl

/-- Length-transport equivalence for `IsNonTriggerPoint` on `reqPrefix`. -/
public theorem isNonTriggerPoint_reqPrefix_iff_of_eq (S : ServerConfig n) (Z : ℝ)
    (req : Fin n → Fin n) {t₁ t₂ : ℕ} (h : t₁ = t₂) (h₁ : t₁ < n) (h₂ : t₂ < n) (y : Fin n) :
    IsNonTriggerPoint S Z (reqPrefix req t₁ (Nat.le_of_succ_le h₁)) h₁ y ↔
      IsNonTriggerPoint S Z (reqPrefix req t₂ (Nat.le_of_succ_le h₂)) h₂ y := by
  subst h; rfl

/-- Step `t < n` is a trigger point iff `expAt t < expAt (t + 1)`. -/
public theorem isTrigger_iff_expAt_lt (S : ServerConfig n) (req : Fin n → Fin n) {t : ℕ}
    (ht : t < n) :
    IsTriggerPoint S (zAt S req t (Nat.le_of_succ_le ht))
      (reqPrefix req t (Nat.le_of_succ_le ht)) ht (req ⟨t, ht⟩) ↔
      expAt S req t (Nat.le_of_succ_le ht) < expAt S req (t + 1) ht := by
  rw [isTriggerPoint_iff, histSnoc_reqPrefix req ht]
  change zAt S req t (Nat.le_of_succ_le ht) ≤ optAt S req (t + 1) ht ↔ _
  constructor
  · intro hle
    have hlt : zAt S req t (Nat.le_of_succ_le ht) < zAt S req (t + 1) ht :=
      lt_of_le_of_lt hle (lt_estimateZ _)
    rw [zAt_eq_pow, zAt_eq_pow] at hlt
    by_contra hge
    have hpow : (10 : ℝ) ^ expAt S req (t + 1) ht ≤
        (10 : ℝ) ^ expAt S req t (Nat.le_of_succ_le ht) :=
      pow_le_pow_right₀ (by norm_num) (not_lt.mp hge)
    linarith
  · intro hlt
    rw [zAt_eq_pow]
    exact pow_ten_le_of_lt_estimateExp hlt

/-- Distinct exponents `0 = k_0 < k_1 < ... < k_m` visited by `expAt` along `0 ≤ t ≤ n`. -/
public noncomputable def phaseExps (S : ServerConfig n) (req : Fin n → Fin n) : Finset ℕ :=
  (Finset.range (n + 1)).image fun t ↦ if ht : t ≤ n then expAt S req t ht else 0

/-- `0 ∈ phaseExps S req` (attained at `t = 0`). -/
public theorem zero_mem_phaseExps (S : ServerConfig n) (req : Fin n → Fin n) :
    0 ∈ phaseExps S req := by
  refine Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n), ?_⟩
  simp [expAt_zero]

/-- Number of triggering phases `m` (`phaseExps.card = m + 1`). -/
public noncomputable def numPhases (S : ServerConfig n) (req : Fin n → Fin n) : ℕ :=
  (phaseExps S req).card - 1

/-- `(phaseExps S req).card = numPhases S req + 1`. -/
public theorem phaseExps_card (S : ServerConfig n) (req : Fin n → Fin n) :
    (phaseExps S req).card = numPhases S req + 1 := by
  have hpos : 0 < (phaseExps S req).card := Finset.card_pos.mpr ⟨0, zero_mem_phaseExps S req⟩
  unfold numPhases
  omega

/-- The `i`-th distinct exponent `k_i` (`0 = k_0 < k_1 < ... < k_m`; `main.tex:497`). -/
public noncomputable def phaseExp (S : ServerConfig n) (req : Fin n → Fin n)
    (i : Fin (numPhases S req + 1)) : ℕ :=
  (phaseExps S req).orderEmbOfFin (phaseExps_card S req) i

/-- The `i`-th geometric threshold `Z_i = 10 ^ k_i` (`main.tex:497`). -/
@[expose] public noncomputable def phaseZ (S : ServerConfig n) (req : Fin n → Fin n)
    (i : Fin (numPhases S req + 1)) : ℝ :=
  (10 : ℝ) ^ phaseExp S req i

/-- Formula for `phaseZ S req i` as a power of `10`. -/
public theorem phaseZ_eq_pow (S : ServerConfig n) (req : Fin n → Fin n)
    (i : Fin (numPhases S req + 1)) :
    phaseZ S req i = (10 : ℝ) ^ phaseExp S req i := rfl

/-- `phaseExp` is strictly increasing. -/
public theorem phaseExp_strictMono (S : ServerConfig n) (req : Fin n → Fin n) :
    StrictMono (phaseExp S req) :=
  ((phaseExps S req).orderEmbOfFin (phaseExps_card S req)).strictMono

/-- `phaseExp S req 0 = 0`. -/
public theorem phaseExp_zero (S : ServerConfig n) (req : Fin n → Fin n) :
    phaseExp S req 0 = 0 := by
  apply Nat.eq_zero_of_le_zero
  have hmem : 0 ∈ Set.range ((phaseExps S req).orderEmbOfFin (phaseExps_card S req)) := by
    rw [Finset.range_orderEmbOfFin]; exact zero_mem_phaseExps S req
  rcases hmem with ⟨j, hj⟩
  calc phaseExp S req 0 ≤ phaseExp S req j := (phaseExp_strictMono S req).monotone (Fin.zero_le j)
    _ = 0 := hj

/-- `phaseZ S req i ≥ 1` and hence strictly positive. -/
public theorem one_le_phaseZ (S : ServerConfig n) (req : Fin n → Fin n)
    (i : Fin (numPhases S req + 1)) : 1 ≤ phaseZ S req i :=
  one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)

/-- `0 < phaseZ S req i`. -/
public theorem phaseZ_pos (S : ServerConfig n) (req : Fin n → Fin n)
    (i : Fin (numPhases S req + 1)) : 0 < phaseZ S req i :=
  lt_of_lt_of_le zero_lt_one (one_le_phaseZ S req i)

/-- Every `phaseExp i` is attained as `expAt t` for some `t ≤ n`. -/
public theorem exists_expAt_eq_phaseExp (S : ServerConfig n) (req : Fin n → Fin n)
    (i : Fin (numPhases S req + 1)) :
    ∃ (t : ℕ) (ht : t ≤ n), expAt S req t ht = phaseExp S req i := by
  have hmem : phaseExp S req i ∈ phaseExps S req :=
    Finset.orderEmbOfFin_mem (phaseExps S req) (phaseExps_card S req) i
  rcases Finset.mem_image.mp hmem with ⟨t, ht_rng, ht_eq⟩
  have ht : t ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht_rng)
  simp only [ht, ↓reduceDIte] at ht_eq
  exact ⟨t, ht, ht_eq⟩

/-- `phaseExp` at the last phase equals `expAt S req n le_rfl`. -/
public theorem phaseExp_last (S : ServerConfig n) (req : Fin n → Fin n) :
    phaseExp S req (Fin.last (numPhases S req)) = expAt S req n le_rfl := by
  apply le_antisymm
  · rcases exists_expAt_eq_phaseExp S req (Fin.last (numPhases S req)) with ⟨t, ht, heq⟩
    rw [← heq]
    exact expAt_mono S req ht le_rfl
  · have hmem : expAt S req n le_rfl ∈ phaseExps S req := by
      refine Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), ?_⟩
      simp
    have hrng : expAt S req n le_rfl ∈
        Set.range ((phaseExps S req).orderEmbOfFin (phaseExps_card S req)) := by
      rwa [Finset.range_orderEmbOfFin]
    rcases hrng with ⟨j, hj⟩
    calc expAt S req n le_rfl = phaseExp S req j := hj.symm
      _ ≤ phaseExp S req (Fin.last (numPhases S req)) :=
          (phaseExp_strictMono S req).monotone (Fin.le_last j)

/-- Maximum index `τ_i ≤ n` such that `OPT(τ_i) < Z_i` (`main.tex:500`). -/
public noncomputable def phaseEnd (S : ServerConfig n) (req : Fin n → Fin n)
    (i : Fin (numPhases S req + 1)) : ℕ :=
  let P : ℕ → Prop := fun t ↦ ∃ ht : t ≤ n, optAt S req t ht < phaseZ S req i
  (@Finset.filter ℕ P (Classical.decPred _) (Finset.range (n + 1))).max'
    ⟨0, (@Finset.mem_filter ℕ P (Classical.decPred _) (Finset.range (n + 1)) 0).mpr
      ⟨Finset.mem_range.mpr (Nat.zero_lt_succ n), Nat.zero_le n, by
        rw [optAt_zero]; exact phaseZ_pos S req i⟩⟩

/-- Start index of the non-trigger block `B_i`: `0` for `i = 0`, and `τ_{i-1} + 1` for `i > 0`
(immediately after the `i`-th trigger request `ρ_i` at index `τ_{i-1}`; `main.tex:502,593`). -/
@[expose] public noncomputable def phaseStart (S : ServerConfig n) (req : Fin n → Fin n)
    (i : Fin (numPhases S req + 1)) : ℕ :=
  if h : i.1 = 0 then 0 else phaseEnd S req ⟨i.1 - 1, by omega⟩ + 1

/-- `phaseStart` at a successor phase equals `phaseEnd` of the preceding phase plus `1`. -/
public theorem phaseStart_succ (S : ServerConfig n) (req : Fin n → Fin n)
    (j : Fin (numPhases S req)) :
    phaseStart S req j.succ = phaseEnd S req j.castSucc + 1 := by
  unfold phaseStart
  have hne : j.succ.1 ≠ 0 := by simp [Fin.val_succ]
  simp only [hne, ↓reduceDIte]
  have hidx : (⟨j.succ.1 - 1, by omega⟩ : Fin (numPhases S req + 1)) = j.castSucc :=
    Fin.ext (by simp [Fin.val_succ])
  rw [hidx]

/-- Specification of `phaseEnd S req i`: `τ_i ≤ n`, `OPT(τ_i) < Z_i`, and maximality. -/
public theorem phaseEnd_spec (S : ServerConfig n) (req : Fin n → Fin n)
    (i : Fin (numPhases S req + 1)) :
    (∃ ht : phaseEnd S req i ≤ n, optAt S req (phaseEnd S req i) ht < phaseZ S req i) ∧
    ∀ (t : ℕ) (ht : t ≤ n), optAt S req t ht < phaseZ S req i → t ≤ phaseEnd S req i := by
  let P : ℕ → Prop := fun t ↦ ∃ ht : t ≤ n, optAt S req t ht < phaseZ S req i
  let F := @Finset.filter ℕ P (Classical.decPred _) (Finset.range (n + 1))
  have hmemF : ∀ t, t ∈ F ↔ t < n + 1 ∧ P t := by
    intro t
    rw [@Finset.mem_filter ℕ P (Classical.decPred _) (Finset.range (n + 1)) t, Finset.mem_range]
  have hne : F.Nonempty := ⟨0, (hmemF 0).mpr ⟨Nat.zero_lt_succ n, Nat.zero_le n, by
    rw [optAt_zero]; exact phaseZ_pos S req i⟩⟩
  have hmax : F.max' hne ∈ F := Finset.max'_mem F hne
  refine ⟨((hmemF _).mp hmax).2, fun t ht hlt ↦ ?_⟩
  exact Finset.le_max' F t ((hmemF t).mpr ⟨Nat.lt_succ_of_le ht, ht, hlt⟩)

/-- `phaseEnd S req i ≤ n`. -/
public theorem phaseEnd_le (S : ServerConfig n) (req : Fin n → Fin n)
    (i : Fin (numPhases S req + 1)) : phaseEnd S req i ≤ n :=
  (phaseEnd_spec S req i).1.1

/-- `OPT(τ_i) < Z_i`. -/
public theorem optAt_phaseEnd_lt (S : ServerConfig n) (req : Fin n → Fin n)
    (i : Fin (numPhases S req + 1)) :
    optAt S req (phaseEnd S req i) (phaseEnd_le S req i) < phaseZ S req i :=
  (phaseEnd_spec S req i).1.2

/-- `expAt (phaseEnd i) = phaseExp i`. -/
public theorem expAt_phaseEnd (S : ServerConfig n) (req : Fin n → Fin n)
    (i : Fin (numPhases S req + 1)) :
    expAt S req (phaseEnd S req i) (phaseEnd_le S req i) = phaseExp S req i := by
  apply le_antisymm
  · by_contra hgt
    have hle := pow_ten_le_of_lt_estimateExp (lt_of_not_ge hgt)
    have hlt := optAt_phaseEnd_lt S req i
    unfold phaseZ at hlt
    linarith
  · rcases exists_expAt_eq_phaseExp S req i with ⟨t₀, ht₀, heq₀⟩
    have hlt₀ : optAt S req t₀ ht₀ < phaseZ S req i := by
      have h := lt_estimateZ (optAt S req t₀ ht₀)
      rw [estimateZ_eq_pow] at h
      change optAt S req t₀ ht₀ < (10 : ℝ) ^ expAt S req t₀ ht₀ at h
      rwa [heq₀] at h
    have hle_t : t₀ ≤ phaseEnd S req i := (phaseEnd_spec S req i).2 t₀ ht₀ hlt₀
    rw [← heq₀]
    exact expAt_mono S req hle_t (phaseEnd_le S req i)

/-- `phaseEnd (Fin.last m) = n`. -/
public theorem phaseEnd_last (S : ServerConfig n) (req : Fin n → Fin n) :
    phaseEnd S req (Fin.last (numPhases S req)) = n := by
  apply le_antisymm (phaseEnd_le S req _)
  apply (phaseEnd_spec S req _).2 n le_rfl
  have h := lt_estimateZ (optAt S req n le_rfl)
  rw [estimateZ_eq_pow] at h
  change optAt S req n le_rfl < (10 : ℝ) ^ expAt S req n le_rfl at h
  rwa [← phaseExp_last S req] at h

/-- For any non-final phase `j : Fin (numPhases S req)`, `phaseEnd j.castSucc < n`. -/
public theorem phaseEnd_lt_n_of_lt_last (S : ServerConfig n) (req : Fin n → Fin n)
    (j : Fin (numPhases S req)) :
    phaseEnd S req j.castSucc < n := by
  have hle := phaseEnd_le S req j.castSucc
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have h1 : expAt S req (phaseEnd S req j.castSucc) hle = expAt S req n le_rfl := by
    congr 1
  rw [expAt_phaseEnd, ← phaseExp_last S req] at h1
  have hlt := phaseExp_strictMono S req (show j.castSucc < Fin.last (numPhases S req) from
    Fin.castSucc_lt_last j)
  omega

/-- At `t = phaseEnd j.castSucc`, request `req ⟨t, _⟩` is a trigger point, and
`expAt (t + 1) = phaseExp j.succ`. -/
public theorem trigger_at_phaseEnd (S : ServerConfig n) (req : Fin n → Fin n)
    (j : Fin (numPhases S req)) :
    let t := phaseEnd S req j.castSucc
    let ht : t < n := phaseEnd_lt_n_of_lt_last S req j
    IsTriggerPoint S (zAt S req t (Nat.le_of_succ_le ht))
      (reqPrefix req t (Nat.le_of_succ_le ht)) ht (req ⟨t, ht⟩) ∧
    expAt S req (t + 1) ht = phaseExp S req j.succ := by
  intro t ht
  have hge_Z : phaseZ S req j.castSucc ≤ optAt S req (t + 1) ht := by
    by_contra hlt
    have hle := (phaseEnd_spec S req j.castSucc).2 (t + 1) ht (not_le.mp hlt)
    omega
  have hz_eq : zAt S req t (Nat.le_of_succ_le ht) = phaseZ S req j.castSucc := by
    rw [zAt_eq_pow, expAt_phaseEnd]; rfl
  have htrig : IsTriggerPoint S (zAt S req t (Nat.le_of_succ_le ht))
      (reqPrefix req t (Nat.le_of_succ_le ht)) ht (req ⟨t, ht⟩) := by
    rw [isTriggerPoint_iff, histSnoc_reqPrefix req ht, hz_eq]
    exact hge_Z
  have hlt_exp : phaseExp S req j.castSucc < expAt S req (t + 1) ht := by
    have := (isTrigger_iff_expAt_lt S req ht).mp htrig
    rwa [expAt_phaseEnd] at this
  have hexp_eq : expAt S req (t + 1) ht = phaseExp S req j.succ := by
    apply le_antisymm
    · rcases exists_expAt_eq_phaseExp S req j.succ with ⟨t₁, ht₁, heq₁⟩
      have ht_lt_t1 : t < t₁ := by
        by_contra hle
        have hmono := expAt_mono S req (not_lt.mp hle) (Nat.le_of_succ_le ht)
        rw [heq₁, expAt_phaseEnd] at hmono
        have hstrict := phaseExp_strictMono S req (Fin.castSucc_lt_succ (i := j))
        omega
      rw [← heq₁]
      exact expAt_mono S req (Nat.succ_le_of_lt ht_lt_t1) ht₁
    · have hmem : expAt S req (t + 1) ht ∈ phaseExps S req := by
        refine Finset.mem_image.mpr ⟨t + 1, Finset.mem_range.mpr (Nat.lt_succ_of_le ht), ?_⟩
        simp [ht]
      have hrng : expAt S req (t + 1) ht ∈
          Set.range ((phaseExps S req).orderEmbOfFin (phaseExps_card S req)) := by
        rwa [Finset.range_orderEmbOfFin]
      rcases hrng with ⟨k, hk⟩
      have hjk : j.castSucc < k := by
        by_contra hle
        have := (phaseExp_strictMono S req).monotone (not_lt.mp hle)
        change phaseExp S req k ≤ phaseExp S req j.castSucc at this
        have hkeq : phaseExp S req k = expAt S req (t + 1) ht := hk
        omega
      have hsucc_le : j.succ ≤ k := by
        rw [Fin.le_def]; have : j.1 < k.1 := hjk; simp [Fin.val_succ]; omega
      have := (phaseExp_strictMono S req).monotone hsucc_le
      rwa [show phaseExp S req k = expAt S req (t + 1) ht from hk] at this
  exact ⟨htrig, hexp_eq⟩

/-- `phaseStart i ≤ phaseEnd i` for every phase `i`. -/
public theorem phaseStart_le_phaseEnd (S : ServerConfig n) (req : Fin n → Fin n)
    (i : Fin (numPhases S req + 1)) : phaseStart S req i ≤ phaseEnd S req i := by
  unfold phaseStart
  split_ifs with h0
  · exact Nat.zero_le _
  · let j : Fin (numPhases S req) := ⟨i.1 - 1, by omega⟩
    have hj_succ : j.succ = i := Fin.ext (by dsimp only [j, Fin.val_succ]; omega)
    have htr := trigger_at_phaseEnd S req j
    have ht : phaseEnd S req j.castSucc < n := phaseEnd_lt_n_of_lt_last S req j
    have hlt_Z : optAt S req (phaseEnd S req j.castSucc + 1) ht < phaseZ S req i := by
      have h := lt_estimateZ (optAt S req (phaseEnd S req j.castSucc + 1) ht)
      rw [estimateZ_eq_pow] at h
      change optAt S req (phaseEnd S req j.castSucc + 1) ht <
        (10 : ℝ) ^ expAt S req (phaseEnd S req j.castSucc + 1) ht at h
      rw [htr.2, hj_succ] at h
      exact h
    exact (phaseEnd_spec S req i).2 (phaseEnd S req j.castSucc + 1) ht hlt_Z

/-- For every `t` in `[phaseStart i, phaseEnd i]`, `expAt t = phaseExp i` and `zAt t = phaseZ i`. -/
public theorem expAt_in_phase (S : ServerConfig n) (req : Fin n → Fin n)
    (i : Fin (numPhases S req + 1)) {t : ℕ} (ht : t ≤ n)
    (hlo : phaseStart S req i ≤ t) (hhi : t ≤ phaseEnd S req i) :
    expAt S req t ht = phaseExp S req i ∧ zAt S req t ht = phaseZ S req i := by
  have hexp : expAt S req t ht = phaseExp S req i := by
    apply le_antisymm
    · rw [← expAt_phaseEnd S req i]
      exact expAt_mono S req hhi (phaseEnd_le S req i)
    · unfold phaseStart at hlo
      split_ifs at hlo with h0
      · have hi0 : i = 0 := Fin.ext h0
        rw [hi0, phaseExp_zero]
        exact Nat.zero_le _
      · let j : Fin (numPhases S req) := ⟨i.1 - 1, by omega⟩
        have hj_succ : j.succ = i := Fin.ext (by dsimp only [j, Fin.val_succ]; omega)
        have htr := trigger_at_phaseEnd S req j
        rw [← hj_succ, ← htr.2]
        exact expAt_mono S req hlo ht
  exact ⟨hexp, by rw [zAt_eq_pow, hexp]; rfl⟩

/-- Every step `t` with `phaseStart i ≤ t < phaseEnd i` is a non-trigger step at threshold `Z_i`. -/
public theorem isNonTrigger_in_phase (S : ServerConfig n) (req : Fin n → Fin n)
    (i : Fin (numPhases S req + 1)) {t : ℕ} (hlo : phaseStart S req i ≤ t)
    (hhi : t < phaseEnd S req i) :
    let ht : t < n := lt_of_lt_of_le hhi (phaseEnd_le S req i)
    IsNonTriggerPoint S (zAt S req t (Nat.le_of_succ_le ht))
      (reqPrefix req t (Nat.le_of_succ_le ht)) ht (req ⟨t, ht⟩) := by
  intro ht
  rw [isNonTriggerPoint_iff_not_trigger, isTrigger_iff_expAt_lt S req ht]
  have h1 := (expAt_in_phase S req i (Nat.le_of_succ_le ht) hlo (le_of_lt hhi)).1
  have h2 := (expAt_in_phase S req i ht (le_trans hlo (Nat.le_succ t)) (Nat.succ_le_of_lt hhi)).1
  rw [h1, h2]
  exact lt_irrefl _

/-- Geometric-series helper: `9 * ∑_{h < k} 10^h + 1 = 10^k`. -/
private theorem nine_mul_sum_pow_ten (k : ℕ) :
    9 * (∑ h ∈ Finset.range k, (10 : ℝ) ^ h) + 1 = (10 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    linarith

/-- Geometric sum bound (`main.tex:750`):
`∑_{i ≤ j} Z_i ≤ (1 / 9) * Z_{j+1}` for every `j : Fin (numPhases S req)`. -/
public theorem sum_phaseZ_le_div_nine (S : ServerConfig n) (req : Fin n → Fin n)
    (j : Fin (numPhases S req)) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin (numPhases S req + 1) ↦ i.1 ≤ j.1), phaseZ S req i ≤
      (1 / 9 : ℝ) * phaseZ S req j.succ := by
  let Sidx := Finset.univ.filter (fun i : Fin (numPhases S req + 1) ↦ i.1 ≤ j.1)
  have himg_sub : Sidx.image (phaseExp S req) ⊆ Finset.range (phaseExp S req j.castSucc + 1) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    have hij : i ≤ j.castSucc := Fin.le_def.mpr (Finset.mem_filter.mp hi).2
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((phaseExp_strictMono S req).monotone hij))
  have hsum_eq : ∑ i ∈ Sidx, phaseZ S req i =
      ∑ k ∈ Sidx.image (phaseExp S req), (10 : ℝ) ^ k := by
    rw [Finset.sum_image (fun a _ b _ hab ↦ (phaseExp_strictMono S req).injective hab)]
    rfl
  have hle_rng : ∑ k ∈ Sidx.image (phaseExp S req), (10 : ℝ) ^ k ≤
      ∑ k ∈ Finset.range (phaseExp S req j.castSucc + 1), (10 : ℝ) ^ k :=
    Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun _ _ _ ↦ by positivity)
  have hgeom := nine_mul_sum_pow_ten (phaseExp S req j.castSucc + 1)
  have hpow_le : (10 : ℝ) ^ (phaseExp S req j.castSucc + 1) ≤ phaseZ S req j.succ := by
    unfold phaseZ
    exact pow_le_pow_right₀ (by norm_num)
      (Nat.succ_le_of_lt (phaseExp_strictMono S req (Fin.castSucc_lt_succ (i := j))))
  linarith

/-- Total geometric sum bound (`main.tex:793`):
`∑_{i=0}^m Z_i ≤ (10 / 9) * Z_m`. -/
public theorem sum_all_phaseZ_le (S : ServerConfig n) (req : Fin n → Fin n) :
    ∑ i : Fin (numPhases S req + 1), phaseZ S req i ≤
      (10 / 9 : ℝ) * phaseZ S req (Fin.last (numPhases S req)) := by
  have himg_sub : (Finset.univ : Finset (Fin (numPhases S req + 1))).image (phaseExp S req) ⊆
      Finset.range (phaseExp S req (Fin.last (numPhases S req)) + 1) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact Finset.mem_range.mpr
      (Nat.lt_succ_of_le ((phaseExp_strictMono S req).monotone (Fin.le_last i)))
  have hsum_eq : ∑ i : Fin (numPhases S req + 1), phaseZ S req i =
      ∑ k ∈ Finset.univ.image (phaseExp S req), (10 : ℝ) ^ k := by
    rw [Finset.sum_image (fun a _ b _ hab ↦ (phaseExp_strictMono S req).injective hab)]
    rfl
  have hle_rng : ∑ k ∈ Finset.univ.image (phaseExp S req), (10 : ℝ) ^ k ≤
      ∑ k ∈ Finset.range (phaseExp S req (Fin.last (numPhases S req)) + 1), (10 : ℝ) ^ k :=
    Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun _ _ _ ↦ by positivity)
  have hgeom := nine_mul_sum_pow_ten (phaseExp S req (Fin.last (numPhases S req)) + 1)
  have hpow : (10 : ℝ) ^ (phaseExp S req (Fin.last (numPhases S req)) + 1) =
      10 * phaseZ S req (Fin.last (numPhases S req)) := by
    unfold phaseZ; rw [pow_succ]; ring
  linarith

end PhaseDecomposition

/-! ### Expected Costs, Prefix Marginalization, and Coupled Phase Runs -/

section PhaseExpectations

variable {n : ℕ}

/-- Sum of `.toReal` weights of any `PMF` over a finite type equals `1`. -/
public theorem pmf_sum_toReal_eq_one {α : Type*} [Fintype α] (μ : PMF α) :
    ∑ a : α, (μ a).toReal = 1 := by
  have hts := PMF.tsum_coe μ
  rw [tsum_fintype] at hts
  rw [← ENNReal.toReal_sum (fun a _ ↦ PMF.apply_ne_top μ a), hts, ENNReal.toReal_one]

/-- Expectation of a function `f` under `PMF.pure a` equals `f a`. -/
public theorem pmf_sum_pure_mul {α : Type*} [Fintype α] (a : α) (f : α → ℝ) :
    ∑ x : α, (PMF.pure a x).toReal * f x = f a := by
  classical
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hba; simp [PMF.pure_apply, hba]
  · intro ha; exact (ha (Finset.mem_univ a)).elim

/-- If `f a ≤ g a` for every `a ∈ μ.support`, then the expectation of `f` is at most that of `g`. -/
public theorem pmf_exp_le_of_support {α : Type*} [Fintype α] (μ : PMF α) {f g : α → ℝ}
    (hle : ∀ a ∈ μ.support, f a ≤ g a) :
    ∑ a : α, (μ a).toReal * f a ≤ ∑ a : α, (μ a).toReal * g a := by
  refine Finset.sum_le_sum fun a _ ↦ ?_
  by_cases ha : a ∈ μ.support
  · exact mul_le_mul_of_nonneg_left (hle a ha) ENNReal.toReal_nonneg
  · have h0 : μ a = 0 := not_not.mp ((PMF.mem_support_iff μ a).not.mp ha)
    simp [h0]

/-- Expected MDH assignment distance of request `q : Fin t` under prefix run `mdhRun` of length
`t ≤ n`. -/
@[expose] public noncomputable def mdhStepCostAt (S : ServerConfig n) (req : Fin n → Fin n)
    (t : ℕ) (ht : t ≤ n) (q : Fin t) : ℝ :=
  ∑ st : (Fin t → Fin n) × Finset (Fin n),
    (mdhRun S (reqPrefix req t ht) ht st).toReal * S.dist (req (Fin.castLE ht q)) (st.1 q)

/-- Expected total MDH cost over the first `t ≤ n` requests. -/
@[expose] public noncomputable def mdhPrefixExpCost (S : ServerConfig n) (req : Fin n → Fin n)
    (t : ℕ) (ht : t ≤ n) : ℝ :=
  ∑ st : (Fin t → Fin n) × Finset (Fin n),
    (mdhRun S (reqPrefix req t ht) ht st).toReal *
      ∑ q : Fin t, S.dist (req (Fin.castLE ht q)) (st.1 q)

/-- Expected MDH cost of the non-trigger requests `B_i` in phase `i` (`E[|W_i|]`). -/
@[expose] public noncomputable def mdhPhaseNonTriggerCost (S : ServerConfig n) (req : Fin n → Fin n)
    (i : Fin (numPhases S req + 1)) : ℝ :=
  ∑ q ∈ Finset.univ.filter (fun q : Fin n ↦ phaseStart S req i ≤ q.1 ∧ q.1 < phaseEnd S req i),
    mdhStepCostAt S req n le_rfl q

/-- Expected MDH cost of the `(j + 1)`-th trigger request `ρ_{j+1}` (`E[|e_{j+1}|]`). -/
@[expose] public noncomputable def mdhTriggerCost (S : ServerConfig n) (req : Fin n → Fin n)
    (j : Fin (numPhases S req)) : ℝ :=
  mdhStepCostAt S req n le_rfl ⟨phaseEnd S req j.castSucc, phaseEnd_lt_n_of_lt_last S req j⟩

/-- Expected total MDH cost over the entire sequence of `n` requests (`E[|W|]`). -/
@[expose] public noncomputable def mdhTotalExpectedCost (S : ServerConfig n)
    (req : Fin n → Fin n) : ℝ :=
  mdhPrefixExpCost S req n le_rfl

/-- Expansion of `mdhStepCostAt` as an expectation over `mdhRun`. -/
public theorem mdhStepCostAt_eq_expect (S : ServerConfig n) (req : Fin n → Fin n)
    (t : ℕ) (ht : t ≤ n) (q : Fin t) :
    mdhStepCostAt S req t ht q =
      ∑ st : (Fin t → Fin n) × Finset (Fin n),
        (mdhRun S (reqPrefix req t ht) ht st).toReal * S.dist (req (Fin.castLE ht q)) (st.1 q) :=
  rfl

/-- Expansion of `mdhPrefixExpCost` as an expectation over `mdhRun`. -/
public theorem mdhPrefixExpCost_eq_expect (S : ServerConfig n) (req : Fin n → Fin n)
    (t : ℕ) (ht : t ≤ n) :
    mdhPrefixExpCost S req t ht =
      ∑ st : (Fin t → Fin n) × Finset (Fin n),
        (mdhRun S (reqPrefix req t ht) ht st).toReal *
          ∑ q : Fin t, S.dist (req (Fin.castLE ht q)) (st.1 q) := rfl

/-- Expansion of `mdhPhaseNonTriggerCost` as the sum of step costs over phase `i`. -/
public theorem mdhPhaseNonTriggerCost_eq_sum (S : ServerConfig n) (req : Fin n → Fin n)
    (i : Fin (numPhases S req + 1)) :
    mdhPhaseNonTriggerCost S req i =
      ∑ q ∈ Finset.univ.filter (fun q : Fin n ↦ phaseStart S req i ≤ q.1 ∧ q.1 < phaseEnd S req i),
        mdhStepCostAt S req n le_rfl q := rfl

/-- Characterization of `mdhTriggerCost` as the step cost at index `phaseEnd j.castSucc`. -/
public theorem mdhTriggerCost_eq_step (S : ServerConfig n) (req : Fin n → Fin n)
    (j : Fin (numPhases S req)) :
    mdhTriggerCost S req j =
      mdhStepCostAt S req n le_rfl ⟨phaseEnd S req j.castSucc, phaseEnd_lt_n_of_lt_last S req j⟩ :=
  rfl

/-- `mdhTotalExpectedCost` equals `mdhPrefixExpCost` at full length `n`. -/
public theorem mdhTotalExpectedCost_eq_prefix (S : ServerConfig n) (req : Fin n → Fin n) :
    mdhTotalExpectedCost S req = mdhPrefixExpCost S req n le_rfl := rfl

/-- Length-transport equality for `mdhPrefixExpCost`. -/
public theorem mdhPrefixExpCost_eq_of_eq (S : ServerConfig n) (req : Fin n → Fin n) {t₁ t₂ : ℕ}
    (h : t₁ = t₂) (h₁ : t₁ ≤ n) (h₂ : t₂ ≤ n) :
    mdhPrefixExpCost S req t₁ h₁ = mdhPrefixExpCost S req t₂ h₂ := by
  subst h; rfl

/-- Length-transport equality for expected `mdhAssignPMF` step cost under `mdhRun`. -/
public theorem mdhRun_stepExpectedCost_eq_of_eq (S : ServerConfig n) (Z : ℝ)
    (req : Fin n → Fin n) {t₁ t₂ : ℕ} (h : t₁ = t₂) (h₁ : t₁ < n) (h₂ : t₂ < n) (y : Fin n) :
    (∑ st : (Fin t₁ → Fin n) × Finset (Fin n),
      (mdhRun S (reqPrefix req t₁ (Nat.le_of_succ_le h₁)) (Nat.le_of_succ_le h₁) st).toReal *
        stepExpectedCost S (mdhAssignPMF S Z (reqPrefix req t₁ (Nat.le_of_succ_le h₁)) h₁
          (Finset.univ \ Finset.univ.image st.1) st.2 y) y) =
    (∑ st : (Fin t₂ → Fin n) × Finset (Fin n),
      (mdhRun S (reqPrefix req t₂ (Nat.le_of_succ_le h₂)) (Nat.le_of_succ_le h₂) st).toReal *
        stepExpectedCost S (mdhAssignPMF S Z (reqPrefix req t₂ (Nat.le_of_succ_le h₂)) h₂
          (Finset.univ \ Finset.univ.image st.1) st.2 y) y) := by
  subst h; rfl

/-- Prefix marginalization: the expected distance of request `q < t₁` is invariant under extending
`mdhRun` from `t₁` to any `t₂ ≥ t₁`. -/
public theorem mdhStepCostAt_castLE (S : ServerConfig n) (req : Fin n → Fin n)
    {t₁ t₂ : ℕ} (h12 : t₁ ≤ t₂) (h₂ : t₂ ≤ n) (q : Fin t₁) :
    mdhStepCostAt S req t₂ h₂ (Fin.castLE h12 q) =
      mdhStepCostAt S req t₁ (le_trans h12 h₂) q := by
  induction t₂ with
  | zero =>
    have ht1 : t₁ = 0 := Nat.le_zero.mp h12
    subst ht1
    exact Fin.elim0 q
  | succ t₂ ih =>
    rcases eq_or_lt_of_le h12 with rfl | hlt
    · rfl
    · have hle : t₁ ≤ t₂ := Nat.le_of_lt_succ hlt
      have ht₂ : t₂ ≤ n := Nat.le_of_succ_le h₂
      have hcast_eq : Fin.castLE h12 q = (Fin.castLE hle q).castSucc := Fin.ext rfl
      rw [hcast_eq]
      suffices hstep : mdhStepCostAt S req (t₂ + 1) h₂ (Fin.castLE hle q).castSucc =
          mdhStepCostAt S req t₂ ht₂ (Fin.castLE hle q) from
        hstep.trans (ih hle ht₂)
      unfold mdhStepCostAt
      by_cases htrig : IsTriggerPoint S
          (estimateZ (optPrefixCost S.loc (S.loc ∘ fun j : Fin t₂ ↦
            reqPrefix req (t₂ + 1) h₂ j.castSucc) ht₂))
          (fun j : Fin t₂ ↦ reqPrefix req (t₂ + 1) h₂ j.castSucc) h₂
          (reqPrefix req (t₂ + 1) h₂ (Fin.last t₂))
      · rw [mdhRun_succ_trigger S (reqPrefix req (t₂ + 1) h₂) h₂ htrig]
        rw [Cslib.Probability.PMF.sum_bind_mul]
        refine Finset.sum_congr rfl fun st _ ↦ ?_
        rw [Cslib.Probability.PMF.sum_bind_mul]
        have hinner : ∀ s_σ : Fin n,
            ∑ x : (Fin (t₂ + 1) → Fin n) × Finset (Fin n),
              (PMF.map (fun μ ↦ (Fin.snoc (α := fun _ ↦ Fin n) st.1 s_σ,
                  Finset.univ \ Finset.univ.image μ))
                (harmonicRun S
                  (estimateZ (optPrefixCost S.loc (S.loc ∘ reqPrefix req (t₂ + 1) h₂) h₂))
                  (reqPrefix req (t₂ + 1) h₂)) x).toReal *
                S.dist (req (Fin.castLE h₂ (Fin.castLE hle q).castSucc))
                  (x.1 (Fin.castLE hle q).castSucc) =
              S.dist (req (Fin.castLE ht₂ (Fin.castLE hle q))) (st.1 (Fin.castLE hle q)) := by
          intro s_σ
          rw [Cslib.Probability.PMF.sum_map_mul]
          simp only [Fin.snoc_castSucc, ← Finset.sum_mul, pmf_sum_toReal_eq_one, one_mul]
          rfl
        simp_rw [hinner, ← Finset.sum_mul, pmf_sum_toReal_eq_one, one_mul]
        rfl
      · have hnt : IsNonTriggerPoint S
            (estimateZ (optPrefixCost S.loc (S.loc ∘ fun j : Fin t₂ ↦
              reqPrefix req (t₂ + 1) h₂ j.castSucc) ht₂))
            (fun j : Fin t₂ ↦ reqPrefix req (t₂ + 1) h₂ j.castSucc) h₂
            (reqPrefix req (t₂ + 1) h₂ (Fin.last t₂)) :=
          (isNonTriggerPoint_iff_not_trigger S _ _ h₂ _).mpr htrig
        rw [mdhRun_succ_nonTrigger S (reqPrefix req (t₂ + 1) h₂) h₂ hnt]
        rw [Cslib.Probability.PMF.sum_bind_mul]
        refine Finset.sum_congr rfl fun st _ ↦ ?_
        rw [Cslib.Probability.PMF.sum_map_mul]
        simp only [Fin.snoc_castSucc, ← Finset.sum_mul, pmf_sum_toReal_eq_one, one_mul]
        rfl

/-- Linearity of expectation: `mdhPrefixExpCost S req t ht = ∑ q : Fin t, mdhStepCostAt ... q`. -/
public theorem mdhPrefixExpCost_eq_sum (S : ServerConfig n) (req : Fin n → Fin n)
    (t : ℕ) (ht : t ≤ n) :
    mdhPrefixExpCost S req t ht = ∑ q : Fin t, mdhStepCostAt S req n le_rfl (Fin.castLE ht q) := by
  unfold mdhPrefixExpCost
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  exact (mdhStepCostAt_castLE S req ht le_rfl q).symm

/-- Decomposition of `mdhPrefixExpCost` at `phaseStart i` into all previous phase non-trigger
and trigger costs (`|E_i| + ∑_{j < i} |W_j|`). -/
public theorem mdhPrefixExpCost_phaseStart (S : ServerConfig n) (req : Fin n → Fin n)
    (i : Fin (numPhases S req + 1)) :
    mdhPrefixExpCost S req (phaseStart S req i)
        (le_trans (phaseStart_le_phaseEnd S req i) (phaseEnd_le S req i)) =
      (∑ j ∈ Finset.univ.filter (fun j : Fin (numPhases S req + 1) ↦ j.1 < i.1),
          mdhPhaseNonTriggerCost S req j) +
      ∑ j ∈ Finset.univ.filter (fun j : Fin (numPhases S req) ↦ j.1 < i.1),
        mdhTriggerCost S req j := by
  rcases i with ⟨i, hi⟩
  induction i with
  | zero =>
    have h0 : phaseStart S req ⟨0, hi⟩ = 0 := by simp [phaseStart]
    have hfilt1 : Finset.univ.filter (fun j : Fin (numPhases S req + 1) ↦ j.1 < 0) = ∅ := by
      ext j; simp
    have hfilt2 : Finset.univ.filter (fun j : Fin (numPhases S req) ↦ j.1 < 0) = ∅ := by
      ext j; simp
    rw [hfilt1, hfilt2, Finset.sum_empty, Finset.sum_empty, add_zero,
      mdhPrefixExpCost_eq_of_eq S req h0 _ (Nat.zero_le n), mdhPrefixExpCost_eq_sum]
    simp
  | succ i ih =>
    have hi' : i < numPhases S req + 1 := Nat.lt_of_succ_lt hi
    let j0 : Fin (numPhases S req) := ⟨i, Nat.lt_of_succ_lt_succ hi⟩
    have hstart_succ : phaseStart S req ⟨i + 1, hi⟩ = phaseEnd S req j0.castSucc + 1 := by
      simp [phaseStart, j0]
    have ht_lt : phaseEnd S req j0.castSucc < n := phaseEnd_lt_n_of_lt_last S req j0
    have hlo_le : phaseStart S req j0.castSucc ≤ phaseEnd S req j0.castSucc :=
      phaseStart_le_phaseEnd S req j0.castSucc
    have hsplit : mdhPrefixExpCost S req (phaseStart S req ⟨i + 1, hi⟩)
          (le_trans (phaseStart_le_phaseEnd S req ⟨i + 1, hi⟩) (phaseEnd_le S req ⟨i + 1, hi⟩)) =
        mdhPrefixExpCost S req (phaseStart S req j0.castSucc)
          (le_trans hlo_le (phaseEnd_le S req j0.castSucc)) +
        mdhPhaseNonTriggerCost S req j0.castSucc + mdhTriggerCost S req j0 := by
      rw [mdhPrefixExpCost_eq_sum, mdhPrefixExpCost_eq_sum]
      unfold mdhPhaseNonTriggerCost mdhTriggerCost
      have hcast_sum : ∀ (t : ℕ) (ht : t ≤ n),
          ∑ q : Fin t, mdhStepCostAt S req n le_rfl (Fin.castLE ht q) =
            ∑ q ∈ Finset.univ.filter (fun q : Fin n ↦ q.1 < t),
              mdhStepCostAt S req n le_rfl q := by
        intro t ht
        refine Finset.sum_bij (fun q _ ↦ Fin.castLE ht q) ?_ ?_ ?_ ?_
        · intro q _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩
        · intro a _ b _ hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
        · intro q hq
          exact ⟨⟨q.1, (Finset.mem_filter.mp hq).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · intro q _; rfl
      rw [hcast_sum, hcast_sum, hstart_succ]
      let qTrig : Fin n := ⟨phaseEnd S req j0.castSucc, ht_lt⟩
      have hU1 : Finset.univ.filter (fun q : Fin n ↦ q.1 < phaseEnd S req j0.castSucc + 1) =
          insert qTrig (Finset.univ.filter (fun q : Fin n ↦ q.1 < phaseEnd S req j0.castSucc)) := by
        ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, qTrig]; omega
      have hq_not : qTrig ∉
          Finset.univ.filter (fun q : Fin n ↦ q.1 < phaseEnd S req j0.castSucc) := by
        simp [qTrig]
      have hU2 : Finset.univ.filter (fun q : Fin n ↦ q.1 < phaseEnd S req j0.castSucc) =
          Finset.univ.filter (fun q : Fin n ↦ q.1 < phaseStart S req j0.castSucc) ∪
          Finset.univ.filter (fun q : Fin n ↦
            phaseStart S req j0.castSucc ≤ q.1 ∧ q.1 < phaseEnd S req j0.castSucc) := by
        ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
      have hdisj : Disjoint
          (Finset.univ.filter (fun q : Fin n ↦ q.1 < phaseStart S req j0.castSucc))
          (Finset.univ.filter (fun q : Fin n ↦
            phaseStart S req j0.castSucc ≤ q.1 ∧ q.1 < phaseEnd S req j0.castSucc)) := by
        rw [Finset.disjoint_left]
        intro q h1 h2
        have a := (Finset.mem_filter.mp h1).2
        have b := (Finset.mem_filter.mp h2).2.1
        omega
      rw [hU1, Finset.sum_insert hq_not, hU2, Finset.sum_union hdisj]
      ring
    have hf1 : Finset.univ.filter (fun j : Fin (numPhases S req + 1) ↦ j.1 < i + 1) =
        insert j0.castSucc
          (Finset.univ.filter (fun j : Fin (numPhases S req + 1) ↦ j.1 < i)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, j0, Fin.val_castSucc]; omega
    have hf2 : Finset.univ.filter (fun j : Fin (numPhases S req) ↦ j.1 < i + 1) =
        insert j0 (Finset.univ.filter (fun j : Fin (numPhases S req) ↦ j.1 < i)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, j0]; omega
    have hnot1 : j0.castSucc ∉
        Finset.univ.filter (fun j : Fin (numPhases S req + 1) ↦ j.1 < i) := by
      simp [j0]
    have hnot2 : j0 ∉ Finset.univ.filter (fun j : Fin (numPhases S req) ↦ j.1 < i) := by
      simp [j0]
    rw [hsplit, hf1, Finset.sum_insert hnot1, hf2, Finset.sum_insert hnot2]
    have hih := ih hi'
    change mdhPrefixExpCost S req (phaseStart S req j0.castSucc) _ = _ at hih
    linarith

/-- Total expected cost decomposition (`main.tex:784-785`):
`E[|W|] = ∑_{i=0}^m E[|W_i|] + ∑_{j=0}^{m-1} E[|e_{j+1}|]`. -/
public theorem mdhTotalExpectedCost_eq_sum_phases (S : ServerConfig n) (req : Fin n → Fin n) :
    mdhTotalExpectedCost S req =
      (∑ i : Fin (numPhases S req + 1), mdhPhaseNonTriggerCost S req i) +
      ∑ j : Fin (numPhases S req), mdhTriggerCost S req j := by
  let m := numPhases S req
  have hlast_end : phaseEnd S req (Fin.last m) = n := phaseEnd_last S req
  have hlo : phaseStart S req (Fin.last m) ≤ n :=
    le_trans (phaseStart_le_phaseEnd S req (Fin.last m)) (phaseEnd_le S req (Fin.last m))
  have hsplit : mdhTotalExpectedCost S req =
      mdhPrefixExpCost S req (phaseStart S req (Fin.last m)) hlo +
      mdhPhaseNonTriggerCost S req (Fin.last m) := by
    unfold mdhTotalExpectedCost mdhPhaseNonTriggerCost
    rw [mdhPrefixExpCost_eq_sum, mdhPrefixExpCost_eq_sum]
    have hcast_sum : ∀ (t : ℕ) (ht : t ≤ n),
        ∑ q : Fin t, mdhStepCostAt S req n le_rfl (Fin.castLE ht q) =
          ∑ q ∈ Finset.univ.filter (fun q : Fin n ↦ q.1 < t),
            mdhStepCostAt S req n le_rfl q := by
      intro t ht
      refine Finset.sum_bij (fun q _ ↦ Fin.castLE ht q) ?_ ?_ ?_ ?_
      · intro q _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩
      · intro a _ b _ hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
      · intro q hq
        exact ⟨⟨q.1, (Finset.mem_filter.mp hq).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro q _; rfl
    rw [hcast_sum, hcast_sum, hlast_end]
    have hU : Finset.univ.filter (fun q : Fin n ↦ q.1 < n) =
        Finset.univ.filter (fun q : Fin n ↦ q.1 < phaseStart S req (Fin.last m)) ∪
        Finset.univ.filter (fun q : Fin n ↦ phaseStart S req (Fin.last m) ≤ q.1 ∧ q.1 < n) := by
      ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      have := q.2; omega
    have hdisj : Disjoint
        (Finset.univ.filter (fun q : Fin n ↦ q.1 < phaseStart S req (Fin.last m)))
        (Finset.univ.filter (fun q : Fin n ↦ phaseStart S req (Fin.last m) ≤ q.1 ∧ q.1 < n)) := by
      rw [Finset.disjoint_left]
      intro q h1 h2
      have a := (Finset.mem_filter.mp h1).2
      have b := (Finset.mem_filter.mp h2).2.1
      omega
    rw [hU, Finset.sum_union hdisj]
  rw [hsplit, mdhPrefixExpCost_phaseStart S req (Fin.last m)]
  have hf1 : (Finset.univ : Finset (Fin (m + 1))) =
      insert (Fin.last m) (Finset.univ.filter (fun j : Fin (m + 1) ↦ j.1 < m)) := by
    ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
      Fin.ext_iff, Fin.val_last, true_iff]
    have := j.2; omega
  have hnot1 : Fin.last m ∉ Finset.univ.filter (fun j : Fin (m + 1) ↦ j.1 < m) := by simp
  have hsum1 : ∑ i : Fin (m + 1), mdhPhaseNonTriggerCost S req i =
      mdhPhaseNonTriggerCost S req (Fin.last m) +
      ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ j.1 < m), mdhPhaseNonTriggerCost S req j := by
    conv_lhs => rw [hf1]
    rw [Finset.sum_insert hnot1]
  have hf2 : Finset.univ.filter (fun j : Fin m ↦ j.1 < m) = Finset.univ := by
    ext j; simp
  change (∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ j.1 < m),
        mdhPhaseNonTriggerCost S req j) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < m), mdhTriggerCost S req j) +
      mdhPhaseNonTriggerCost S req (Fin.last m) = _
  rw [hsum1, hf2]
  ring

/-- Base-case zero cost on an injective prefix (`OPT(t) = 0`, including `W_0 = 0` under
`UnitSeparated`; `main.tex:752`). -/
public theorem mdhRun_eq_pure_of_injective (S : ServerConfig n) (req : Fin n → Fin n)
    {t : ℕ} (ht : t ≤ n) (hinj : Function.Injective (reqPrefix req t ht)) :
    mdhRun S (reqPrefix req t ht) ht =
      PMF.pure (reqPrefix req t ht, Finset.univ \ Finset.univ.image (reqPrefix req t ht)) := by
  induction t with
  | zero =>
    rw [mdhRun_zero]
    congr 1
    ext1
    · funext q; exact Fin.elim0 q
    · simp
  | succ t ih =>
    have ht₀ : t ≤ n := Nat.le_of_succ_le ht
    have hinj₀ : Function.Injective (reqPrefix req t ht₀) := fun a b hab ↦
      Fin.castSucc_injective t (hinj hab)
    have hopt₁ : optPrefixCost S.loc (S.loc ∘ reqPrefix req (t + 1) ht) ht = 0 :=
      optPrefixCost_eq_zero_of_injective S (reqPrefix req (t + 1) ht) ht hinj
    have hnt : IsNonTriggerPoint S
        (estimateZ (optPrefixCost S.loc (S.loc ∘ fun q : Fin t ↦
          reqPrefix req (t + 1) ht q.castSucc) ht₀))
        (fun q : Fin t ↦ reqPrefix req (t + 1) ht q.castSucc) ht
        (reqPrefix req (t + 1) ht (Fin.last t)) := by
      rw [isNonTriggerPoint_iff]
      change optPrefixCost S.loc (S.loc ∘ histSnoc (reqPrefix req t ht₀) (req ⟨t, ht⟩)) ht <
        estimateZ (optPrefixCost S.loc (S.loc ∘ reqPrefix req t ht₀) ht₀)
      rw [histSnoc_reqPrefix req ht, hopt₁]
      exact estimateZ_pos _
    rw [mdhRun_succ_nonTrigger S (reqPrefix req (t + 1) ht) ht hnt]
    change (mdhRun S (reqPrefix req t ht₀) ht₀).bind _ = _
    rw [ih ht₀ hinj₀, PMF.pure_bind]
    have hr_mem : req ⟨t, ht⟩ ∈ Finset.univ \ Finset.univ.image (reqPrefix req t ht₀) := by
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, true_and, not_exists]
      intro q hq
      exact Fin.castSucc_ne_last q (hinj hq)
    change PMF.map _ (mdhCoupledNonTriggerStep S _ _ _ (req ⟨t, ht⟩)) = _
    rw [mdhCoupledNonTriggerStep_of_mem S _ hr_mem, harmonicStep_of_mem S _ hr_mem,
      PMF.pure_map, PMF.pure_map]
    congr 1
    ext1
    · exact histSnoc_reqPrefix req ht
    · ext x
      simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image,
        true_and, not_exists]
      constructor
      · rintro ⟨hne, hprev⟩ q hq
        refine Fin.lastCases ?_ (fun j ↦ ?_) q hq
        · intro hlast; exact hne hlast.symm
        · intro hcast; exact hprev j hcast
      · intro h
        exact ⟨fun heq ↦ h (Fin.last t) heq.symm, fun j hj ↦ h j.castSucc hj⟩

/-- On any injective prefix, `mdhPrefixExpCost = 0`. -/
public theorem mdhPrefixExpCost_eq_zero_of_injective (S : ServerConfig n) (req : Fin n → Fin n)
    {t : ℕ} (ht : t ≤ n) (hinj : Function.Injective (reqPrefix req t ht)) :
    mdhPrefixExpCost S req t ht = 0 := by
  unfold mdhPrefixExpCost
  rw [mdhRun_eq_pure_of_injective S req ht hinj, pmf_sum_pure_mul]
  simp [reqPrefix_apply]

/-- Under `UnitSeparated`, `E[|W_0|] = 0` (`main.tex:752`). -/
public theorem phase0_cost_eq_zero (S : ServerConfig n) (hsep : S.UnitSeparated)
    (req : Fin n → Fin n) : mdhPhaseNonTriggerCost S req 0 = 0 := by
  have hlt : optAt S req (phaseEnd S req 0) (phaseEnd_le S req 0) < 1 := by
    have h := optAt_phaseEnd_lt S req 0
    unfold phaseZ at h
    rwa [phaseExp_zero, pow_zero] at h
  have hinj : Function.Injective (reqPrefix req (phaseEnd S req 0) (phaseEnd_le S req 0)) := by
    by_contra hni
    have hge := one_le_optPrefixCost_of_not_injective hsep
      (reqPrefix req (phaseEnd S req 0) (phaseEnd_le S req 0)) (phaseEnd_le S req 0) hni
    unfold optAt at hlt
    linarith
  have hzero := mdhPrefixExpCost_eq_zero_of_injective S req (phaseEnd_le S req 0) hinj
  rw [mdhPrefixExpCost_eq_sum] at hzero
  have hnn : ∀ q : Fin (phaseEnd S req 0),
      0 ≤ mdhStepCostAt S req n le_rfl (Fin.castLE (phaseEnd_le S req 0) q) := fun q ↦
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _)
  have hall0 : ∀ q : Fin (phaseEnd S req 0),
      mdhStepCostAt S req n le_rfl (Fin.castLE (phaseEnd_le S req 0) q) = 0 := by
    intro q
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hnn j)).mp hzero q (Finset.mem_univ q)
  unfold mdhPhaseNonTriggerCost
  refine Finset.sum_eq_zero fun q hq ↦ ?_
  have hlt_q : q.1 < phaseEnd S req 0 := (Finset.mem_filter.mp hq).2.2
  exact hall0 ⟨q.1, hlt_q⟩

/-! ### Coupled Phase Execution (`mdhPhaseCoupled`) and Lemma `lemma:costMi` -/

/-- Coupled `(σ, μ)` execution during phase `i` over the first `k` non-trigger steps starting at
`t₀ = phaseStart S req i`: at `k = 0`, `σ` is the MDH prefix assignment and `μ` is an independent
fresh Harmonic simulation at threshold `Z_i`; each step `k → k + 1` couples real and imaginary
moves via `mdhCoupledNonTriggerStep`. -/
public noncomputable def mdhPhaseCoupled (S : ServerConfig n) (req : Fin n → Fin n)
    (i : Fin (numPhases S req + 1)) :
    (k : ℕ) → (phaseStart S req i + k ≤ phaseEnd S req i) →
      PMF ((Fin (phaseStart S req i + k) → Fin n) × (Fin (phaseStart S req i + k) → Fin n))
  | 0, hk =>
    let t₀ := phaseStart S req i
    let ht₀ : t₀ ≤ n := le_trans hk (phaseEnd_le S req i)
    (PMF.map Prod.fst (mdhRun S (reqPrefix req t₀ ht₀) ht₀)).bind fun σ₀ ↦
      PMF.map (fun μ₀ ↦ (σ₀, μ₀)) (harmonicRun S (phaseZ S req i) (reqPrefix req t₀ ht₀))
  | k + 1, hk =>
    let t₀ := phaseStart S req i
    let hk₀ : t₀ + k ≤ phaseEnd S req i := Nat.le_of_succ_le hk
    let ht : t₀ + k < n := lt_of_lt_of_le (Nat.lt_of_succ_le hk) (phaseEnd_le S req i)
    (mdhPhaseCoupled S req i k hk₀).bind fun p ↦
      PMF.map (fun q ↦ (Fin.snoc (α := fun _ ↦ Fin n) p.1 q.1,
          Fin.snoc (α := fun _ ↦ Fin n) p.2 q.2))
        (mdhCoupledNonTriggerStep S (phaseZ S req i)
          (Finset.univ \ Finset.univ.image p.1)
          (Finset.univ \ Finset.univ.image p.2)
          (req ⟨t₀ + k, ht⟩))

/-- `Fin.snoc` preserves injectivity when appending an element not in the image. -/
private theorem injective_snoc_of_mem_sdiff {t : ℕ} {f : Fin t → Fin n}
    (hf : Function.Injective f) {s : Fin n} (hs : s ∈ Finset.univ \ Finset.univ.image f) :
    Function.Injective (Fin.snoc (α := fun _ ↦ Fin n) f s) := by
  intro a b hab
  have hsnot : ∀ q : Fin t, f q ≠ s := fun q heq ↦
    (Finset.mem_sdiff.mp hs).2 (Finset.mem_image.mpr ⟨q, Finset.mem_univ q, heq⟩)
  refine Fin.lastCases ?_ (fun i ↦ ?_) a hab
  · refine Fin.lastCases ?_ (fun j ↦ ?_) b
    · intro _; rfl
    · intro heq; simp only [Fin.snoc_last, Fin.snoc_castSucc] at heq
      exact (hsnot j heq.symm).elim
  · refine Fin.lastCases ?_ (fun j ↦ ?_) b
    · intro heq; simp only [Fin.snoc_last, Fin.snoc_castSucc] at heq
      exact (hsnot i heq).elim
    · intro heq; simp only [Fin.snoc_castSucc] at heq
      exact congrArg Fin.castSucc (hf heq)

/-- Complement of the image of `Fin.snoc f s` equals erasing `s` from the complement of the image
of `f`. -/
private theorem sdiff_image_snoc {t : ℕ} (f : Fin t → Fin n) (s : Fin n) :
    Finset.univ \ Finset.univ.image (Fin.snoc (α := fun _ ↦ Fin n) f s) =
      (Finset.univ \ Finset.univ.image f).erase s := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, Finset.mem_erase,
    true_and, not_exists]
  constructor
  · intro h
    exact ⟨fun heq ↦ h (Fin.last t) (by simp [heq]),
      fun q hq ↦ h q.castSucc (by simpa [Fin.snoc_castSucc] using hq)⟩
  · rintro ⟨hne, hprev⟩ q hq
    refine Fin.lastCases ?_ (fun j ↦ ?_) q hq
    · intro hlast; simp only [Fin.snoc_last] at hlast; exact hne hlast.symm
    · intro hcast; simp only [Fin.snoc_castSucc] at hcast; exact hprev j hcast

/-- Lemma `lemma:costMi` (`main.tex:595-605`): for any two injective matchings `σ, μ` of
the first `t` requests, the optimal matching cost between the remaining server sets is at most the
sum of their matching costs. -/
public theorem cost_Mi_le (S : ServerConfig n) {t : ℕ} (req : Fin t → Fin n)
    {σ μ : Fin t → Fin n} (hσ : Function.Injective σ) (hμ : Function.Injective μ)
    (hcard : (Finset.univ \ Finset.univ.image σ).card =
      (Finset.univ \ Finset.univ.image μ).card) :
    optSubsetCost S (Finset.univ \ Finset.univ.image σ)
        (Finset.univ \ Finset.univ.image μ) hcard ≤
      (∑ q : Fin t, S.dist (req q) (σ q)) + ∑ q : Fin t, S.dist (req q) (μ q) := by
  rcases exists_bijection_cost_le S.loc (S.loc ∘ req) ⟨σ, hσ⟩ ⟨μ, hμ⟩ with ⟨M, hM⟩
  rw [optSubsetCost_comm]
  exact le_trans (optSubsetCost_le_of_equiv S _ _ hcard.symm M) hM

/-- Support invariant & full-phase Lemma `lemma:ec_invariant` (`main.tex:559-583`) combined with
Lemma `lemma:costMi` (`main.tex:595-605`) for `mdhPhaseCoupled`. -/
public theorem mdhPhaseCoupled_support_inv (S : ServerConfig n) (req : Fin n → Fin n)
    (i : Fin (numPhases S req + 1)) (k : ℕ)
    (hk : phaseStart S req i + k ≤ phaseEnd S req i)
    {σ μ : Fin (phaseStart S req i + k) → Fin n}
    (hmem : (σ, μ) ∈ (mdhPhaseCoupled S req i k hk).support) :
    Function.Injective σ ∧ Function.Injective μ ∧
    ∃ hcard : (Finset.univ \ Finset.univ.image σ).card =
        (Finset.univ \ Finset.univ.image μ).card,
      optSubsetCost S (Finset.univ \ Finset.univ.image σ)
          (Finset.univ \ Finset.univ.image μ) hcard +
        (∑ q ∈ Finset.univ.filter (fun q : Fin (phaseStart S req i + k) ↦
            phaseStart S req i ≤ q.1), S.dist (req (Fin.castLE
              (le_trans hk (phaseEnd_le S req i)) q)) (σ q)) -
        (∑ q ∈ Finset.univ.filter (fun q : Fin (phaseStart S req i + k) ↦
            phaseStart S req i ≤ q.1), S.dist (req (Fin.castLE
              (le_trans hk (phaseEnd_le S req i)) q)) (μ q)) ≤
        (∑ q ∈ Finset.univ.filter (fun q : Fin (phaseStart S req i + k) ↦
            q.1 < phaseStart S req i), S.dist (req (Fin.castLE
              (le_trans hk (phaseEnd_le S req i)) q)) (σ q)) +
        (∑ q ∈ Finset.univ.filter (fun q : Fin (phaseStart S req i + k) ↦
            q.1 < phaseStart S req i), S.dist (req (Fin.castLE
              (le_trans hk (phaseEnd_le S req i)) q)) (μ q)) := by
  classical
  let t₀ := phaseStart S req i
  let Z := phaseZ S req i
  induction k with
  | zero =>
    unfold mdhPhaseCoupled at hmem
    rw [PMF.mem_support_bind_iff] at hmem
    rcases hmem with ⟨σ₀, hσ₀, hμ₀⟩
    rw [PMF.mem_support_map_iff] at hσ₀ hμ₀
    rcases hσ₀ with ⟨⟨σ₁, Sι₁⟩, hst₁, rfl⟩
    rcases hμ₀ with ⟨μ₀, hμ₀_supp, heq⟩
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    have ht₀ : t₀ ≤ n := le_trans hk (phaseEnd_le S req i)
    have hσ_inj : Function.Injective σ₁ := (mem_support_mdhRun_inv S _ ht₀ hst₁).1
    have hopt_lt : optAt S req t₀ ht₀ < Z :=
      lt_of_le_of_lt (optAt_mono S req hk (phaseEnd_le S req i)) (optAt_phaseEnd_lt S req i)
    rcases exists_optPrefixCost_eq S.loc (S.loc ∘ reqPrefix req t₀ ht₀) ht₀ with ⟨φ, hφ_eq⟩
    have hφ_comp : ∀ q : Fin t₀, SameComp S Z (reqPrefix req t₀ ht₀ q) (φ q) := by
      intro q
      have hle : S.dist (reqPrefix req t₀ ht₀ q) (φ q) ≤
          injMatchCost S.loc (S.loc ∘ reqPrefix req t₀ ht₀) φ := by
        rw [ServerConfig.dist_eq_abs_sub, injMatchCost_eq_sum]
        exact Finset.single_le_sum (f := fun j ↦ |S.loc (reqPrefix req t₀ ht₀ j) - S.loc (φ j)|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ q)
      rw [hφ_eq] at hle
      exact (sameComp_iff S Z _ _).mpr (pseudoDist_ne_top_of_dist_lt S (lt_of_le_of_lt hle hopt_lt))
    have hμ_inj : Function.Injective μ₀ :=
      (mem_support_harmonicRun_inv S Z (reqPrefix req t₀ ht₀) φ hφ_comp hμ₀_supp).1
    have hcard : (Finset.univ \ Finset.univ.image σ₁).card =
        (Finset.univ \ Finset.univ.image μ₀).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_image_of_injective _ hσ_inj,
        Finset.card_image_of_injective _ hμ_inj]
    refine ⟨hσ_inj, hμ_inj, hcard, ?_⟩
    have hge_empty : Finset.univ.filter (fun q : Fin t₀ ↦ t₀ ≤ q.1) = ∅ := by
      ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]; exact not_le.mpr q.2
    have hlt_univ : Finset.univ.filter (fun q : Fin t₀ ↦ q.1 < t₀) = Finset.univ := by
      ext q; simp
    change optSubsetCost S _ _ hcard +
        (∑ q ∈ Finset.univ.filter (fun q : Fin t₀ ↦ t₀ ≤ q.1), _) -
        (∑ q ∈ Finset.univ.filter (fun q : Fin t₀ ↦ t₀ ≤ q.1), _) ≤
        (∑ q ∈ Finset.univ.filter (fun q : Fin t₀ ↦ q.1 < t₀), _) +
        (∑ q ∈ Finset.univ.filter (fun q : Fin t₀ ↦ q.1 < t₀), _)
    rw [hge_empty, hlt_univ, Finset.sum_empty, Finset.sum_empty, add_zero, sub_zero]
    exact cost_Mi_le S (reqPrefix req t₀ ht₀) hσ_inj hμ_inj hcard
  | succ k ih =>
    have hk₀ : t₀ + k ≤ phaseEnd S req i := Nat.le_of_succ_le hk
    have ht_lt : t₀ + k < n := lt_of_lt_of_le (Nat.lt_of_succ_le hk) (phaseEnd_le S req i)
    unfold mdhPhaseCoupled at hmem
    rw [PMF.mem_support_bind_iff] at hmem
    rcases hmem with ⟨⟨σ₀, μ₀⟩, hp₀, hq⟩
    rw [PMF.mem_support_map_iff] at hq
    rcases hq with ⟨⟨s_σ, s_γ⟩, hstep, heq⟩
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    rcases ih hk₀ hp₀ with ⟨hσ₀_inj, hμ₀_inj, hcard₀, hec₀⟩
    let Sρ₀ : Finset (Fin n) := Finset.univ \ Finset.univ.image σ₀
    let Sι₀ : Finset (Fin n) := Finset.univ \ Finset.univ.image μ₀
    have hSρ₀_card : Sρ₀.card = n - (t₀ + k) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_image_of_injective _ hσ₀_inj, Finset.card_univ, Fintype.card_fin]
    have hSρ₀_ne : Sρ₀.Nonempty := Finset.card_pos.mp (by omega)
    have hSι₀_ne : Sι₀.Nonempty := Finset.card_pos.mp (by
      have hpos : 0 < Sρ₀.card := Finset.card_pos.mpr hSρ₀_ne
      exact hcard₀ ▸ hpos)
    have hsγ_supp : s_γ ∈ (harmonicStep S Z Sι₀ (req ⟨t₀ + k, ht_lt⟩)).support := by
      rw [← mdhCoupledNonTriggerStep_snd S Z hcard₀ (req ⟨t₀ + k, ht_lt⟩),
        PMF.mem_support_map_iff]
      exact ⟨(s_σ, s_γ), hstep, rfl⟩
    have hsγ_mem : s_γ ∈ Sι₀ := mem_support_harmonicStep_mem S Z hSι₀_ne _ _ hsγ_supp
    have hnt_step : IsNonTriggerPoint S Z (reqPrefix req (t₀ + k) (Nat.le_of_succ_le ht_lt))
        ht_lt (req ⟨t₀ + k, ht_lt⟩) := by
      have hz := (expAt_in_phase S req i (Nat.le_of_succ_le ht_lt) (Nat.le_add_right t₀ k) hk₀).2
      rw [show Z = zAt S req (t₀ + k) (Nat.le_of_succ_le ht_lt) from hz.symm]
      exact isNonTrigger_in_phase S req i (Nat.le_add_right t₀ k) (Nat.lt_of_succ_le hk)
    have hsσ_supp : s_σ ∈ (mdhAssignPMF S Z (reqPrefix req (t₀ + k) (Nat.le_of_succ_le ht_lt))
        ht_lt Sρ₀ Sι₀ (req ⟨t₀ + k, ht_lt⟩)).support := by
      rw [← mdhCoupledNonTriggerStep_fst S Z _ ht_lt hcard₀ hnt_step, PMF.mem_support_map_iff]
      exact ⟨(s_σ, s_γ), hstep, rfl⟩
    have hsσ_mem : s_σ ∈ Sρ₀ := mem_support_mdhAssignPMF S Z _ ht_lt hSρ₀_ne hsσ_supp
    have hσ_inj := injective_snoc_of_mem_sdiff hσ₀_inj hsσ_mem
    have hμ_inj := injective_snoc_of_mem_sdiff hμ₀_inj hsγ_mem
    have hcard₁ : (Finset.univ \ Finset.univ.image (Fin.snoc (α := fun _ ↦ Fin n) σ₀ s_σ)).card =
        (Finset.univ \ Finset.univ.image (Fin.snoc (α := fun _ ↦ Fin n) μ₀ s_γ)).card := by
      rw [sdiff_image_snoc, sdiff_image_snoc, Finset.card_erase_of_mem hsσ_mem,
        Finset.card_erase_of_mem hsγ_mem, hcard₀]
    refine ⟨hσ_inj, hμ_inj, hcard₁, ?_⟩
    have hstep_ec := ec_invariant_step S Z hcard₀ hSρ₀_ne (req ⟨t₀ + k, ht_lt⟩) hstep
      (by rw [Finset.card_erase_of_mem hsσ_mem, Finset.card_erase_of_mem hsγ_mem, hcard₀])
    have hopt_eq : optSubsetCost S
          (Finset.univ \ Finset.univ.image (Fin.snoc (α := fun _ ↦ Fin n) σ₀ s_σ))
          (Finset.univ \ Finset.univ.image (Fin.snoc (α := fun _ ↦ Fin n) μ₀ s_γ)) hcard₁ =
        optSubsetCost S (Sρ₀.erase s_σ) (Sι₀.erase s_γ)
          (by rw [Finset.card_erase_of_mem hsσ_mem, Finset.card_erase_of_mem hsγ_mem, hcard₀]) := by
      have hcongr : ∀ (P1 P2 Q1 Q2 : Finset (Fin n)) (hP : P1 = P2) (hQ : Q1 = Q2)
          (h1 : P1.card = Q1.card) (h2 : P2.card = Q2.card),
          optSubsetCost S P1 Q1 h1 = optSubsetCost S P2 Q2 h2 := by
        intro P1 P2 Q1 Q2 hP hQ h1 h2; subst hP; subst hQ; rfl
      exact hcongr _ _ _ _ (sdiff_image_snoc σ₀ s_σ) (sdiff_image_snoc μ₀ s_γ) _ _
    have hsum_ge : ∀ (f : Fin (t₀ + k) → Fin n) (s : Fin n),
        ∑ q ∈ Finset.univ.filter (fun q : Fin (t₀ + k + 1) ↦ t₀ ≤ q.1),
            S.dist (req (Fin.castLE (le_trans hk (phaseEnd_le S req i)) q))
              (Fin.snoc (α := fun _ ↦ Fin n) f s q) =
          (∑ q ∈ Finset.univ.filter (fun q : Fin (t₀ + k) ↦ t₀ ≤ q.1),
            S.dist (req (Fin.castLE (le_trans hk₀ (phaseEnd_le S req i)) q)) (f q)) +
          S.dist (req ⟨t₀ + k, ht_lt⟩) s := by
      intro f s
      rw [← Finset.sum_filter_add_sum_filter_not _
        (fun q : Fin (t₀ + k + 1) ↦ q = Fin.last (t₀ + k))]
      have h1 : (Finset.univ.filter (fun q : Fin (t₀ + k + 1) ↦ t₀ ≤ q.1)).filter
          (fun q ↦ q = Fin.last (t₀ + k)) = {Fin.last (t₀ + k)} := by
        ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨by rw [h]; exact Nat.le_add_right t₀ k, h⟩⟩
      rw [h1, Finset.sum_singleton, Fin.snoc_last, add_comm]
      congr 1
      symm
      refine Finset.sum_bij (fun q _ ↦ q.castSucc) ?_ ?_ ?_ ?_
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        exact ⟨hq, Fin.castSucc_ne_last q⟩
      · intro a _ b _ h; exact Fin.castSucc_injective _ h
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        refine Fin.lastCases (fun h ↦ (h.2 rfl).elim) (fun j hj ↦ ?_) q hq
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.1⟩, rfl⟩
      · intro q _; simp
    have hsum_lt : ∀ (f : Fin (t₀ + k) → Fin n) (s : Fin n),
        ∑ q ∈ Finset.univ.filter (fun q : Fin (t₀ + k + 1) ↦ q.1 < t₀),
            S.dist (req (Fin.castLE (le_trans hk (phaseEnd_le S req i)) q))
              (Fin.snoc (α := fun _ ↦ Fin n) f s q) =
          ∑ q ∈ Finset.univ.filter (fun q : Fin (t₀ + k) ↦ q.1 < t₀),
            S.dist (req (Fin.castLE (le_trans hk₀ (phaseEnd_le S req i)) q)) (f q) := by
      intro f s
      symm
      refine Finset.sum_bij (fun q _ ↦ q.castSucc) ?_ ?_ ?_ ?_
      · intro q hq; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩
      · intro a _ b _ h; exact Fin.castSucc_injective _ h
      · intro q hq
        have hlt_q : q.1 < t₀ := (Finset.mem_filter.mp hq).2
        have hne : q ≠ Fin.last (t₀ + k) := fun heq ↦ by rw [heq] at hlt_q; dsimp at hlt_q; omega
        refine Fin.lastCases (fun h _ ↦ (h rfl).elim) (fun j _ hj_lt ↦ ?_) q hne hlt_q
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_lt⟩, rfl⟩
      · intro q _; simp
    dsimp only
    change optSubsetCost S _ _ hcard₁ +
        (∑ q ∈ Finset.univ.filter (fun q : Fin (t₀ + k + 1) ↦ t₀ ≤ q.1),
          S.dist (req (Fin.castLE (le_trans hk (phaseEnd_le S req i)) q))
            (Fin.snoc (α := fun _ ↦ Fin n) σ₀ s_σ q)) -
        (∑ q ∈ Finset.univ.filter (fun q : Fin (t₀ + k + 1) ↦ t₀ ≤ q.1),
          S.dist (req (Fin.castLE (le_trans hk (phaseEnd_le S req i)) q))
            (Fin.snoc (α := fun _ ↦ Fin n) μ₀ s_γ q)) ≤
        (∑ q ∈ Finset.univ.filter (fun q : Fin (t₀ + k + 1) ↦ q.1 < t₀),
          S.dist (req (Fin.castLE (le_trans hk (phaseEnd_le S req i)) q))
            (Fin.snoc (α := fun _ ↦ Fin n) σ₀ s_σ q)) +
        (∑ q ∈ Finset.univ.filter (fun q : Fin (t₀ + k + 1) ↦ q.1 < t₀),
          S.dist (req (Fin.castLE (le_trans hk (phaseEnd_le S req i)) q))
            (Fin.snoc (α := fun _ ↦ Fin n) μ₀ s_γ q))
    rw [hopt_eq, hsum_ge σ₀ s_σ, hsum_ge μ₀ s_γ, hsum_lt σ₀ s_σ, hsum_lt μ₀ s_γ]
    linarith

/-- First marginal equivalence: mapping `(σ, μ) ↦ (σ, univ \ image μ)` on `mdhPhaseCoupled`
reproduces `mdhRun` identically at every step of phase `i`. -/
public theorem mdhPhaseCoupled_mdh_marginal (S : ServerConfig n) (req : Fin n → Fin n)
    (i : Fin (numPhases S req + 1)) (k : ℕ)
    (hk : phaseStart S req i + k ≤ phaseEnd S req i) :
    PMF.map (fun p : (Fin (phaseStart S req i + k) → Fin n) ×
        (Fin (phaseStart S req i + k) → Fin n) ↦
        (p.1, Finset.univ \ Finset.univ.image p.2))
      (mdhPhaseCoupled S req i k hk) =
    mdhRun S (reqPrefix req (phaseStart S req i + k) (le_trans hk (phaseEnd_le S req i)))
      (le_trans hk (phaseEnd_le S req i)) := by
  let t₀ := phaseStart S req i
  let Z := phaseZ S req i
  induction k with
  | zero =>
    unfold mdhPhaseCoupled
    have ht₀ : t₀ ≤ n := le_trans hk (phaseEnd_le S req i)
    rw [PMF.map_bind]
    trans ((PMF.map Prod.fst (mdhRun S (reqPrefix req t₀ ht₀) ht₀)).bind fun σ₀ ↦
      PMF.map (fun μ₀ ↦ (σ₀, Finset.univ \ Finset.univ.image μ₀))
        (harmonicRun S Z (reqPrefix req t₀ ht₀)))
    · congr 1; funext σ₀; rw [PMF.map_comp]; rfl
    rw [PMF.bind_map]
    change (mdhRun S (reqPrefix req t₀ ht₀) ht₀).bind _ = mdhRun S (reqPrefix req t₀ ht₀) ht₀
    by_cases h0 : i.1 = 0
    · have ht0_eq : t₀ = 0 := by simp [t₀, phaseStart, h0]
      have hzero : ∀ (m : ℕ) (hm : m ≤ n), m = 0 →
          (mdhRun S (reqPrefix req m hm) hm).bind
              ((fun σ₀ ↦ PMF.map (fun μ₀ ↦ (σ₀, Finset.univ \ Finset.univ.image μ₀))
                (harmonicRun S Z (reqPrefix req m hm))) ∘ Prod.fst) =
            mdhRun S (reqPrefix req m hm) hm := by
        rintro _ hm rfl
        rw [mdhRun_zero, PMF.pure_bind, harmonicRun_zero]
        dsimp only [Function.comp_apply]
        rw [PMF.pure_map]
        congr 1
      exact hzero t₀ ht₀ ht0_eq
    · let j : Fin (numPhases S req) := ⟨i.1 - 1, by omega⟩
      have ht0_eq : t₀ = phaseEnd S req j.castSucc + 1 := by simp [t₀, phaseStart, h0, j]
      have htr := trigger_at_phaseEnd S req j
      have hZ_eq : estimateZ (optPrefixCost S.loc (S.loc ∘ reqPrefix req t₀ ht₀) ht₀) = Z := by
        change zAt S req t₀ ht₀ = Z
        rw [zAt_eq_pow]
        have heq : expAt S req t₀ ht₀ = phaseExp S req i :=
          (expAt_in_phase S req i ht₀ le_rfl (phaseStart_le_phaseEnd S req i)).1
        rw [heq]; rfl
      have hsucc : ∀ (m : ℕ) (hm : m ≤ n), m = phaseEnd S req j.castSucc + 1 →
          estimateZ (optPrefixCost S.loc (S.loc ∘ reqPrefix req m hm) hm) = Z →
          (mdhRun S (reqPrefix req m hm) hm).bind
              ((fun σ₀ ↦ PMF.map (fun μ₀ ↦ (σ₀, Finset.univ \ Finset.univ.image μ₀))
                (harmonicRun S Z (reqPrefix req m hm))) ∘ Prod.fst) =
            mdhRun S (reqPrefix req m hm) hm := by
        rintro _ hm rfl hZ_eq'
        rw [mdhRun_succ_trigger S (reqPrefix req (phaseEnd S req j.castSucc + 1) hm) hm htr.1]
        rw [hZ_eq', PMF.bind_bind]
        congr 1; funext st
        rw [PMF.bind_bind]
        congr 1; funext s_σ
        rw [PMF.bind_map]
        ext x
        rw [PMF.bind_apply]
        dsimp only [Function.comp_apply]
        rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      exact hsucc t₀ ht₀ ht0_eq hZ_eq
  | succ k ih =>
    have hk₀ : t₀ + k ≤ phaseEnd S req i := Nat.le_of_succ_le hk
    have ht_lt : t₀ + k < n := lt_of_lt_of_le (Nat.lt_of_succ_le hk) (phaseEnd_le S req i)
    have hnt_step := isNonTrigger_in_phase S req i (Nat.le_add_right t₀ k) (Nat.lt_of_succ_le hk)
    have hz_eq := (expAt_in_phase S req i (Nat.le_of_succ_le ht_lt)
      (Nat.le_add_right t₀ k) hk₀).2
    change PMF.map _ (mdhPhaseCoupled S req i (k + 1) hk) =
      mdhRun S (reqPrefix req (t₀ + k + 1) ht_lt) ht_lt
    rw [mdhRun_succ_nonTrigger S (reqPrefix req (t₀ + k + 1) ht_lt) ht_lt hnt_step]
    change _ = (mdhRun S (reqPrefix req (t₀ + k) (Nat.le_of_succ_le ht_lt))
        (Nat.le_of_succ_le ht_lt)).bind fun st ↦
      PMF.map (fun p ↦ (Fin.snoc (α := fun _ ↦ Fin n) st.1 p.1, st.2.erase p.2))
        (mdhCoupledNonTriggerStep S (zAt S req (t₀ + k) (Nat.le_of_succ_le ht_lt))
          (Finset.univ \ Finset.univ.image st.1) st.2 (req ⟨t₀ + k, ht_lt⟩))
    rw [hz_eq, ← ih hk₀, PMF.bind_map]
    conv_lhs => unfold mdhPhaseCoupled; dsimp only
    rw [PMF.map_bind]
    congr 1; funext p
    rw [PMF.map_comp]
    congr 1; funext q
    ext1
    · rfl
    · exact sdiff_image_snoc p.2 q.2

/-- Second marginal equivalence: the `μ`-marginal of `mdhPhaseCoupled` equals
`harmonicRun S Z_i`. -/
public theorem mdhPhaseCoupled_harmonic_marginal (S : ServerConfig n) (req : Fin n → Fin n)
    (i : Fin (numPhases S req + 1)) (k : ℕ)
    (hk : phaseStart S req i + k ≤ phaseEnd S req i) :
    PMF.map Prod.snd (mdhPhaseCoupled S req i k hk) =
      harmonicRun S (phaseZ S req i)
        (reqPrefix req (phaseStart S req i + k) (le_trans hk (phaseEnd_le S req i))) := by
  let t₀ := phaseStart S req i
  let Z := phaseZ S req i
  induction k with
  | zero =>
    unfold mdhPhaseCoupled
    rw [PMF.map_bind]
    have ht₀ : t₀ ≤ n := le_trans hk (phaseEnd_le S req i)
    trans ((PMF.map Prod.fst (mdhRun S (reqPrefix req t₀ ht₀) ht₀)).bind fun _ ↦
      harmonicRun S Z (reqPrefix req t₀ ht₀))
    · congr 1; funext σ₀
      rw [PMF.map_comp]
      exact PMF.map_id _
    ext μ
    rw [PMF.bind_apply, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    rfl
  | succ k ih =>
    have hk₀ : t₀ + k ≤ phaseEnd S req i := Nat.le_of_succ_le hk
    have ht_lt : t₀ + k < n := lt_of_lt_of_le (Nat.lt_of_succ_le hk) (phaseEnd_le S req i)
    change PMF.map Prod.snd (mdhPhaseCoupled S req i (k + 1) hk) =
      harmonicRun S Z (reqPrefix req (t₀ + k + 1) ht_lt)
    rw [harmonicRun_succ]
    change _ = (harmonicRun S Z (reqPrefix req (t₀ + k) (Nat.le_of_succ_le ht_lt))).bind fun μ₀ ↦
      PMF.map (fun s ↦ Fin.snoc (α := fun _ ↦ Fin n) μ₀ s)
        (harmonicStep S Z (Finset.univ \ Finset.univ.image μ₀) (req ⟨t₀ + k, ht_lt⟩))
    rw [← ih hk₀, PMF.bind_map]
    conv_lhs => unfold mdhPhaseCoupled; dsimp only
    rw [PMF.map_bind]
    ext μ
    rw [PMF.bind_apply, PMF.bind_apply]
    refine tsum_congr fun p ↦ ?_
    by_cases hp : p ∈ (mdhPhaseCoupled S req i k hk₀).support
    · rcases mdhPhaseCoupled_support_inv S req i k hk₀ hp with ⟨_, _, hcard₀, _⟩
      congr 1
      have hmap : PMF.map Prod.snd (PMF.map (fun q : Fin n × Fin n ↦
            (Fin.snoc (α := fun _ ↦ Fin n) p.1 q.1, Fin.snoc (α := fun _ ↦ Fin n) p.2 q.2))
            (mdhCoupledNonTriggerStep S Z (Finset.univ \ Finset.univ.image p.1)
              (Finset.univ \ Finset.univ.image p.2) (req ⟨t₀ + k, ht_lt⟩))) =
          PMF.map (fun s ↦ Fin.snoc (α := fun _ ↦ Fin n) p.2 s)
            (harmonicStep S Z (Finset.univ \ Finset.univ.image p.2) (req ⟨t₀ + k, ht_lt⟩)) := by
        rw [PMF.map_comp, ← mdhCoupledNonTriggerStep_snd S Z hcard₀ (req ⟨t₀ + k, ht_lt⟩),
          PMF.map_comp]
        rfl
      exact congrArg (fun ν ↦ ν μ) hmap
    · have h0 : mdhPhaseCoupled S req i k hk₀ p = 0 :=
        not_not.mp ((PMF.mem_support_iff _ _).not.mp hp)
      simp [h0]

end PhaseExpectations

end Papers.arxiv_2310_12394
