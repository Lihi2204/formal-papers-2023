module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Sau, "Concentration and local
   smoothness of the averaging process", arXiv:2311.14176, https://arxiv.org/abs/2311.14176,
   DOI: https://doi.org/10.1214/24-ejp1154. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_14176.BinomialSplitting

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Order.LiminfLimsup

/-!
# Total-Variation Cutoff for the Binomial Splitting Process (Proposition 7.1)

Formalizes the total-variation cutoff theorem (**Proposition 7.1**, `pr:cutoff-bin`,
`eq:cutoff-bin-lb`, `eq:cutoff-bin-ub`, `main.tex` lines 921–1048) for the $k$-particle binomial
splitting process on $\mathbb{T}^d_N$ from Section 7 of Federico Sau, *Concentration and local
smoothness of the averaging process* (`arXiv:2311.14176`).

All declarations are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2311.14176».binSplitCutoffWindow`,
  `Papers.«arxiv-2311.14176».binSplitCutoffTime`: cutoff window
  $w_k = \max(1, \frac{\log k}{N^d})$ and parameterized cutoff time
  $T_{N, k}(a) = \frac{t_{\mathrm{rel}}^N}{2}(\log k + a w_k)$ (`eq:T(a)`, `main.tex` line 922).
* `Papers.«arxiv-2311.14176».binSplitTvDistSeq`: total-variation distance wrapper along arbitrary
  modulus sequences `N : ℕ` (agreeing with `binSplitTvDist d N k t` for all `N ≥ 1`).
* `Papers.«arxiv-2311.14176».tendsto_limsup_binSplitTvDist_cutoff_ub`: **Proposition 7.1(b)**
  (`it:cutoff-ub`, `eq:cutoff-bin-ub`, `main.tex` lines 936 and 958–972) for all $k_N \to \infty$.
* `Papers.«arxiv-2311.14176».tendsto_liminf_binSplitTvDist_cutoff_lb`: **Proposition 7.1(a)**
  (`it:cutoff-lb`, `eq:cutoff-bin-lb`, `main.tex` lines 935 and 976–1048) for all $k_N \to \infty$
  satisfying $\log k_N = o(N^d \log N)$.
* `Papers.«arxiv-2311.14176».binSplit_cutoff`: combined **Proposition 7.1** (`pr:cutoff-bin`).

## Source correspondence

* `main.tex` (`arXiv:2311.14176`), Section 7 (`sec:mixing-bin`,
  lines 921–1048): `eq:T(a)`, `eq:cutoff-bin-lb`, `eq:cutoff-bin-ub`, Proposition 7.1
  `pr:cutoff-bin`, `eq:mixing-bin-lb1`, `eq:pit-pi-b`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_14176

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped BigOperators ENNReal Matrix

/-! ### 1. Binomial Marginal, Stochastic Domination, Chebyshev, and Cantelli Helpers -/

private def bernWeight (k : ℕ) (p : ℝ) (b : Fin k → Bool) : ℝ :=
  ∏ j : Fin k, if b j then p else 1 - p

private def boolCount (k : ℕ) (b : Fin k → Bool) : ℝ :=
  ∑ j : Fin k, if b j then (1 : ℝ) else 0

private def binomTailProb (k : ℕ) (p r : ℝ) : ℝ :=
  ∑ b : Fin k → Bool, if r ≤ boolCount k b then bernWeight k p b else 0

private lemma card_filter_true_eq_boolCount (k : ℕ) (b : Fin k → Bool) :
    ((Finset.univ.filter fun j : Fin k ↦ b j = true).card : ℝ) = boolCount k b := by
  rw [boolCount, Finset.sum_boole]

private lemma bernWeight_nonneg {k : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Fin k → Bool) :
    0 ≤ bernWeight k p b :=
  Finset.prod_nonneg fun j _ ↦ by split_ifs <;> linarith

private lemma sum_bernWeight (k : ℕ) (p : ℝ) :
    ∑ b : Fin k → Bool, bernWeight k p b = 1 := by
  dsimp only [bernWeight]
  rw [← Fintype.prod_sum (fun (_ : Fin k) (x : Bool) ↦ if x then p else 1 - p)]
  exact Finset.prod_eq_one fun _ _ ↦ by
    rw [Fintype.sum_bool]; simp

private lemma binomTailProb_nonneg {k : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (r : ℝ) :
    0 ≤ binomTailProb k p r :=
  Finset.sum_nonneg fun b _ ↦ by
    by_cases h : r ≤ boolCount k b
    · rw [ite_eq_left h]; exact bernWeight_nonneg hp0 hp1 b
    · rw [ite_eq_right h]

private lemma binomTailProb_anti_threshold (k : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    binomTailProb k p r₂ ≤ binomTailProb k p r₁ :=
  Finset.sum_le_sum fun b _ ↦ by
    by_cases h2 : r₂ ≤ boolCount k b
    · rw [ite_eq_left h2, ite_eq_left (hr.trans h2)]
    · rw [ite_eq_right h2]
      by_cases h1 : r₁ ≤ boolCount k b
      · rw [ite_eq_left h1]; exact bernWeight_nonneg hp0 hp1 b
      · rw [ite_eq_right h1]

private lemma binomTailProb_succ (k : ℕ) (p r : ℝ) :
    binomTailProb (k + 1) p r =
      p * binomTailProb k p (r - 1) + (1 - p) * binomTailProb k p r := by
  let e : (Bool × (Fin k → Bool)) ≃ (Fin (k + 1) → Bool) :=
    { toFun := fun q ↦ Fin.cons q.1 q.2
      invFun := fun b ↦ (b 0, Fin.tail b)
      left_inv := fun ⟨_, _⟩ ↦ by simp
      right_inv := fun b ↦ Fin.cons_self_tail b }
  dsimp only [binomTailProb]
  rw [← Fintype.sum_equiv e _ _ fun _ ↦ rfl, Fintype.sum_prod_type, Fintype.sum_bool]
  have hcnt : ∀ (b0 : Bool) (bs : Fin k → Bool),
      boolCount (k + 1) (Fin.cons b0 bs) = (if b0 then (1 : ℝ) else 0) + boolCount k bs :=
    fun b0 bs ↦ by simp only [boolCount, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  have hw : ∀ (b0 : Bool) (bs : Fin k → Bool),
      bernWeight (k + 1) p (Fin.cons b0 bs) =
        (if b0 then p else 1 - p) * bernWeight k p bs :=
    fun b0 bs ↦ by simp only [bernWeight, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  simp only [e, Equiv.coe_fn_mk, hcnt, hw, Bool.false_eq_true, ↓reduceIte, zero_add]
  rw [Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun bs _ ↦ ?_
    have hiff : r ≤ 1 + boolCount k bs ↔ r - 1 ≤ boolCount k bs :=
      ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    by_cases h : r - 1 ≤ boolCount k bs
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h, mul_zero]
  · refine Finset.sum_congr rfl fun bs _ ↦ ?_
    by_cases h : r ≤ boolCount k bs <;> simp [h]

private lemma binomTailProb_mono_prob (k : ℕ) {p q : ℝ} (hp0 : 0 ≤ p) (hpq : p ≤ q) (hq1 : q ≤ 1)
    (r : ℝ) :
    binomTailProb k p r ≤ binomTailProb k q r := by
  induction k generalizing r with
  | zero =>
    simp only [binomTailProb, bernWeight, Finset.univ_unique]
    rfl
  | succ k ih =>
    have hp1 : p ≤ 1 := hpq.trans hq1
    have hq0 : 0 ≤ q := hp0.trans hpq
    rw [binomTailProb_succ, binomTailProb_succ]
    have h1 := ih (r - 1)
    have h2 := ih r
    have h3 : binomTailProb k q r ≤ binomTailProb k q (r - 1) :=
      binomTailProb_anti_threshold k hq0 hq1 (by linarith)
    calc
      p * binomTailProb k p (r - 1) + (1 - p) * binomTailProb k p r
        ≤ p * binomTailProb k q (r - 1) + (1 - p) * binomTailProb k q r :=
          add_le_add (mul_le_mul_of_nonneg_left h1 hp0)
            (mul_le_mul_of_nonneg_left h2 (by linarith))
      _ = binomTailProb k q r + p * (binomTailProb k q (r - 1) - binomTailProb k q r) := by ring
      _ ≤ binomTailProb k q r + q * (binomTailProb k q (r - 1) - binomTailProb k q r) := by
          linarith [mul_le_mul_of_nonneg_right hpq (sub_nonneg.mpr h3)]
      _ = q * binomTailProb k q (r - 1) + (1 - q) * binomTailProb k q r := by ring

private lemma sum_bernWeight_centered_eq_zero (k : ℕ) (p : ℝ) (j₀ : Fin k) :
    ∑ b : Fin k → Bool, bernWeight k p b * ((if b j₀ then (1 : ℝ) else 0) - p) = 0 := by
  have hsplit : ∀ b : Fin k → Bool,
      bernWeight k p b * ((if b j₀ then (1 : ℝ) else 0) - p) =
        ((if b j₀ then p else 1 - p) * ((if b j₀ then (1 : ℝ) else 0) - p)) *
          ∏ j ∈ Finset.univ.erase j₀, (if b j then p else 1 - p) := fun b ↦ by
    dsimp only [bernWeight]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]; ring
  simp_rw [hsplit]
  let g : Fin k → Bool → ℝ := fun j x ↦
    if j = j₀ then (if x then p else 1 - p) * ((if x then (1 : ℝ) else 0) - p)
    else (if x then p else 1 - p)
  have hprod_eq : ∀ b : Fin k → Bool,
      ((if b j₀ then p else 1 - p) * ((if b j₀ then (1 : ℝ) else 0) - p)) *
        (∏ j ∈ Finset.univ.erase j₀, if b j then p else 1 - p) =
      ∏ j : Fin k, g j (b j) := fun b ↦ by
    rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ g j (b j)) (Finset.mem_univ j₀)]
    congr 1
    · simp [g]
    · exact Finset.prod_congr rfl fun j hj ↦ by simp [g, Finset.ne_of_mem_erase hj]
  simp_rw [hprod_eq, ← Fintype.prod_sum]
  refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
  rw [Fintype.sum_bool]
  simp [g]; ring

private lemma sum_bernWeight_centered_mul_eq_zero (k : ℕ) (p : ℝ) {j₁ j₂ : Fin k} (hne : j₁ ≠ j₂) :
    ∑ b : Fin k → Bool, bernWeight k p b *
      (((if b j₁ then (1 : ℝ) else 0) - p) * ((if b j₂ then (1 : ℝ) else 0) - p)) = 0 := by
  let g : Fin k → Bool → ℝ := fun j x ↦
    if j = j₁ then (if x then p else 1 - p) * ((if x then (1 : ℝ) else 0) - p)
    else if j = j₂ then (if x then p else 1 - p) * ((if x then (1 : ℝ) else 0) - p)
    else (if x then p else 1 - p)
  have hprod_eq : ∀ b : Fin k → Bool,
      bernWeight k p b *
        (((if b j₁ then (1 : ℝ) else 0) - p) * ((if b j₂ then (1 : ℝ) else 0) - p)) =
      ∏ j : Fin k, g j (b j) := fun b ↦ by
    have hj₂_mem : j₂ ∈ Finset.univ.erase j₁ :=
      Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j₂⟩
    dsimp only [bernWeight]
    rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ if b j then p else 1 - p)
        (Finset.mem_univ j₁),
      ← Finset.mul_prod_erase (Finset.univ.erase j₁) (fun j ↦ if b j then p else 1 - p) hj₂_mem,
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ g j (b j)) (Finset.mem_univ j₁),
      ← Finset.mul_prod_erase (Finset.univ.erase j₁) (fun j ↦ g j (b j)) hj₂_mem]
    have hrest : (∏ j ∈ (Finset.univ.erase j₁).erase j₂, g j (b j)) =
        ∏ j ∈ (Finset.univ.erase j₁).erase j₂, (if b j then p else 1 - p) :=
      Finset.prod_congr rfl fun j hj ↦ by
        have h1 : j ≠ j₂ := (Finset.mem_erase.mp hj).1
        have h2 : j ≠ j₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        simp [g, h1, h2]
    have hg1 : g j₁ (b j₁) = (if b j₁ then p else 1 - p) * ((if b j₁ then (1 : ℝ) else 0) - p) :=
      by simp [g]
    have hg2 : g j₂ (b j₂) = (if b j₂ then p else 1 - p) * ((if b j₂ then (1 : ℝ) else 0) - p) :=
      by simp [g, hne.symm]
    rw [hg1, hg2, hrest]; ring
  simp_rw [hprod_eq, ← Fintype.prod_sum]
  refine Finset.prod_eq_zero (Finset.mem_univ j₁) ?_
  rw [Fintype.sum_bool]
  simp [g]; ring

private lemma sum_bernWeight_centered_sq_coord (k : ℕ) (p : ℝ) (j₀ : Fin k) :
    ∑ b : Fin k → Bool, bernWeight k p b * ((if b j₀ then (1 : ℝ) else 0) - p) ^ 2 =
      p * (1 - p) := by
  let g : Fin k → Bool → ℝ := fun j x ↦
    if j = j₀ then (if x then p else 1 - p) * ((if x then (1 : ℝ) else 0) - p) ^ 2
    else (if x then p else 1 - p)
  have hprod_eq : ∀ b : Fin k → Bool,
      bernWeight k p b * ((if b j₀ then (1 : ℝ) else 0) - p) ^ 2 =
      ∏ j : Fin k, g j (b j) := fun b ↦ by
    dsimp only [bernWeight]
    rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ if b j then p else 1 - p)
        (Finset.mem_univ j₀),
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ g j (b j)) (Finset.mem_univ j₀)]
    have hrest : (∏ j ∈ Finset.univ.erase j₀, g j (b j)) =
        ∏ j ∈ Finset.univ.erase j₀, (if b j then p else 1 - p) :=
      Finset.prod_congr rfl fun j hj ↦ by simp [g, Finset.ne_of_mem_erase hj]
    rw [show g j₀ (b j₀) = (if b j₀ then p else 1 - p) * ((if b j₀ then (1 : ℝ) else 0) - p) ^ 2
      by simp [g], hrest]; ring
  simp_rw [hprod_eq, ← Fintype.prod_sum]
  rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ ∑ x : Bool, g j x) (Finset.mem_univ j₀)]
  have hrest1 : ∏ j ∈ Finset.univ.erase j₀, (∑ x : Bool, g j x) = 1 :=
    Finset.prod_eq_one fun j hj ↦ by
      rw [Fintype.sum_bool]; simp [g, Finset.ne_of_mem_erase hj]
  rw [hrest1, mul_one, Fintype.sum_bool]
  simp [g]; ring

private lemma sum_bernWeight_boolCount_mean (k : ℕ) (p : ℝ) :
    ∑ b : Fin k → Bool, bernWeight k p b * (boolCount k b - (k : ℝ) * p) = 0 := by
  have hexp : ∀ b : Fin k → Bool,
      boolCount k b - (k : ℝ) * p = ∑ j : Fin k, ((if b j then (1 : ℝ) else 0) - p) := fun b ↦ by
    dsimp only [boolCount]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [hexp, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun j _ ↦ sum_bernWeight_centered_eq_zero k p j

private lemma sum_bernWeight_boolCount_var (k : ℕ) (p : ℝ) :
    ∑ b : Fin k → Bool, bernWeight k p b * (boolCount k b - (k : ℝ) * p) ^ 2 =
      (k : ℝ) * p * (1 - p) := by
  have hexp : ∀ b : Fin k → Bool,
      (boolCount k b - (k : ℝ) * p) ^ 2 =
        ∑ j₁ : Fin k, ∑ j₂ : Fin k,
          ((if b j₁ then (1 : ℝ) else 0) - p) * ((if b j₂ then (1 : ℝ) else 0) - p) := fun b ↦ by
    have h1 : boolCount k b - (k : ℝ) * p = ∑ j : Fin k, ((if b j then (1 : ℝ) else 0) - p) := by
      dsimp only [boolCount]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    rw [h1, sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j₁ _ ↦ Finset.mul_sum _ _ _
  simp_rw [hexp, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hrow : ∀ j₁ : Fin k,
      (∑ b : Fin k → Bool, ∑ j₂ : Fin k, bernWeight k p b *
        (((if b j₁ then (1 : ℝ) else 0) - p) * ((if b j₂ then (1 : ℝ) else 0) - p))) =
      p * (1 - p) := fun j₁ ↦ by
    rw [Finset.sum_comm, Finset.sum_eq_single j₁]
    · simpa only [sq] using sum_bernWeight_centered_sq_coord k p j₁
    · intro j₂ _ hne
      exact sum_bernWeight_centered_mul_eq_zero k p hne.symm
    · intro hmem; exact False.elim (hmem (Finset.mem_univ j₁))
  rw [Finset.sum_congr rfl fun j₁ _ ↦ hrow j₁, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_assoc]

private lemma sum_multinomialDist_tail_eq_binomTailProb {d N k : ℕ} [NeZero N]
    {η : (Fin d → ZMod N) → ℝ} (hη : IsProbDist η) (B : Finset (Fin d → ZMod N)) (r : ℝ) :
    (∑ ζ : BinSplitConfig d N k,
        if r ≤ (∑ v ∈ B, ζ.1 v : ℕ) then multinomialDist d N k η ζ else 0) =
      binomTailProb k (∑ v ∈ B, η v) r := by
  let p : ℝ := ∑ v ∈ B, η v
  have hp_compl : ∑ v ∈ Bᶜ, η v = 1 - p := by
    dsimp only [p]
    linarith [Finset.sum_add_sum_compl B η, hη.sum_eq_one]
  have hcnt_proj : ∀ x : Fin k → (Fin d → ZMod N),
      ((∑ v ∈ B, (projBinSplit x).1 v : ℕ) : ℝ) =
        boolCount k (fun j ↦ decide (x j ∈ B)) := fun x ↦ by
    have hbi : (Finset.univ.filter fun j : Fin k ↦ x j ∈ B) =
        B.biUnion fun v ↦ Finset.univ.filter fun j ↦ x j = v := by
      ext j; simp
    have hdisj : (B : Set (Fin d → ZMod N)).PairwiseDisjoint
        (fun v ↦ Finset.univ.filter fun j : Fin k ↦ x j = v) := fun v₁ _ v₂ _ hne ↦
      Finset.disjoint_left.mpr fun j h1 h2 ↦
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hcard_nat : ∑ v ∈ B, (projBinSplit x).1 v =
        (Finset.univ.filter fun j : Fin k ↦ x j ∈ B).card := by
      simp_rw [projBinSplit_val]
      exact (Finset.card_biUnion hdisj).symm.trans (congrArg Finset.card hbi.symm)
    rw [hcard_nat, ← card_filter_true_eq_boolCount]
    exact congrArg (fun s : Finset (Fin k) ↦ (s.card : ℝ)) (by ext j; simp)
  have hlhs : (∑ ζ : BinSplitConfig d N k,
        if r ≤ ((∑ v ∈ B, ζ.1 v : ℕ) : ℝ) then multinomialDist d N k η ζ else 0) =
      ∑ x : Fin k → (Fin d → ZMod N),
        if r ≤ boolCount k (fun j ↦ decide (x j ∈ B)) then ∏ j : Fin k, η (x j) else 0 := by
    simp_rw [← sum_prod_filter_projBinSplit]
    have hpart : (Finset.univ : Finset (Fin k → (Fin d → ZMod N))) =
        Finset.univ.biUnion fun ζ : BinSplitConfig d N k ↦
          Finset.univ.filter fun x ↦ projBinSplit x = ζ := by
      ext x; simp
    have hdisj : ((Finset.univ : Finset (BinSplitConfig d N k)) :
        Set (BinSplitConfig d N k)).PairwiseDisjoint
        (fun ζ ↦ Finset.univ.filter fun x : Fin k → (Fin d → ZMod N) ↦ projBinSplit x = ζ) :=
      fun ζ₁ _ ζ₂ _ hne ↦ Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
        hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)
    conv_rhs => rw [hpart, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun ζ _ ↦ ?_
    by_cases hr : r ≤ ((∑ v ∈ B, ζ.1 v : ℕ) : ℝ)
    · rw [ite_eq_left hr]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hproj : projBinSplit x = ζ := (Finset.mem_filter.mp hx).2
      rw [← hcnt_proj x, hproj, ite_eq_left hr]
    · rw [ite_eq_right hr]
      refine (Finset.sum_eq_zero fun x hx ↦ ?_).symm
      have hproj : projBinSplit x = ζ := (Finset.mem_filter.mp hx).2
      rw [← hcnt_proj x, hproj, ite_eq_right hr]
  rw [hlhs]
  have hpartB : (Finset.univ : Finset (Fin k → (Fin d → ZMod N))) =
      Finset.univ.biUnion fun b : Fin k → Bool ↦
        Finset.univ.filter fun x ↦ (fun j ↦ decide (x j ∈ B)) = b := by
    ext x; simp
  have hdisjB : ((Finset.univ : Finset (Fin k → Bool)) : Set (Fin k → Bool)).PairwiseDisjoint
      (fun b ↦ Finset.univ.filter fun x : Fin k → (Fin d → ZMod N) ↦
        (fun j ↦ decide (x j ∈ B)) = b) :=
    fun b₁ _ b₂ _ hne ↦ Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
      hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)
  rw [hpartB, Finset.sum_biUnion hdisjB, binomTailProb]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hfiber_sum :
      (∑ x ∈ Finset.univ.filter (fun x : Fin k → (Fin d → ZMod N) ↦
          (fun j ↦ decide (x j ∈ B)) = b), ∏ j : Fin k, η (x j)) =
        bernWeight k p b := by
    have hrew : (∑ x ∈ Finset.univ.filter (fun x : Fin k → (Fin d → ZMod N) ↦
          (fun j ↦ decide (x j ∈ B)) = b), ∏ j : Fin k, η (x j)) =
        ∑ x : Fin k → (Fin d → ZMod N),
          ∏ j : Fin k, (if decide (x j ∈ B) = b j then η (x j) else 0) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hxb : (fun j ↦ decide (x j ∈ B)) = b
      · rw [ite_eq_left hxb]
        exact Finset.prod_congr rfl fun j _ ↦ by rw [congrFun hxb j, ite_eq_left rfl]
      · rw [ite_eq_right hxb]
        obtain ⟨j₀, hj₀⟩ : ∃ j, decide (x j ∈ B) ≠ b j := by
          by_contra! hall; exact hxb (funext hall)
        exact (Finset.prod_eq_zero (Finset.mem_univ j₀) (ite_eq_right hj₀)).symm
    rw [hrew, ← Fintype.prod_sum (fun j v ↦ if decide (v ∈ B) = b j then η v else 0), bernWeight]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    cases hbj : b j
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← Finset.sum_filter]
      have hcompl_eq :
          (Finset.univ.filter fun v : Fin d → ZMod N ↦ decide (v ∈ B) = false) = Bᶜ := by
        ext v; simp
      rw [hcompl_eq, hp_compl]
    · simp only [↓reduceIte, decide_eq_true_eq]
      rw [← Finset.sum_filter, Finset.filter_univ_mem]
  by_cases hr : r ≤ boolCount k b
  · rw [ite_eq_left hr, ← hfiber_sum]
    exact Finset.sum_congr rfl fun x hx ↦ by
      rw [(Finset.mem_filter.mp hx).2, ite_eq_left hr]
  · rw [ite_eq_right hr]
    exact Finset.sum_eq_zero fun x hx ↦ by
      rw [(Finset.mem_filter.mp hx).2, ite_eq_right hr]

private lemma binomTailProb_chebyshev_le {k : ℕ} (hk : 1 ≤ k) {p b_par : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hb : 0 < b_par) :
    binomTailProb k p ((k : ℝ) * p + b_par * Real.sqrt k) ≤ 1 / b_par ^ 2 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hterm : ∀ b : Fin k → Bool,
      (b_par ^ 2 * (k : ℝ)) *
        (if (k : ℝ) * p + b_par * Real.sqrt k ≤ boolCount k b then bernWeight k p b else 0) ≤
      bernWeight k p b * (boolCount k b - (k : ℝ) * p) ^ 2 := fun b ↦ by
    by_cases hge : (k : ℝ) * p + b_par * Real.sqrt k ≤ boolCount k b
    · rw [ite_eq_left hge]
      have hdiff : b_par * Real.sqrt k ≤ boolCount k b - (k : ℝ) * p := by linarith
      have hsq : b_par ^ 2 * (k : ℝ) ≤ (boolCount k b - (k : ℝ) * p) ^ 2 := by
        calc
          b_par ^ 2 * (k : ℝ) = (b_par * Real.sqrt k) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hk_pos.le]
          _ ≤ (boolCount k b - (k : ℝ) * p) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hdiff 2
      simpa [mul_comm] using mul_le_mul_of_nonneg_left hsq (bernWeight_nonneg hp0 hp1 b)
    · rw [ite_eq_right hge, mul_zero]
      exact mul_nonneg (bernWeight_nonneg hp0 hp1 b) (sq_nonneg _)
  have hsum := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) ↦ hterm b
  rw [← Finset.mul_sum, sum_bernWeight_boolCount_var] at hsum
  have hk_var : (k : ℝ) * p * (1 - p) ≤ (k : ℝ) :=
    mul_le_of_le_one_right (mul_nonneg hk_pos.le hp0) (by linarith) |>.trans
      (mul_le_of_le_one_right hk_pos.le hp1)
  rw [le_div_iff₀ (sq_pos_of_pos hb)]
  have hmul : binomTailProb k p ((k : ℝ) * p + b_par * Real.sqrt k) * b_par ^ 2 * (k : ℝ) ≤
      1 * (k : ℝ) := by
    dsimp only [binomTailProb]
    linarith [hsum, hk_var]
  exact le_of_mul_le_mul_right hmul hk_pos

private lemma binomTailProb_cantelli_ge {k : ℕ} (hk : 1 ≤ k) {p u_par : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hu : 0 < u_par) :
    u_par ^ 2 / (u_par ^ 2 + 1) ≤
      binomTailProb k p ((k : ℝ) * p - u_par * Real.sqrt k) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  let δ : ℝ := u_par * Real.sqrt k
  have hδ_pos : 0 < δ := mul_pos hu (Real.sqrt_pos.mpr hk_pos)
  let σ2 : ℝ := (k : ℝ) * p * (1 - p)
  have hσ2_nn : 0 ≤ σ2 := mul_nonneg (mul_nonneg hk_pos.le hp0) (sub_nonneg.mpr hp1)
  have hσ2_le_k : σ2 ≤ (k : ℝ) :=
    (mul_le_of_le_one_right (mul_nonneg hk_pos.le hp0) (by linarith)).trans
      (mul_le_of_le_one_right hk_pos.le hp1)
  let τ : ℝ := σ2 / δ
  have hτ_nn : 0 ≤ τ := div_nonneg hσ2_nn hδ_pos.le
  let q_bad : ℝ := ∑ b : Fin k → Bool,
    if (k : ℝ) * p - δ ≤ boolCount k b then 0 else bernWeight k p b
  have hpart : binomTailProb k p ((k : ℝ) * p - δ) + q_bad = 1 := by
    dsimp only [binomTailProb, q_bad]
    rw [← Finset.sum_add_distrib, ← sum_bernWeight k p]
    exact Finset.sum_congr rfl fun b _ ↦ by
      by_cases h : (k : ℝ) * p - δ ≤ boolCount k b <;> simp [h]
  have hpt : ∀ b : Fin k → Bool,
      (δ + τ) ^ 2 * (if (k : ℝ) * p - δ ≤ boolCount k b then 0 else bernWeight k p b) ≤
        bernWeight k p b * (((k : ℝ) * p - boolCount k b) + τ) ^ 2 := fun b ↦ by
    by_cases h : (k : ℝ) * p - δ ≤ boolCount k b
    · rw [ite_eq_left h, mul_zero]
      exact mul_nonneg (bernWeight_nonneg hp0 hp1 b) (sq_nonneg _)
    · rw [ite_eq_right h]
      have hgt : δ < (k : ℝ) * p - boolCount k b := by linarith
      have hsq : (δ + τ) ^ 2 ≤ (((k : ℝ) * p - boolCount k b) + τ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      simpa [mul_comm] using mul_le_mul_of_nonneg_left hsq (bernWeight_nonneg hp0 hp1 b)
  have hsum := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) ↦ hpt b
  rw [← Finset.mul_sum] at hsum
  have hexp_rhs : (∑ b : Fin k → Bool,
        bernWeight k p b * (((k : ℝ) * p - boolCount k b) + τ) ^ 2) =
      σ2 + τ ^ 2 := by
    have hrew : ∀ b : Fin k → Bool,
        bernWeight k p b * (((k : ℝ) * p - boolCount k b) + τ) ^ 2 =
          bernWeight k p b * (boolCount k b - (k : ℝ) * p) ^ 2 -
            2 * τ * (bernWeight k p b * (boolCount k b - (k : ℝ) * p)) +
              τ ^ 2 * bernWeight k p b := fun _ ↦ by ring
    simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_bernWeight_boolCount_var, sum_bernWeight_boolCount_mean, sum_bernWeight]
    dsimp only [σ2]; ring
  rw [hexp_rhs] at hsum
  have hq_le : q_bad ≤ σ2 / (δ ^ 2 + σ2) := by
    have hpos_sum : 0 < δ ^ 2 + σ2 := by positivity
    have h1 : (δ + τ) ^ 2 = (δ ^ 2 + σ2) ^ 2 / δ ^ 2 := by
      dsimp only [τ]; field_simp [hδ_pos.ne']
    have h2 : σ2 + τ ^ 2 = σ2 * (δ ^ 2 + σ2) / δ ^ 2 := by
      dsimp only [τ]; field_simp [hδ_pos.ne']
    rw [h1, h2] at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum (sq_nonneg δ)
    have hl : δ ^ 2 * ((δ ^ 2 + σ2) ^ 2 / δ ^ 2 * q_bad) = (δ ^ 2 + σ2) ^ 2 * q_bad := by
      field_simp [hδ_pos.ne']
    have hr : δ ^ 2 * (σ2 * (δ ^ 2 + σ2) / δ ^ 2) = σ2 * (δ ^ 2 + σ2) := by
      field_simp [hδ_pos.ne']
    rw [hl, hr] at hmul
    rw [le_div_iff₀ hpos_sum]
    nlinarith
  have htail_ge : δ ^ 2 / (δ ^ 2 + σ2) ≤ binomTailProb k p ((k : ℝ) * p - δ) := by
    have hpos_sum : 0 < δ ^ 2 + σ2 := by positivity
    have h1 : 1 - σ2 / (δ ^ 2 + σ2) = δ ^ 2 / (δ ^ 2 + σ2) := by
      field_simp [hpos_sum.ne']; ring
    linarith
  have hδ2 : δ ^ 2 = u_par ^ 2 * (k : ℝ) := by
    dsimp only [δ]; rw [mul_pow, Real.sq_sqrt hk_pos.le]
  refine le_trans ?_ htail_ge
  rw [hδ2, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg u_par]

private lemma measure_cantelli_ge {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} {m r : ℝ} (hr : 0 < r)
    (hY_meas : Measurable Y) (hY_int : Integrable Y μ)
    (hY2_int : Integrable (fun ω ↦ (Y ω - m) ^ 2) μ)
    (hmean : ∫ ω, Y ω ∂μ = m) :
    1 / (1 + (∫ ω, (Y ω - m) ^ 2 ∂μ) / r ^ 2) ≤ μ.real {ω | m - r ≤ Y ω} := by
  let A : Set Ω := {ω | m - r ≤ Y ω}
  have hA_meas : MeasurableSet A := measurableSet_le measurable_const hY_meas
  let σ2 : ℝ := ∫ ω, (Y ω - m) ^ 2 ∂μ
  have hσ2_nn : 0 ≤ σ2 := integral_nonneg fun _ ↦ sq_nonneg _
  let τ : ℝ := σ2 / r
  have hτ_nn : 0 ≤ τ := div_nonneg hσ2_nn hr.le
  have hcompl_prob : μ.real A + μ.real Aᶜ = 1 := by
    have hind : A.indicator (1 : Ω → ℝ) + Aᶜ.indicator (1 : Ω → ℝ) = fun _ ↦ (1 : ℝ) :=
      funext fun ω ↦ by by_cases hω : ω ∈ A <;> simp [hω]
    have hiA : Integrable (A.indicator (1 : Ω → ℝ)) μ :=
      (integrable_const (1 : ℝ)).indicator hA_meas
    have hiAc : Integrable (Aᶜ.indicator (1 : Ω → ℝ)) μ :=
      (integrable_const (1 : ℝ)).indicator hA_meas.compl
    have h1 := integral_add hiA hiAc
    change ∫ ω, (A.indicator (1 : Ω → ℝ) + Aᶜ.indicator (1 : Ω → ℝ)) ω ∂μ = _ at h1
    rw [hind, integral_const, smul_eq_mul, probReal_univ, one_mul,
      integral_indicator_one hA_meas, integral_indicator_one hA_meas.compl] at h1
    exact h1.symm
  have hpt : ∀ ω : Ω,
      (r + τ) ^ 2 * Aᶜ.indicator (1 : Ω → ℝ) ω ≤ ((m - Y ω) + τ) ^ 2 := fun ω ↦ by
    by_cases hω : ω ∈ A
    · have hnot : ω ∉ Aᶜ := fun hc ↦ hc hω
      rw [Set.indicator_of_notMem hnot, mul_zero]
      exact sq_nonneg _
    · have hin : ω ∈ Aᶜ := hω
      rw [Set.indicator_of_mem hin, Pi.one_apply, mul_one]
      have hlt : Y ω < m - r := not_le.mp hω
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hint_lhs : Integrable (fun ω ↦ (r + τ) ^ 2 * Aᶜ.indicator (1 : Ω → ℝ) ω) μ :=
    ((integrable_const (1 : ℝ)).indicator hA_meas.compl).const_mul _
  have hint_rhs : Integrable (fun ω ↦ ((m - Y ω) + τ) ^ 2) μ := by
    have hrew : (fun ω ↦ ((m - Y ω) + τ) ^ 2) =
        fun ω ↦ ((Y ω - m) ^ 2 - 2 * τ * (Y ω - m)) + τ ^ 2 := funext fun _ ↦ by ring
    rw [hrew]
    exact (hY2_int.sub ((hY_int.sub (integrable_const m)).const_mul _)).add
      (integrable_const (τ ^ 2))
  have hmono := integral_mono hint_lhs hint_rhs hpt
  have hlhs_eq : (∫ ω, (r + τ) ^ 2 * Aᶜ.indicator (1 : Ω → ℝ) ω ∂μ) =
      (r + τ) ^ 2 * μ.real Aᶜ := by
    rw [integral_const_mul, integral_indicator_one hA_meas.compl]
  have hrhs_eq : (∫ ω, ((m - Y ω) + τ) ^ 2 ∂μ) = σ2 + τ ^ 2 := by
    have hrew : (fun ω ↦ ((m - Y ω) + τ) ^ 2) =
        fun ω ↦ ((Y ω - m) ^ 2 - 2 * τ * (Y ω - m)) + τ ^ 2 := funext fun _ ↦ by ring
    rw [hrew, integral_add (f := fun ω ↦ (Y ω - m) ^ 2 - 2 * τ * (Y ω - m))
        (g := fun _ ↦ τ ^ 2)
        (hY2_int.sub ((hY_int.sub (integrable_const m)).const_mul _)) (integrable_const _),
      integral_sub (f := fun ω ↦ (Y ω - m) ^ 2) (g := fun ω ↦ 2 * τ * (Y ω - m))
        hY2_int ((hY_int.sub (integrable_const m)).const_mul _),
      integral_const_mul, integral_sub hY_int (integrable_const m), hmean,
      integral_const, smul_eq_mul, probReal_univ, one_mul, sub_self, mul_zero, sub_zero,
      integral_const, smul_eq_mul, probReal_univ, one_mul]
  rw [hlhs_eq, hrhs_eq] at hmono
  have hAc_le : μ.real Aᶜ ≤ σ2 / (r ^ 2 + σ2) := by
    have hpos_sum : 0 < r ^ 2 + σ2 := by positivity
    have h1 : (r + τ) ^ 2 = (r ^ 2 + σ2) ^ 2 / r ^ 2 := by
      dsimp only [τ]; field_simp [hr.ne']
    have h2 : σ2 + τ ^ 2 = σ2 * (r ^ 2 + σ2) / r ^ 2 := by
      dsimp only [τ]; field_simp [hr.ne']
    rw [h1, h2] at hmono
    have hmul := mul_le_mul_of_nonneg_left hmono (sq_nonneg r)
    have hl : r ^ 2 * ((r ^ 2 + σ2) ^ 2 / r ^ 2 * μ.real Aᶜ) = (r ^ 2 + σ2) ^ 2 * μ.real Aᶜ := by
      field_simp [hr.ne']
    have hr' : r ^ 2 * (σ2 * (r ^ 2 + σ2) / r ^ 2) = σ2 * (r ^ 2 + σ2) := by
      field_simp [hr.ne']
    rw [hl, hr'] at hmul
    rw [le_div_iff₀ hpos_sum]
    nlinarith
  have hpos_sum : 0 < r ^ 2 + σ2 := by positivity
  have h1 : 1 / (1 + σ2 / r ^ 2) = 1 - σ2 / (r ^ 2 + σ2) := by
    have hdenom : 1 + σ2 / r ^ 2 = (r ^ 2 + σ2) / r ^ 2 := by field_simp [hr.ne']
    rw [hdenom]
    field_simp [hr.ne', hpos_sum.ne']; ring
  dsimp only [σ2] at h1 hAc_le
  linarith

/-! ### 2. Cutoff Window, Cutoff Time (`eq:T(a)`), and Proposition 7.1 (`pr:cutoff-bin`) -/

/-- Enlarged cutoff window $w_k = \max(1, \frac{\log k}{N^d})$. -/
def binSplitCutoffWindow (d N k : ℕ) : ℝ :=
  max 1 (Real.log (k : ℝ) / (N : ℝ) ^ d)

/-- Definitional expansion of `binSplitCutoffWindow`. -/
theorem binSplitCutoffWindow_def (d N k : ℕ) :
    binSplitCutoffWindow d N k = max 1 (Real.log (k : ℝ) / (N : ℝ) ^ d) := by
  rfl

/-- Parameterized cutoff time $T_{N, k}(a) = \frac{t_{\mathrm{rel}}^N}{2}(\log k + a w_k)$. -/
def binSplitCutoffTime (d N k : ℕ) (a : ℝ) : ℝ :=
  (torusRelaxationTime N / 2) * (Real.log (k : ℝ) + a * binSplitCutoffWindow d N k)

/-- Definitional expansion of `binSplitCutoffTime`. -/
theorem binSplitCutoffTime_def (d N k : ℕ) (a : ℝ) :
    binSplitCutoffTime d N k a =
      (torusRelaxationTime N / 2) * (Real.log (k : ℝ) + a * binSplitCutoffWindow d N k) := by
  rfl

/-- Total-variation distance sequence wrapper on `ℕ` agreeing with `binSplitTvDist d N k t` for
every `N ≥ 1` (`0` at `N = 0`). -/
def binSplitTvDistSeq (d N k : ℕ) (t : ℝ) : ℝ :=
  if h : 0 < N then @binSplitTvDist d N k ⟨Nat.ne_of_gt h⟩ t else 0

/-- Agreement of `binSplitTvDistSeq` with `binSplitTvDist` whenever `[NeZero N]`. -/
@[simp] theorem binSplitTvDistSeq_of_neZero (d N k : ℕ) [NeZero N] (t : ℝ) :
    binSplitTvDistSeq d N k t = binSplitTvDist d N k t := by
  exact dite_eq_left (NeZero.pos N)

private lemma rpow_half_add_one_eq_sqrt_pow_cutoff {t : ℝ} (ht : 0 ≤ t) (d : ℕ) :
    t ^ ((d : ℝ) / 2 + 1) = √t ^ (d + 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht]
  congr 1; push_cast; ring

private lemma rpow_half_eq_sqrt_pow_cutoff {t : ℝ} (ht : 0 ≤ t) (d : ℕ) :
    t ^ ((d : ℝ) / 2) = √t ^ d := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht]
  congr 1; ring

/-- Total-variation cutoff upper bound for the $k$-particle binomial splitting process: for every
`1 ≤ d` and every particle-count sequence `k : ℕ → ℕ` with `k N → ∞` as `N → ∞`,
$\lim_{a \to +\infty} \limsup_{N \to \infty} d_{N, k_N}(T_{N, k_N}(a)) = 0$. -/
theorem tendsto_limsup_binSplitTvDist_cutoff_ub {d : ℕ} (hd : 1 ≤ d) {k : ℕ → ℕ}
    (hk : Tendsto k atTop atTop) :
    Tendsto (fun a : ℝ ↦
      Filter.limsup (fun N : ℕ ↦
        binSplitTvDistSeq d N (k N) (binSplitCutoffTime d N (k N) a)) atTop)
      atTop (𝓝 0) := by
  obtain ⟨B, hB, C, hC, N₁, hN₁, hl2⟩ := exists_avgLpMoment_two_pi_single_zero_le hd
  obtain ⟨N_k, hNk⟩ := eventually_atTop.mp (tendsto_atTop.mp hk 3)
  let K_pref : ℝ := Real.sqrt (Real.exp 1 * C)
  have hK_pos : 0 < K_pref := by positivity
  let g_ub : ℝ → ℝ := fun a ↦ K_pref * Real.exp (-3 * a / 8 + B / 32)
  have hg_tendsto : Tendsto g_ub atTop (𝓝 0) := by
    have hlin : Tendsto (fun a : ℝ ↦ -3 * a / 8 + B / 32) atTop atBot := by
      refine Filter.tendsto_atBot.mpr fun M ↦ eventually_atTop.mpr
        ⟨(B / 32 - M) * 8 / 3, fun a ha ↦ by linarith⟩
    simpa [g_ub] using (Real.tendsto_exp_atBot.comp hlin).const_mul K_pref
  refine squeeze_zero' (eventually_atTop.mpr ⟨4 * Real.pi ^ 2, fun a ha ↦ ?_⟩)
    (eventually_atTop.mpr ⟨max (4 * Real.pi ^ 2) (B / 12 + 1), fun a ha ↦ ?_⟩) hg_tendsto
  · let u : ℕ → ℝ := fun N ↦ binSplitTvDistSeq d N (k N) (binSplitCutoffTime d N (k N) a)
    have ha_pos : 0 < a := lt_of_lt_of_le (by positivity) ha
    have hu_ev : ∀ᶠ N in atTop, 0 ≤ u N ∧ u N ≤ 1 := by
      refine eventually_atTop.mpr ⟨max N₁ N_k, fun N hN ↦ ?_⟩
      have hN3 : 3 ≤ N := hN₁.trans ((le_max_left _ _).trans hN)
      have hpos : 0 < N := by omega
      have : NeZero N := ⟨Nat.ne_of_gt hpos⟩
      have hk3 : 3 ≤ k N := hNk N ((le_max_right _ _).trans hN)
      have ht_nn : 0 ≤ binSplitCutoffTime d N (k N) a := by
        rw [binSplitCutoffTime_def, binSplitCutoffWindow_def]
        have hτ : 0 < torusRelaxationTime N := torusRelaxationTime_pos (by omega)
        have hlog : 0 ≤ Real.log (k N : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k N))
        have hw : 1 ≤ max 1 (Real.log (k N : ℝ) / (N : ℝ) ^ d) := le_max_left _ _
        exact mul_nonneg (by linarith) (by nlinarith)
      dsimp only [u]
      rw [binSplitTvDistSeq_of_neZero]
      exact ⟨binSplitTvDist_nonneg d N (k N) _, binSplitTvDist_le_one d N (k N) ht_nn⟩
    have hbdd_le : atTop.IsBoundedUnder (· ≤ ·) u :=
      ⟨1, eventually_map.mpr (hu_ev.mono fun _ h ↦ h.2)⟩
    exact le_limsup_of_frequently_le ((hu_ev.mono fun _ h ↦ h.1).frequently) hbdd_le
  · let u : ℕ → ℝ := fun N ↦ binSplitTvDistSeq d N (k N) (binSplitCutoffTime d N (k N) a)
    have ha_pi : 4 * Real.pi ^ 2 ≤ a := (le_max_left _ _).trans ha
    have ha_B : B / 12 + 1 ≤ a := (le_max_right _ _).trans ha
    have ha_pos : 0 < a := lt_of_lt_of_le (by positivity) ha_pi
    have hpt : ∀ᶠ N in atTop, 0 ≤ u N ∧ u N ≤ g_ub a := by
      refine eventually_atTop.mpr ⟨max (max N₁ N_k) (⌈B / 4⌉₊ + 1), fun N hN ↦ ?_⟩
      have hN_N₁ : N₁ ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
      have hN_Nk : N_k ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
      have hN_B : ⌈B / 4⌉₊ + 1 ≤ N := (le_max_right _ _).trans hN
      have hN3 : 3 ≤ N := hN₁.trans hN_N₁
      have hpos : 0 < N := by omega
      have : NeZero N := ⟨Nat.ne_of_gt hpos⟩
      have hN_rpos : (0 : ℝ) < N := Nat.cast_pos.mpr hpos
      have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
      have hk3 : 3 ≤ k N := hNk N hN_Nk
      have hk_pos : (0 : ℝ) < k N := Nat.cast_pos.mpr (by omega)
      have hlog_nn : 0 ≤ Real.log (k N : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k N))
      let w : ℝ := binSplitCutoffWindow d N (k N)
      have hw_ge1 : 1 ≤ w := by
        dsimp only [w]; rw [binSplitCutoffWindow_def]; exact le_max_left _ _
      have hlog_div_le_w : Real.log (k N : ℝ) / (N : ℝ) ^ d ≤ w := by
        dsimp only [w]; rw [binSplitCutoffWindow_def]; exact le_max_right _ _
      let t : ℝ := binSplitCutoffTime d N (k N) a
      have hτ_pos := torusRelaxationTime_pos (N := N) (by omega)
      have hτ_ge := sq_div_two_mul_pi_sq_le_torusRelaxationTime (N := N) (by omega)
      have hτ_le := torusRelaxationTime_le_sq_div_eight (N := N) (by omega)
      have ht_ge_N2 : (N : ℝ) ^ 2 ≤ t := by
        dsimp only [t]
        rw [binSplitCutoffTime_def]
        have hsum_ge : 4 * Real.pi ^ 2 ≤ Real.log (k N : ℝ) + a * w := by nlinarith
        calc
          (N : ℝ) ^ 2 = ((N : ℝ) ^ 2 / (2 * Real.pi ^ 2) / 2) * (4 * Real.pi ^ 2) := by
            field_simp [Real.pi_ne_zero]; ring
          _ ≤ (torusRelaxationTime N / 2) * (Real.log (k N : ℝ) + a * w) :=
            mul_le_mul (by linarith) hsum_ge (by positivity) (by positivity)
      have ht_nn : 0 ≤ t := (sq_nonneg _).trans ht_ge_N2
      dsimp only [u]
      rw [binSplitTvDistSeq_of_neZero]
      refine ⟨binSplitTvDist_nonneg d N (k N) t, ?_⟩
      have hNd_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ d := one_le_pow₀ hN_ge1
      have hmin_d : min ((N : ℝ) ^ d) (t ^ ((d : ℝ) / 2)) = (N : ℝ) ^ d := by
        rw [rpow_half_eq_sqrt_pow_cutoff ht_nn d]
        have hN_le_sqrt : (N : ℝ) ≤ √t :=
          (Real.sqrt_sq hN_rpos.le).symm.trans_le (Real.sqrt_le_sqrt ht_ge_N2)
        exact min_eq_left (pow_le_pow_left₀ hN_rpos.le hN_le_sqrt d)
      have hl2_t := hl2 hN_N₁ ht_nn
      rw [hmin_d, max_eq_left hNd_ge1] at hl2_t
      have hsqrt_l2 : Real.sqrt (avgLpMoment d N 2 (Pi.single 0 1) t) ≤
          Real.sqrt C * Real.exp (-t / torusRelaxationTime N + B * t / (2 * (N : ℝ) ^ (d + 2))) :=
        by
        have hrhs_eq : C * (N : ℝ) ^ d / (N : ℝ) ^ d *
            Real.exp (-2 * t / torusRelaxationTime N + B * t / (N : ℝ) ^ (d + 2)) =
            (Real.sqrt C *
              Real.exp (-t / torusRelaxationTime N + B * t / (2 * (N : ℝ) ^ (d + 2)))) ^ 2 := by
          have hdiv_C : C * (N : ℝ) ^ d / (N : ℝ) ^ d = C :=
            mul_div_cancel_right₀ C (pow_pos hN_rpos d).ne'
          rw [hdiv_C, mul_pow, Real.sq_sqrt hC.le, ← Real.exp_nat_mul]
          congr 2; push_cast; ring
        rw [hrhs_eq] at hl2_t
        exact (Real.sqrt_le_sqrt hl2_t).trans_eq (Real.sqrt_sq (by positivity))
      have htv_step := (binSplitTvDist_le_sqrt_exp_mul_avgLpMoment d N (k N) ht_nn).trans
        (mul_le_mul_of_nonneg_left hsqrt_l2 (Real.sqrt_nonneg _))
      have hsqrt_k : Real.sqrt (k N : ℝ) = Real.exp (Real.log (k N : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hk_pos]
        congr 1; ring
      have hprod_eq : Real.sqrt (Real.exp 1 * (k N : ℝ)) *
          (Real.sqrt C * Real.exp (-t / torusRelaxationTime N + B * t / (2 * (N : ℝ) ^ (d + 2)))) =
          K_pref * Real.exp (-a * w / 2 + B * t / (2 * (N : ℝ) ^ (d + 2))) := by
        have ht_div : -t / torusRelaxationTime N = -(Real.log (k N : ℝ) + a * w) / 2 := by
          dsimp only [t]; rw [binSplitCutoffTime_def]; field_simp [hτ_pos.ne']; ring
        rw [Real.sqrt_mul (Real.exp_nonneg 1), hsqrt_k, ht_div]
        have hK_eq : Real.sqrt (Real.exp 1) * Real.sqrt C = K_pref :=
          (Real.sqrt_mul (Real.exp_nonneg 1) C).symm
        calc
          (Real.sqrt (Real.exp 1) * Real.exp (Real.log (k N : ℝ) / 2)) *
              (Real.sqrt C *
                Real.exp (-(Real.log (k N : ℝ) + a * w) / 2 + B * t / (2 * (N : ℝ) ^ (d + 2))))
            = (Real.sqrt (Real.exp 1) * Real.sqrt C) *
                (Real.exp (Real.log (k N : ℝ) / 2) *
                  Real.exp (-(Real.log (k N : ℝ) + a * w) / 2 + B * t / (2 * (N : ℝ) ^ (d + 2)))) :=
              by ring
          _ = K_pref * Real.exp (-a * w / 2 + B * t / (2 * (N : ℝ) ^ (d + 2))) := by
              rw [hK_eq, ← Real.exp_add]; congr 2; ring
      rw [hprod_eq] at htv_step
      have hB_Nd : B / 4 ≤ (N : ℝ) ^ d := by
        have h1 : B / 4 ≤ (N : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈B / 4⌉₊ ≤ N))
        exact h1.trans (by simpa using pow_le_pow_right₀ hN_ge1 hd)
      have hBt_le : B * t / (2 * (N : ℝ) ^ (d + 2)) ≤ (B / 32 + a / 8) * w := by
        have h1 : B * t / (2 * (N : ℝ) ^ (d + 2)) ≤
            (B / 32) * (Real.log (k N : ℝ) / (N : ℝ) ^ d + a * w / (N : ℝ) ^ d) := by
          dsimp only [t]
          rw [binSplitCutoffTime_def, pow_add]
          have hτ_div : torusRelaxationTime N / 2 ≤ (N : ℝ) ^ 2 / 16 := by linarith
          have hsum_pos : 0 ≤ Real.log (k N : ℝ) + a * w := by nlinarith
          calc
            B * ((torusRelaxationTime N / 2) * (Real.log (k N : ℝ) + a * w)) /
                (2 * ((N : ℝ) ^ d * (N : ℝ) ^ 2))
              ≤ B * (((N : ℝ) ^ 2 / 16) * (Real.log (k N : ℝ) + a * w)) /
                  (2 * ((N : ℝ) ^ d * (N : ℝ) ^ 2)) :=
                div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right hτ_div hsum_pos) hB.le) (by positivity)
            _ = (B / 32) * (Real.log (k N : ℝ) / (N : ℝ) ^ d + a * w / (N : ℝ) ^ d) := by
                field_simp [hN_rpos.ne']; ring
        have h2 : (B / 32) * (a * w / (N : ℝ) ^ d) ≤ (a / 8) * w := by
          rw [show (B / 32) * (a * w / (N : ℝ) ^ d) = (B / (32 * (N : ℝ) ^ d)) * (a * w) by ring]
          have hB32 : B / (32 * (N : ℝ) ^ d) ≤ 1 / 8 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith
          have := mul_le_mul_of_nonneg_right hB32 (by positivity : 0 ≤ a * w)
          linarith
        nlinarith [h1, h2, hlog_div_le_w]
      have hexp_le : -a * w / 2 + B * t / (2 * (N : ℝ) ^ (d + 2)) ≤ -3 * a / 8 + B / 32 := by
        have hcoef_neg : -3 * a / 8 + B / 32 ≤ 0 := by linarith
        nlinarith [hw_ge1, hBt_le, hcoef_neg]
      exact htv_step.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) hK_pos.le)
    have hbdd_ge : atTop.IsBoundedUnder (· ≥ ·) u :=
      ⟨0, eventually_map.mpr (hpt.mono fun _ h ↦ h.1)⟩
    exact limsup_le_of_le hbdd_ge.isCobounded_le (hpt.mono fun _ h ↦ h.2)

private lemma integral_var_sum_etaKernel_le_avgFluctuationL2Sq (d N : ℕ) [NeZero N] {t : ℝ}
    (ht : 0 ≤ t) (Bstar : Finset (Fin d → ZMod N)) :
    ∫ ω, ((∑ v ∈ Bstar, etaKernel d N t 0 v ω) -
        ∑ v ∈ Bstar, heatKernelMatrix (torusSrwRate d N) t 0 v) ^ 2 ∂avgEnvLaw d N ≤
      (1 / 4 : ℝ) * avgFluctuationL2Sq d N (Pi.single 0 1) t := by
  let ξ₀ : (Fin d → ZMod N) → ℝ := Pi.single 0 1
  have hξ₀ : IsProbDist ξ₀ := isProbDist_pi_single 0
  let Y : AvgEnv d N → ℝ := fun ω ↦ ∑ v ∈ Bstar, etaKernel d N t 0 v ω
  let πtB : ℝ := ∑ v ∈ Bstar, heatKernelMatrix (torusSrwRate d N) t 0 v
  have hY_eq_proc : ∀ ω, ∑ v ∈ Bstar, etaProcess d N ξ₀ t ω v = Y ω := fun ω ↦
    Finset.sum_congr rfl fun v _ ↦ by dsimp only [ξ₀]; rw [etaProcess_pi_single]
  have hY2_int : Integrable (fun ω ↦ (Y ω - πtB) ^ 2) (avgEnvLaw d N) := by
    dsimp only [Y]; simp_rw [etaKernel_def]
    exact integrable_comp_etaTransition d N
      (F := fun M ↦ ((∑ v ∈ Bstar, M 0 v) - πtB) ^ 2) (by fun_prop) 0 t
  have hpt_var : ∀ ω : AvgEnv d N,
      (Y ω - πtB) ^ 2 ≤ (1 / 4 : ℝ) * ∑ v : Fin d → ZMod N,
        torusUniform d N v *
          (etaProcess d N ξ₀ t ω v / torusUniform d N v -
            (ξ₀ ᵥ* heatKernelMatrix (torusSrwRate d N) t) v / torusUniform d N v) ^ 2 :=
    fun ω ↦ by
      let μω : (Fin d → ZMod N) → ℝ := etaProcess d N ξ₀ t ω
      let νt : (Fin d → ZMod N) → ℝ := ξ₀ ᵥ* heatKernelMatrix (torusSrwRate d N) t
      have hμω : IsProbDist μω := isProbDist_etaProcess d N hξ₀ t ω
      have hp_ν : ∀ v, νt v = heatKernelMatrix (torusSrwRate d N) t 0 v := fun v ↦ by
        dsimp only [νt, ξ₀, Matrix.vecMul, dotProduct]
        rw [Finset.sum_eq_single 0 (fun u _ hu ↦ by simp [hu])
          (fun h0 ↦ False.elim (h0 (Finset.mem_univ 0)))]; simp
      have hνt : IsProbDist νt :=
        ⟨fun v ↦ by
            rw [hp_ν v]; exact (isProbDist_heatKernelMatrix_torusSrwRate_row ht 0).nonneg v,
          by simp_rw [hp_ν]; exact (isProbDist_heatKernelMatrix_torusSrwRate_row ht 0).sum_eq_one⟩
      have hdiff_eq : Y ω - πtB = ∑ v ∈ Bstar, (μω v - νt v) := by
        rw [Finset.sum_sub_distrib, hY_eq_proc ω]
        exact congrArg (Y ω - ·) (Finset.sum_congr rfl fun v _ ↦ (hp_ν v).symm)
      have habs_tv : |Y ω - πtB| ≤ tvDistVec μω νt := by
        rw [hdiff_eq]
        exact abs_sum_sub_le_tvDistVec (hμω.sum_eq_one.trans hνt.sum_eq_one.symm) Bstar
      have htv_l1 : 2 * tvDistVec μω νt = ∑ v : Fin d → ZMod N,
          torusUniform d N v * |μω v / torusUniform d N v - νt v / torusUniform d N v| := by
        rw [tvDistVec_apply, ← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        have hπv := torusUniform_pos (d := d) (N := N) v
        have hrew : μω v - νt v =
            torusUniform d N v * (μω v / torusUniform d N v - νt v / torusUniform d N v) := by
          field_simp [hπv.ne']
        rw [hrew, abs_mul, abs_of_pos hπv]
      have hcs : (2 * tvDistVec μω νt) ^ 2 ≤ ∑ v : Fin d → ZMod N,
          torusUniform d N v * (μω v / torusUniform d N v - νt v / torusUniform d N v) ^ 2 := by
        rw [htv_l1]
        have hconv : ConvexOn ℝ Set.univ (fun u : ℝ ↦ u ^ 2) :=
          Even.convexOn_pow (by decide : Even 2)
        simpa [smul_eq_mul, sq_abs] using hconv.map_sum_le (t := Finset.univ)
          (p := fun v ↦ |μω v / torusUniform d N v - νt v / torusUniform d N v|)
          (fun v _ ↦ (torusUniform_pos v).le) (isProbDist_torusUniform d N).sum_eq_one
          (fun _ _ ↦ Set.mem_univ _)
      have hsq1 : (Y ω - πtB) ^ 2 ≤ (tvDistVec μω νt) ^ 2 := by
        rw [← sq_abs (Y ω - πtB)]
        exact pow_le_pow_left₀ (abs_nonneg _) habs_tv 2
      nlinarith
  have hint_v : ∀ v ∈ (Finset.univ : Finset (Fin d → ZMod N)),
      Integrable (fun ω ↦ torusUniform d N v *
        (etaProcess d N ξ₀ t ω v / torusUniform d N v -
          (ξ₀ ᵥ* heatKernelMatrix (torusSrwRate d N) t) v / torusUniform d N v) ^ 2)
        (avgEnvLaw d N) := fun v _ ↦ by
    simp_rw [etaProcess_def]
    exact (integrable_comp_etaTransition d N
      (F := fun M ↦ ((ξ₀ ᵥ* M) v / torusUniform d N v -
        (ξ₀ ᵥ* heatKernelMatrix (torusSrwRate d N) t) v / torusUniform d N v) ^ 2)
      (by simp only [Matrix.vecMul, dotProduct]; fun_prop) 0 t).const_mul _
  have hm := integral_mono hY2_int ((integrable_finsetSum Finset.univ hint_v).const_mul _) hpt_var
  rw [integral_const_mul, integral_finsetSum Finset.univ hint_v] at hm
  refine hm.trans_eq ?_
  rw [avgFluctuationL2Sq_def]
  congr 1
  exact Finset.sum_congr rfl fun v _ ↦ integral_const_mul _ _

private lemma binSplitTvDist_ge_of_gap (d N k : ℕ) [NeZero N] (hk : 1 ≤ k) {t ε' b_par c_par : ℝ}
    (ht : 0 ≤ t) (hε'_le : ε' ≤ 1 / 2) (hb_pos : 0 < b_par) (hc_gt_b : b_par < c_par)
    (hinv_b2 : 1 / b_par ^ 2 = ε' / 4)
    (hcb_ge : 1 - ε' / 4 ≤ (c_par - b_par) ^ 2 / ((c_par - b_par) ^ 2 + 1))
    (Bstar : Finset (Fin d → ZMod N))
    (hr_pos : 0 < (∑ v ∈ Bstar, heatKernelMatrix (torusSrwRate d N) t 0 v) -
      (∑ v ∈ Bstar, torusUniform d N v) - c_par / Real.sqrt (k : ℝ))
    (hfluct_ratio : ((1 / 4 : ℝ) * avgFluctuationL2Sq d N (Pi.single 0 1) t) /
      ((∑ v ∈ Bstar, heatKernelMatrix (torusSrwRate d N) t 0 v) -
        (∑ v ∈ Bstar, torusUniform d N v) - c_par / Real.sqrt (k : ℝ)) ^ 2 ≤ ε' / 4) :
    1 - ε' ≤ binSplitTvDist d N k t := by
  have hk_rpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hc_pos : 0 < c_par := lt_trans hb_pos hc_gt_b
  let πB : ℝ := ∑ v ∈ Bstar, torusUniform d N v
  let πtB : ℝ := ∑ v ∈ Bstar, heatKernelMatrix (torusSrwRate d N) t 0 v
  let r_gap : ℝ := πtB - πB - c_par / Real.sqrt (k : ℝ)
  have hπB_nn : 0 ≤ πB := Finset.sum_nonneg fun v _ ↦ (torusUniform_pos v).le
  have hπB_le1 : πB ≤ 1 := by
    rw [← (isProbDist_torusUniform d N).sum_eq_one]
    exact Finset.sum_le_univ_sum_of_nonneg fun v ↦ (torusUniform_pos v).le
  have hπtB_le1 : πtB ≤ 1 := by
    rw [← (isProbDist_heatKernelMatrix_torusSrwRate_row ht (0 : Fin d → ZMod N)).sum_eq_one]
    exact Finset.sum_le_univ_sum_of_nonneg fun v ↦
      (isProbDist_heatKernelMatrix_torusSrwRate_row ht (0 : Fin d → ZMod N)).nonneg v
  let p' : ℝ := πB + c_par / Real.sqrt (k : ℝ)
  have hp'_nn : 0 ≤ p' := by dsimp only [p']; positivity
  have hp'_le1 : p' ≤ 1 := by
    have : p' = πtB - r_gap := by dsimp only [p', r_gap]; ring
    linarith
  let r_thresh : ℝ := (k : ℝ) * πB + b_par * Real.sqrt (k : ℝ)
  let Astar : Finset (BinSplitConfig d N k) :=
    Finset.univ.filter fun ζ ↦ r_thresh ≤ ((∑ v ∈ Bstar, ζ.1 v : ℕ) : ℝ)
  let ξ₀ : (Fin d → ZMod N) → ℝ := Pi.single 0 1
  have hξ₀ : IsProbDist ξ₀ := isProbDist_pi_single 0
  have htv_event :
      (∫ ω, (∑ ζ ∈ Astar, multinomialDist d N k (etaProcess d N ξ₀ t ω) ζ) ∂avgEnvLaw d N) -
        (∑ ζ ∈ Astar, multinomialDist d N k (torusUniform d N) ζ) ≤
      binSplitTvDist d N k t := by
    let μt := multinomialDist d N k ξ₀ ᵥ* binSplitTransition d N k t
    let πk := multinomialDist d N k (torusUniform d N)
    have hμt_prob : IsProbDist μt :=
      (isStochasticMatrix_binSplitTransition d N k ht).vecMul_isProbDist
        (isProbDist_multinomialDist d N k hξ₀)
    have hπk_prob : IsProbDist πk :=
      isProbDist_multinomialDist d N k (isProbDist_torusUniform d N)
    have hev_le : ∑ ζ ∈ Astar, (μt ζ - πk ζ) ≤ tvDistVec μt πk :=
      (le_abs_self _).trans
        (abs_sum_sub_le_tvDistVec (hμt_prob.sum_eq_one.trans hπk_prob.sum_eq_one.symm) Astar)
    have hμt_sum : ∑ ζ ∈ Astar, μt ζ =
        ∫ ω, (∑ ζ ∈ Astar, multinomialDist d N k (etaProcess d N ξ₀ t ω) ζ) ∂avgEnvLaw d N := by
      simp_rw [μt, vecMul_multinomialDist_binSplitTransition d N k ξ₀ ht]
      refine (integral_finsetSum Astar fun ζ _ ↦ ?_).symm
      simp_rw [multinomialDist_def, etaProcess_def]
      exact integrable_comp_etaTransition d N
        (F := fun M ↦ ((Nat.factorial k : ℝ) /
          ∏ v : Fin d → ZMod N, (Nat.factorial (ζ.1 v) : ℝ)) *
            ∏ v : Fin d → ZMod N, (ξ₀ ᵥ* M) v ^ ζ.1 v)
        (by simp only [Matrix.vecMul, dotProduct]; fun_prop) 0 t
    rw [Finset.sum_sub_distrib, hμt_sum] at hev_le
    exact hev_le.trans (tvDistVec_le_binSplitTvDist d N k ht (isProbDist_multinomialDist d N k hξ₀))
  have hA_eq_tail : ∀ η : (Fin d → ZMod N) → ℝ, IsProbDist η →
      (∑ ζ ∈ Astar, multinomialDist d N k η ζ) =
        binomTailProb k (∑ v ∈ Bstar, η v) r_thresh := fun η hη ↦ by
    rw [Finset.sum_filter]
    exact sum_multinomialDist_tail_eq_binomTailProb hη Bstar r_thresh
  have hπ_tail_le : ∑ ζ ∈ Astar, multinomialDist d N k (torusUniform d N) ζ ≤ ε' / 4 := by
    rw [hA_eq_tail _ (isProbDist_torusUniform d N)]
    exact (binomTailProb_chebyshev_le hk hπB_nn hπB_le1 hb_pos).trans_eq hinv_b2
  let Y : AvgEnv d N → ℝ := fun ω ↦ ∑ v ∈ Bstar, etaKernel d N t 0 v ω
  have hY_eq_proc : ∀ ω, ∑ v ∈ Bstar, etaProcess d N ξ₀ t ω v = Y ω := fun ω ↦
    Finset.sum_congr rfl fun v _ ↦ by dsimp only [ξ₀]; rw [etaProcess_pi_single]
  have hY_meas : Measurable Y := by
    dsimp only [Y]; simp_rw [etaKernel_def]
    exact (Continuous.measurable (f := fun M : Matrix (Fin d → ZMod N) (Fin d → ZMod N) ℝ ↦
      ∑ v ∈ Bstar, M 0 v) (by fun_prop)).comp (measurable_etaTransition d N 0 t)
  have hY_int : Integrable Y (avgEnvLaw d N) := by
    dsimp only [Y]; simp_rw [etaKernel_def]
    exact integrable_comp_etaTransition d N (F := fun M ↦ ∑ v ∈ Bstar, M 0 v) (by fun_prop) 0 t
  have hY_mean : ∫ ω, Y ω ∂avgEnvLaw d N = πtB := by
    have hint_B : ∀ v ∈ Bstar, Integrable (fun ω ↦ etaKernel d N t 0 v ω) (avgEnvLaw d N) :=
      fun v _ ↦ by
        simp_rw [etaKernel_def]
        exact integrable_comp_etaTransition d N (F := fun M ↦ M 0 v) (by fun_prop) 0 t
    dsimp only [Y, πtB]
    rw [integral_finsetSum Bstar hint_B]
    exact Finset.sum_congr rfl fun v _ ↦ integral_etaKernel_eq_heatKernelMatrix d N ht 0 v
  have hY2_int : Integrable (fun ω ↦ (Y ω - πtB) ^ 2) (avgEnvLaw d N) := by
    dsimp only [Y]; simp_rw [etaKernel_def]
    exact integrable_comp_etaTransition d N
      (F := fun M ↦ ((∑ v ∈ Bstar, M 0 v) - πtB) ^ 2) (by fun_prop) 0 t
  let Ev : Set (AvgEnv d N) := {ω | πtB - r_gap ≤ Y ω}
  have hEv_meas : MeasurableSet Ev := measurableSet_le measurable_const hY_meas
  have hpt_dom : ∀ ω : AvgEnv d N,
      ((c_par - b_par) ^ 2 / ((c_par - b_par) ^ 2 + 1)) *
        Ev.indicator (1 : AvgEnv d N → ℝ) ω ≤
      ∑ ζ ∈ Astar, multinomialDist d N k (etaProcess d N ξ₀ t ω) ζ := fun ω ↦ by
    have hη_prob : IsProbDist (etaProcess d N ξ₀ t ω) := isProbDist_etaProcess d N hξ₀ t ω
    rw [hA_eq_tail _ hη_prob, hY_eq_proc ω]
    by_cases hω : ω ∈ Ev
    · rw [Set.indicator_of_mem hω, Pi.one_apply, mul_one]
      have hp'_le_Y : p' ≤ Y ω := by
        have : πtB - r_gap = p' := by dsimp only [p', r_gap]; ring
        exact this ▸ hω
      have hY_le1 : Y ω ≤ 1 := by
        rw [← hY_eq_proc ω, ← hη_prob.sum_eq_one]
        exact Finset.sum_le_univ_sum_of_nonneg hη_prob.nonneg
      have hmono_p := binomTailProb_mono_prob k hp'_nn hp'_le_Y hY_le1 r_thresh
      have hthresh_eq : r_thresh = (k : ℝ) * p' - (c_par - b_par) * Real.sqrt (k : ℝ) := by
        dsimp only [r_thresh, p']
        have hsq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt hk_rpos.le
        have hdiv : (k : ℝ) * (c_par / Real.sqrt (k : ℝ)) = c_par * Real.sqrt (k : ℝ) := by
          field_simp [(Real.sqrt_pos.mpr hk_rpos).ne']; linarith [hsq]
        linarith
      conv_lhs at hmono_p => rw [hthresh_eq]
      exact (binomTailProb_cantelli_ge hk hp'_nn hp'_le1 (sub_pos.mpr hc_gt_b)).trans hmono_p
    · rw [Set.indicator_of_notMem hω, mul_zero]
      have hY_nn : 0 ≤ Y ω := by
        rw [← hY_eq_proc ω]; exact Finset.sum_nonneg fun v _ ↦ hη_prob.nonneg v
      have hY_le1 : Y ω ≤ 1 := by
        rw [← hY_eq_proc ω, ← hη_prob.sum_eq_one]
        exact Finset.sum_le_univ_sum_of_nonneg hη_prob.nonneg
      exact binomTailProb_nonneg hY_nn hY_le1 r_thresh
  have hint_A : Integrable
      (fun ω ↦ ∑ ζ ∈ Astar, multinomialDist d N k (etaProcess d N ξ₀ t ω) ζ) (avgEnvLaw d N) :=
    integrable_finsetSum Astar fun ζ _ ↦ by
      simp_rw [multinomialDist_def, etaProcess_def]
      exact integrable_comp_etaTransition d N
        (F := fun M ↦ ((Nat.factorial k : ℝ) /
          ∏ v : Fin d → ZMod N, (Nat.factorial (ζ.1 v) : ℝ)) *
            ∏ v : Fin d → ZMod N, (ξ₀ ᵥ* M) v ^ ζ.1 v)
        (by simp only [Matrix.vecMul, dotProduct]; fun_prop) 0 t
  have hint_ind : Integrable
      (fun ω ↦ ((c_par - b_par) ^ 2 / ((c_par - b_par) ^ 2 + 1)) *
        Ev.indicator (1 : AvgEnv d N → ℝ) ω) (avgEnvLaw d N) :=
    ((integrable_const (1 : ℝ)).indicator hEv_meas).const_mul _
  have hexp_A_lb :
      ((c_par - b_par) ^ 2 / ((c_par - b_par) ^ 2 + 1)) * (avgEnvLaw d N).real Ev ≤
        ∫ ω, (∑ ζ ∈ Astar, multinomialDist d N k (etaProcess d N ξ₀ t ω) ζ) ∂avgEnvLaw d N := by
    have hm := integral_mono hint_ind hint_A hpt_dom
    rwa [integral_const_mul, integral_indicator_one hEv_meas] at hm
  let σ2 : ℝ := ∫ ω, (Y ω - πtB) ^ 2 ∂avgEnvLaw d N
  have hσ2_ratio : σ2 / r_gap ^ 2 ≤ ε' / 4 :=
    (div_le_div_of_nonneg_right
      (integral_var_sum_etaKernel_le_avgFluctuationL2Sq d N ht Bstar)
      (sq_nonneg r_gap)).trans hfluct_ratio
  have hcant_Ev : 1 - ε' / 4 ≤ (avgEnvLaw d N).real Ev := by
    have hc := measure_cantelli_ge (avgEnvLaw d N) hr_pos hY_meas hY_int hY2_int hY_mean
    have h1 : 1 - ε' / 4 ≤ 1 / (1 + σ2 / r_gap ^ 2) := by
      have hσ2_nn : 0 ≤ σ2 := integral_nonneg fun _ ↦ sq_nonneg _
      have hpos_den : 0 < 1 + σ2 / r_gap ^ 2 := by positivity
      rw [le_div_iff₀ hpos_den]
      have : (1 - ε' / 4) * (1 + σ2 / r_gap ^ 2) ≤ (1 - ε' / 4) * (1 + ε' / 4) :=
        mul_le_mul_of_nonneg_left (by linarith [hσ2_ratio]) (by linarith [hε'_le])
      nlinarith [sq_nonneg ε']
    exact h1.trans hc
  have hprod_lb : 1 - 3 * ε' / 4 ≤
      ((c_par - b_par) ^ 2 / ((c_par - b_par) ^ 2 + 1)) * (avgEnvLaw d N).real Ev := by
    have hε'_nn : 0 ≤ ε' := by
      have : 0 ≤ 1 / b_par ^ 2 := by positivity
      linarith [hinv_b2]
    have hm := mul_le_mul hcb_ge hcant_Ev (by linarith [hε'_le]) (by positivity)
    have hge : 1 - 3 * ε' / 4 ≤ (1 - ε' / 4) * (1 - ε' / 4) := by nlinarith [sq_nonneg ε', hε'_nn]
    exact hge.trans hm
  linarith [htv_event, hπ_tail_le, hexp_A_lb, hprod_lb]

/-- Total-variation cutoff lower bound for the $k$-particle binomial splitting process: for every
`1 ≤ d` and every particle-count sequence `k : ℕ → ℕ` with `k N → ∞` and
$\frac{\log k_N}{N^d \log N} \to 0$ as `N → ∞`,
$\lim_{a \to -\infty} \liminf_{N \to \infty} d_{N, k_N}(T_{N, k_N}(a)) = 1$. -/
theorem tendsto_liminf_binSplitTvDist_cutoff_lb {d : ℕ} (hd : 1 ≤ d) {k : ℕ → ℕ}
    (hk : Tendsto k atTop atTop)
    (hsub : Tendsto (fun N : ℕ ↦ Real.log (k N : ℝ) / ((N : ℝ) ^ d * Real.log (N : ℝ)))
      atTop (𝓝 0)) :
    Tendsto (fun a : ℝ ↦
      Filter.liminf (fun N : ℕ ↦
        binSplitTvDistSeq d N (k N) (binSplitCutoffTime d N (k N) a)) atTop)
      atBot (𝓝 1) := by
  obtain ⟨B, hB, _, _, C₂, hC₂, N₁, hN₁, hconc⟩ := exists_concentration_bounds hd
  rw [Metric.tendsto_nhds]
  intro ε hε
  let ε' : ℝ := min (ε / 2) (1 / 2)
  have hε'_pos : 0 < ε' := lt_min (half_pos hε) (by norm_num)
  have hε'_le_half : ε' ≤ 1 / 2 := min_le_right _ _
  have hε'_lt_ε : ε' < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  let b_par : ℝ := Real.sqrt (4 / ε')
  have hb_pos : 0 < b_par := Real.sqrt_pos.mpr (by positivity)
  have hinv_b2 : 1 / b_par ^ 2 = ε' / 4 := by
    dsimp only [b_par]; rw [Real.sq_sqrt (by positivity)]; field_simp
  let c_par : ℝ := b_par + Real.sqrt (4 / ε')
  have hc_gt_b : b_par < c_par := by dsimp only [c_par]; linarith
  have hc_pos : 0 < c_par := lt_trans hb_pos hc_gt_b
  have hcb_ge : 1 - ε' / 4 ≤ (c_par - b_par) ^ 2 / ((c_par - b_par) ^ 2 + 1) := by
    have hdiff : (c_par - b_par) ^ 2 = 4 / ε' := by
      dsimp only [c_par]; rw [add_sub_cancel_left, Real.sq_sqrt (by positivity)]
    rw [hdiff, le_div_iff₀ (by positivity)]
    have h1 : (1 - ε' / 4) * (4 / ε' + 1) = 4 / ε' - ε' / 4 := by
      field_simp [hε'_pos.ne']; ring
    linarith
  let a₀ : ℝ := min (-2) (-2 * Real.log (4 * c_par + 1))
  refine eventually_atBot.mpr ⟨a₀, fun a ha ↦ ?_⟩
  have ha_neg2 : a ≤ -2 := ha.trans (min_le_left _ _)
  have ha_log : a ≤ -2 * Real.log (4 * c_par + 1) := ha.trans (min_le_right _ _)
  have ha_lt0 : a < 0 := by linarith
  let u : ℕ → ℝ := fun N ↦ binSplitTvDistSeq d N (k N) (binSplitCutoffTime d N (k N) a)
  have hk_big : ∀ᶠ N in atTop, Nat.ceil (Real.exp (max (8 * Real.pi ^ 2) (-4 * a))) + 3 ≤ k N :=
    tendsto_atTop.mp hk _
  have hsub_small : ∀ᶠ N in atTop,
      |Real.log (k N : ℝ) / ((N : ℝ) ^ d * Real.log (N : ℝ))| < 16 / B := by
    simpa only [Real.dist_eq, sub_zero] using Metric.tendsto_nhds.mp hsub (16 / B) (by positivity)
  have hpt : ∀ᶠ N in atTop, 1 - ε' ≤ u N ∧ u N ≤ 1 := by
    filter_upwards [hk_big, hsub_small,
      eventually_ge_atTop (max (max N₁ (⌈-2 * a⌉₊ + 1)) (⌈16 * C₂ / ε'⌉₊ + 1))]
      with N hkN hsubN hNN
    have hN_N₁ : N₁ ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hNN
    have hN_a : ⌈-2 * a⌉₊ + 1 ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hNN
    have hN_C : ⌈16 * C₂ / ε'⌉₊ + 1 ≤ N := (le_max_right _ _).trans hNN
    have hN3 : 3 ≤ N := hN₁.trans hN_N₁
    have hpos : 0 < N := by omega
    have : NeZero N := ⟨Nat.ne_of_gt hpos⟩
    have hN_rpos : (0 : ℝ) < N := Nat.cast_pos.mpr hpos
    have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    have hk_ge1 : 1 ≤ k N := by omega
    have hk_rpos : (0 : ℝ) < k N := Nat.cast_pos.mpr (by omega)
    have hlog_k_ge : max (8 * Real.pi ^ 2) (-4 * a) ≤ Real.log (k N : ℝ) := by
      have hceil_le : ⌈Real.exp (max (8 * Real.pi ^ 2) (-4 * a))⌉₊ ≤ k N := by omega
      have h1 : Real.exp (max (8 * Real.pi ^ 2) (-4 * a)) ≤ (k N : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr hceil_le)
      exact (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) h1)
    have hlog_k_pos : 0 < Real.log (k N : ℝ) :=
      lt_of_lt_of_le (by positivity) ((le_max_left _ _).trans hlog_k_ge)
    let w : ℝ := binSplitCutoffWindow d N (k N)
    have hw_ge1 : 1 ≤ w := by
      dsimp only [w]; rw [binSplitCutoffWindow_def]; exact le_max_left _ _
    have hNd_ge_2a : -2 * a ≤ (N : ℝ) ^ d := by
      have h1 : -2 * a ≤ (N : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈-2 * a⌉₊ ≤ N))
      exact h1.trans (by simpa using pow_le_pow_right₀ hN_ge1 hd)
    have haw_le : (-a) * w ≤ (1 / 2 : ℝ) * Real.log (k N : ℝ) := by
      dsimp only [w]; rw [binSplitCutoffWindow_def]
      rcases max_choice 1 (Real.log (k N : ℝ) / (N : ℝ) ^ d) with hm | hm
      · rw [hm]; linarith [(le_max_right _ _).trans hlog_k_ge]
      · rw [hm, show (-a) * (Real.log (k N : ℝ) / (N : ℝ) ^ d) =
          ((-a) / (N : ℝ) ^ d) * Real.log (k N : ℝ) by ring]
        refine mul_le_mul_of_nonneg_right ?_ hlog_k_pos.le
        rw [div_le_div_iff₀ (pow_pos hN_rpos d) zero_lt_two]; linarith
    let t : ℝ := binSplitCutoffTime d N (k N) a
    have hτ_pos := torusRelaxationTime_pos (N := N) (by omega)
    have hτ_ge := sq_div_two_mul_pi_sq_le_torusRelaxationTime (N := N) (by omega)
    have hτ_le := torusRelaxationTime_le_sq_div_eight (N := N) (by omega)
    have ht_ge_N2 : (N : ℝ) ^ 2 ≤ t := by
      dsimp only [t]; rw [binSplitCutoffTime_def]
      have hsum_ge : 4 * Real.pi ^ 2 ≤ Real.log (k N : ℝ) + a * w := by
        linarith [(le_max_left _ _).trans hlog_k_ge, haw_le]
      calc
        (N : ℝ) ^ 2 = ((N : ℝ) ^ 2 / (2 * Real.pi ^ 2) / 2) * (4 * Real.pi ^ 2) := by
          field_simp [Real.pi_ne_zero]; ring
        _ ≤ (torusRelaxationTime N / 2) * (Real.log (k N : ℝ) + a * w) :=
          mul_le_mul (by linarith) hsum_ge (by positivity) (by positivity)
    have ht_nn : 0 ≤ t := (sq_nonneg _).trans ht_ge_N2
    dsimp only [u]
    rw [binSplitTvDistSeq_of_neZero]
    refine ⟨?_, binSplitTvDist_le_one d N (k N) ht_nn⟩
    obtain ⟨Bstar, hBstar⟩ := exists_finset_heatKernelMatrix_sub_torusUniform_ge hd hN3 ht_nn
    let πB : ℝ := ∑ v ∈ Bstar, torusUniform d N v
    let πtB : ℝ := ∑ v ∈ Bstar, heatKernelMatrix (torusSrwRate d N) t 0 v
    have hexp_t_rel : Real.exp (-t / torusRelaxationTime N) =
        Real.exp (-a * w / 2) / Real.sqrt (k N : ℝ) := by
      have ht_div : -t / torusRelaxationTime N = -a * w / 2 - Real.log (k N : ℝ) / 2 := by
        dsimp only [t]; rw [binSplitCutoffTime_def]; field_simp [hτ_pos.ne']; ring
      have hsqrt_k : Real.sqrt (k N : ℝ) = Real.exp (Real.log (k N : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hk_rpos]
        congr 1; ring
      rw [ht_div, sub_eq_add_neg, Real.exp_add, Real.exp_neg, ← hsqrt_k, ← div_eq_mul_inv]
    have hexp_gt_4c : 4 * c_par < Real.exp (-a * w / 2) := by
      have h1 : Real.log (4 * c_par + 1) ≤ -a / 2 := by linarith
      have h2 : -a / 2 ≤ -a * w / 2 := by nlinarith
      have h3 := Real.exp_le_exp.mpr (h1.trans h2)
      rw [Real.exp_log (by positivity)] at h3; linarith
    have hpit_lb : πB + Real.exp (-a * w / 2) / (2 * Real.sqrt (k N : ℝ)) ≤ πtB := by
      rw [hexp_t_rel] at hBstar
      have hhalf : 1 / 2 * (Real.exp (-a * w / 2) / Real.sqrt (k N : ℝ)) =
          Real.exp (-a * w / 2) / (2 * Real.sqrt (k N : ℝ)) := by ring
      dsimp only [πB, πtB]; linarith
    let r_gap : ℝ := πtB - πB - c_par / Real.sqrt (k N : ℝ)
    have hr_ge : Real.exp (-a * w / 2) / (4 * Real.sqrt (k N : ℝ)) ≤ r_gap := by
      have hsqrt_pos : 0 < Real.sqrt (k N : ℝ) := Real.sqrt_pos.mpr hk_rpos
      have h1 : c_par / Real.sqrt (k N : ℝ) ≤
          Real.exp (-a * w / 2) / (4 * Real.sqrt (k N : ℝ)) := by
        rw [div_le_div_iff₀ hsqrt_pos (by positivity)]; nlinarith
      have hsub_q : Real.exp (-a * w / 2) / (2 * Real.sqrt (k N : ℝ)) -
          Real.exp (-a * w / 2) / (4 * Real.sqrt (k N : ℝ)) =
          Real.exp (-a * w / 2) / (4 * Real.sqrt (k N : ℝ)) := by ring
      dsimp only [r_gap]; linarith
    have hr_pos : 0 < r_gap := lt_of_lt_of_le (by positivity) hr_ge
    have hfluct_ratio : ((1 / 4 : ℝ) * avgFluctuationL2Sq d N (Pi.single 0 1) t) / r_gap ^ 2 ≤
        ε' / 4 := by
      have hN2_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ hN_ge1
      have hNd2_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (d + 2) := one_le_pow₀ hN_ge1
      have ht_ge1 : 1 ≤ t := hN2_ge1.trans ht_ge_N2
      have hmin_d2 : min ((N : ℝ) ^ (d + 2)) (t ^ ((d : ℝ) / 2 + 1)) = (N : ℝ) ^ (d + 2) := by
        rw [rpow_half_add_one_eq_sqrt_pow_cutoff ht_nn d]
        have hN_le_sqrt : (N : ℝ) ≤ √t :=
          (Real.sqrt_sq hN_rpos.le).symm.trans_le (Real.sqrt_le_sqrt ht_ge_N2)
        exact min_eq_left (pow_le_pow_left₀ hN_rpos.le hN_le_sqrt (d + 2))
      have hconc_t := (hconc hN_N₁ ht_nn).2
      rw [min_eq_left ht_ge1, torusDirichletScale_def, hmin_d2, max_eq_left hNd2_ge1] at hconc_t
      have hexp2_rel : Real.exp (-2 * t / torusRelaxationTime N) =
          Real.exp (-a * w) / (k N : ℝ) := by
        have h1 : -2 * t / torusRelaxationTime N = (2 : ℕ) * (-t / torusRelaxationTime N) := by
          push_cast; ring
        rw [h1, Real.exp_nat_mul, hexp_t_rel, div_pow, Real.sq_sqrt hk_rpos.le,
          ← Real.exp_nat_mul]
        congr 2; push_cast; ring
      have hBt_le_logN : B * t / (N : ℝ) ^ (d + 2) ≤ Real.log (N : ℝ) := by
        have hlogN_pos : 0 < Real.log (N : ℝ) :=
          Real.log_pos (by exact_mod_cast (by omega : 1 < N))
        have h1 : B * t / (N : ℝ) ^ (d + 2) ≤ (B / 16) * (Real.log (k N : ℝ) / (N : ℝ) ^ d) := by
          dsimp only [t]; rw [binSplitCutoffTime_def, pow_add]
          have hsum_le_logk : Real.log (k N : ℝ) + a * w ≤ Real.log (k N : ℝ) := by
            have : a * w ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha_lt0.le (zero_le_one.trans hw_ge1)
            linarith
          have hsum_nn : 0 ≤ Real.log (k N : ℝ) + a * w := by
            linarith [(le_max_left _ _).trans hlog_k_ge, haw_le]
          have hτ_div : torusRelaxationTime N / 2 ≤ (N : ℝ) ^ 2 / 16 := by linarith
          calc
            B * ((torusRelaxationTime N / 2) * (Real.log (k N : ℝ) + a * w)) /
                ((N : ℝ) ^ d * (N : ℝ) ^ 2)
              ≤ B * (((N : ℝ) ^ 2 / 16) * Real.log (k N : ℝ)) / ((N : ℝ) ^ d * (N : ℝ) ^ 2) :=
                div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left
                    (mul_le_mul hτ_div hsum_le_logk hsum_nn (by positivity)) hB.le)
                  (by positivity)
            _ = (B / 16) * (Real.log (k N : ℝ) / (N : ℝ) ^ d) := by
                field_simp [hN_rpos.ne']
        have hsub_le := (le_abs_self _).trans hsubN.le
        have h2 : (B / 16) * (Real.log (k N : ℝ) / (N : ℝ) ^ d) ≤ Real.log (N : ℝ) := by
          have hm' := mul_le_mul_of_nonneg_left hsub_le
            (by positivity : 0 ≤ (B / 16) * Real.log (N : ℝ))
          have hl' : (B / 16) * Real.log (N : ℝ) *
              (Real.log (k N : ℝ) / ((N : ℝ) ^ d * Real.log (N : ℝ))) =
              (B / 16) * (Real.log (k N : ℝ) / (N : ℝ) ^ d) := by
            field_simp [hN_rpos.ne', hlogN_pos.ne']
          have hr' : (B / 16) * Real.log (N : ℝ) * (16 / B) = Real.log (N : ℝ) := by
            field_simp [hB.ne']
          linarith
        exact h1.trans h2
      have hfl_ub : (1 / 4 : ℝ) * avgFluctuationL2Sq d N (Pi.single 0 1) t ≤
          (C₂ / (4 * (N : ℝ))) * (Real.exp (-a * w) / (k N : ℝ)) := by
        have hexp_N : Real.exp (B * t / (N : ℝ) ^ (d + 2)) ≤ (N : ℝ) :=
          (Real.exp_le_exp.mpr hBt_le_logN).trans_eq (Real.exp_log hN_rpos)
        calc
          (1 / 4 : ℝ) * avgFluctuationL2Sq d N (Pi.single 0 1) t
            ≤ (1 / 4 : ℝ) * (C₂ * 1 * ((N : ℝ) ^ d * Real.exp (-2 * t / torusRelaxationTime N) /
                (N : ℝ) ^ (d + 2)) * Real.exp (B * t / (N : ℝ) ^ (d + 2))) :=
              mul_le_mul_of_nonneg_left hconc_t (by norm_num)
          _ ≤ (1 / 4 : ℝ) * (C₂ * 1 * ((N : ℝ) ^ d * (Real.exp (-a * w) / (k N : ℝ)) /
                (N : ℝ) ^ (d + 2)) * (N : ℝ)) := by
              rw [hexp2_rel]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hexp_N (by positivity)) (by norm_num)
          _ = (C₂ / (4 * (N : ℝ))) * (Real.exp (-a * w) / (k N : ℝ)) := by
              rw [pow_add]; field_simp [hN_rpos.ne', hk_rpos.ne']
      have hr2_lb : Real.exp (-a * w) / (16 * (k N : ℝ)) ≤ r_gap ^ 2 := by
        calc
          Real.exp (-a * w) / (16 * (k N : ℝ))
            = (Real.exp (-a * w / 2) / (4 * Real.sqrt (k N : ℝ))) ^ 2 := by
                rw [div_pow, mul_pow, Real.sq_sqrt hk_rpos.le, ← Real.exp_nat_mul]
                congr 1
                · congr 1; push_cast; ring
                · ring
          _ ≤ r_gap ^ 2 := pow_le_pow_left₀ (by positivity) hr_ge 2
      have hdiv1 : ((1 / 4 : ℝ) * avgFluctuationL2Sq d N (Pi.single 0 1) t) / r_gap ^ 2 ≤
          4 * C₂ / (N : ℝ) := by
        have hpos_ek : 0 < Real.exp (-a * w) / (16 * (k N : ℝ)) := by positivity
        calc
          ((1 / 4 : ℝ) * avgFluctuationL2Sq d N (Pi.single 0 1) t) / r_gap ^ 2
            ≤ ((C₂ / (4 * (N : ℝ))) * (Real.exp (-a * w) / (k N : ℝ))) /
                (Real.exp (-a * w) / (16 * (k N : ℝ))) :=
              (div_le_div_of_nonneg_right hfl_ub (sq_nonneg _)).trans
                (div_le_div_of_nonneg_left (by positivity) hpos_ek hr2_lb)
          _ = 4 * C₂ / (N : ℝ) := by
              field_simp [hN_rpos.ne', hk_rpos.ne', (Real.exp_pos (-a * w)).ne']; ring
      have hNC : 16 * C₂ / ε' ≤ (N : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈16 * C₂ / ε'⌉₊ ≤ N))
      refine hdiv1.trans ?_
      rw [div_le_div_iff₀ hN_rpos (by norm_num)]
      have hm := mul_le_mul_of_nonneg_left hNC hε'_pos.le
      rw [mul_div_cancel₀ _ hε'_pos.ne'] at hm
      linarith
    exact binSplitTvDist_ge_of_gap d N (k N) hk_ge1 ht_nn hε'_le_half hb_pos hc_gt_b hinv_b2
      hcb_ge Bstar hr_pos hfluct_ratio
  have hbdd_le : atTop.IsBoundedUnder (· ≤ ·) u :=
    ⟨1, eventually_map.mpr (hpt.mono fun _ h ↦ h.2)⟩
  have hbdd_ge : atTop.IsBoundedUnder (· ≥ ·) u :=
    ⟨1 - ε', eventually_map.mpr (hpt.mono fun _ h ↦ h.1)⟩
  have hliminf_ge : 1 - ε' ≤ Filter.liminf u atTop :=
    le_liminf_of_le hbdd_le.isCobounded_ge (hpt.mono fun _ h ↦ h.1)
  have hliminf_le : Filter.liminf u atTop ≤ 1 :=
    liminf_le_of_frequently_le ((hpt.mono fun _ h ↦ h.2).frequently) hbdd_ge
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Combined total-variation cutoff theorem for the $k$-particle binomial splitting process: for
`1 ≤ d` and any `k : ℕ → ℕ` with `k N → ∞` and $\frac{\log k_N}{N^d \log N} \to 0$ as `N → ∞`, the
$k_N$-particle binomial splitting process on $\mathbb{T}^d_N$ exhibits total-variation cutoff
around $\frac{1}{2} t_{\mathrm{rel}}^N \log k_N$ with window $w_k = \max(1, \frac{\log k}{N^d})$.
-/
theorem binSplit_cutoff {d : ℕ} (hd : 1 ≤ d) {k : ℕ → ℕ}
    (hk : Tendsto k atTop atTop)
    (hsub : Tendsto (fun N : ℕ ↦ Real.log (k N : ℝ) / ((N : ℝ) ^ d * Real.log (N : ℝ)))
      atTop (𝓝 0)) :
    Tendsto (fun a : ℝ ↦
      Filter.liminf (fun N : ℕ ↦
        binSplitTvDistSeq d N (k N) (binSplitCutoffTime d N (k N) a)) atTop)
      atBot (𝓝 1) ∧
    Tendsto (fun a : ℝ ↦
      Filter.limsup (fun N : ℕ ↦
        binSplitTvDistSeq d N (k N) (binSplitCutoffTime d N (k N) a)) atTop)
      atTop (𝓝 0) :=
  ⟨tendsto_liminf_binSplitTvDist_cutoff_lb hd hk hsub,
    tendsto_limsup_binSplitTvDist_cutoff_ub hd hk⟩

end Papers.arxiv_2311_14176
end
