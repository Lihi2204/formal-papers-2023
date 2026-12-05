module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toniann Pitassi, Morgan Shirley, and Adi
   Shraibman, "The Strength of Equality Oracles in Communication", lipics-itcs-2023-89, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2023.89. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2023_89.BinaryGamma2
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Foundations.Data.ENat.IInf
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma

/-!
# Characterizations of Nondeterministic Equality-Oracle Classes

This module formalizes Section 3.3 of Pitassi–Shirley–Shraibman (ITCS 2023):
- **Lemma 23**: $\log_2 \gamma_{2,B}(A) \le O(\mathrm{UP}^{\mathrm{EQcc}}(F)\cdot \log n)$ and
  $\log_2 \gamma_{2,B}^\infty(A) \le O(\mathrm{NP}^{\mathrm{EQcc}}(F)\cdot \log n)$,
- **Lemma 24**: $\mathrm{U\cdot EQ}^{cc}(F) = \lceil \log_2 \chi_1^B(F)\rceil + 1$ and
  $\exists\cdot\mathrm{EQ}^{cc}(F) = \lceil \log_2 C_1^B(F)\rceil + 1$,
- **Theorem 2**: full equivalence chain connecting `UP^{EQcc}`, `U·EQ^{cc}`, `χ₁ᴮ`, and `γ_{2,B}`
  (and the nondeterministic counterparts `NP^{EQcc}`, `∃·EQ^{cc}`, `C₁ᴮ`, `γ_{2,B}^∞`),
- **Corollary 3**: `ClassUPEQcc = ClassUEQcc` and `ClassNPEQcc = ClassExistsEQcc`.
-/

public section

namespace Papers.lipics_itcs_2023_89

open Cslib Cslib.Communication

section Lemma22

variable {X Y : Type*} [Fintype X] [Fintype Y]

private theorem rankLt_of_mem {K : ℕ} {α : Type*} (S : Fin K → Finset α) {x : α} {k : Fin K}
    (hx : x ∈ S k) (bound : ℕ)
    (hbound : by classical exact (Finset.univ.filter fun k' : Fin K => x ∈ S k').card ≤ bound) :
    by classical exact (Finset.univ.filter fun k' : Fin K => k' < k ∧ x ∈ S k').card < bound := by
  classical
  have hsub : (Finset.univ.filter fun k' : Fin K => k' < k ∧ x ∈ S k') ⊂
      (Finset.univ.filter fun k' : Fin K => x ∈ S k') := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun k' hk' => Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk').2.2⟩,
      fun heq => ?_⟩
    have hmem : k ∈ Finset.univ.filter (fun k' : Fin K => x ∈ S k') :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
    rw [← heq] at hmem
    exact lt_irrefl k (Finset.mem_filter.mp hmem).2.1
  exact lt_of_lt_of_le (Finset.card_lt_card hsub) hbound

private theorem rankInj_of_mem {K : ℕ} {α : Type*} (S : Fin K → Finset α) {x : α}
    {k₁ k₂ : Fin K} (h1 : x ∈ S k₁) (h2 : x ∈ S k₂)
    (hr : by classical exact
      (Finset.univ.filter fun k' : Fin K => k' < k₁ ∧ x ∈ S k').card =
      (Finset.univ.filter fun k' : Fin K => k' < k₂ ∧ x ∈ S k').card) :
    k₁ = k₂ := by
  classical
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · have hsub : (Finset.univ.filter fun k' : Fin K => k' < k₁ ∧ x ∈ S k') ⊂
        (Finset.univ.filter fun k' : Fin K => k' < k₂ ∧ x ∈ S k') := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun k' hk' => Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk').2.1.trans hlt,
            (Finset.mem_filter.mp hk').2.2⟩,
        fun heq => ?_⟩
      have hm : k₁ ∈ Finset.univ.filter (fun k' : Fin K => k' < k₂ ∧ x ∈ S k') :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, h1⟩
      rw [← heq] at hm
      exact lt_irrefl k₁ (Finset.mem_filter.mp hm).2.1
    exact absurd hr (ne_of_lt (Finset.card_lt_card hsub))
  · rfl
  · have hsub : (Finset.univ.filter fun k' : Fin K => k' < k₂ ∧ x ∈ S k') ⊂
        (Finset.univ.filter fun k' : Fin K => k' < k₁ ∧ x ∈ S k') := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun k' hk' => Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk').2.1.trans hgt,
            (Finset.mem_filter.mp hk').2.2⟩,
        fun heq => ?_⟩
      have hm : k₂ ∈ Finset.univ.filter (fun k' : Fin K => k' < k₁ ∧ x ∈ S k') :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, h2⟩
      rw [← heq] at hm
      exact lt_irrefl k₂ (Finset.mem_filter.mp hm).2.1
    exact absurd hr.symm (ne_of_lt (Finset.card_lt_card hsub))

/-- From any rectangle decomposition `(S, T)` of `M : X → Y → ℕ`, build `kx * ky` blocky matrices
whose integer sum is `M` (second half of Lemma 22). -/
theorem exists_blocky_sum_of_rectDecomp {M : X → Y → ℕ} {K : ℕ}
    {S : Fin K → Finset X} {T : Fin K → Finset Y} (hdec : IsRectDecomp M S T) :
    ∃ (B : Fin (rectRowLoad S * rectColLoad T) → X → Y → Bool),
      (∀ t, IsBlocky (B t)) ∧
        ∀ x y, (∑ t, (B t x y).toNat) = M x y := by
  classical
  set kx := rectRowLoad S
  set ky := rectColLoad T
  let rankX : X → Fin K → ℕ := fun x k =>
    (Finset.univ.filter fun k' : Fin K => k' < k ∧ x ∈ S k').card
  let rankY : Y → Fin K → ℕ := fun y k =>
    (Finset.univ.filter fun k' : Fin K => k' < k ∧ y ∈ T k').card
  have hrankX_lt {x : X} {k : Fin K} (hx : x ∈ S k) : rankX x k < kx :=
    rankLt_of_mem S hx kx (Finset.le_sup
      (f := fun x => (Finset.univ.filter fun k' : Fin K => x ∈ S k').card) (Finset.mem_univ x))
  have hrankY_lt {y : Y} {k : Fin K} (hy : y ∈ T k) : rankY y k < ky :=
    rankLt_of_mem T hy ky (Finset.le_sup
      (f := fun y => (Finset.univ.filter fun k' : Fin K => y ∈ T k').card) (Finset.mem_univ y))
  have hrankX_inj {x : X} {k₁ k₂ : Fin K} (h1 : x ∈ S k₁) (h2 : x ∈ S k₂)
      (hr : rankX x k₁ = rankX x k₂) : k₁ = k₂ :=
    rankInj_of_mem S h1 h2 hr
  have hrankY_inj {y : Y} {k₁ k₂ : Fin K} (h1 : y ∈ T k₁) (h2 : y ∈ T k₂)
      (hr : rankY y k₁ = rankY y k₂) : k₁ = k₂ :=
    rankInj_of_mem T h1 h2 hr
  let e := (finProdFinEquiv (m := kx) (n := ky)).symm
  let B : Fin (kx * ky) → X → Y → Bool := fun t x y =>
    decide (∃ k : Fin K, x ∈ S k ∧ y ∈ T k ∧ rankX x k = (e t).1.1 ∧ rankY y k = (e t).2.1)
  refine ⟨B, fun t => ?_, fun x y => ?_⟩
  · rw [isBlocky_iff_difunctional]
    intro x x' y y' h1 h2 h3
    simp only [B, decide_eq_true_eq] at h1 h2 h3 ⊢
    obtain ⟨k₁, hx1, hy1, hrx1, hry1⟩ := h1
    obtain ⟨k₂, hx2, hy'2, hrx2, hry'2⟩ := h2
    obtain ⟨k₃, hx'3, hy'3, hrx'3, hry'3⟩ := h3
    have h12 : k₁ = k₂ := hrankX_inj hx1 hx2 (hrx1.trans hrx2.symm)
    have h23 : k₂ = k₃ := hrankY_inj hy'2 hy'3 (hry'2.trans hry'3.symm)
    subst h12 h23
    exact ⟨k₁, hx'3, hy1, hrx'3, hry1⟩
  · rw [← hdec x y]
    have hL : (∑ t : Fin (kx * ky), (B t x y).toNat) =
        (Finset.univ.filter fun p : Fin kx × Fin ky =>
          ∃ k : Fin K, x ∈ S k ∧ y ∈ T k ∧ rankX x k = p.1.1 ∧ rankY y k = p.2.1).card := by
      rw [Finset.card_filter]
      refine Fintype.sum_equiv e _ _ fun t => ?_
      by_cases hp : ∃ k : Fin K, x ∈ S k ∧ y ∈ T k ∧
          rankX x k = (e t).1.1 ∧ rankY y k = (e t).2.1 <;> simp [B, hp]
    have hR : (∑ k : Fin K, if x ∈ S k ∧ y ∈ T k then 1 else 0) =
        (Finset.univ.filter fun k : Fin K => x ∈ S k ∧ y ∈ T k).card := by
      rw [Finset.card_filter]
    rw [hL, hR]
    symm
    refine Finset.card_bij
      (fun k hk =>
        (⟨rankX x k, hrankX_lt (Finset.mem_filter.mp hk).2.1⟩,
          ⟨rankY y k, hrankY_lt (Finset.mem_filter.mp hk).2.2⟩))
      (fun k hk => by
        obtain ⟨hx, hy⟩ := (Finset.mem_filter.mp hk).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, hx, hy, rfl, rfl⟩)
      (fun k₁ h1 k₂ h2 heq => by
        have hrx : rankX x k₁ = rankX x k₂ := congrArg (fun p => p.1.1) heq
        exact hrankX_inj (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1 hrx)
      (fun p hp => by
        obtain ⟨k, hx, hy, hrx, hry⟩ := (Finset.mem_filter.mp hp).2
        refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, hy⟩, ?_⟩
        exact Prod.ext (Fin.ext hrx) (Fin.ext hry))

/-- **Lemma 22 (part 1, lower bound)**: `gamma2B A ≤ χ₁ᴮ(A)`. -/
theorem lemma22_gamma2B_le_blockyPartitionNum (A : X → Y → Bool) :
    gamma2B (toNatMat A) ≤ ((blockyPartitionNum A).toNat : ℝ) := by
  obtain ⟨r, B, hpart, hr⟩ := exists_blockyPartitionNum A
  have hr_nat : (blockyPartitionNum A).toNat = r := by rw [← hr]; rfl
  rw [hr_nat]
  obtain ⟨K, S, T, hdec, hrl, hcl⟩ := exists_rectDecomp_fin_sum
    (fun i : Fin r => toNatMat (B i)) (r := 1) (c := 1)
    (fun i => exists_rectDecomp_le_one_of_isBlocky (hpart.1 i))
  have hdecA : IsRectDecomp (toNatMat A) S T := fun x y => (hdec x y).trans (hpart.2 x y)
  have hsq : gamma2BSq (toNatMat A) ≤ r * r :=
    (gamma2BSq_le_of_rectDecomp hdecA).trans (by simpa using Nat.mul_le_mul hrl hcl)
  calc gamma2B (toNatMat A)
      = Real.sqrt (gamma2BSq (toNatMat A) : ℝ) := gamma2B_eq_sqrt (toNatMat A)
    _ ≤ Real.sqrt ((r : ℝ) * r) := by refine Real.sqrt_le_sqrt ?_; exact_mod_cast hsq
    _ = (r : ℝ) := Real.sqrt_mul_self (Nat.cast_nonneg _)

/-- **Lemma 22 (part 1, upper bound)**: `χ₁ᴮ(A) ≤ (gamma2B A)^2`. -/
theorem lemma22_blockyPartitionNum_le_gamma2B_sq (A : X → Y → Bool) :
    ((blockyPartitionNum A).toNat : ℝ) ≤ (gamma2B (toNatMat A)) ^ 2 := by
  classical
  obtain ⟨K, U, V, hfac, hopt⟩ := exists_optimal_factorization (toNatMat A)
  let S : Fin K → Finset X := fun k => Finset.univ.filter fun x => U x k = true
  let T : Fin K → Finset Y := fun k => Finset.univ.filter fun y => V y k = true
  obtain ⟨hdec, hr, hc⟩ := isRectDecomp_of_factorization hfac
  obtain ⟨B, hB, hsum⟩ := exists_blocky_sum_of_rectDecomp hdec
  have hpart : IsBlockyPartition A B := ⟨hB, hsum⟩
  have hle : blockyPartitionNum A ≤ (rectRowLoad S * rectColLoad T : ℕ) :=
    blockyPartitionNum_le_iff.mpr ⟨B, hpart⟩
  have htoNat : (blockyPartitionNum A).toNat ≤ gamma2BSq (toNatMat A) := by
    have hlt := blockyPartitionNum_lt_top A
    obtain ⟨r, hr_eq⟩ := ENat.ne_top_iff_exists.mp hlt.ne
    rw [← hr_eq] at hle ⊢
    have hnat : r ≤ rectRowLoad S * rectColLoad T := by exact_mod_cast hle
    dsimp only [S, T] at hnat
    simpa [hr, hc, hopt] using hnat
  rw [gamma2B_sq]
  exact_mod_cast htoNat

/-- **Lemma 22 (part 2, lower bound)**: `gamma2BInf A ≤ C₁ᴮ(A)`. -/
theorem lemma22_gamma2BInf_le_blockyCoverNum (A : X → Y → Bool) :
    gamma2BInf A ≤ ((blockyCoverNum A).toNat : ℝ) := by
  obtain ⟨r, B, hcov, hr⟩ := exists_blockyCoverNum A
  have hr_nat : (blockyCoverNum A).toNat = r := by rw [← hr]; rfl
  rw [hr_nat]
  let A' : X → Y → ℕ := fun x y => ∑ i : Fin r, (B i x y).toNat
  have happrox : IsInfApprox A A' := by
    intro x y
    constructor
    · intro hAf
      refine Finset.sum_eq_zero fun i _ => ?_
      have hBi : B i x y = false := Bool.eq_false_iff.mpr fun ht => by
        have := (hcov.2 x y).mpr ⟨i, ht⟩; simp [hAf] at this
      simp [hBi]
    · intro hAt
      obtain ⟨i, hi⟩ := (hcov.2 x y).mp hAt
      have hle := Finset.single_le_sum (f := fun j : Fin r => (B j x y).toNat)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      simpa [hi] using hle
  obtain ⟨K, S, T, hdec, hrl, hcl⟩ := exists_rectDecomp_fin_sum
    (fun i : Fin r => toNatMat (B i)) (r := 1) (c := 1)
    (fun i => exists_rectDecomp_le_one_of_isBlocky (hcov.1 i))
  have hsq : gamma2BInfSq A ≤ r * r :=
    (gamma2BInfSq_le_of_approx happrox).trans
      ((gamma2BSq_le_of_rectDecomp hdec).trans (by simpa using Nat.mul_le_mul hrl hcl))
  calc gamma2BInf A
      = Real.sqrt (gamma2BInfSq A : ℝ) := gamma2BInf_eq_sqrt A
    _ ≤ Real.sqrt ((r : ℝ) * r) := by refine Real.sqrt_le_sqrt ?_; exact_mod_cast hsq
    _ = (r : ℝ) := Real.sqrt_mul_self (Nat.cast_nonneg _)

/-- **Lemma 22 (part 2, upper bound)**: `C₁ᴮ(A) ≤ (gamma2BInf A)^2`. -/
theorem lemma22_blockyCoverNum_le_gamma2BInf_sq (A : X → Y → Bool) :
    ((blockyCoverNum A).toNat : ℝ) ≤ (gamma2BInf A) ^ 2 := by
  classical
  obtain ⟨A', happrox, hopt_inf⟩ := exists_optimal_infApprox A
  obtain ⟨K, U, V, hfac, hopt⟩ := exists_optimal_factorization A'
  let S : Fin K → Finset X := fun k => Finset.univ.filter fun x => U x k = true
  let T : Fin K → Finset Y := fun k => Finset.univ.filter fun y => V y k = true
  obtain ⟨hdec, hr, hc⟩ := isRectDecomp_of_factorization hfac
  obtain ⟨B, hB, hsum⟩ := exists_blocky_sum_of_rectDecomp hdec
  have hcov : IsBlockyCover A B := by
    refine ⟨hB, fun x y => ?_⟩
    constructor
    · intro hAt
      have h1 : 1 ≤ ∑ t, (B t x y).toNat := by
        rw [hsum x y]; exact (happrox x y).2 hAt
      by_contra hn
      push Not at hn
      have hz : ∑ t, (B t x y).toNat = 0 :=
        Finset.sum_eq_zero fun t _ => by rw [Bool.eq_false_iff.mpr (hn t)]; rfl
      omega
    · rintro ⟨t, ht⟩
      by_contra hAf
      have h0 : ∑ t', (B t' x y).toNat = 0 := by
        rw [hsum x y]; exact (happrox x y).1 (Bool.eq_false_iff.mpr hAf)
      have hle := Finset.single_le_sum (f := fun t' => (B t' x y).toNat)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
      rw [h0, ht, Bool.toNat_true] at hle
      omega
  have hle : blockyCoverNum A ≤ (rectRowLoad S * rectColLoad T : ℕ) :=
    blockyCoverNum_le_iff.mpr ⟨B, hcov⟩
  have htoNat : (blockyCoverNum A).toNat ≤ gamma2BInfSq A := by
    have hlt := blockyCoverNum_lt_top A
    obtain ⟨r, hr_eq⟩ := ENat.ne_top_iff_exists.mp hlt.ne
    rw [← hr_eq] at hle ⊢
    have hnat : r ≤ rectRowLoad S * rectColLoad T := by exact_mod_cast hle
    dsimp only [S, T] at hnat
    simpa [hr, hc, hopt, hopt_inf] using hnat
  rw [gamma2BInf_sq]
  exact_mod_cast htoNat

end Lemma22

section Lemmas23And24AndTheorem2

/-- Every leaf reachability matrix of an `EqProtocol` of depth `≤ d` on `BitString n × BitString n`
has a symmetric rectangle decomposition with row load and column load both at most `(n + 1) ^ d`.
-/
private theorem exists_rectDecomp_leafReach {n : ℕ}
    (p : EqProtocol (BitString n) (BitString n) Bool)
    (i : Fin p.leafCount) :
    ∃ (K : ℕ) (S : Fin K → Finset (BitString n)) (T : Fin K → Finset (BitString n)),
      IsRectDecomp (toNatMat (p.leafReach i)) S T ∧
        rectRowLoad S ≤ (n + 1) ^ p.depth ∧ rectColLoad T ≤ (n + 1) ^ p.depth := by
  classical
  obtain ⟨l, B, pos, hl, hB, hiff⟩ := p.exists_leafReach_eq_prod_blocky i
  have hclog_le : Nat.clog 2 (min (Fintype.card (BitString n)) (Fintype.card (BitString n)) + 1) ≤
      n + 1 := by
    rw [min_self, BitString.card]
    refine Nat.clog_le_of_le_pow ?_
    have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    rw [pow_succ]; omega
  suffices hgen : ∀ (l : ℕ) (B : Fin l → BitString n → BitString n → Bool) (pos : Fin l → Bool),
      (∀ k, IsBlocky (B k)) →
      ∃ (K : ℕ) (S : Fin K → Finset (BitString n)) (T : Fin K → Finset (BitString n)),
        IsRectDecomp (toNatMat fun x y => by classical exact decide (∀ k, B k x y = pos k)) S T ∧
          rectRowLoad S ≤ (n + 1) ^ l ∧ rectColLoad T ≤ (n + 1) ^ l by
    obtain ⟨K, S, T, hdec, hr, hc⟩ := hgen l B pos hB
    have heq : (fun x y => toNatMat (p.leafReach i) x y) =
        (fun x y => toNatMat (fun x y => by classical exact decide (∀ k, B k x y =
          pos k)) x y) := by
      ext x y
      classical
      simp only [toNatMat_apply]
      congr 1
      rw [Bool.eq_iff_iff, decide_eq_true_iff]
      exact hiff x y
    have hpow : (n + 1) ^ l ≤ (n + 1) ^ p.depth := Nat.pow_le_pow_right (by omega) hl
    refine ⟨K, S, T, fun x y => ?_, hr.trans hpow, hc.trans hpow⟩
    have hxy := congrArg (fun f => f x y) heq
    dsimp only at hxy
    rw [hxy]
    exact hdec x y
  intro l
  induction l with
  | zero =>
      intro B pos _
      refine ⟨1, fun _ => Finset.univ, fun _ => Finset.univ, fun x y => ?_, ?_, ?_⟩
      · classical
        have ht : (∀ k : Fin 0, B k x y = pos k) := fun k => k.elim0
        simp [toNatMat_apply]
      · refine Finset.sup_le fun x _ => by simp
      · refine Finset.sup_le fun y _ => by simp
  | succ l ih =>
      intro B pos hB
      obtain ⟨K₁, S₁, T₁, hd1, hr1, hc1⟩ := ih (fun k => B k.succ) (fun k => pos k.succ)
        (fun k => hB k.succ)
      have hfactor : ∃ (K₀ : ℕ) (S₀ : Fin K₀ → Finset (BitString n))
          (T₀ : Fin K₀ → Finset (BitString n)),
          IsRectDecomp (toNatMat fun x y => decide (B 0 x y = pos 0)) S₀ T₀ ∧
            rectRowLoad S₀ ≤ n + 1 ∧ rectColLoad T₀ ≤ n + 1 := by
        cases hpos0 : pos 0
        · obtain ⟨K₀, S₀, T₀, hd0, hr0, hc0⟩ := exists_rectDecomp_not_blocky (hB 0)
          refine ⟨K₀, S₀, T₀, fun x y => ?_, hr0.trans hclog_le, hc0.trans hclog_le⟩
          have heq : (toNatMat fun x y => decide (B 0 x y = false)) x y =
              (toNatMat fun x y => !B 0 x y) x y := by
            cases B 0 x y <;> rfl
          rw [heq]; exact hd0 x y
        · obtain ⟨K₀, S₀, T₀, hd0, hr0, hc0⟩ := exists_rectDecomp_le_one_of_isBlocky (hB 0)
          refine ⟨K₀, S₀, T₀, fun x y => ?_, hr0.trans (by omega), hc0.trans (by omega)⟩
          have heq : (toNatMat fun x y => decide (B 0 x y = true)) x y = toNatMat (B 0) x y := by
            cases B 0 x y <;> rfl
          rw [heq]; exact hd0 x y
      obtain ⟨K₀, S₀, T₀, hd0, hr0, hc0⟩ := hfactor
      obtain ⟨hprod, hrp, hcp⟩ := isRectDecomp_mul hd0 hd1
      refine ⟨K₀ * K₁, _, _, fun x y => ?_,
        hrp.trans ((Nat.mul_le_mul hr0 hr1).trans_eq (pow_succ' (n + 1) l).symm),
        hcp.trans ((Nat.mul_le_mul hc0 hc1).trans_eq (pow_succ' (n + 1) l).symm)⟩
      rw [hprod x y]
      classical
      simp only [toNatMat_apply]
      by_cases h0 : B 0 x y = pos 0 <;> by_cases hrest : ∀ k : Fin l, B k.succ x y = pos k.succ
      · have hall : ∀ k : Fin (l + 1), B k x y = pos k := Fin.cases h0 hrest
        simp [h0, hrest, hall]
      · have hnall : ¬∀ k : Fin (l + 1), B k x y = pos k := fun h => hrest fun k => h k.succ
        simp [h0, hrest, hnall]
      · have hnall : ¬∀ k : Fin (l + 1), B k x y = pos k := fun h => h0 (h 0)
        simp [h0, hrest, hnall]
      · have hnall : ¬∀ k : Fin (l + 1), B k x y = pos k := fun h => h0 (h 0)
        simp [h0, hrest, hnall]

/-- Core leaf-summation bound for Lemma 23: any `NondetEqProtocol` `π` on `BitString n` yields an
integer matrix `A'` equal to the sum of accepting leaf reachability matrices with
`gamma2B A' ≤ (2 * (n + 1)) ^ π.cost`; `A' = toNatMat π.run` if `π.IsUnambiguous`, and
`IsInfApprox π.run A'` always. -/
private theorem gamma2B_nondetEqProtocol_bound {n : ℕ}
    (π : NondetEqProtocol (BitString n) (BitString n)) :
    let Acc := Σ w : BitString π.witnessBits,
      {i : Fin (π.trees w).leafCount // (π.trees w).leafOutput i = true}
    let A' : BitString n → BitString n → ℕ :=
      fun x y => ∑ p : Acc, ((π.trees p.1).leafReach p.2.1 x y).toNat
    gamma2BSq A' ≤ ((2 * (n + 1)) ^ π.cost) ^ 2 ∧
      IsInfApprox π.run A' ∧
      (π.IsUnambiguous → A' = toNatMat π.run) := by
  classical
  dsimp only
  set Acc := Σ w : BitString π.witnessBits,
    {i : Fin (π.trees w).leafCount // (π.trees w).leafOutput i = true}
  set A' : BitString n → BitString n → ℕ :=
    fun x y => ∑ p : Acc, ((π.trees p.1).leafReach p.2.1 x y).toNat
  have hcard_acc : Fintype.card Acc ≤ 2 ^ π.cost := by
    rw [Fintype.card_sigma]
    calc ∑ w : BitString π.witnessBits,
            Fintype.card {i : Fin (π.trees w).leafCount // (π.trees w).leafOutput i = true}
        ≤ ∑ _w : BitString π.witnessBits, 2 ^ π.depthBound := by
          refine Finset.sum_le_sum fun w _ => ?_
          calc Fintype.card {i : Fin (π.trees w).leafCount // (π.trees w).leafOutput i = true}
              ≤ Fintype.card (Fin (π.trees w).leafCount) := Fintype.card_subtype_le _
            _ = (π.trees w).leafCount := Fintype.card_fin _
            _ ≤ 2 ^ (π.trees w).depth := (π.trees w).leafCount_le_two_pow_depth
            _ ≤ 2 ^ π.depthBound := Nat.pow_le_pow_right (by omega) (π.depth_le w)
      _ = 2 ^ π.witnessBits * 2 ^ π.depthBound := by simp
      _ = 2 ^ π.cost := (pow_add 2 π.witnessBits π.depthBound).symm
  have hleaf (p : Acc) : ∃ (K : ℕ) (S : Fin K → Finset (BitString n))
      (T : Fin K → Finset (BitString n)),
      IsRectDecomp (toNatMat ((π.trees p.1).leafReach p.2.1)) S T ∧
        rectRowLoad S ≤ (n + 1) ^ π.depthBound ∧ rectColLoad T ≤ (n + 1) ^ π.depthBound := by
    obtain ⟨K, S, T, hd, hr, hc⟩ := exists_rectDecomp_leafReach (π.trees p.1) p.2.1
    have hpow := Nat.pow_le_pow_right (by omega : 1 ≤ n + 1) (π.depth_le p.1)
    exact ⟨K, S, T, hd, hr.trans hpow, hc.trans hpow⟩
  obtain ⟨K, S, T, hdec, hr, hc⟩ := exists_rectDecomp_fin_sum
    (fun p : Acc => toNatMat ((π.trees p.1).leafReach p.2.1)) hleaf
  have hload_le : Fintype.card Acc * (n + 1) ^ π.depthBound ≤ (2 * (n + 1)) ^ π.cost := by
    calc Fintype.card Acc * (n + 1) ^ π.depthBound
        ≤ 2 ^ π.cost * (n + 1) ^ π.cost :=
          Nat.mul_le_mul hcard_acc (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _))
      _ = (2 * (n + 1)) ^ π.cost := (Nat.mul_pow 2 (n + 1) π.cost).symm
  have hsq : gamma2BSq A' ≤ ((2 * (n + 1)) ^ π.cost) ^ 2 := by
    rw [sq]
    exact (gamma2BSq_le_of_rectDecomp hdec).trans
      (Nat.mul_le_mul (hr.trans hload_le) (hc.trans hload_le))
  have hinner (w : BitString π.witnessBits) (x y : BitString n) :
      (∑ i : {i : Fin (π.trees w).leafCount // (π.trees w).leafOutput i = true},
        ((π.trees w).leafReach i.1 x y).toNat) = ((π.trees w).run x y).toNat := by
    rw [(π.trees w).run_eq_leafOutput_leaf x y]
    cases hout : (π.trees w).leafOutput ((π.trees w).leaf x y)
    · simp only [Bool.toNat_false]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hne : (π.trees w).leaf x y ≠ i.1 := fun h => by
        rw [h, i.2] at hout; simp at hout
      have hf : (π.trees w).leafReach i.1 x y = false :=
        Bool.eq_false_iff.mpr fun ht => hne (((π.trees w).leafReach_eq_true_iff i.1 x y).mp ht)
      simp [hf]
    · simp only [Bool.toNat_true]
      let i₀ : {i : Fin (π.trees w).leafCount // (π.trees w).leafOutput i = true} :=
        ⟨(π.trees w).leaf x y, hout⟩
      rw [Finset.sum_eq_single i₀]
      · have ht : (π.trees w).leafReach i₀.1 x y = true :=
          ((π.trees w).leafReach_eq_true_iff i₀.1 x y).mpr rfl
        simp [ht]
      · intro i _ hne
        have hf : (π.trees w).leafReach i.1 x y = false :=
          Bool.eq_false_iff.mpr fun ht => hne (Subtype.ext
            (((π.trees w).leafReach_eq_true_iff i.1 x y).mp ht).symm)
        simp [hf]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hA'_eq (x y : BitString n) :
      A' x y = ∑ w : BitString π.witnessBits, ((π.trees w).run x y).toNat := by
    change (∑ p : Acc, ((π.trees p.1).leafReach p.2.1 x y).toNat) =
      ∑ w : BitString π.witnessBits, ((π.trees w).run x y).toNat
    rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun w _ => hinner w x y
  refine ⟨hsq, ?_, ?_⟩
  · intro x y
    rw [hA'_eq x y]
    constructor
    · intro hrf
      refine Finset.sum_eq_zero fun w _ => ?_
      have hwf : (π.trees w).run x y = false := Bool.eq_false_iff.mpr fun ht => by
        have := (π.run_eq_true_iff x y).mpr ⟨w, ht⟩; simp [hrf] at this
      simp [hwf]
    · intro hrt
      obtain ⟨w, hw⟩ := (π.run_eq_true_iff x y).mp hrt
      have hle := Finset.single_le_sum (f := fun w' => ((π.trees w').run x y).toNat)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ w)
      simpa [hw] using hle
  · intro hunamb
    ext x y
    rw [hA'_eq x y, toNatMat_apply]
    cases hr : π.run x y
    · simp only [Bool.toNat_false]
      refine Finset.sum_eq_zero fun w _ => ?_
      have hwf : (π.trees w).run x y = false := Bool.eq_false_iff.mpr fun ht => by
        have := (π.run_eq_true_iff x y).mpr ⟨w, ht⟩; simp [hr] at this
      simp [hwf]
    · simp only [Bool.toNat_true]
      obtain ⟨w₀, hw₀⟩ := (π.run_eq_true_iff x y).mp hr
      rw [Finset.sum_eq_single w₀]
      · simp [hw₀]
      · intro w _ hne
        have hwf : (π.trees w).run x y = false := Bool.eq_false_iff.mpr fun ht =>
          hne (hunamb w w₀ x y ht hw₀)
        simp [hwf]
      · intro h; exact absurd (Finset.mem_univ _) h

/-- **Lemma 23 (part 1, multiplicative form)**: if `upEqComplexity F ≤ c`, then
`gamma2B (toNatMat F) ≤ (2 * (n + 1)) ^ c`. -/
theorem lemma23_gamma2B_le_of_upEqComplexity {n c : ℕ}
    {F : BitString n → BitString n → Bool} (h : upEqComplexity F ≤ c) :
    gamma2B (toNatMat F) ≤ ((2 * (n + 1) : ℝ)) ^ c := by
  obtain ⟨π, ⟨hunamb, hrun⟩, hcost⟩ :=
    (ENat.iInf_subtype_natCast_le_natCast_iff (d := NondetEqProtocol.cost)).mp h
  obtain ⟨hsq, _, heq⟩ := gamma2B_nondetEqProtocol_bound π
  rw [heq hunamb, hrun] at hsq
  have hle : gamma2BSq (toNatMat F) ≤ ((2 * (n + 1)) ^ c) ^ 2 :=
    hsq.trans (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by omega) hcost) 2)
  calc gamma2B (toNatMat F)
      = Real.sqrt (gamma2BSq (toNatMat F) : ℝ) := gamma2B_eq_sqrt (toNatMat F)
    _ ≤ Real.sqrt ((((2 * (n + 1) : ℝ)) ^ c) ^ 2) := by
        refine Real.sqrt_le_sqrt ?_; exact_mod_cast hle
    _ = ((2 * (n + 1) : ℝ)) ^ c := Real.sqrt_sq (by positivity)

/-- **Lemma 23 (part 1, logarithmic form)**: if `upEqComplexity F ≤ c`, then
`Real.logb 2 (gamma2B (toNatMat F)) ≤ c * Real.logb 2 (2 * (n + 1))`. -/
theorem lemma23_logb_gamma2B_le {n c : ℕ}
    {F : BitString n → BitString n → Bool} (h : upEqComplexity F ≤ c) :
    Real.logb 2 (gamma2B (toNatMat F)) ≤ (c : ℝ) * Real.logb 2 (2 * (n + 1)) := by
  by_cases h0 : gamma2B (toNatMat F) = 0
  · rw [h0, Real.logb_zero]
    have h2 : (1 : ℝ) ≤ 2 * (n + 1) := by linarith
    exact mul_nonneg (Nat.cast_nonneg c) (Real.logb_nonneg (by norm_num) h2)
  · have hpos : 0 < gamma2B (toNatMat F) := lt_of_le_of_ne (gamma2B_nonneg _) (Ne.symm h0)
    have hle := lemma23_gamma2B_le_of_upEqComplexity h
    calc Real.logb 2 (gamma2B (toNatMat F))
        ≤ Real.logb 2 (((2 * (n + 1) : ℝ)) ^ c) := Real.logb_le_logb_of_le (by norm_num) hpos hle
      _ = (c : ℝ) * Real.logb 2 (2 * (n + 1)) := Real.logb_pow 2 (2 * ((n : ℝ) + 1)) c

/-- **Lemma 23 (part 2, multiplicative form)**: if `npEqComplexity F ≤ c`, then
`gamma2BInf F ≤ (2 * (n + 1)) ^ c`. -/
theorem lemma23_gamma2BInf_le_of_npEqComplexity {n c : ℕ}
    {F : BitString n → BitString n → Bool} (h : npEqComplexity F ≤ c) :
    gamma2BInf F ≤ ((2 * (n + 1) : ℝ)) ^ c := by
  obtain ⟨π, hrun, hcost⟩ :=
    (ENat.iInf_subtype_natCast_le_natCast_iff (d := NondetEqProtocol.cost)).mp h
  obtain ⟨hsq, happrox, _⟩ := gamma2B_nondetEqProtocol_bound π
  rw [hrun] at happrox
  have hle : gamma2BInfSq F ≤ ((2 * (n + 1)) ^ c) ^ 2 :=
    (gamma2BInfSq_le_of_approx happrox).trans
      (hsq.trans (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by omega) hcost) 2))
  calc gamma2BInf F
      = Real.sqrt (gamma2BInfSq F : ℝ) := gamma2BInf_eq_sqrt F
    _ ≤ Real.sqrt ((((2 * (n + 1) : ℝ)) ^ c) ^ 2) := by
        refine Real.sqrt_le_sqrt ?_; exact_mod_cast hle
    _ = ((2 * (n + 1) : ℝ)) ^ c := Real.sqrt_sq (by positivity)

/-- **Lemma 23 (part 2, logarithmic form)**: if `npEqComplexity F ≤ c`, then
`Real.logb 2 (gamma2BInf F) ≤ c * Real.logb 2 (2 * (n + 1))`. -/
theorem lemma23_logb_gamma2BInf_le {n c : ℕ}
    {F : BitString n → BitString n → Bool} (h : npEqComplexity F ≤ c) :
    Real.logb 2 (gamma2BInf F) ≤ (c : ℝ) * Real.logb 2 (2 * (n + 1)) := by
  by_cases h0 : gamma2BInf F = 0
  · rw [h0, Real.logb_zero]
    have h2 : (1 : ℝ) ≤ 2 * (n + 1) := by linarith
    exact mul_nonneg (Nat.cast_nonneg c) (Real.logb_nonneg (by norm_num) h2)
  · have hpos : 0 < gamma2BInf F := lt_of_le_of_ne (gamma2BInf_nonneg _) (Ne.symm h0)
    have hle := lemma23_gamma2BInf_le_of_npEqComplexity h
    calc Real.logb 2 (gamma2BInf F)
        ≤ Real.logb 2 (((2 * (n + 1) : ℝ)) ^ c) := Real.logb_le_logb_of_le (by norm_num) hpos hle
      _ = (c : ℝ) * Real.logb 2 (2 * (n + 1)) := Real.logb_pow 2 (2 * ((n : ℝ) + 1)) c

/-- **Lemma 24 (part 1)**: `U·EQ^{cc}(F) = ⌈log₂ χ₁ᴮ(F)⌉ + 1` on any finite domain.
(The `+ 1` reflects the single Equality oracle query in Definitions 12–14.) -/
theorem lemma24_uEqComplexity_eq_clog_blockyPartitionNum {X Y : Type*} [Finite X] [Finite Y]
    (F : X → Y → Bool) :
    uEqComplexity F = ((Nat.clog 2 (blockyPartitionNum F).toNat + 1 : ℕ) : ℕ∞) := by
  classical
  obtain ⟨r, B, hpart, hr⟩ := exists_blockyPartitionNum F
  have hr_nat : (blockyPartitionNum F).toNat = r := by rw [← hr]; rfl
  rw [hr_nat]
  refine le_antisymm ?_ ?_
  · set m := Nat.clog 2 r
    have hr_le : r ≤ 2 ^ m := Nat.le_pow_clog one_lt_two r
    choose fX fY hiff using hpart.1
    let e := BitString.equivFin m
    let π : ManyOneEqProtocol X Y :=
      { witnessBits := m
        fX := fun w x => if h : (e w : ℕ) < r then fX ⟨e w, h⟩ x else none
        fY := fun w y => if h : (e w : ℕ) < r then fY ⟨e w, h⟩ y else some (Sum.inr y) }
    have hrun : π.run = F := by
      ext x y
      rw [Bool.eq_iff_iff, π.run_eq_true_iff]
      have hiff_part := isBlockyPartition_iff.mp hpart
      constructor
      · rintro ⟨w, hw⟩
        by_cases hlt : (e w : ℕ) < r
        · simp only [π, hlt, ↓reduceDIte] at hw
          have hBt : B ⟨e w, hlt⟩ x y = true := (hiff ⟨e w, hlt⟩ x y).mpr hw
          by_contra hAf
          have := hiff_part.2.2 x y ⟨e w, hlt⟩ (Bool.eq_false_iff.mpr hAf)
          simp [hBt] at this
        · simp [π, hlt] at hw
      · intro hF
        obtain ⟨i, hi, _⟩ := hiff_part.2.1 x y hF
        refine ⟨e.symm ⟨i.1, i.isLt.trans_le hr_le⟩, ?_⟩
        have hlt : (e (e.symm ⟨i.1, i.isLt.trans_le hr_le⟩) : ℕ) < r := by simp [i.isLt]
        simp only [π, hlt, ↓reduceDIte]
        have hi_eq : (⟨(e (e.symm ⟨i.1, i.isLt.trans_le hr_le⟩) : ℕ), hlt⟩ : Fin r) = i := by
          ext; simp
        rw [hi_eq]
        exact (hiff i x y).mp hi
    have hunamb : π.IsUnambiguous := by
      intro w₁ w₂ x y h1 h2
      by_cases hl1 : (e w₁ : ℕ) < r
      · by_cases hl2 : (e w₂ : ℕ) < r
        · simp only [π, hl1, hl2, ↓reduceDIte] at h1 h2
          have hB1 : B ⟨e w₁, hl1⟩ x y = true := (hiff _ x y).mpr h1
          have hB2 : B ⟨e w₂, hl2⟩ x y = true := (hiff _ x y).mpr h2
          have hF : F x y = true := by
            have hsum := hpart.2 x y
            have hle := Finset.single_le_sum (f := fun i : Fin r => (B i x y).toNat)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨e w₁, hl1⟩)
            rw [hsum, hB1, Bool.toNat_true] at hle
            cases hFx : F x y <;> simp_all
          obtain ⟨i₀, _, huniq⟩ := (isBlockyPartition_iff.mp hpart).2.1 x y hF
          have heq1 := huniq ⟨e w₁, hl1⟩ hB1
          have heq2 := huniq ⟨e w₂, hl2⟩ hB2
          have hv : (e w₁ : ℕ) = (e w₂ : ℕ) :=
            congrArg (fun x : Fin r => x.val) (heq1.trans heq2.symm)
          exact e.injective (Fin.ext hv)
        · simp [π, hl2] at h2
      · simp [π, hl1] at h1
    exact (iInf_le (fun π' : {π' : ManyOneEqProtocol X Y // π'.IsUnambiguous ∧ π'.run = F} =>
      (π'.1.cost : ℕ∞)) ⟨π, hunamb, hrun⟩).trans_eq rfl
  · refine le_iInf fun π => ?_
    let e := (BitString.equivFin π.1.witnessBits).symm
    let B' : Fin (2 ^ π.1.witnessBits) → X → Y → Bool :=
      fun i x y => EqProtocol.eqBit (π.1.fX (e i)) (π.1.fY (e i)) x y
    have hpart' : IsBlockyPartition F B' := by
      rw [isBlockyPartition_iff]
      refine ⟨fun i => ⟨π.1.fX (e i), π.1.fY (e i), fun x y =>
          EqProtocol.eqBit_eq_true_iff _ _ x y⟩, fun x y hF => ?_, fun x y i hAf => ?_⟩
      · have hrun : π.1.run x y = true := by rw [π.2.2]; exact hF
        obtain ⟨w, hw⟩ := (π.1.run_eq_true_iff x y).mp hrun
        refine ⟨BitString.equivFin π.1.witnessBits w, ?_, fun j hj => ?_⟩
        · simp [B', e, hw]
        · simp only [B', EqProtocol.eqBit_eq_true_iff] at hj
          have hw' : e j = w := π.2.1 (e j) w x y hj hw
          rw [← hw']; simp [e]
      · refine Bool.eq_false_iff.mpr fun ht => ?_
        simp only [B', EqProtocol.eqBit_eq_true_iff] at ht
        have hrun : π.1.run x y = true := (π.1.run_eq_true_iff x y).mpr ⟨e i, ht⟩
        rw [π.2.2] at hrun
        simp [hAf] at hrun
    have hr_le : r ≤ 2 ^ π.1.witnessBits := by
      have h1 : blockyPartitionNum F ≤ (2 ^ π.1.witnessBits : ℕ) :=
        blockyPartitionNum_le_iff.mpr ⟨B', hpart'⟩
      rw [← hr] at h1
      exact_mod_cast h1
    have hclog : Nat.clog 2 r ≤ π.1.witnessBits := Nat.clog_le_of_le_pow hr_le
    exact_mod_cast Nat.succ_le_succ hclog

/-- **Lemma 24 (part 2)**: `∃·EQ^{cc}(F) = ⌈log₂ C₁ᴮ(F)⌉ + 1` on any finite domain.
(The `+ 1` reflects the single Equality oracle query in Definitions 12–14.) -/
theorem lemma24_existsEqComplexity_eq_clog_blockyCoverNum {X Y : Type*} [Finite X] [Finite Y]
    (F : X → Y → Bool) :
    existsEqComplexity F = ((Nat.clog 2 (blockyCoverNum F).toNat + 1 : ℕ) : ℕ∞) := by
  classical
  obtain ⟨r, B, hcov, hr⟩ := exists_blockyCoverNum F
  have hr_nat : (blockyCoverNum F).toNat = r := by rw [← hr]; rfl
  rw [hr_nat]
  refine le_antisymm ?_ ?_
  · set m := Nat.clog 2 r
    have hr_le : r ≤ 2 ^ m := Nat.le_pow_clog one_lt_two r
    choose fX fY hiff using hcov.1
    let e := BitString.equivFin m
    let π : ManyOneEqProtocol X Y :=
      { witnessBits := m
        fX := fun w x => if h : (e w : ℕ) < r then fX ⟨e w, h⟩ x else none
        fY := fun w y => if h : (e w : ℕ) < r then fY ⟨e w, h⟩ y else some (Sum.inr y) }
    have hrun : π.run = F := by
      ext x y
      rw [Bool.eq_iff_iff, π.run_eq_true_iff, hcov.2 x y]
      constructor
      · rintro ⟨w, hw⟩
        by_cases hlt : (e w : ℕ) < r
        · simp only [π, hlt, ↓reduceDIte] at hw
          exact ⟨⟨e w, hlt⟩, (hiff ⟨e w, hlt⟩ x y).mpr hw⟩
        · simp [π, hlt] at hw
      · rintro ⟨i, hi⟩
        refine ⟨e.symm ⟨i.1, i.isLt.trans_le hr_le⟩, ?_⟩
        have hlt : (e (e.symm ⟨i.1, i.isLt.trans_le hr_le⟩) : ℕ) < r := by simp [i.isLt]
        simp only [π, hlt, ↓reduceDIte]
        have hi_eq : (⟨(e (e.symm ⟨i.1, i.isLt.trans_le hr_le⟩) : ℕ), hlt⟩ : Fin r) = i := by
          ext; simp
        rw [hi_eq]
        exact (hiff i x y).mp hi
    exact (iInf_le (fun π' : {π' : ManyOneEqProtocol X Y // π'.run = F} =>
      (π'.1.cost : ℕ∞)) ⟨π, hrun⟩).trans_eq rfl
  · refine le_iInf fun π => ?_
    let e := (BitString.equivFin π.1.witnessBits).symm
    let B' : Fin (2 ^ π.1.witnessBits) → X → Y → Bool :=
      fun i x y => EqProtocol.eqBit (π.1.fX (e i)) (π.1.fY (e i)) x y
    have hcov' : IsBlockyCover F B' := by
      refine ⟨fun i => ⟨π.1.fX (e i), π.1.fY (e i), fun x y =>
          EqProtocol.eqBit_eq_true_iff _ _ x y⟩, fun x y => ?_⟩
      have hrun_eq := congrFun (congrFun π.2 x) y
      rw [← hrun_eq, π.1.run_eq_true_iff]
      constructor
      · rintro ⟨w, hw⟩
        exact ⟨BitString.equivFin π.1.witnessBits w, by simp [B', e, hw]⟩
      · rintro ⟨i, hi⟩
        simp only [B', EqProtocol.eqBit_eq_true_iff] at hi
        exact ⟨e i, hi⟩
    have hr_le : r ≤ 2 ^ π.1.witnessBits := by
      have h1 : blockyCoverNum F ≤ (2 ^ π.1.witnessBits : ℕ) :=
        blockyCoverNum_le_iff.mpr ⟨B', hcov'⟩
      rw [← hr] at h1
      exact_mod_cast h1
    have hclog : Nat.clog 2 r ≤ π.1.witnessBits := Nat.clog_le_of_le_pow hr_le
    exact_mod_cast Nat.succ_le_succ hclog

private theorem clog_pow_le_four_mul {n c r : ℕ}
    (hr : r ≤ ((2 * (n + 1)) ^ c) ^ 2) :
    Nat.clog 2 r ≤ 4 * c * Nat.clog 2 (n + 2) := by
  refine Nat.clog_le_of_le_pow ?_
  have h1 : 2 * (n + 1) ≤ 2 ^ (2 * Nat.clog 2 (n + 2)) := by
    have hle : n + 2 ≤ 2 ^ Nat.clog 2 (n + 2) := Nat.le_pow_clog one_lt_two (n + 2)
    have hc1 : 1 ≤ Nat.clog 2 (n + 2) := Nat.clog_pos one_lt_two (by omega)
    have h2 : 2 ≤ 2 ^ Nat.clog 2 (n + 2) := by
      simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) hc1
    calc 2 * (n + 1)
        ≤ 2 * (n + 2) := by omega
      _ ≤ 2 ^ Nat.clog 2 (n + 2) * 2 ^ Nat.clog 2 (n + 2) := Nat.mul_le_mul h2 hle
      _ = 2 ^ (2 * Nat.clog 2 (n + 2)) := by rw [← pow_add, two_mul]
  calc r ≤ ((2 * (n + 1)) ^ c) ^ 2 := hr
    _ ≤ ((2 ^ (2 * Nat.clog 2 (n + 2))) ^ c) ^ 2 :=
        Nat.pow_le_pow_left (Nat.pow_le_pow_left h1 c) 2
    _ = 2 ^ (4 * c * Nat.clog 2 (n + 2)) := by
        rw [← pow_mul, ← pow_mul]
        congr 1; ring

/-- **Theorem 2 (part 1, unambiguous characterization)**: for every
`F : BitString n → BitString n → Bool`,
`UP^{EQcc}(F) ≤ U·EQ^{cc}(F) = ⌈log₂ χ₁ᴮ(F)⌉ + 1` and whenever `UP^{EQcc}(F) ≤ c`,
`⌈log₂ χ₁ᴮ(F)⌉ ≤ 4 * c * ⌈log₂(n + 2)⌉`. -/
theorem theorem2_upEq_characterization {n : ℕ} (F : BitString n → BitString n → Bool) :
    upEqComplexity F ≤ uEqComplexity F ∧
      uEqComplexity F = ((Nat.clog 2 (blockyPartitionNum F).toNat + 1 : ℕ) : ℕ∞) ∧
      (∀ c : ℕ, upEqComplexity F ≤ c →
        Nat.clog 2 (blockyPartitionNum F).toNat ≤ 4 * c * Nat.clog 2 (n + 2)) := by
  refine ⟨upEqComplexity_le_uEqComplexity F,
    lemma24_uEqComplexity_eq_clog_blockyPartitionNum F, fun c hc => ?_⟩
  have h1 := lemma22_blockyPartitionNum_le_gamma2B_sq F
  have h2 := lemma23_gamma2B_le_of_upEqComplexity hc
  have hsq : ((blockyPartitionNum F).toNat : ℝ) ≤ (((2 * (n + 1) : ℝ)) ^ c) ^ 2 :=
    h1.trans (pow_le_pow_left₀ (gamma2B_nonneg _) h2 2)
  have hnat : (blockyPartitionNum F).toNat ≤ ((2 * (n + 1)) ^ c) ^ 2 := by
    exact_mod_cast hsq
  exact clog_pow_le_four_mul hnat

/-- **Theorem 2 (part 2, nondeterministic characterization)**: for every
`F : BitString n → BitString n → Bool`,
`NP^{EQcc}(F) ≤ ∃·EQ^{cc}(F) = ⌈log₂ C₁ᴮ(F)⌉ + 1` and whenever `NP^{EQcc}(F) ≤ c`,
`⌈log₂ C₁ᴮ(F)⌉ ≤ 4 * c * ⌈log₂(n + 2)⌉`. -/
theorem theorem2_npEq_characterization {n : ℕ} (F : BitString n → BitString n → Bool) :
    npEqComplexity F ≤ existsEqComplexity F ∧
      existsEqComplexity F = ((Nat.clog 2 (blockyCoverNum F).toNat + 1 : ℕ) : ℕ∞) ∧
      (∀ c : ℕ, npEqComplexity F ≤ c →
        Nat.clog 2 (blockyCoverNum F).toNat ≤ 4 * c * Nat.clog 2 (n + 2)) := by
  refine ⟨npEqComplexity_le_existsEqComplexity F,
    lemma24_existsEqComplexity_eq_clog_blockyCoverNum F, fun c hc => ?_⟩
  have h1 := lemma22_blockyCoverNum_le_gamma2BInf_sq F
  have h2 := lemma23_gamma2BInf_le_of_npEqComplexity hc
  have hsq : ((blockyCoverNum F).toNat : ℝ) ≤ (((2 * (n + 1) : ℝ)) ^ c) ^ 2 :=
    h1.trans (pow_le_pow_left₀ (gamma2BInf_nonneg _) h2 2)
  have hnat : (blockyCoverNum F).toNat ≤ ((2 * (n + 1)) ^ c) ^ 2 := by
    exact_mod_cast hsq
  exact clog_pow_le_four_mul hnat

/-- **Corollary 3 (part 1)**: `UP^{EQcc} = U·EQ^{cc}`. -/
theorem corollary3_classUPEQcc_eq_classUEQcc : ClassUPEQcc = ClassUEQcc := by
  ext F
  constructor
  · rintro ⟨C, k, hF⟩
    refine ⟨4 * C + 1, k + 1, fun n => ?_⟩
    obtain ⟨_, huEq, hclog⟩ := theorem2_upEq_characterization (F n)
    change uEqComplexity (F n) ≤ ((4 * C + 1) * (Nat.clog 2 (n + 2)) ^ (k + 1) : ℕ)
    rw [huEq]
    have hbound := hclog (C * (Nat.clog 2 (n + 2)) ^ k) (hF n)
    have hc1 : 1 ≤ (Nat.clog 2 (n + 2)) ^ (k + 1) :=
      Nat.one_le_pow _ _ (Nat.clog_pos one_lt_two (by omega))
    have hle : Nat.clog 2 (blockyPartitionNum (F n)).toNat + 1 ≤
        (4 * C + 1) * (Nat.clog 2 (n + 2)) ^ (k + 1) := by
      have hmul : 4 * (C * (Nat.clog 2 (n + 2)) ^ k) * Nat.clog 2 (n + 2) =
          4 * C * (Nat.clog 2 (n + 2)) ^ (k + 1) := by rw [pow_succ]; ring
      rw [hmul] at hbound
      nlinarith
    exact_mod_cast hle
  · rintro ⟨C, k, hF⟩
    exact ⟨C, k, fun n => (upEqComplexity_le_uEqComplexity (F n)).trans (hF n)⟩

/-- **Corollary 3 (part 2)**: `NP^{EQcc} = ∃·EQ^{cc}`. -/
theorem corollary3_classNPEQcc_eq_classExistsEQcc : ClassNPEQcc = ClassExistsEQcc := by
  ext F
  constructor
  · rintro ⟨C, k, hF⟩
    refine ⟨4 * C + 1, k + 1, fun n => ?_⟩
    obtain ⟨_, heEq, hclog⟩ := theorem2_npEq_characterization (F n)
    change existsEqComplexity (F n) ≤ ((4 * C + 1) * (Nat.clog 2 (n + 2)) ^ (k + 1) : ℕ)
    rw [heEq]
    have hbound := hclog (C * (Nat.clog 2 (n + 2)) ^ k) (hF n)
    have hc1 : 1 ≤ (Nat.clog 2 (n + 2)) ^ (k + 1) :=
      Nat.one_le_pow _ _ (Nat.clog_pos one_lt_two (by omega))
    have hle : Nat.clog 2 (blockyCoverNum (F n)).toNat + 1 ≤
        (4 * C + 1) * (Nat.clog 2 (n + 2)) ^ (k + 1) := by
      have hmul : 4 * (C * (Nat.clog 2 (n + 2)) ^ k) * Nat.clog 2 (n + 2) =
          4 * C * (Nat.clog 2 (n + 2)) ^ (k + 1) := by rw [pow_succ]; ring
      rw [hmul] at hbound
      nlinarith
    exact_mod_cast hle
  · rintro ⟨C, k, hF⟩
    exact ⟨C, k, fun n => (npEqComplexity_le_existsEqComplexity (F n)).trans (hF n)⟩

end Lemmas23And24AndTheorem2

end Papers.lipics_itcs_2023_89
